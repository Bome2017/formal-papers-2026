module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17942.TermGraph
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Logic.Relation
import Mathlib.Order.Prod.Lex.Basic

/-!
# Proper Term Graph Rewriting and Plump's Lifting Theorems

This module formalizes proper term graph rewrite steps, garbage collection, and Plump's
confluence lifting theorems from Section 3.4 of Carmosino, Dang, and Jackman (`arXiv:2602.17942`),
building on `Papers/arxiv_2602_17942/TermGraph.lean`:

- Open-vertex pattern matching `MatchesAt` (`\label{def:redux}`, `03-DeMorgan-Simp.tex:201-204`),
  proper rewrite steps `ProperStep` (`\label{def:tgrs}`, `03-DeMorgan-Simp.tex:141-153` and
  Algorithm `\label{algo:ckt-simp-system}`), and the collapse-plus-proper system `CollapseTRS`.
- **Plump Corollary 1.7.4 (`plump_collapse_convergent`)**: for every convergent TRS `R` (even
  non-left-linear), `CollapseTRS R` is terminating and confluent up to hypergraph isomorphism
  (`03-DeMorgan-Simp.tex:163-167`, `\label{thm:ckt-simp-systems}` (1)).
- **Plump Theorem 1.7.12 (`plump_plain_convergent_of_leftLinear`)**: for every **left-linear**
  convergent TRS `R`, plain term graph rewriting `ProperStep R` is terminating and confluent up to
  bisimilarity (the sharp left-linear form of `\label{thm:ckt-simp-systems}` (2),
  `03-DeMorgan-Simp.tex:168`).
- **General plain rewriting (`plump_plain_terminating_and_normal_bisim`)**: for every convergent
  TRS `R`, `ProperStep R` is terminating and derivations ending at `R`-normal unrollings are
  bisimilar.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib.Circuits Relation

namespace TermGraph

variable {σ : Signature.{0}} {Z : Type}

/-! ## 1. Pattern Matching (`MatchesAt`) and Term-to-Graph Match Lifting -/

/-- Open-vertex pattern matching (`\label{def:redux}`, `03-DeMorgan-Simp.tex:201-204`):
`MatchesAt G p t v` holds iff the pattern `◇t` admits a root-preserving morphism into `G[v]`
sending each open vertex `z ∈ Z` to `p z`. -/
inductive MatchesAt (G : TermGraph σ) (p : Z → Fin G.numNodes) :
    SigTerm σ Z → Fin G.numNodes → Prop
  /-- An open variable `z` matches `v` iff `p z = v`. -/
  | var (z : Z) (v : Fin G.numNodes) : p z = v → MatchesAt G p (.var z) v
  /-- An application `f(t₁, ..., t_k)` matches `v` iff `G.lab v = f`, arities agree, and each
  argument `t_i` matches the `i`-th child of `v`. -/
  | app (f : σ.Op) (args : List (SigTerm σ Z)) (v : Fin G.numNodes) :
      G.lab v = f →
      (hlen : args.length = (G.args v).length) →
      (∀ (k : ℕ) (hk : k < args.length),
        MatchesAt G p args[k] ((G.args v)[k]'(hlen ▸ hk))) →
      MatchesAt G p (.app f args) v

/-- Pattern matching depends only on `p` restricted to `t.varList`. -/
theorem MatchesAt.congr {G : TermGraph σ} {p₁ p₂ : Z → Fin G.numNodes}
    {t : SigTerm σ Z} {v : Fin G.numNodes}
    (hp : ∀ z ∈ t.varList, p₁ z = p₂ z) (h : MatchesAt G p₁ t v) :
    MatchesAt G p₂ t v := by
  induction h with
  | var z v hv =>
    exact MatchesAt.var z v ((hp z (by simp)).symm.trans hv)
  | app f args v hlab hlen _ ih =>
    refine MatchesAt.app f args v hlab hlen fun k hk ↦ ih k hk fun z hz ↦ hp z ?_
    simp only [SigTerm.varList_app, List.mem_flatMap]
    exact ⟨args[k], List.getElem_mem hk, hz⟩

/-- A matched pattern at vertex `v` unrolls to `t.subst (fun z ↦ G.termAt (p z))`. -/
theorem MatchesAt.termAt_eq {G : TermGraph σ} {p : Z → Fin G.numNodes}
    {t : SigTerm σ Z} {v : Fin G.numNodes} (h : MatchesAt G p t v) :
    G.termAt v = t.subst (fun z ↦ G.termAt (p z)) := by
  induction h with
  | var z v hv =>
    subst hv
    simp only [SigTerm.subst_var]
  | app f args v hlab hlen _ ih =>
    rw [G.termAt_eq v, hlab]
    simp only [SigTerm.subst_app]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk₁ hk₂
      simp only [List.getElem_map]
      exact ih k (by simpa using hk₂)

private theorem matchesAt_var_reach {G : TermGraph σ} {p : Z → Fin G.numNodes}
    {u : SigTerm σ Z} {w : Fin G.numNodes} (hm : MatchesAt G p u w)
    {z : Z} (hz : z ∈ u.varList) : ReflTransGen G.Child w (p z) := by
  induction hm with
  | var z' w hw =>
    simp only [SigTerm.varList_var, List.mem_singleton] at hz
    subst hz; rw [hw]
  | app f args w _ hlen _ ih =>
    simp only [SigTerm.varList_app, List.mem_flatMap] at hz
    rcases hz with ⟨a, ha, hza⟩
    rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
    have hcw : G.Child w ((G.args w)[k]'(hlen ▸ hk)) := (G.child_iff _ _).mpr (List.getElem_mem _)
    exact ReflTransGen.head hcw (ih k hk hza)

/-- Every variable occurring in a matched non-variable pattern `t` at `v` maps to a strict
descendant of `v` in `G`. -/
theorem MatchesAt.var_strict_descendant {G : TermGraph σ} {p : Z → Fin G.numNodes}
    {t : SigTerm σ Z} {v : Fin G.numNodes} (h : MatchesAt G p t v)
    (hnv : ∀ z, t ≠ .var z) {z : Z} (hz : z ∈ t.varList) :
    TransGen G.Child v (p z) := by
  cases h with
  | var z' _ _ => exact False.elim (hnv z' rfl)
  | app f args _ _ hlen hkids =>
    simp only [SigTerm.varList_app, List.mem_flatMap] at hz
    rcases hz with ⟨a, ha, hza⟩
    rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
    have hcw : G.Child v ((G.args v)[k]'(hlen ▸ hk)) := (G.child_iff _ _).mpr (List.getElem_mem _)
    exact TransGen.head' hcw (matchesAt_var_reach (hkids k hk) hza)

private theorem getElem_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (h : xs.map f = ys.map g)
    (k : ℕ) (hx : k < xs.length) (hy : k < ys.length) :
    f xs[k] = g ys[k] := by
  have hopt := congrArg (fun l ↦ l[k]?) h
  rw [List.getElem?_eq_getElem (by simpa using hx),
    List.getElem?_eq_getElem (by simpa using hy),
    Option.some.injEq, List.getElem_map, List.getElem_map] at hopt
  exact hopt

private theorem exists_node_of_termAt_eq_subst {G : TermGraph σ} {τ : Z → SigTerm σ Empty}
    (u : SigTerm σ Z) (w : Fin G.numNodes) (hw : G.termAt w = u.subst τ) :
    ∀ z ∈ u.varList, ∃ x : Fin G.numNodes, G.termAt x = τ z := by
  match u with
  | .var z' =>
    intro z hz
    simp only [SigTerm.varList_var, List.mem_singleton] at hz
    subst hz
    simp only [SigTerm.subst_var] at hw
    exact ⟨w, hw⟩
  | .app f args =>
    intro z hz
    rw [G.termAt_eq w] at hw
    simp only [SigTerm.subst_app, SigTerm.app.injEq] at hw
    rcases hw with ⟨_, hmap⟩
    simp only [SigTerm.varList_app, List.mem_flatMap] at hz
    rcases hz with ⟨a, ha, hza⟩
    rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
    have hlen : (G.args w).length = args.length := by
      simpa only [List.length_map] using congrArg List.length hmap
    have hk_eq : G.termAt ((G.args w)[k]'(hlen ▸ hk)) = args[k].subst τ :=
      getElem_of_map_eq hmap k (hlen ▸ hk) hk
    have hsz : args[k].size < 1 + (args.map SigTerm.size).sum := by
      simpa only [SigTerm.size_app] using SigTerm.size_lt_of_mem_args (f := f) (List.getElem_mem hk)
    exact exists_node_of_termAt_eq_subst args[k] ((G.args w)[k]'(hlen ▸ hk)) hk_eq z hza
termination_by u.size

private theorem matchesAt_of_injective_aux {G : TermGraph σ} (hinj : Function.Injective G.termAt)
    {τ : Z → SigTerm σ Empty} {p : Z → Fin G.numNodes}
    (u : SigTerm σ Z) (w : Fin G.numNodes) (hw : G.termAt w = u.subst τ)
    (hp : ∀ z ∈ u.varList, G.termAt (p z) = τ z) : MatchesAt G p u w := by
  match u with
  | .var z' =>
    simp only [SigTerm.subst_var] at hw
    exact MatchesAt.var z' w (hinj ((hp z' (by simp)).trans hw.symm))
  | .app f args =>
    rw [G.termAt_eq w] at hw
    simp only [SigTerm.subst_app, SigTerm.app.injEq] at hw
    rcases hw with ⟨hlab, hmap⟩
    have hlen : args.length = (G.args w).length := by
      simpa only [List.length_map] using (congrArg List.length hmap).symm
    refine MatchesAt.app f args w hlab hlen fun k hk ↦ ?_
    have hk_eq : G.termAt ((G.args w)[k]'(hlen ▸ hk)) = args[k].subst τ :=
      getElem_of_map_eq hmap k (hlen ▸ hk) hk
    have hsz : args[k].size < 1 + (args.map SigTerm.size).sum := by
      simpa only [SigTerm.size_app] using SigTerm.size_lt_of_mem_args (f := f) (List.getElem_mem hk)
    exact matchesAt_of_injective_aux hinj args[k] ((G.args w)[k]'(hlen ▸ hk)) hk_eq fun z hz ↦
      hp z (by
        simp only [SigTerm.varList_app, List.mem_flatMap]
        exact ⟨args[k], List.getElem_mem hk, hz⟩)
termination_by u.size

/-- Lifting a term match to a term-graph match when `G.termAt` is **injective** (collapse-normal).
-/
theorem exists_matchesAt_of_injective {G : TermGraph σ} (hinj : Function.Injective G.termAt)
    {t : SigTerm σ Z} {v : Fin G.numNodes} {τ : Z → SigTerm σ Empty}
    (heq : G.termAt v = t.subst τ) :
    ∃ p : Z → Fin G.numNodes, MatchesAt G p t v ∧ ∀ z ∈ t.varList, G.termAt (p z) = τ z := by
  classical
  let p : Z → Fin G.numNodes := fun z ↦
    if h : ∃ x : Fin G.numNodes, G.termAt x = τ z then Classical.choose h else v
  have hp : ∀ z ∈ t.varList, G.termAt (p z) = τ z := by
    intro z hz
    have h := exists_node_of_termAt_eq_subst t v heq z hz
    simp only [p, h, ↓reduceDIte]
    exact Classical.choose_spec h
  exact ⟨p, matchesAt_of_injective_aux hinj t v heq hp, hp⟩

/-- Lifting a term match to a term-graph match when `t` is **linear** (even WITHOUT collapse). -/
theorem exists_matchesAt_of_linear {G : TermGraph σ} (t : SigTerm σ Z) {v : Fin G.numNodes}
    {τ : Z → SigTerm σ Empty} (hlin : t.IsLinear) (heq : G.termAt v = t.subst τ) :
    ∃ p : Z → Fin G.numNodes, MatchesAt G p t v ∧ ∀ z ∈ t.varList, G.termAt (p z) = τ z := by
  classical
  match t with
  | .var z =>
    refine ⟨fun _ ↦ v, MatchesAt.var z v rfl, fun z' hz' ↦ ?_⟩
    simp only [SigTerm.varList_var, List.mem_singleton] at hz'
    subst hz'
    simpa only [SigTerm.subst_var] using heq
  | .app f args =>
    rw [G.termAt_eq v] at heq
    simp only [SigTerm.subst_app, SigTerm.app.injEq] at heq
    rcases heq with ⟨hlab, hmap⟩
    have hlen : args.length = (G.args v).length := by
      simpa only [List.length_map] using (congrArg List.length hmap).symm
    have hnd : (args.flatMap SigTerm.varList).Nodup := by
      simpa only [SigTerm.varList_app] using (SigTerm.isLinear_iff _).mp hlin
    have hlin_k : ∀ (k : Fin args.length), args[k.val].IsLinear := fun k ↦
      (SigTerm.isLinear_iff _).mpr
        ((List.nodup_flatMap.mp hnd).1 args[k.val] (List.getElem_mem k.isLt))
    have hdisj : ∀ (i j : Fin args.length), i ≠ j →
        List.Disjoint args[i.val].varList args[j.val].varList := by
      intro i j hij
      have hpw := (List.nodup_flatMap.mp hnd).2
      have hord : ∀ (a b : Fin args.length), a.val < b.val →
          List.Disjoint args[a.val].varList args[b.val].varList := fun a b hab ↦
        List.pairwise_iff_getElem.mp hpw a.val b.val a.isLt b.isLt hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hord i j hlt
      · exact (hord j i hgt).symm
    have hch : ∀ k : Fin args.length,
        ∃ p_k : Z → Fin G.numNodes,
          MatchesAt G p_k args[k.val] ((G.args v)[k.val]'(hlen ▸ k.isLt)) ∧
          ∀ z ∈ args[k.val].varList, G.termAt (p_k z) = τ z := by
      intro k
      have hk_eq : G.termAt ((G.args v)[k.val]'(hlen ▸ k.isLt)) = args[k.val].subst τ :=
        getElem_of_map_eq hmap k.val (hlen ▸ k.isLt) k.isLt
      have hsz : args[k.val].size < 1 + (args.map SigTerm.size).sum := by
        simpa only [SigTerm.size_app] using
          SigTerm.size_lt_of_mem_args (f := f) (List.getElem_mem k.isLt)
      exact exists_matchesAt_of_linear args[k.val] (hlin_k k) hk_eq
    let p_fn : Fin args.length → Z → Fin G.numNodes := fun k ↦ Classical.choose (hch k)
    let p : Z → Fin G.numNodes := fun z ↦
      if h : ∃ k : Fin args.length, z ∈ args[k.val].varList then
        p_fn (Classical.choose h) z
      else v
    have hp_agree : ∀ (k : Fin args.length) (z : Z), z ∈ args[k.val].varList →
        p z = p_fn k z := by
      intro k z hzk
      have hex : ∃ j : Fin args.length, z ∈ args[j.val].varList := ⟨k, hzk⟩
      simp only [p, hex, ↓reduceDIte]
      have hjeq : Classical.choose hex = k := by
        by_contra hne
        exact hdisj _ _ hne (Classical.choose_spec hex) hzk
      rw [hjeq]
    refine ⟨p, MatchesAt.app f args v hlab hlen fun k hk ↦ ?_, fun z hz ↦ ?_⟩
    · exact MatchesAt.congr (fun z hzk ↦ (hp_agree ⟨k, hk⟩ z hzk).symm)
        (Classical.choose_spec (hch ⟨k, hk⟩)).1
    · simp only [SigTerm.varList_app, List.mem_flatMap] at hz
      rcases hz with ⟨a, ha, hza⟩
      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
      rw [hp_agree ⟨k, hk⟩ z hza]
      exact (Classical.choose_spec (hch ⟨k, hk⟩)).2 z hza
termination_by t.size

/-! ## 2. Pre-Graphs, Garbage Collection, and Proper Rewrite Steps -/

/-- Intermediate finite acyclic pre-graph before garbage collection (may contain unreachable
vertices). -/
structure PreGraph (σ : Signature.{0}) (V : Type) : Type where
  /-- Root vertex. -/
  root : V
  /-- Label of each vertex's unique edge. -/
  lab : V → σ.Op
  /-- Argument vertex list of each vertex's unique edge. -/
  args : V → List V
  /-- Argument list length matches `σ.Arity (lab v)`. -/
  args_length : ∀ v : V, (args v).length = σ.Arity (lab v)
  /-- Acyclicity. -/
  acyclic : WellFounded (fun c p : V ↦ c ∈ args p)

/-- Unrolling of a vertex in a `PreGraph`. -/
noncomputable def PreGraph.termAt {V : Type} (P : PreGraph σ V) : V → SigTerm σ Empty :=
  P.acyclic.fix fun v rec ↦ .app (P.lab v) ((P.args v).attach.map fun ⟨c, hc⟩ ↦ rec c hc)

/-- Unfolding equation for `PreGraph.termAt`. -/
theorem PreGraph.termAt_eq {V : Type} (P : PreGraph σ V) (v : V) :
    P.termAt v = .app (P.lab v) ((P.args v).map P.termAt) := by
  conv_lhs => unfold PreGraph.termAt; rw [WellFounded.fix_eq]
  congr 1
  change ((P.args v).attach.map fun ⟨c, _⟩ ↦ P.termAt c) = (P.args v).map P.termAt
  exact List.map_attach_eq_pmap.trans (by simp)

/-- Garbage-collect a `PreGraph` to a `TermGraph` by keeping only vertices reachable from `root`
(Plump Definition 1.4.5 Step 3 / Algorithm `\label{algo:ckt-simp-system}` Step 5). -/
noncomputable def PreGraph.gc {V : Type} [Fintype V] (P : PreGraph σ V) : TermGraph σ := by
  classical
  let Reach : V → Prop := fun u ↦ ReflTransGen (fun p c ↦ c ∈ P.args p) P.root u
  let R := { u : V // Reach u }
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  refine
    { numNodes := Fintype.card R
      root := e ⟨P.root, .refl⟩
      lab := fun k ↦ P.lab (e.symm k).val
      args := fun k ↦ (P.args (e.symm k).val).attach.map fun ⟨c, hc⟩ ↦
        e ⟨c, (e.symm k).property.tail hc⟩
      args_length := fun k ↦ by
        simp only [List.length_map, List.length_attach]
        exact P.args_length (e.symm k).val
      reachable := ?_
      acyclic := ?_ }
  · intro k
    have hr := (e.symm k).property
    have hgen : ∀ (u : V) (hu : Reach u),
        ReflTransGen
          (fun p c : Fin (Fintype.card R) ↦
            c ∈ (P.args (e.symm p).val).attach.map fun ⟨w, hw⟩ ↦
              e ⟨w, (e.symm p).property.tail hw⟩)
          (e ⟨P.root, .refl⟩) (e ⟨u, hu⟩) := by
      intro u hu
      induction hu with
      | refl => exact .refl
      | @tail a b hab hstep ih =>
        refine ih.tail ?_
        have hstep' : b ∈ P.args (e.symm (e ⟨a, hab⟩)).val := by
          rw [e.symm_apply_apply]; exact hstep
        refine List.mem_map.mpr ⟨⟨b, hstep'⟩, List.mem_attach _ _, ?_⟩
        congr 1
    have hfin := hgen (e.symm k).val hr
    have hek : e ⟨(e.symm k).val, hr⟩ = k := by
      change e (e.symm k) = k; exact e.apply_symm_apply k
    rwa [hek] at hfin
  · refine Subrelation.wf (r := InvImage (fun c p ↦ c ∈ P.args p) (fun k ↦ (e.symm k).val))
      ?_ (InvImage.wf _ P.acyclic)
    intro c p hcp
    rcases List.mem_map.mp hcp with ⟨⟨w, hw⟩, _, rfl⟩
    change (e.symm (e ⟨w, _⟩)).val ∈ P.args (e.symm p).val
    rw [e.symm_apply_apply]
    exact hw

/-- If an injective map `f : Fin H.numNodes → V` maps `H.root` to `P.root` and preserves labels
and argument lists, then `H` is isomorphic to `P.gc`. -/
theorem iso_gc_of_inj {V : Type} [Fintype V] {P : PreGraph σ V} {H : TermGraph σ}
    (f : Fin H.numNodes → V) (hinj : Function.Injective f)
    (hroot : f H.root = P.root)
    (hlab : ∀ v : Fin H.numNodes, P.lab (f v) = H.lab v)
    (hargs : ∀ v : Fin H.numNodes, P.args (f v) = (H.args v).map f) :
    Iso H P.gc := by
  classical
  let Reach : V → Prop := fun u ↦ ReflTransGen (fun p c ↦ c ∈ P.args p) P.root u
  let R := { u : V // Reach u }
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have hreach : ∀ v : Fin H.numNodes, Reach (f v) := by
    intro v
    have hr := H.reachable v
    induction hr with
    | refl => rw [hroot]
    | @tail a b _ hab ih =>
      refine ih.tail ?_
      rw [hargs a]
      exact List.mem_map_of_mem hab
  have hsurj : ∀ u : V, Reach u → ∃ v : Fin H.numNodes, f v = u := by
    intro u hu
    induction hu with
    | refl => exact ⟨H.root, hroot⟩
    | @tail a b _ hab ih =>
      rcases ih with ⟨v, rfl⟩
      rw [hargs v] at hab
      rcases List.mem_map.mp hab with ⟨w, _, hw⟩
      exact ⟨w, hw⟩
  let m : Morphism H P.gc :=
    { toFun := fun v ↦ e ⟨f v, hreach v⟩
      map_root := by
        change e ⟨f H.root, hreach H.root⟩ = e ⟨P.root, .refl⟩
        congr 1; exact Subtype.ext hroot
      map_lab := fun v ↦ by
        change P.lab (e.symm (e ⟨f v, hreach v⟩)).val = H.lab v
        rw [e.symm_apply_apply]; exact hlab v
      map_args := fun v ↦ by
        have hfv : (e.symm (e ⟨f v, hreach v⟩)).val = f v := by rw [e.symm_apply_apply]
        apply List.ext_getElem
        · simp only [PreGraph.gc, List.length_map, List.length_attach]
          change (P.args (e.symm (e ⟨f v, hreach v⟩)).val).length = (H.args v).length
          rw [hfv, hargs v, List.length_map]
        · intro i hi₁ hi₂
          have hi_h : i < (H.args v).length := Nat.lt_of_lt_of_eq hi₂ (List.length_map _)
          have hi_p : i < (P.args (e.symm (e ⟨f v, hreach v⟩)).val).length := by
            rw [hfv, hargs v, List.length_map]; exact hi_h
          simp only [PreGraph.gc, List.getElem_map, List.getElem_attach]
          congr 1
          apply Subtype.ext
          change ((P.args (e.symm (e ⟨f v, hreach v⟩)).val)[i]'hi_p) = f ((H.args v)[i]'hi_h)
          simp only [hfv, hargs v, List.getElem_map] }
  refine (iso_iff H P.gc).mpr ⟨m, ?_, ?_⟩
  · intro u v huv
    have hsub : (⟨f u, hreach u⟩ : R) = ⟨f v, hreach v⟩ := e.injective huv
    exact hinj (congrArg Subtype.val hsub)
  · intro k
    rcases hsurj (e.symm k).val (e.symm k).property with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change e ⟨f v, hreach v⟩ = k
    have hsub : (⟨f v, hreach v⟩ : R) = e.symm k := Subtype.ext hv
    rw [hsub]
    exact e.apply_symm_apply k

/-- Garbage collection preserves the root term `term(gc P) = P.termAt P.root`. -/
theorem PreGraph.gc_term {V : Type} [Fintype V] (P : PreGraph σ V) :
    P.gc.term = P.termAt P.root := by
  classical
  let Reach : V → Prop := fun u ↦ ReflTransGen (fun p c ↦ c ∈ P.args p) P.root u
  let R := { u : V // Reach u }
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have htermAt : ∀ k : Fin P.gc.numNodes, P.gc.termAt k = P.termAt (e.symm k).val := by
    intro k
    induction k using P.gc.acyclic.induction with
    | h k ih =>
      rw [P.gc.termAt_eq, P.termAt_eq]
      change SigTerm.app (P.lab (e.symm k).val) _ = _
      congr 1
      apply List.ext_getElem
      · simp only [PreGraph.gc, List.length_map, List.length_attach]
        rfl
      · intro i hi₁ hi₂
        have hi_p : i < (P.args (e.symm k).val).length := by simpa using hi₂
        rw [List.getElem_map, ih _ (List.getElem_mem (by simpa using hi₁))]
        simp only [PreGraph.gc, List.getElem_map, List.getElem_attach]
        change P.termAt (e.symm (e ⟨(P.args (e.symm k).val)[i]'hi_p, _⟩)).val =
          P.termAt ((P.args (e.symm k).val)[i]'hi_p)
        rw [e.symm_apply_apply]
  rw [term_eq_termAt_root, htermAt]
  change P.termAt (e.symm (e ⟨P.root, .refl⟩)).val = _
  rw [e.symm_apply_apply]

private def rewritePreGraphVar (G : TermGraph σ) (v : Fin G.numNodes) (z : Z)
    (p : Z → Fin G.numNodes) (hdesc : TransGen G.Child v (p z)) :
    PreGraph σ (Fin G.numNodes) :=
  have hne : p z ≠ v := fun heq ↦ G.transGen_child_irrefl v (heq ▸ hdesc)
  let redir : Fin G.numNodes → Fin G.numNodes := fun u ↦ if u = v then p z else u
  { root := redir G.root
    lab := fun u ↦ G.lab (redir u)
    args := fun u ↦ (G.args (redir u)).map redir
    args_length := fun u ↦ by simp [G.args_length]
    acyclic := by
      refine Subrelation.wf (r := InvImage (fun c a ↦ TransGen G.Child a c) redir)
        ?_ (InvImage.wf redir G.wf_transGen_child_rev)
      intro c a hca
      rcases List.mem_map.mp hca with ⟨w, hw, rfl⟩
      have hrc : redir (redir w) = redir w := by
        by_cases h1 : w = v
        · simp [redir, h1]
        · simp [redir, h1]
      change TransGen G.Child (redir a) (redir (redir w))
      rw [hrc]
      have hw' : G.Child (redir a) w := (G.child_iff _ _).mpr hw
      by_cases hwv : w = v
      · subst hwv
        simp only [redir, ↓reduceIte]
        exact TransGen.head hw' hdesc
      · simp only [redir, hwv, ↓reduceIte]
        exact TransGen.single hw' }

private def nonVarOp : (u : SigTerm σ Z) → (∀ z, u ≠ .var z) → σ.Op
  | .var z, h => False.elim (h z rfl)
  | .app g _, _ => g

private def nonVarArgs : (u : SigTerm σ Z) → (∀ z, u ≠ .var z) → List (SigTerm σ Z)
  | .var z, h => False.elim (h z rfl)
  | .app _ ga, _ => ga

private theorem nonVarOp_eq {u : SigTerm σ Z} {g : σ.Op} {ga : List (SigTerm σ Z)}
    (hu : ∀ z, u ≠ .var z) (heq : u = .app g ga) : nonVarOp u hu = g := by
  subst heq; rfl

private theorem nonVarArgs_eq {u : SigTerm σ Z} {g : σ.Op} {ga : List (SigTerm σ Z)}
    (hu : ∀ z, u ≠ .var z) (heq : u = .app g ga) : nonVarArgs u hu = ga := by
  subst heq; rfl

private theorem nonVarArgs_length {u : SigTerm σ Z} (hu : ∀ z, u ≠ .var z) (hwa : u.WellArity) :
    (nonVarArgs u hu).length = σ.Arity (nonVarOp u hu) := by
  cases hwa with
  | var z => exact False.elim (hu z rfl)
  | app _ _ hlen _ => exact hlen

private noncomputable def properSubterms (r : SigTerm σ Z) : List (SigTerm σ Z) :=
  @List.dedup _ (Classical.decEq _) (r.nonVarSubterms.filter (fun u ↦ u.size < r.size))

private noncomputable def idxTerm (L : List (SigTerm σ Z)) (u : SigTerm σ Z) : ℕ :=
  @List.idxOf _ (@instBEqOfDecidableEq _ (Classical.decEq _)) u L

private theorem mem_properSubterms (r u : SigTerm σ Z) :
    u ∈ properSubterms r ↔ u ∈ r.nonVarSubterms ∧ u.size < r.size := by
  let _ : DecidableEq (SigTerm σ Z) := Classical.decEq _
  simp [properSubterms]

private theorem idxTerm_lt {L : List (SigTerm σ Z)} {u : SigTerm σ Z} (h : u ∈ L) :
    idxTerm L u < L.length := by
  let _ : DecidableEq (SigTerm σ Z) := Classical.decEq _
  exact List.idxOf_lt_length_of_mem h

private theorem getElem_idxTerm {L : List (SigTerm σ Z)} {u : SigTerm σ Z} (h : u ∈ L) :
    L[idxTerm L u]'(idxTerm_lt h) = u := by
  let _ : DecidableEq (SigTerm σ Z) := Classical.decEq _
  exact List.getElem_idxOf (idxTerm_lt h)

private noncomputable def rewriteAppSubToV (G : TermGraph σ) (r : SigTerm σ Z)
    (p : Z → Fin G.numNodes) (u : SigTerm σ Z) (hu : u ∈ r.subterms) (hsz : u.size < r.size) :
    Fin G.numNodes ⊕ Fin (properSubterms r).length :=
  match h : u with
  | .var z => Sum.inl (p z)
  | .app g ga =>
    have hL : SigTerm.app g ga ∈ properSubterms r :=
      (mem_properSubterms r _).mpr ⟨SigTerm.mem_nonVarSubterms_of_mem_subterms (h ▸ hu), h ▸ hsz⟩
    Sum.inr ⟨idxTerm (properSubterms r) (.app g ga), idxTerm_lt hL⟩

private theorem list_forall₂_of_getElem {α β : Type} {r : α → β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ (k : ℕ) (hk₁ : k < xs.length) (hk₂ : k < ys.length), r xs[k] ys[k]) :
    List.Forall₂ r xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      exact .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        (ih (by simpa using hlen) fun k hk₁ hk₂ ↦
          h (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂))

private theorem rewriteAppSubToV_congr (G : TermGraph σ) (r : SigTerm σ Z) (p : Z → Fin G.numNodes)
    {u₁ u₂ : SigTerm σ Z} (heq : u₁ = u₂)
    (h₁ : u₁ ∈ r.subterms) (h₂ : u₂ ∈ r.subterms) (s₁ : u₁.size < r.size) (s₂ : u₂.size < r.size) :
    rewriteAppSubToV G r p u₁ h₁ s₁ = rewriteAppSubToV G r p u₂ h₂ s₂ := by
  subst heq; rfl

private noncomputable def rewritePreGraphApp
    (G : TermGraph σ) (v : Fin G.numNodes) (f : σ.Op) (rargs : List (SigTerm σ Z))
    (hrwa : (SigTerm.app f rargs).WellArity)
    (p : Z → Fin G.numNodes)
    (hdesc_all : ∀ z ∈ (SigTerm.app f rargs).varList, TransGen G.Child v (p z)) :
    PreGraph σ (Fin G.numNodes ⊕ Fin (properSubterms (.app f rargs)).length) :=
  let r : SigTerm σ Z := .app f rargs
  let L := properSubterms r
  have hnotvar_L : ∀ (q : Fin L.length) (z : Z), L[q.val] ≠ .var z := fun q z ↦
    SigTerm.not_isVar_of_mem_nonVarSubterms
      ((mem_properSubterms r _).mp (List.getElem_mem q.isLt)).1 z
  have hq_mem : ∀ (q : Fin L.length) {u : SigTerm σ Z},
      u ∈ nonVarArgs L[q.val] (hnotvar_L q) → u ∈ r.subterms ∧ u.size < L[q.val].size := by
    intro q u hu
    have hqL := (mem_properSubterms r _).mp (List.getElem_mem q.isLt)
    have hqsub := SigTerm.mem_subterms_of_mem_nonVarSubterms hqL.1
    cases hql : L[q.val] with
    | var z => exact False.elim (hnotvar_L q z hql)
    | app g ga =>
      rw [hql] at hqsub
      have hu' : u ∈ ga := (nonVarArgs_eq (hnotvar_L q) hql) ▸ hu
      exact ⟨SigTerm.mem_subterms_arg hqsub hu', SigTerm.size_lt_of_mem_args hu'⟩
  { root := Sum.inl G.root
    lab := fun
      | Sum.inl u => if u = v then f else G.lab u
      | Sum.inr q => nonVarOp L[q.val] (hnotvar_L q)
    args := fun
      | Sum.inl u =>
        if u = v then
          rargs.attach.map fun ⟨a, ha⟩ ↦
            rewriteAppSubToV G r p a (SigTerm.mem_subterms_arg (SigTerm.mem_subterms_self r) ha)
              (SigTerm.size_lt_of_mem_args ha)
        else
          (G.args u).map Sum.inl
      | Sum.inr q =>
        (nonVarArgs L[q.val] (hnotvar_L q)).attach.map fun ⟨a, ha⟩ ↦
          rewriteAppSubToV G r p a (hq_mem q ha).1
            (Nat.lt_trans (hq_mem q ha).2 ((mem_properSubterms r _).mp (List.getElem_mem q.isLt)).2)
    args_length := fun
      | Sum.inl u => by
        by_cases huv : u = v
        · cases hrwa with
          | app _ _ hlen _ => simp [huv, hlen]
        · simp [huv, G.args_length u]
      | Sum.inr q => by
        simp only [List.length_map, List.length_attach]
        have hqsub := SigTerm.mem_subterms_of_mem_nonVarSubterms
          ((mem_properSubterms r _).mp (List.getElem_mem q.isLt)).1
        exact nonVarArgs_length (hnotvar_L q) (hrwa.of_mem_subterms hqsub)
    acyclic := by
      let rank : Fin G.numNodes ⊕ Fin L.length → Fin G.numNodes × ℕ
        | Sum.inl u => (u, r.size)
        | Sum.inr q => (v, L[q.val].size)
      have hwf : WellFounded (Prod.Lex (fun c a : Fin G.numNodes ↦ TransGen G.Child a c)
          (· < ·)) :=
        WellFounded.prod_lex G.wf_transGen_child_rev Nat.lt_wfRel.wf
      refine Subrelation.wf
        (r := InvImage (Prod.Lex (fun c a : Fin G.numNodes ↦ TransGen G.Child a c) (· < ·)) rank)
        ?_ (InvImage.wf rank hwf)
      intro c a hca
      have hsubToV_rank : ∀ (u : SigTerm σ Z) (hu : u ∈ r.subterms)
          (hsz : u.size < r.size) (n_lim : ℕ) (hbound : u.size < n_lim),
          Prod.Lex (fun c a : Fin G.numNodes ↦ TransGen G.Child a c) (· < ·)
            (rank (rewriteAppSubToV G r p u hu hsz)) (v, n_lim) := by
        intro u hu hsz n_lim hbound
        cases u with
        | var z =>
          exact Prod.Lex.left _ _
            (hdesc_all z (SigTerm.mem_varList_of_mem_subterms hu (by simp)))
        | app g ga =>
          dsimp only [rewriteAppSubToV, rank]
          have hL : SigTerm.app g ga ∈ L :=
            (mem_properSubterms r _).mpr ⟨SigTerm.mem_nonVarSubterms_of_mem_subterms hu, hsz⟩
          rw [getElem_idxTerm hL]
          exact Prod.Lex.right _ hbound
      cases a with
      | inl u =>
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hca
          rcases hca with ⟨w, hw, rfl⟩
          exact hsubToV_rank w _ _ r.size (SigTerm.size_lt_of_mem_args hw)
        · simp only [huv, ↓reduceIte, List.mem_map] at hca
          rcases hca with ⟨w, hw, rfl⟩
          exact Prod.Lex.left _ _ (TransGen.single ((G.child_iff _ _).mpr hw))
      | inr q =>
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hca
        rcases hca with ⟨w, hw, rfl⟩
        exact hsubToV_rank w _ _ L[q.val].size (hq_mem q hw).2 }

/-- Explicit proper term graph rewrite result (`def:tgrs`, `03-DeMorgan-Simp.tex:141-153` &
Algorithm `\label{algo:ckt-simp-system}`). -/
noncomputable def applyProperStep
    (G : TermGraph σ) (v : Fin G.numNodes) (rule : TermRule σ Z)
    (p : Z → Fin G.numNodes) (hmatch : MatchesAt G p rule.lhs v) : TermGraph σ :=
  match hrhs : rule.rhs with
  | .var z =>
    (rewritePreGraphVar G v z p
      (hmatch.var_strict_descendant rule.lhs_not_var
        (rule.vars_subset z (by rw [hrhs]; simp)))).gc
  | .app f rargs =>
    (rewritePreGraphApp G v f rargs (hrhs ▸ rule.rhs_wellArity) p (fun z hz ↦
      hmatch.var_strict_descendant rule.lhs_not_var
        (rule.vars_subset z (by rw [hrhs]; exact hz)))).gc

private theorem rewritePreGraphVar_termAt_of_not_reach (G : TermGraph σ) (v : Fin G.numNodes)
    (z : Z) (p : Z → Fin G.numNodes) (hdesc : TransGen G.Child v (p z)) :
    ∀ u : Fin G.numNodes, ¬ ReflTransGen G.Child u v →
      (rewritePreGraphVar G v z p hdesc).termAt u = G.termAt u := by
  intro u
  induction u using G.acyclic.induction with
  | h u ih =>
    intro hnr
    have huv : u ≠ v := fun hc ↦ hnr (hc ▸ .refl)
    have hpt := PreGraph.termAt_eq (rewritePreGraphVar G v z p hdesc) u
    rw [hpt, G.termAt_eq]
    change SigTerm.app (G.lab (if u = v then p z else u))
      (((G.args (if u = v then p z else u)).map fun w ↦ if w = v then p z else w).map _) = _
    simp only [huv, ↓reduceIte]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hi' : i < (G.args u).length := by simpa using hi₂
      simp only [List.getElem_map]
      have hnr_w : ¬ ReflTransGen G.Child ((G.args u)[i]'hi') v := fun h ↦
        hnr (ReflTransGen.head ((G.child_iff _ _).mpr (List.getElem_mem hi')) h)
      have hne_w : (G.args u)[i]'hi' ≠ v := fun hc ↦ hnr_w (hc ▸ .refl)
      simp only [hne_w, ↓reduceIte]
      exact ih _ (List.getElem_mem hi') hnr_w

private theorem rewritePreGraphVar_stepPlus {R : TRS σ Z} (G : TermGraph σ) (v : Fin G.numNodes)
    {rule : TermRule σ Z} (hrule : R rule) (z : Z) (hrhs : rule.rhs = .var z)
    (p : Z → Fin G.numNodes) (hmatch : MatchesAt G p rule.lhs v)
    (hdesc : TransGen G.Child v (p z)) :
    ∀ u : Fin G.numNodes, ReflTransGen G.Child u v →
      TransGen (TRS.Step R) (G.termAt u)
        ((rewritePreGraphVar G v z p hdesc).termAt (if u = v then p z else u)) := by
  have hno_back : ¬ ReflTransGen G.Child (p z) v := fun huv ↦
    G.transGen_child_irrefl v (TransGen.trans_left hdesc huv)
  have hpz_eq : (rewritePreGraphVar G v z p hdesc).termAt (p z) = G.termAt (p z) :=
    rewritePreGraphVar_termAt_of_not_reach G v z p hdesc (p z) hno_back
  intro u
  induction u using G.acyclic.induction with
  | h u ih =>
    intro hreach
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, hpz_eq, hmatch.termAt_eq]
      have hr : G.termAt (p z) = rule.rhs.subst (fun w ↦ G.termAt (p w)) := by
        rw [hrhs]; simp only [SigTerm.subst_var]
      rw [hr]
      exact TransGen.single (TRS.Step.root hrule (fun w ↦ G.termAt (p w)))
    · simp only [huv, ↓reduceIte]
      have hpt := PreGraph.termAt_eq (rewritePreGraphVar G v z p hdesc) u
      rw [hpt, G.termAt_eq]
      change TransGen (TRS.Step R) (.app (G.lab u) ((G.args u).map G.termAt))
        (.app (G.lab (if u = v then p z else u))
          (((G.args (if u = v then p z else u)).map fun w ↦ if w = v then p z else w).map _))
      simp only [huv, ↓reduceIte]
      rcases hreach.cases_head with hEq | ⟨w₀, hw₀, hw₀v⟩
      · exact False.elim (huv hEq)
      · rcases List.getElem_of_mem ((G.child_iff _ _).mp hw₀) with ⟨k₀, hk₀, rfl⟩
        refine TRS.plus_congr_args (G.lab u) ?_ ?_
        · refine list_forall₂_of_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
          simp only [List.getElem_map]
          have hk' : k < (G.args u).length := by simpa using hk₁
          by_cases hrk : ReflTransGen G.Child ((G.args u)[k]'hk') v
          · exact (ih _ (List.getElem_mem hk') hrk).to_reflTransGen
          · have hnek : (G.args u)[k]'hk' ≠ v := fun hc ↦ hrk (hc ▸ .refl)
            simp only [hnek, ↓reduceIte]
            rw [rewritePreGraphVar_termAt_of_not_reach G v z p hdesc _ hrk]
        · refine ⟨k₀, by simp [hk₀], by simp [hk₀], ?_⟩
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hk₀) hw₀v

private theorem rewritePreGraphApp_termAt_of_not_reach
    (G : TermGraph σ) (v : Fin G.numNodes) (f : σ.Op) (rargs : List (SigTerm σ Z))
    (hrwa : (SigTerm.app f rargs).WellArity) (p : Z → Fin G.numNodes)
    (hdesc_all : ∀ z ∈ (SigTerm.app f rargs).varList, TransGen G.Child v (p z)) :
    ∀ u : Fin G.numNodes, ¬ ReflTransGen G.Child u v →
      (rewritePreGraphApp G v f rargs hrwa p hdesc_all).termAt (Sum.inl u) = G.termAt u := by
  intro u
  induction u using G.acyclic.induction with
  | h u ih =>
    intro hnr
    have huv : u ≠ v := fun hc ↦ hnr (hc ▸ .refl)
    have hpt := PreGraph.termAt_eq (rewritePreGraphApp G v f rargs hrwa p hdesc_all) (Sum.inl u)
    rw [hpt, G.termAt_eq]
    change SigTerm.app (if u = v then f else G.lab u)
      ((if u = v then _ else (G.args u).map Sum.inl).map _) = _
    simp only [huv, ↓reduceIte]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hi' : i < (G.args u).length := by simpa using hi₂
      simp only [List.getElem_map]
      exact ih _ (List.getElem_mem hi') fun h ↦
        hnr (ReflTransGen.head ((G.child_iff _ _).mpr (List.getElem_mem hi')) h)

private theorem rewritePreGraphApp_termAt_v
    (G : TermGraph σ) (v : Fin G.numNodes) (f : σ.Op) (rargs : List (SigTerm σ Z))
    (hrwa : (SigTerm.app f rargs).WellArity) (p : Z → Fin G.numNodes)
    (hdesc_all : ∀ z ∈ (SigTerm.app f rargs).varList, TransGen G.Child v (p z)) :
    (rewritePreGraphApp G v f rargs hrwa p hdesc_all).termAt (Sum.inl v) =
      (SigTerm.app f rargs).subst (fun z ↦ G.termAt (p z)) := by
  let P := rewritePreGraphApp G v f rargs hrwa p hdesc_all
  let r : SigTerm σ Z := .app f rargs
  let L := properSubterms r
  have hpz : ∀ z ∈ r.varList, P.termAt (Sum.inl (p z)) = G.termAt (p z) := by
    intro z hz
    have hnr : ¬ ReflTransGen G.Child (p z) v := fun huv ↦
      G.transGen_child_irrefl v (TransGen.trans_left (hdesc_all z hz) huv)
    exact rewritePreGraphApp_termAt_of_not_reach G v f rargs hrwa p hdesc_all (p z) hnr
  have hL_term : ∀ (n : ℕ) (q : Fin L.length), L[q.val].size ≤ n →
      P.termAt (Sum.inr q) = L[q.val].subst (fun z ↦ G.termAt (p z)) := by
    intro n
    induction n with
    | zero =>
      intro q hle
      have := SigTerm.size_pos L[q.val]; omega
    | succ n ih =>
      intro q hle
      have hqL := (mem_properSubterms r _).mp (List.getElem_mem q.isLt)
      have hqsub := SigTerm.mem_subterms_of_mem_nonVarSubterms hqL.1
      have hnv : ∀ z, L[q.val] ≠ .var z := SigTerm.not_isVar_of_mem_nonVarSubterms hqL.1
      rw [P.termAt_eq (Sum.inr q)]
      cases hql : L[q.val] with
      | var z => exact False.elim (hnv z hql)
      | app g ga =>
        rw [hql] at hqsub hle
        have hlab_q : P.lab (Sum.inr q) = g := nonVarOp_eq hnv hql
        have hargs_q : nonVarArgs L[q.val] (fun z ↦ SigTerm.not_isVar_of_mem_nonVarSubterms
            ((mem_properSubterms r _).mp (List.getElem_mem q.isLt)).1 z) = ga :=
          nonVarArgs_eq _ hql
        rw [hlab_q]
        simp only [SigTerm.subst_app]
        congr 1
        have hstep_sub : ∀ (a : SigTerm σ Z) (ha : a ∈ r.subterms) (hsz : a.size < r.size),
            a.size ≤ n →
            P.termAt (rewriteAppSubToV G r p a ha hsz) = a.subst (fun z ↦ G.termAt (p z)) := by
          intro a ha hsz hle'
          cases a with
          | var z =>
            simp only [rewriteAppSubToV, SigTerm.subst_var]
            exact hpz z (SigTerm.mem_varList_of_mem_subterms ha (by simp))
          | app g' ga' =>
            simp only [rewriteAppSubToV]
            have hL' : SigTerm.app g' ga' ∈ L :=
              (mem_properSubterms r _).mpr ⟨SigTerm.mem_nonVarSubterms_of_mem_subterms ha, hsz⟩
            let q' : Fin L.length := ⟨idxTerm L (.app g' ga'), idxTerm_lt hL'⟩
            have hget' : L[q'.val] = .app g' ga' := getElem_idxTerm hL'
            have := ih q' (by rw [hget']; exact hle')
            simpa [q', hget'] using this
        apply List.ext_getElem
        · simp only [P, rewritePreGraphApp, List.length_map, List.length_attach]
          change (nonVarArgs L[q.val] _).length = ga.length
          rw [hargs_q]
        · intro i hi₁ hi₂
          have hi_ga : i < ga.length := by simpa using hi₂
          rw [List.getElem_map, List.getElem_map]
          have harg_i : (P.args (Sum.inr q))[i]'(by simpa using hi₁) =
              rewriteAppSubToV G r p (ga[i]'hi_ga)
                (SigTerm.mem_subterms_arg hqsub (List.getElem_mem hi_ga))
                (Nat.lt_trans (SigTerm.size_lt_of_mem_args (List.getElem_mem hi_ga))
                  (hql ▸ hqL.2)) := by
            simp only [P, rewritePreGraphApp, List.getElem_map, List.getElem_attach]
            have hgi : (nonVarArgs L[q.val] _)[i]'(by rw [hargs_q]; exact hi_ga) = ga[i]'hi_ga := by
              simp [hargs_q]
            exact rewriteAppSubToV_congr G r p hgi _ _ _ _
          rw [harg_i]
          have hlt_ga : (ga[i]'hi_ga).size < (SigTerm.app g ga).size :=
            SigTerm.size_lt_of_mem_args (List.getElem_mem hi_ga)
          exact hstep_sub (ga[i]'hi_ga) _ _ (by omega)
  have hsub_all : ∀ (a : SigTerm σ Z) (ha : a ∈ r.subterms) (hsz : a.size < r.size),
      P.termAt (rewriteAppSubToV G r p a ha hsz) = a.subst (fun z ↦ G.termAt (p z)) := by
    intro a ha hsz
    cases a with
    | var z =>
      simp only [rewriteAppSubToV, SigTerm.subst_var]
      exact hpz z (SigTerm.mem_varList_of_mem_subterms ha (by simp))
    | app g' ga' =>
      simp only [rewriteAppSubToV]
      have hL' : SigTerm.app g' ga' ∈ L :=
        (mem_properSubterms r _).mpr ⟨SigTerm.mem_nonVarSubterms_of_mem_subterms ha, hsz⟩
      let q' : Fin L.length := ⟨idxTerm L (.app g' ga'), idxTerm_lt hL'⟩
      have hget' : L[q'.val] = .app g' ga' := getElem_idxTerm hL'
      have := hL_term L[q'.val].size q' le_rfl
      simpa [q', hget'] using this
  rw [P.termAt_eq (Sum.inl v)]
  have hlab : P.lab (Sum.inl v) = f := by simp [P, rewritePreGraphApp]
  rw [hlab]
  simp only [SigTerm.subst_app]
  congr 1
  apply List.ext_getElem
  · simp [P, rewritePreGraphApp]
  · intro i hi₁ hi₂
    have hi_r : i < rargs.length := by simpa using hi₂
    rw [List.getElem_map, List.getElem_map]
    have harg_i : (P.args (Sum.inl v))[i]'(by simpa using hi₁) =
        rewriteAppSubToV G r p (rargs[i]'hi_r)
          (SigTerm.mem_subterms_arg (SigTerm.mem_subterms_self r) (List.getElem_mem hi_r))
          (SigTerm.size_lt_of_mem_args (List.getElem_mem hi_r)) := by
      simp only [P, rewritePreGraphApp, ↓reduceIte, List.getElem_map, List.getElem_attach]
      rfl
    rw [harg_i]
    exact hsub_all (rargs[i]'hi_r) _ _

private theorem rewritePreGraphApp_stepPlus
    {R : TRS σ Z} (G : TermGraph σ) (v : Fin G.numNodes)
    {rule : TermRule σ Z} (hrule : R rule) (f : σ.Op) (rargs : List (SigTerm σ Z))
    (hrhs : rule.rhs = .app f rargs) (hrwa : (SigTerm.app f rargs).WellArity)
    (p : Z → Fin G.numNodes) (hmatch : MatchesAt G p rule.lhs v)
    (hdesc_all : ∀ z ∈ (SigTerm.app f rargs).varList, TransGen G.Child v (p z)) :
    ∀ u : Fin G.numNodes, ReflTransGen G.Child u v →
      TransGen (TRS.Step R) (G.termAt u)
        ((rewritePreGraphApp G v f rargs hrwa p hdesc_all).termAt (Sum.inl u)) := by
  intro u
  induction u using G.acyclic.induction with
  | h u ih =>
    intro hreach
    by_cases huv : u = v
    · subst huv
      rw [rewritePreGraphApp_termAt_v, hmatch.termAt_eq, ← hrhs]
      exact TransGen.single (TRS.Step.root hrule (fun w ↦ G.termAt (p w)))
    · have hpt := PreGraph.termAt_eq (rewritePreGraphApp G v f rargs hrwa p hdesc_all) (Sum.inl u)
      rw [hpt, G.termAt_eq]
      change TransGen (TRS.Step R) (.app (G.lab u) ((G.args u).map G.termAt))
        (.app (if u = v then f else G.lab u)
          ((if u = v then _ else (G.args u).map Sum.inl).map _))
      simp only [huv, ↓reduceIte]
      rcases hreach.cases_head with hEq | ⟨w₀, hw₀, hw₀v⟩
      · exact False.elim (huv hEq)
      · rcases List.getElem_of_mem ((G.child_iff _ _).mp hw₀) with ⟨k₀, hk₀, rfl⟩
        refine TRS.plus_congr_args (G.lab u) ?_ ?_
        · refine list_forall₂_of_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
          simp only [List.getElem_map]
          have hk' : k < (G.args u).length := by simpa using hk₁
          by_cases hrk : ReflTransGen G.Child ((G.args u)[k]'hk') v
          · exact (ih _ (List.getElem_mem hk') hrk).to_reflTransGen
          · rw [rewritePreGraphApp_termAt_of_not_reach G v f rargs hrwa p hdesc_all _ hrk]
        · refine ⟨k₀, by simp [hk₀], by simp [hk₀], ?_⟩
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hk₀) hw₀v

/-- Every proper term graph rewrite step `G ⇒ H` lifts to a non-empty term rewrite sequence
`term(G) →⁺_R term(H)` (`TransGen (TRS.Step R)`). -/
theorem applyProperStep_term_stepPlus
    {R : TRS σ Z} (G : TermGraph σ) (v : Fin G.numNodes) {rule : TermRule σ Z}
    (hrule : R rule) (p : Z → Fin G.numNodes) (hmatch : MatchesAt G p rule.lhs v) :
    TransGen (TRS.Step R) G.term (applyProperStep G v rule p hmatch).term := by
  unfold applyProperStep
  split
  · next z hrhs =>
    rw [PreGraph.gc_term, G.term_eq_termAt_root]
    exact rewritePreGraphVar_stepPlus G v hrule z hrhs p hmatch _ G.root (G.reachable_child v)
  · next f rargs hrhs =>
    rw [PreGraph.gc_term, G.term_eq_termAt_root]
    exact rewritePreGraphApp_stepPlus G v hrule f rargs hrhs _ p hmatch _ G.root
      (G.reachable_child v)

/-- **Plain term graph rewrite step** (`ProperStep R G H`,
`03-DeMorgan-Simp.tex:141-153`): `G` has a redex `⟨v, rule⟩` matched by `p` and `H` is isomorphic
to `applyProperStep G v rule p`. -/
def ProperStep (R : TRS σ Z) (G H : TermGraph σ) : Prop :=
  ∃ (v : Fin G.numNodes) (rule : TermRule σ Z) (p : Z → Fin G.numNodes)
    (hmatch : MatchesAt G p rule.lhs v),
    R rule ∧ Iso H (applyProperStep G v rule p hmatch)

/-- Characterization of `ProperStep`. -/
theorem properStep_iff (R : TRS σ Z) (G H : TermGraph σ) :
    ProperStep R G H ↔
      ∃ (v : Fin G.numNodes) (rule : TermRule σ Z) (p : Z → Fin G.numNodes)
        (hmatch : MatchesAt G p rule.lhs v),
        R rule ∧ Iso H (applyProperStep G v rule p hmatch) := by rfl

/-- Sufficient condition for a concrete `TermGraph` `H` to be the result of a `ProperStep` applying
a variable-RHS rule `rule.rhs = .var z` at vertex `v` in `G`. -/
theorem properStep_of_var_rhs_inj {R : TRS σ Z} {G H : TermGraph σ} (v : Fin G.numNodes)
    {rule : TermRule σ Z} (hrule : R rule) (z : Z) (hrhs : rule.rhs = .var z)
    (p : Z → Fin G.numNodes) (hmatch : MatchesAt G p rule.lhs v)
    (f : Fin H.numNodes → Fin G.numNodes) (hinj : Function.Injective f)
    (hroot : f H.root = if G.root = v then p z else G.root)
    (hlab : ∀ u : Fin H.numNodes, G.lab (if f u = v then p z else f u) = H.lab u)
    (hargs : ∀ u : Fin H.numNodes,
      (G.args (if f u = v then p z else f u)).map (fun w ↦ if w = v then p z else w) =
        (H.args u).map f) :
    ProperStep R G H := by
  refine ⟨v, rule, p, hmatch, hrule, ?_⟩
  unfold applyProperStep
  split
  · next z' hrhs' =>
    have hz : z' = z := by rw [hrhs] at hrhs'; cases hrhs'; rfl
    subst hz
    exact iso_gc_of_inj f hinj hroot hlab hargs
  · next f' rargs hrhs' =>
    rw [hrhs] at hrhs'; cases hrhs'

/-- **Combined term graph rewriting with collapse** (`CollapseTRS R`, system `S` of Plump
Corollary 1.7.4 / `03-DeMorgan-Simp.tex:167`): proper rewrite steps union collapse steps. -/
def CollapseTRS (R : TRS σ Z) (G H : TermGraph σ) : Prop :=
  ProperStep R G H ∨ CollapseStep G H

/-- Characterization of `CollapseTRS`. -/
theorem collapseTRS_iff (R : TRS σ Z) (G H : TermGraph σ) :
    CollapseTRS R G H ↔ ProperStep R G H ∨ CollapseStep G H := by rfl

/-- A relation `r` on term graphs is **confluent up to an equivalence `E`** (hypergraph
isomorphism `Iso` or bisimilarity `Bisimilar`) iff every divergence `G →* H₁`, `G →* H₂` can be
extended to `H₁ →* K₁`, `H₂ →* K₂` with `E K₁ K₂`. -/
def ConfluentUpTo (r : TermGraph σ → TermGraph σ → Prop)
    (E : TermGraph σ → TermGraph σ → Prop) : Prop :=
  ∀ G H₁ H₂ : TermGraph σ, ReflTransGen r G H₁ → ReflTransGen r G H₂ →
    ∃ K₁ K₂ : TermGraph σ, ReflTransGen r H₁ K₁ ∧ ReflTransGen r H₂ K₂ ∧ E K₁ K₂

/-- Characterization of `ConfluentUpTo`. -/
theorem confluentUpTo_iff (r E : TermGraph σ → TermGraph σ → Prop) :
    ConfluentUpTo r E ↔
      ∀ G H₁ H₂ : TermGraph σ, ReflTransGen r G H₁ → ReflTransGen r G H₂ →
        ∃ K₁ K₂ : TermGraph σ, ReflTransGen r H₁ K₁ ∧ ReflTransGen r H₂ K₂ ∧ E K₁ K₂ := by rfl

/-- A relation `r` on term graphs is **convergent up to `E`** iff it is terminating and confluent
up to `E`. -/
def ConvergentUpTo (r : TermGraph σ → TermGraph σ → Prop)
    (E : TermGraph σ → TermGraph σ → Prop) : Prop :=
  Terminating r ∧ ConfluentUpTo r E

/-- Characterization of `ConvergentUpTo`. -/
theorem convergentUpTo_iff (r E : TermGraph σ → TermGraph σ → Prop) :
    ConvergentUpTo r E ↔ Terminating r ∧ ConfluentUpTo r E := by rfl

/-- Every `ProperStep R G H` lifts to a non-empty `TRS.Step R` chain on unrolled terms. -/
theorem ProperStep.term_stepPlus
    {R : TRS σ Z} {G H : TermGraph σ} (h : ProperStep R G H) :
    TransGen (TRS.Step R) G.term H.term := by
  rcases h with ⟨v, rule, p, hmatch, hrule, hiso⟩
  rcases (iso_iff _ _).mp hiso with ⟨f, _⟩
  rw [← f.term_eq]
  exact applyProperStep_term_stepPlus G v hrule p hmatch

/-- Every multi-step `CollapseTRS R` derivation lifts to `ReflTransGen (TRS.Step R)` on terms. -/
theorem collapseTRS_star_term
    {R : TRS σ Z} {G H : TermGraph σ} (h : ReflTransGen (CollapseTRS R) G H) :
    ReflTransGen (TRS.Step R) G.term H.term := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with hp | hc
    · exact ih.trans hp.term_stepPlus.to_reflTransGen
    · rwa [← hc.term_eq]

/-- Every multi-step `ProperStep R` derivation lifts to `ReflTransGen (TRS.Step R)` on terms. -/
theorem properStep_star_term
    {R : TRS σ Z} {G H : TermGraph σ} (h : ReflTransGen (ProperStep R) G H) :
    ReflTransGen (TRS.Step R) G.term H.term := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans hstep.term_stepPlus.to_reflTransGen

/-! ## 3. Plump's Lifting Theorems (`thm:ckt-simp-systems`, Corollary 1.7.4 & Theorem 1.7.12) -/

private theorem exists_vertex_redex_of_term_step {R : TRS σ Z} (G : TermGraph σ)
    (u : Fin G.numNodes) {t' : SigTerm σ Empty} (hstep : TRS.Step R (G.termAt u) t') :
    ∃ (v : Fin G.numNodes) (rule : TermRule σ Z) (τ : Z → SigTerm σ Empty),
      R rule ∧ G.termAt v = rule.lhs.subst τ := by
  induction u using G.acyclic.induction generalizing t' with
  | h u ih =>
    generalize htu : G.termAt u = tu at hstep
    cases hstep with
    | @root rule hrule τ =>
      exact ⟨u, rule, τ, hrule, htu⟩
    | @arg f pre post a a' hsub =>
      rw [G.termAt_eq u] at htu
      simp only [SigTerm.app.injEq] at htu
      rcases htu with ⟨_, hmap⟩
      have hmem_a : a ∈ (G.args u).map G.termAt := by
        rw [hmap]; simp
      rcases List.mem_map.mp hmem_a with ⟨c, hc, rfl⟩
      exact ih c hc hsub

/-- **Plump Corollary 1.7.4 (`plump_collapse_convergent`, `\label{thm:ckt-simp-systems}` (1),
`03-DeMorgan-Simp.tex:163-167`)**: for EVERY convergent term rewriting system `R` (including
non-left-linear systems such as `R_B` and `R_⊕`), the term graph rewriting system `CollapseTRS R`
(proper rewrite steps plus the collapse rule) is **convergent up to hypergraph isomorphism**. -/
theorem plump_collapse_convergent
    {R : TRS σ Z} (hconv : Convergent (TRS.Step R)) :
    ConvergentUpTo (CollapseTRS R) Iso := by
  have hterm : Terminating (CollapseTRS R) := by
    have hwf_term : WellFounded (fun t₂ t₁ ↦ TransGen (TRS.Step R) t₁ t₂) :=
      hconv.to_terminating.to_transGen
    have hwf_lex : WellFounded (Prod.Lex (fun t₂ t₁ ↦ TransGen (TRS.Step R) t₁ t₂) (· < ·)) :=
      WellFounded.prod_lex hwf_term Nat.lt_wfRel.wf
    refine Subrelation.wf (r := InvImage (Prod.Lex (fun t₂ t₁ ↦ TransGen (TRS.Step R) t₁ t₂)
        (· < ·)) (fun G : TermGraph σ ↦ (G.term, G.numNodes))) ?_ (InvImage.wf _ hwf_lex)
    intro H G hGH
    change Prod.Lex _ _ (H.term, H.numNodes) (G.term, G.numNodes)
    rcases hGH with hp | hc
    · exact Prod.Lex.left _ _ hp.term_stepPlus
    · rw [← hc.term_eq]
      exact Prod.Lex.right _ hc.numNodes_lt
  refine ⟨hterm, ?_⟩
  intro G H₁ H₂ h₁ h₂
  obtain ⟨N₁, hN₁, hnf₁⟩ := hterm.to_normalizing H₁
  obtain ⟨N₂, hN₂, hnf₂⟩ := hterm.to_normalizing H₂
  have hnorm_term : ∀ N : TermGraph σ, Normal (CollapseTRS R) N → Normal (TRS.Step R) N.term := by
    intro N hnf
    have hnc : Normal CollapseStep N := fun ⟨M, hM⟩ ↦ hnf ⟨M, Or.inr hM⟩
    have hinj : Function.Injective N.termAt :=
      (normal_collapseStep_iff_termAt_injective N).mp hnc
    rintro ⟨t', hst⟩
    rw [N.term_eq_termAt_root] at hst
    obtain ⟨v, rule, τ, hrule, hv⟩ := exists_vertex_redex_of_term_step N N.root hst
    obtain ⟨p, hmatch, _⟩ := exists_matchesAt_of_injective hinj hv
    exact hnf ⟨applyProperStep N v rule p hmatch,
      Or.inl ⟨v, rule, p, hmatch, hrule, Iso.refl _⟩⟩
  have ht₁ := collapseTRS_star_term (h₁.trans hN₁)
  have ht₂ := collapseTRS_star_term (h₂.trans hN₂)
  have hterm_eq : N₁.term = N₂.term :=
    (hconv.unique_normal G.term).unique ⟨ht₁, hnorm_term N₁ hnf₁⟩ ⟨ht₂, hnorm_term N₂ hnf₂⟩
  have hiso₁ : Iso N₁ (maxSharedGraph N₁.term N₁.term_wellArity) :=
    iso_maxShared_of_normal_collapseStep (fun ⟨M, hM⟩ ↦ hnf₁ ⟨M, Or.inr hM⟩)
  have hiso₂ : Iso N₂ (maxSharedGraph N₂.term N₂.term_wellArity) :=
    iso_maxShared_of_normal_collapseStep (fun ⟨M, hM⟩ ↦ hnf₂ ⟨M, Or.inr hM⟩)
  have hms_eq : maxSharedGraph N₁.term N₁.term_wellArity =
      maxSharedGraph N₂.term N₂.term_wellArity := by
    congr 1
  exact ⟨N₁, N₂, hN₁, hN₂, hiso₁.trans (hms_eq ▸ hiso₂.symm)⟩

/-- **Plump Theorem 1.7.12 (`plump_plain_convergent_of_leftLinear`, sharp repair of
`\label{thm:ckt-simp-systems}` (2), `03-DeMorgan-Simp.tex:168`)**: for every **left-linear**
convergent term rewriting system `R`, plain term graph rewriting `ProperStep R` (without the
collapse rule) is **convergent up to bisimilarity**. -/
theorem plump_plain_convergent_of_leftLinear
    {R : TRS σ Z} (hconv : Convergent (TRS.Step R)) (hlin : R.IsLeftLinear) :
    ConvergentUpTo (ProperStep R) Bisimilar := by
  have hterm : Terminating (ProperStep R) := by
    have hwf_term : WellFounded (fun t₂ t₁ ↦ TransGen (TRS.Step R) t₁ t₂) :=
      hconv.to_terminating.to_transGen
    refine Subrelation.wf (r := InvImage (fun t₂ t₁ ↦ TransGen (TRS.Step R) t₁ t₂) term)
      (fun {_ _} h ↦ h.term_stepPlus) (InvImage.wf term hwf_term)
  refine ⟨hterm, ?_⟩
  intro G H₁ H₂ h₁ h₂
  obtain ⟨N₁, hN₁, hnf₁⟩ := hterm.to_normalizing H₁
  obtain ⟨N₂, hN₂, hnf₂⟩ := hterm.to_normalizing H₂
  have hnorm_term : ∀ N : TermGraph σ, Normal (ProperStep R) N → Normal (TRS.Step R) N.term := by
    intro N hnf
    rintro ⟨t', hst⟩
    rw [N.term_eq_termAt_root] at hst
    obtain ⟨v, rule, τ, hrule, hv⟩ := exists_vertex_redex_of_term_step N N.root hst
    obtain ⟨p, hmatch, _⟩ := exists_matchesAt_of_linear rule.lhs (hlin.lhs_isLinear hrule) hv
    exact hnf ⟨applyProperStep N v rule p hmatch,
      ⟨v, rule, p, hmatch, hrule, Iso.refl _⟩⟩
  have ht₁ := properStep_star_term (h₁.trans hN₁)
  have ht₂ := properStep_star_term (h₂.trans hN₂)
  exact ⟨N₁, N₂, hN₁, hN₂, (bisimilar_iff _ _).mpr
    ((hconv.unique_normal G.term).unique ⟨ht₁, hnorm_term N₁ hnf₁⟩ ⟨ht₂, hnorm_term N₂ hnf₂⟩)⟩

/-- General property of plain term graph rewriting for any (possibly non-left-linear) convergent
TRS `R`: `ProperStep R` is terminating, and any two derivations reaching graphs whose unrollings
are `TRS.Step R`-normal end at bisimilar graphs. -/
theorem plump_plain_terminating_and_normal_bisim
    {R : TRS σ Z} (hconv : Convergent (TRS.Step R)) :
    Terminating (ProperStep R) ∧
    ∀ {G H₁ H₂ : TermGraph σ},
      ReflTransGen (ProperStep R) G H₁ → ReflTransGen (ProperStep R) G H₂ →
      Normal (TRS.Step R) H₁.term → Normal (TRS.Step R) H₂.term →
      Bisimilar H₁ H₂ := by
  have hterm : Terminating (ProperStep R) := by
    have hwf_term : WellFounded (fun t₂ t₁ ↦ TransGen (TRS.Step R) t₁ t₂) :=
      hconv.to_terminating.to_transGen
    refine Subrelation.wf (r := InvImage (fun t₂ t₁ ↦ TransGen (TRS.Step R) t₁ t₂) term)
      (fun {_ _} h ↦ h.term_stepPlus) (InvImage.wf term hwf_term)
  refine ⟨hterm, fun {G H₁ H₂} h₁ h₂ hn₁ hn₂ ↦ (bisimilar_iff _ _).mpr ?_⟩
  exact (hconv.unique_normal G.term).unique
    ⟨properStep_star_term h₁, hn₁⟩ ⟨properStep_star_term h₂, hn₂⟩

private theorem transGen_wellArityStep_of_step {R : TRS σ Z} {t₁ t₂ : TRS.WellArityTerm σ}
    (h : TransGen (TRS.Step R) t₁.val t₂.val) : TransGen (TRS.WellArityStep R) t₁ t₂ := by
  have haux : ∀ {a b : SigTerm σ Empty}, TransGen (TRS.Step R) a b →
      ∀ (ha : a.WellArity) (hb : b.WellArity), TransGen (TRS.WellArityStep R) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | single h1 =>
      intro ha hb
      exact TransGen.single ((TRS.wellArityStep_iff R ⟨_, ha⟩ ⟨_, hb⟩).mpr h1)
    | @tail c d hac hcd ih =>
      intro ha hd
      have hc : c.WellArity := by
        clear hcd ih hd
        induction hac with
        | single h1 => exact h1.wellArity_of ha
        | tail _ h2 ih2 => exact h2.wellArity_of ih2
      exact (ih ha hc).tail ((TRS.wellArityStep_iff R ⟨c, hc⟩ ⟨d, hd⟩).mpr hcd)
  exact haux h t₁.property t₂.property

private theorem star_wellArityStep_of_step {R : TRS σ Z} {t₁ t₂ : TRS.WellArityTerm σ}
    (h : ReflTransGen (TRS.Step R) t₁.val t₂.val) : ReflTransGen (TRS.WellArityStep R) t₁ t₂ := by
  rcases ReflTransGen.cases_head h with heq | ⟨c, h1, hrest⟩
  · rw [Subtype.ext heq]
  · exact (transGen_wellArityStep_of_step (TransGen.head' h1 hrest)).to_reflTransGen

/-- **Plump Corollary 1.7.4 on well-arity terms `T(σ)` (`plump_collapse_convergent_wellArity`,
`\label{thm:ckt-simp-systems}` (1))**: if `R` is convergent on arity-well-formed ground terms
`TRS.WellArityTerm σ`, then `CollapseTRS R` is convergent up to hypergraph isomorphism. -/
theorem plump_collapse_convergent_wellArity
    {R : TRS σ Z} (hconv : Convergent (TRS.WellArityStep R)) :
    ConvergentUpTo (CollapseTRS R) Iso := by
  let wt : TermGraph σ → TRS.WellArityTerm σ := fun G ↦ ⟨G.term, G.term_wellArity⟩
  have hterm : Terminating (CollapseTRS R) := by
    have hwf_term : WellFounded (fun t₂ t₁ ↦ TransGen (TRS.WellArityStep R) t₁ t₂) :=
      hconv.to_terminating.to_transGen
    have hwf_lex :
        WellFounded (Prod.Lex (fun t₂ t₁ ↦ TransGen (TRS.WellArityStep R) t₁ t₂) (· < ·)) :=
      WellFounded.prod_lex hwf_term Nat.lt_wfRel.wf
    refine Subrelation.wf
      (r := InvImage (Prod.Lex (fun t₂ t₁ ↦ TransGen (TRS.WellArityStep R) t₁ t₂) (· < ·))
        (fun G : TermGraph σ ↦ (wt G, G.numNodes))) ?_ (InvImage.wf _ hwf_lex)
    intro H G hGH
    change Prod.Lex _ _ (wt H, H.numNodes) (wt G, G.numNodes)
    rcases hGH with hp | hc
    · exact Prod.Lex.left _ _ (transGen_wellArityStep_of_step hp.term_stepPlus)
    · have hwt : wt H = wt G := Subtype.ext hc.term_eq.symm
      rw [hwt]
      exact Prod.Lex.right _ hc.numNodes_lt
  refine ⟨hterm, ?_⟩
  intro G H₁ H₂ h₁ h₂
  obtain ⟨N₁, hN₁, hnf₁⟩ := hterm.to_normalizing H₁
  obtain ⟨N₂, hN₂, hnf₂⟩ := hterm.to_normalizing H₂
  have hnorm_term : ∀ N : TermGraph σ, Normal (CollapseTRS R) N →
      Normal (TRS.WellArityStep R) (wt N) := by
    intro N hnf
    have hnc : Normal CollapseStep N := fun ⟨M, hM⟩ ↦ hnf ⟨M, Or.inr hM⟩
    have hinj : Function.Injective N.termAt :=
      (normal_collapseStep_iff_termAt_injective N).mp hnc
    rintro ⟨t', hst⟩
    have hst' : TRS.Step R N.term t'.val := (TRS.wellArityStep_iff R (wt N) t').mp hst
    rw [N.term_eq_termAt_root] at hst'
    obtain ⟨v, rule, τ, hrule, hv⟩ := exists_vertex_redex_of_term_step N N.root hst'
    obtain ⟨p, hmatch, _⟩ := exists_matchesAt_of_injective hinj hv
    exact hnf ⟨applyProperStep N v rule p hmatch,
      Or.inl ⟨v, rule, p, hmatch, hrule, Iso.refl _⟩⟩
  have ht₁ := star_wellArityStep_of_step (t₁ := wt G) (t₂ := wt N₁)
    (collapseTRS_star_term (h₁.trans hN₁))
  have ht₂ := star_wellArityStep_of_step (t₁ := wt G) (t₂ := wt N₂)
    (collapseTRS_star_term (h₂.trans hN₂))
  have hwt_eq : wt N₁ = wt N₂ :=
    (hconv.unique_normal (wt G)).unique ⟨ht₁, hnorm_term N₁ hnf₁⟩ ⟨ht₂, hnorm_term N₂ hnf₂⟩
  have hterm_eq : N₁.term = N₂.term := congrArg Subtype.val hwt_eq
  have hiso₁ : Iso N₁ (maxSharedGraph N₁.term N₁.term_wellArity) :=
    iso_maxShared_of_normal_collapseStep (fun ⟨M, hM⟩ ↦ hnf₁ ⟨M, Or.inr hM⟩)
  have hiso₂ : Iso N₂ (maxSharedGraph N₂.term N₂.term_wellArity) :=
    iso_maxShared_of_normal_collapseStep (fun ⟨M, hM⟩ ↦ hnf₂ ⟨M, Or.inr hM⟩)
  have hms_eq : maxSharedGraph N₁.term N₁.term_wellArity =
      maxSharedGraph N₂.term N₂.term_wellArity := by
    congr 1
  exact ⟨N₁, N₂, hN₁, hN₂, hiso₁.trans (hms_eq ▸ hiso₂.symm)⟩

/-- **Plump Theorem 1.7.12 on well-arity terms `T(σ)`
(`plump_plain_convergent_of_leftLinear_wellArity`)**: for every left-linear TRS `R` convergent on
`TRS.WellArityTerm σ`, plain term graph rewriting `ProperStep R` is convergent up to bisimilarity.
-/
theorem plump_plain_convergent_of_leftLinear_wellArity
    {R : TRS σ Z} (hconv : Convergent (TRS.WellArityStep R)) (hlin : R.IsLeftLinear) :
    ConvergentUpTo (ProperStep R) Bisimilar := by
  let wt : TermGraph σ → TRS.WellArityTerm σ := fun G ↦ ⟨G.term, G.term_wellArity⟩
  have hterm : Terminating (ProperStep R) := by
    have hwf_term : WellFounded (fun t₂ t₁ ↦ TransGen (TRS.WellArityStep R) t₁ t₂) :=
      hconv.to_terminating.to_transGen
    refine Subrelation.wf (r := InvImage (fun t₂ t₁ ↦ TransGen (TRS.WellArityStep R) t₁ t₂) wt)
      (fun {_ _} h ↦ transGen_wellArityStep_of_step h.term_stepPlus) (InvImage.wf wt hwf_term)
  refine ⟨hterm, ?_⟩
  intro G H₁ H₂ h₁ h₂
  obtain ⟨N₁, hN₁, hnf₁⟩ := hterm.to_normalizing H₁
  obtain ⟨N₂, hN₂, hnf₂⟩ := hterm.to_normalizing H₂
  have hnorm_term : ∀ N : TermGraph σ, Normal (ProperStep R) N →
      Normal (TRS.WellArityStep R) (wt N) := by
    intro N hnf
    rintro ⟨t', hst⟩
    have hst' : TRS.Step R N.term t'.val := (TRS.wellArityStep_iff R (wt N) t').mp hst
    rw [N.term_eq_termAt_root] at hst'
    obtain ⟨v, rule, τ, hrule, hv⟩ := exists_vertex_redex_of_term_step N N.root hst'
    obtain ⟨p, hmatch, _⟩ := exists_matchesAt_of_linear rule.lhs (hlin.lhs_isLinear hrule) hv
    exact hnf ⟨applyProperStep N v rule p hmatch, ⟨v, rule, p, hmatch, hrule, Iso.refl _⟩⟩
  have ht₁ := star_wellArityStep_of_step (t₁ := wt G) (t₂ := wt N₁)
    (properStep_star_term (h₁.trans hN₁))
  have ht₂ := star_wellArityStep_of_step (t₁ := wt G) (t₂ := wt N₂)
    (properStep_star_term (h₂.trans hN₂))
  have hwt_eq : wt N₁ = wt N₂ :=
    (hconv.unique_normal (wt G)).unique ⟨ht₁, hnorm_term N₁ hnf₁⟩ ⟨ht₂, hnorm_term N₂ hnf₂⟩
  exact ⟨N₁, N₂, hN₁, hN₂, (bisimilar_iff _ _).mpr (congrArg Subtype.val hwt_eq)⟩

/-- General plain rewriting on well-arity terms `T(σ)`: if `R` is convergent on
`TRS.WellArityTerm σ`, then `ProperStep R` terminates and derivations ending at `R`-normal
unrollings are bisimilar. -/
theorem plump_plain_terminating_and_normal_bisim_wellArity
    {R : TRS σ Z} (hconv : Convergent (TRS.WellArityStep R)) :
    Terminating (ProperStep R) ∧
    ∀ {G H₁ H₂ : TermGraph σ},
      ReflTransGen (ProperStep R) G H₁ → ReflTransGen (ProperStep R) G H₂ →
      Normal (TRS.Step R) H₁.term → Normal (TRS.Step R) H₂.term →
      Bisimilar H₁ H₂ := by
  let wt : TermGraph σ → TRS.WellArityTerm σ := fun G ↦ ⟨G.term, G.term_wellArity⟩
  have hterm : Terminating (ProperStep R) := by
    have hwf_term : WellFounded (fun t₂ t₁ ↦ TransGen (TRS.WellArityStep R) t₁ t₂) :=
      hconv.to_terminating.to_transGen
    refine Subrelation.wf (r := InvImage (fun t₂ t₁ ↦ TransGen (TRS.WellArityStep R) t₁ t₂) wt)
      (fun {_ _} h ↦ transGen_wellArityStep_of_step h.term_stepPlus) (InvImage.wf wt hwf_term)
  refine ⟨hterm, fun {G H₁ H₂} h₁ h₂ hn₁ hn₂ ↦ (bisimilar_iff _ _).mpr ?_⟩
  have hwt_eq : wt H₁ = wt H₂ :=
    (hconv.unique_normal (wt G)).unique
      ⟨star_wellArityStep_of_step (properStep_star_term h₁),
        fun ⟨t', ht'⟩ ↦ hn₁ ⟨t'.val, (TRS.wellArityStep_iff _ _ _).mp ht'⟩⟩
      ⟨star_wellArityStep_of_step (properStep_star_term h₂),
        fun ⟨t', ht'⟩ ↦ hn₂ ⟨t'.val, (TRS.wellArityStep_iff _ _ _).mp ht'⟩⟩
  exact congrArg Subtype.val hwt_eq

/-- Transport `Convergent` across an equivalence `e : α ≃ β` that preserves the step relation. -/
theorem convergent_of_equiv {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : α ≃ β) (hiff : ∀ a₁ a₂, r a₁ a₂ ↔ s (e a₁) (e a₂)) (hs : Convergent s) :
    Convergent r := by
  have hstar_to : ∀ {a₁ a₂}, ReflTransGen r a₁ a₂ → ReflTransGen s (e a₁) (e a₂) := by
    intro a₁ a₂ h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((hiff _ _).mp hbc)
  have hstar_of : ∀ {b₁ b₂}, ReflTransGen s b₁ b₂ → ReflTransGen r (e.symm b₁) (e.symm b₂) := by
    intro b₁ b₂ h
    induction h with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      refine ih.tail ((hiff _ _).mpr ?_)
      simpa only [Equiv.apply_symm_apply] using hcd
  have hterm : Terminating r := by
    refine Subrelation.wf (r := InvImage (fun y x ↦ s x y) e) ?_ (InvImage.wf e hs.to_terminating)
    intro a₂ a₁ h
    exact (hiff a₁ a₂).mp h
  have hconf : Confluent r := by
    intro a b c hab hac
    rcases hs.to_confluent (hstar_to hab) (hstar_to hac) with ⟨d, hbd, hcd⟩
    refine ⟨e.symm d, ?_, ?_⟩
    · simpa only [Equiv.symm_apply_apply] using hstar_of hbd
    · simpa only [Equiv.symm_apply_apply] using hstar_of hcd
  exact ⟨hconf, hterm⟩

end TermGraph

end Papers.arxiv_2602_17942
