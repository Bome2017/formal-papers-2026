module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Resource
public import Papers.arxiv_2601_16485.ColoredPredAVL
public import Papers.arxiv_2601_16485.EulerTourNCA
public import Papers.arxiv_2601_16485.PersistentAVL
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Semi-Dynamic NCA Module and Lemma 6 (Section 4.1.3)

This module proves **Lemma 6** (`lem:semi_dynamic_nca`, `main.tex:1062-1068`) as genuine
`Cslib.DataStructure.Module` reductions on top of `coloredPredecessorSpec` (and
`incrColoredPredecessorSpec`):

- **Fully dynamic module** (`semiDynamicNCAModule`, `lemma6_semi_dynamic_nca_bound`): reduces
  `semiDynamicNCASpec ν σ` to `NCALowerSpec ν σ`, transporting ANY `CP(m, σ)` colored predecessor
  bound to `≤ 5 * CP(4 * (m + 1), σ) + 2 = O(CP(m, σ))` per operation with `O(m)` space
  (`NCARep.size_bounds`).
- **Incremental module** (`incrSemiDynamicNCAModule`, `lemma6_incr_semi_dynamic_nca_bound`):
  reduces `incrSemiDynamicNCASpec ν σ` to `IncrNCALowerSpec ν σ`, transporting ANY `CP_incr(m, σ)`
  bound to `≤ 5 * CP_incr(4 * (m + 1), σ) + 2 = O(CP_incr(m, σ))` per operation.
- **Unconditional AVL instantiations** (`avlSemiDynamicNCAImpl`,
  `lemma6_avl_semi_dynamic_nca_bound`, `avlIncrSemiDynamicNCAImpl`,
  `lemma6_avl_incr_semi_dynamic_nca_bound`) and **non-vacuity witness**
  (`lemma6_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section NCARepDef

/-- Representation invariant coupling abstract `T : ColoredTree ν σ` with lower state
`(cp, metaTbl)` of `NCALowerSpec ν σ`. -/
structure NCARep {ν σ : Type} [DecidableEq σ] (T : ColoredTree ν σ)
    (e : ColoredListState (EulerTok ν) σ × (ν → Option σ × Option ν)) : Prop where
  /-- The colored predecessor list is a valid Euler tour of `T`. -/
  euler : EulerTourRep T e.1.elems
  /-- Each active token `(x, b)` carries exactly `{c}` if `T.color x = some c`, else `∅`. -/
  colors_eq : ∀ x ∈ T.nodes, ∀ b,
    e.1.colors (x, b) = match T.color x with | none => ∅ | some c => {c}
  /-- The `O(1)` node table stores `(T.color x, T.strictNCA x c)` for every colored active node. -/
  meta_color : ∀ x ∈ T.nodes, (e.2 x).1 = T.color x
  /-- Precomputed strict same-color ancestor pointer (`main.tex:1024`). -/
  meta_prev : ∀ x ∈ T.nodes, ∀ c, T.color x = some c → (e.2 x).2 = T.strictNCA x c

/-- Under `NCARep T (cp, metaTbl)`, each element carries at most 1 color and
`cp.totalSize ≤ 4 * m`. -/
theorem NCARep.size_bounds {ν σ : Type} [DecidableEq σ] {T : ColoredTree ν σ}
    {e : ColoredListState (EulerTok ν) σ × (ν → Option σ × Option ν)} (hr : NCARep T e) :
    (∀ x, (e.1.colors x).card ≤ 1) ∧ e.1.totalSize ≤ 4 * T.nodes.card := by
  classical
  have hcard : ∀ x, (e.1.colors x).card ≤ 1 := by
    rintro ⟨x, b⟩
    by_cases hx : x ∈ T.nodes
    · rw [hr.colors_eq x hx b]
      cases T.color x <;> simp
    · have hnot : (x, b) ∉ e.1.elems := fun h ↦ hx ((hr.euler.mem_iff x b).mp h)
      rw [e.1.colors_outside _ hnot]; simp
  have hsum : (e.1.elems.map fun x ↦ (e.1.colors x).card).sum ≤ e.1.elems.length := by
    have hle : ∀ L : List (EulerTok ν), (L.map fun x ↦ (e.1.colors x).card).sum ≤ L.length := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hcard a; omega
    exact hle e.1.elems
  have hlen := hr.euler.length_eq
  refine ⟨hcard, ?_⟩
  rw [ColoredListState.totalSize_eq_add]
  omega

/-- Helper: color membership equivalence under `NCARep`. -/
private theorem NCARep.mem_colors_iff {ν σ : Type} [DecidableEq σ] {T : ColoredTree ν σ}
    {e : ColoredListState (EulerTok ν) σ × (ν → Option σ × Option ν)} (hr : NCARep T e)
    (x : ν) (b : Bool) (c : σ) (hx : x ∈ T.nodes) :
    c ∈ e.1.colors (x, b) ↔ T.color x = some c := by
  rw [hr.colors_eq x hx b]
  cases h : T.color x with
  | none => simp
  | some c' => simp [eq_comm]

end NCARepDef

section Lemma6Module

/-- Lower `StateTransitionSpec` for Lemma 6: a dynamic colored predecessor structure over Euler
tour tokens `ν × Bool` paired with an `O(1)` node table storing
`(color v, strictNCA v (color v))`. -/
abbrev NCALowerSpec (ν σ : Type) [DecidableEq ν] [DecidableEq σ] :
    StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec (coloredPredecessorSpec (EulerTok ν) σ) ν (Option σ × Option ν)

/-- Lower spec for the incremental semi-dynamic NCA problem (uses only `Insert`, `Color`, `Pred`,
`Succ` — zero deletions). -/
abbrev IncrNCALowerSpec (ν σ : Type) [DecidableEq ν] [DecidableEq σ] :
    StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec (incrColoredPredecessorSpec (EulerTok ν) σ) ν (Option σ × Option ν)

variable {ν σ : Type} [DecidableEq ν] [DecidableEq σ]

/-- Helper to update the `O(1)` per-node metadata. -/
@[expose] def setNodeMeta (v : ν) (val : Option σ × Option ν) :
    (NCALowerSpec ν σ).Client Unit :=
  (NCALowerSpec ν σ).call (.inr (.set v val))

/-- Helper subroutine: compute `strictNCA v c` via 1 `pred` query and at most 1 store read
(`main.tex:1025-1029`). -/
@[expose] def ncaStrictProgram (v : ν) (c : σ) : (NCALowerSpec ν σ).Client (Option ν) :=
  PFunctor.FreeM.liftBind (.inl (.pred (v, false) c)) fun r ↦
    match r with
    | none => .pure none
    | some (y, false) => .pure (some y)
    | some (y, true) => PFunctor.FreeM.liftBind (.inr (.get y)) fun metaY ↦ .pure metaY.2

/-- Method suite implementing `semiDynamicNCASpec ν σ` over `NCALowerSpec ν σ` (**Lemma 6**,
`main.tex:1031-1061`). -/
@[expose] def semiDynamicNCAMethods :
    Methods (semiDynamicNCASpec ν σ) (NCALowerSpec ν σ)
  | .insertLeaf u new c =>
    PFunctor.FreeM.liftBind (.inl (.insertAfter (some (u, false)) (new, false))) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.insertAfter (some (new, false)) (new, true))) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.color (new, false) c)) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.color (new, true) c)) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.pred (new, false) c)) fun r ↦
      match r with
      | none => setNodeMeta new (some c, none)
      | some (y, false) => setNodeMeta new (some c, some y)
      | some (y, true) =>
        PFunctor.FreeM.liftBind (.inr (.get y)) fun metaY ↦ setNodeMeta new (some c, metaY.2)
  | .deleteLeaf v =>
    PFunctor.FreeM.liftBind (.inl (.delete (v, false))) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.delete (v, true))) fun _ ↦
    setNodeMeta v (none, none)
  | .nca v c =>
    PFunctor.FreeM.liftBind (.inr (.get v)) fun metaV ↦
      if metaV.1 = some c then .pure (some v)
      else ncaStrictProgram v c
  | .strictNca v c => ncaStrictProgram v c

/-! ### Non-unfolding stepping lemmas for `NCALowerSpec` -/

private theorem vh_inl {α : Type} {s s' : ColoredListState (EulerTok ν) σ}
    {m : ν → Option σ × Option ν} {o : ColoredPredOp (EulerTok ν) σ} {r : o.Result}
    (hs : coloredPredStepFn s o = (s', r)) (k : o.Result → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).ValidHistory (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (.liftBind (.inl o) k)) ↔
    coloredPredValid s o ∧
      (NCALowerSpec ν σ).ValidHistory (s', m)
        ((NCALowerSpec ν σ).clientHistory (s', m) (k r)) := by
  change coloredPredValid s o ∧
    (NCALowerSpec ν σ).ValidHistory ((coloredPredStepFn s o).1, m)
      ((NCALowerSpec ν σ).clientHistory ((coloredPredStepFn s o).1, m)
        (k (coloredPredStepFn s o).2)) ↔ _
  rw [hs]

private theorem res_inl {α : Type} {s s' : ColoredListState (EulerTok ν) σ}
    {m : ν → Option σ × Option ν} {o : ColoredPredOp (EulerTok ν) σ} {r : o.Result}
    (hs : coloredPredStepFn s o = (s', r)) (k : o.Result → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).clientResult (s, m) (.liftBind (.inl o) k) =
      (NCALowerSpec ν σ).clientResult (s', m) (k r) := by
  change (NCALowerSpec ν σ).clientResult ((coloredPredStepFn s o).1, m)
    (k (coloredPredStepFn s o).2) = _
  rw [hs]

private theorem st_inl {α : Type} {s s' : ColoredListState (EulerTok ν) σ}
    {m : ν → Option σ × Option ν} {o : ColoredPredOp (EulerTok ν) σ} {r : o.Result}
    (hs : coloredPredStepFn s o = (s', r)) (k : o.Result → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).clientState (s, m) (.liftBind (.inl o) k) =
      (NCALowerSpec ν σ).clientState (s', m) (k r) := by
  change (NCALowerSpec ν σ).clientState ((coloredPredStepFn s o).1, m)
    (k (coloredPredStepFn s o).2) = _
  rw [hs]

private theorem cost_inl {α : Type}
    (charge : (NCALowerSpec ν σ).State → (NCALowerSpec ν σ).Op → ℕ)
    {s s' : ColoredListState (EulerTok ν) σ} {m : ν → Option σ × Option ν}
    {o : ColoredPredOp (EulerTok ν) σ} {r : o.Result}
    (hs : coloredPredStepFn s o = (s', r)) (k : o.Result → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).totalCost charge (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (.liftBind (.inl o) k)) =
    charge (s, m) (.inl o) +
      (NCALowerSpec ν σ).totalCost charge (s', m)
        ((NCALowerSpec ν σ).clientHistory (s', m) (k r)) := by
  change charge (s, m) (.inl o) +
    (NCALowerSpec ν σ).totalCost charge ((coloredPredStepFn s o).1, m)
      ((NCALowerSpec ν σ).clientHistory ((coloredPredStepFn s o).1, m)
        (k (coloredPredStepFn s o).2)) = _
  rw [hs]

private theorem vh_get {α : Type} (s : ColoredListState (EulerTok ν) σ)
    (m : ν → Option σ × Option ν) (k : ν)
    (cont : Option σ × Option ν → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).ValidHistory (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (.liftBind (.inr (.get k)) cont)) ↔
    (NCALowerSpec ν σ).ValidHistory (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (cont (m k))) := by
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

private theorem vh_set (s : ColoredListState (EulerTok ν) σ)
    (m : ν → Option σ × Option ν) (k : ν) (val : Option σ × Option ν) :
    (NCALowerSpec ν σ).ValidHistory (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (setNodeMeta k val)) :=
  ⟨trivial, trivial⟩

private theorem res_get {α : Type} (s : ColoredListState (EulerTok ν) σ)
    (m : ν → Option σ × Option ν) (k : ν)
    (cont : Option σ × Option ν → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).clientResult (s, m) (.liftBind (.inr (.get k)) cont) =
      (NCALowerSpec ν σ).clientResult (s, m) (cont (m k)) := rfl

private theorem st_get {α : Type} (s : ColoredListState (EulerTok ν) σ)
    (m : ν → Option σ × Option ν) (k : ν)
    (cont : Option σ × Option ν → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).clientState (s, m) (.liftBind (.inr (.get k)) cont) =
      (NCALowerSpec ν σ).clientState (s, m) (cont (m k)) := rfl

private theorem res_set (s : ColoredListState (EulerTok ν) σ)
    (m : ν → Option σ × Option ν) (k : ν) (val : Option σ × Option ν) :
    (NCALowerSpec ν σ).clientResult (s, m) (setNodeMeta k val) = () := rfl

private theorem st_set (s : ColoredListState (EulerTok ν) σ)
    (m : ν → Option σ × Option ν) (k : ν) (val : Option σ × Option ν) :
    (NCALowerSpec ν σ).clientState (s, m) (setNodeMeta k val) = (s, Function.update m k val) := rfl

private theorem cost_get {α : Type}
    (charge : (NCALowerSpec ν σ).State → (NCALowerSpec ν σ).Op → ℕ)
    (s : ColoredListState (EulerTok ν) σ) (m : ν → Option σ × Option ν) (k : ν)
    (cont : Option σ × Option ν → (NCALowerSpec ν σ).Client α) :
    (NCALowerSpec ν σ).totalCost charge (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (.liftBind (.inr (.get k)) cont)) =
    charge (s, m) (.inr (.get k)) +
      (NCALowerSpec ν σ).totalCost charge (s, m)
        ((NCALowerSpec ν σ).clientHistory (s, m) (cont (m k))) := rfl

private theorem cost_set (charge : (NCALowerSpec ν σ).State → (NCALowerSpec ν σ).Op → ℕ)
    (s : ColoredListState (EulerTok ν) σ) (m : ν → Option σ × Option ν) (k : ν)
    (val : Option σ × Option ν) :
    (NCALowerSpec ν σ).totalCost charge (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (setNodeMeta k val)) =
    charge (s, m) (.inr (.set k val)) := by
  change charge (s, m) (.inr (.set k val)) + 0 = _
  omega

/-- Helper: exact evaluation, validity, and lower-call cost of `ncaStrictProgram`. -/
private theorem ncaStrictProgram_spec {T : ColoredTree ν σ}
    {s : ColoredListState (EulerTok ν) σ} {m : ν → Option σ × Option ν} (hr : NCARep T (s, m))
    {v : ν} (hv : v ∈ T.nodes) (c : σ) :
    (NCALowerSpec ν σ).ValidHistory (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (ncaStrictProgram v c)) ∧
    (NCALowerSpec ν σ).clientResult (s, m) (ncaStrictProgram v c) = T.strictNCA v c ∧
    (NCALowerSpec ν σ).clientState (s, m) (ncaStrictProgram v c) = (s, m) ∧
    ∀ (charge : (NCALowerSpec ν σ).State → (NCALowerSpec ν σ).Op → ℕ),
      (NCALowerSpec ν σ).totalCost charge (s, m)
        ((NCALowerSpec ν σ).clientHistory (s, m) (ncaStrictProgram v c)) ≤
        charge (s, m) (.inl (.pred (v, false) c)) +
          match listPred s.elems s.colors (v, false) c with
          | some (y, true) => charge (s, m) (.inr (.get y))
          | _ => 0 := by
  have hvL : (v, false) ∈ s.elems := (hr.euler.mem_iff v false).mpr hv
  have hthm := eulerTour_pred_nca hr.euler hr.mem_colors_iff hv c
  have hstep : coloredPredStepFn s (.pred (v, false) c) =
      (s, listPred s.elems s.colors (v, false) c) := rfl
  cases hp : listPred s.elems s.colors (v, false) c with
  | none =>
    rw [hp] at hthm hstep
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ncaStrictProgram, vh_inl hstep]; exact ⟨hvL, trivial⟩
    · rw [ncaStrictProgram, res_inl hstep]; exact hthm.symm
    · rw [ncaStrictProgram, st_inl hstep]; rfl
    · intro charge; rw [ncaStrictProgram, cost_inl charge hstep]; exact le_refl _
  | some tok =>
    obtain ⟨y, b⟩ := tok
    rw [hp] at hthm hstep
    cases b with
    | false =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ncaStrictProgram, vh_inl hstep]; exact ⟨hvL, trivial⟩
      · rw [ncaStrictProgram, res_inl hstep]; exact hthm.symm
      · rw [ncaStrictProgram, st_inl hstep]; rfl
      · intro charge; rw [ncaStrictProgram, cost_inl charge hstep]; exact le_refl _
    | true =>
      obtain ⟨hyT, hycol, hnca_eq⟩ := hthm
      have hmeta := hr.meta_prev y hyT c hycol
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ncaStrictProgram, vh_inl hstep]; exact ⟨hvL, (vh_get s m y _).mpr trivial⟩
      · rw [ncaStrictProgram, res_inl hstep, res_get]; exact hmeta.trans hnca_eq.symm
      · rw [ncaStrictProgram, st_inl hstep, st_get]; rfl
      · intro charge
        rw [ncaStrictProgram, cost_inl charge hstep, cost_get]
        exact le_refl _

/-- Initial lower state representing `ColoredTree.singleton r c`. -/
@[expose] def ncaLowerInit (r : ν) (c : Option σ) :
    ColoredListState (EulerTok ν) σ × (ν → Option σ × Option ν) :=
  let cols : EulerTok ν → Finset σ := fun tok ↦
    if tok.1 = r then (match c with | none => ∅ | some a => {a}) else ∅
  (⟨[(r, false), (r, true)], by simp, cols, fun tok htok ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at htok
    have hne : tok.1 ≠ r := by
      rcases tok with ⟨x, b⟩; cases b <;> intro h <;> subst h
      · exact htok.1 rfl
      · exact htok.2 rfl
    simp [cols, hne]⟩,
   fun _ ↦ (c, none))

/-- `ncaLowerInit r c` satisfies `NCARep (ColoredTree.singleton r c)`. -/
theorem ncaRep_init (r : ν) (c : Option σ) :
    NCARep (ColoredTree.singleton r c) (ncaLowerInit r c) := by
  refine ⟨⟨by simp [ncaLowerInit], ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v b
    simp only [ncaLowerInit, List.mem_cons, List.not_mem_nil, or_false, ColoredTree.singleton_nodes,
      Finset.mem_singleton]
    cases b <;> simp
  · intro v hv
    have rfl_v : v = r := Finset.mem_singleton.mp hv
    subst rfl_v
    exact ⟨0, 1, by simp [ncaLowerInit], by simp [ncaLowerInit], by omega, rfl, rfl⟩
  · intro _ _ _ h; cases h
  · intro u hu v hv h1 _
    have rfl_u : u = r := Finset.mem_singleton.mp hu
    have rfl_v : v = r := Finset.mem_singleton.mp hv
    subst rfl_u; subst rfl_v
    exact absurd h1 (BeforeIn.irrefl (by simp [ncaLowerInit]))
  · intro x hx b
    have rfl_x : x = r := Finset.mem_singleton.mp hx
    subst rfl_x
    simp [ncaLowerInit]
  · intro _ _; rfl
  · intro x hx a _
    have rfl_x : x = r := Finset.mem_singleton.mp hx
    subst rfl_x
    simp [ncaLowerInit, ColoredTree.strictNCA_eq_find?, ColoredTree.strictAncList_eq_tail,
      ColoredTree.ancList_eq_ancWalk]

/-- Bundled result of the 4 colored-predecessor update steps of `insertLeaf u new c`. -/
private structure InsertLeafPrefix (T : ColoredTree ν σ) (s : ColoredListState (EulerTok ν) σ)
    (u new : ν) (c : σ) (hu : u ∈ T.nodes) (hfresh : new ∉ T.nodes) where
  s₁ : ColoredListState (EulerTok ν) σ
  s₂ : ColoredListState (EulerTok ν) σ
  s₃ : ColoredListState (EulerTok ν) σ
  s₄ : ColoredListState (EulerTok ν) σ
  hs₁ : coloredPredStepFn s (.insertAfter (some (u, false)) (new, false)) = (s₁, ())
  hs₂ : coloredPredStepFn s₁ (.insertAfter (some (new, false)) (new, true)) = (s₂, ())
  hs₃ : coloredPredStepFn s₂ (.color (new, false) c) = (s₃, ())
  hs₄ : coloredPredStepFn s₃ (.color (new, true) c) = (s₄, ())
  hv₁ : coloredPredValid s (.insertAfter (some (u, false)) (new, false))
  hv₂ : coloredPredValid s₁ (.insertAfter (some (new, false)) (new, true))
  hv₃ : coloredPredValid s₂ (.color (new, false) c)
  hv₄ : coloredPredValid s₃ (.color (new, true) c)
  heuler₄ : EulerTourRep (T.insertLeaf u new c hu hfresh) s₄.elems
  hcol₄ : ∀ x ∈ (T.insertLeaf u new c hu hfresh).nodes, ∀ b,
    s₄.colors (x, b) =
      match (T.insertLeaf u new c hu hfresh).color x with | none => ∅ | some a => {a}
  hc₁ : ∀ x, (s₁.colors x).card ≤ 1
  hc₂ : ∀ x, (s₂.colors x).card ≤ 1
  hc₃ : ∀ x, (s₃.colors x).card ≤ 1
  hc₄ : ∀ x, (s₄.colors x).card ≤ 1
  hsz₁ : s₁.totalSize ≤ 4 * (T.nodes.card + 1)
  hsz₂ : s₂.totalSize ≤ 4 * (T.nodes.card + 1)
  hsz₃ : s₃.totalSize ≤ 4 * (T.nodes.card + 1)
  hsz₄ : s₄.totalSize ≤ 4 * (T.nodes.card + 1)

/-- Helper: executing the 4 colored-predecessor update steps of `insertLeaf u new c` produces
intermediate states satisfying validity, `EulerTourRep`, color agreement, `≤ 1` color per token,
and `totalSize ≤ 4 * (T.nodes.card + 1)`. -/
private theorem insertLeaf_prefix_spec {T : ColoredTree ν σ}
    {s : ColoredListState (EulerTok ν) σ} {m : ν → Option σ × Option ν} (hr : NCARep T (s, m))
    {u new : ν} (c : σ) (hu : u ∈ T.nodes) (hfresh : new ∉ T.nodes) :
    Nonempty (InsertLeafPrefix T s u new c hu hfresh) := by
  have huL : (u, false) ∈ s.elems := (hr.euler.mem_iff u false).mpr hu
  have hnfL : (new, false) ∉ s.elems := fun h ↦ hfresh ((hr.euler.mem_iff new false).mp h)
  have hntL : (new, true) ∉ s.elems := fun h ↦ hfresh ((hr.euler.mem_iff new true).mp h)
  have hv₁ : coloredPredValid s (.insertAfter (some (u, false)) (new, false)) :=
    ⟨hnfL, fun p hp ↦ Option.some.inj hp ▸ huL⟩
  let s₁ : ColoredListState (EulerTok ν) σ :=
    (coloredPredStepFn s (.insertAfter (some (u, false)) (new, false))).1
  have hs₁_eq : coloredPredStepFn s (.insertAfter (some (u, false)) (new, false)) = (s₁, ()) := rfl
  have hs₁_el : s₁.elems = insertAfterList (some (u, false)) (new, false) s.elems := by
    dsimp only [s₁]
    rw [coloredPredStepFn_insertAfter, dite_eq_left ((coloredPredValid_insertAfter _ _ _).mp hv₁)]
  have hs₁_col : s₁.colors = s.colors := by
    dsimp only [s₁]
    rw [coloredPredStepFn_insertAfter, dite_eq_left ((coloredPredValid_insertAfter _ _ _).mp hv₁)]
  have hnfL₁ : (new, false) ∈ s₁.elems := by
    rw [hs₁_el]; exact (mem_insertAfterList_iff hv₁.2).mpr (Or.inl rfl)
  have hntL₁ : (new, true) ∉ s₁.elems := by
    rw [hs₁_el, mem_insertAfterList_iff hv₁.2]
    rintro (h | h)
    · cases h
    · exact hntL h
  have hv₂ : coloredPredValid s₁ (.insertAfter (some (new, false)) (new, true)) :=
    ⟨hntL₁, fun p hp ↦ Option.some.inj hp ▸ hnfL₁⟩
  let s₂ : ColoredListState (EulerTok ν) σ :=
    (coloredPredStepFn s₁ (.insertAfter (some (new, false)) (new, true))).1
  have hs₂_eq :
      coloredPredStepFn s₁ (.insertAfter (some (new, false)) (new, true)) = (s₂, ()) := rfl
  have hs₂_el : s₂.elems = insertAfterList (some (new, false)) (new, true) s₁.elems := by
    dsimp only [s₂]
    rw [coloredPredStepFn_insertAfter, dite_eq_left ((coloredPredValid_insertAfter _ _ _).mp hv₂)]
  have hs₂_col : s₂.colors = s.colors := by
    dsimp only [s₂]
    rw [coloredPredStepFn_insertAfter, dite_eq_left ((coloredPredValid_insertAfter _ _ _).mp hv₂)]
    exact hs₁_col
  have hnfL₂ : (new, false) ∈ s₂.elems := by
    rw [hs₂_el]; exact (mem_insertAfterList_iff hv₂.2).mpr (Or.inr hnfL₁)
  have hntL₂ : (new, true) ∈ s₂.elems := by
    rw [hs₂_el]; exact (mem_insertAfterList_iff hv₂.2).mpr (Or.inl rfl)
  have hv₃ : coloredPredValid s₂ (.color (new, false) c) := hnfL₂
  let s₃ : ColoredListState (EulerTok ν) σ := (coloredPredStepFn s₂ (.color (new, false) c)).1
  have hs₃_eq : coloredPredStepFn s₂ (.color (new, false) c) = (s₃, ()) := rfl
  have hs₃_el : s₃.elems = s₂.elems := by
    dsimp only [s₃]
    rw [coloredPredStepFn_color, dite_eq_left ((coloredPredValid_color _ _ _).mp hv₃)]
  have hs₃_col : s₃.colors = Function.update s.colors (new, false)
      (insert c (s.colors (new, false))) := by
    dsimp only [s₃]
    rw [coloredPredStepFn_color, dite_eq_left ((coloredPredValid_color _ _ _).mp hv₃)]
    dsimp only; rw [hs₂_col]
  have hv₄ : coloredPredValid s₃ (.color (new, true) c) := by
    rw [coloredPredValid_color, hs₃_el]; exact hntL₂
  let s₄ : ColoredListState (EulerTok ν) σ := (coloredPredStepFn s₃ (.color (new, true) c)).1
  have hs₄_eq : coloredPredStepFn s₃ (.color (new, true) c) = (s₄, ()) := rfl
  have hs₄_el : s₄.elems = s₂.elems := by
    dsimp only [s₄]
    rw [coloredPredStepFn_color, dite_eq_left ((coloredPredValid_color _ _ _).mp hv₄)]
    exact hs₃_el
  have hs₄_col : s₄.colors = Function.update s₃.colors (new, true)
      (insert c (s₃.colors (new, true))) := by
    dsimp only [s₄]
    rw [coloredPredStepFn_color, dite_eq_left ((coloredPredValid_color _ _ _).mp hv₄)]
  have heuler₄ : EulerTourRep (T.insertLeaf u new c hu hfresh) s₄.elems := by
    rw [hs₄_el, hs₂_el, hs₁_el]
    exact eulerTourRep_insertLeaf hr.euler c hu hfresh
  have hcol₄ : ∀ x ∈ (T.insertLeaf u new c hu hfresh).nodes, ∀ b,
      s₄.colors (x, b) =
        match (T.insertLeaf u new c hu hfresh).color x with | none => ∅ | some a => {a} := by
    intro x hx b
    rw [hs₄_col, hs₃_col]
    rcases Finset.mem_insert.mp hx with hxeq | hxT
    · subst x
      simp only [ColoredTree.insertLeaf_color, Function.update_self]
      cases b
      · rw [Function.update_of_ne (fun h ↦ by cases h), Function.update_self,
          s.colors_outside _ hnfL]
        simp
      · rw [Function.update_self, Function.update_of_ne (fun h ↦ by cases h),
          s.colors_outside _ hntL]
        simp
    · have hxn : x ≠ new := fun h ↦ hfresh (h ▸ hxT)
      simp only [ColoredTree.insertLeaf_color, Function.update_of_ne hxn]
      rw [Function.update_of_ne (fun h ↦ hxn (Prod.mk.inj h).1),
        Function.update_of_ne (fun h ↦ hxn (Prod.mk.inj h).1)]
      exact hr.colors_eq x hxT b
  have hlen₄ : s₄.elems.length = 2 * (T.nodes.card + 1) := by
    rw [heuler₄.length_eq]
    simp [Finset.card_insert_of_notMem hfresh]
  have hlen₂ : s₂.elems.length = 2 * (T.nodes.card + 1) := by rw [← hs₄_el]; exact hlen₄
  have hlen₃ : s₃.elems.length = 2 * (T.nodes.card + 1) := by rw [hs₃_el]; exact hlen₂
  have hlen₁ : s₁.elems.length ≤ 2 * (T.nodes.card + 1) := by
    have hsub : s₁.elems.Sublist s₂.elems := by rw [hs₂_el]; exact sublist_insertAfterList _ _ _
    exact hsub.length_le.trans hlen₂.le
  have hbound : ∀ (st : ColoredListState (EulerTok ν) σ),
      st.elems.length ≤ 2 * (T.nodes.card + 1) →
      (∀ tok, (st.colors tok).card ≤ 1) →
      st.totalSize ≤ 4 * (T.nodes.card + 1) := by
    intro st hlen hc
    have hsum : ∀ L : List (EulerTok ν), (L.map fun x ↦ (st.colors x).card).sum ≤ L.length := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hc a; omega
    have := hsum st.elems
    rw [ColoredListState.totalSize_eq_add]
    omega
  have hc0 : ∀ tok, (s.colors tok).card ≤ 1 := hr.size_bounds.1
  have hc₁ : ∀ tok, (s₁.colors tok).card ≤ 1 := fun tok ↦ by rw [hs₁_col]; exact hc0 tok
  have hc₂ : ∀ tok, (s₂.colors tok).card ≤ 1 := fun tok ↦ by rw [hs₂_col]; exact hc0 tok
  have hc₃ : ∀ tok, (s₃.colors tok).card ≤ 1 := fun tok ↦ by
    rw [hs₃_col]
    by_cases ht : tok = (new, false)
    · subst ht; rw [Function.update_self, s.colors_outside _ hnfL]; simp
    · rw [Function.update_of_ne ht]; exact hc0 tok
  have hc₄ : ∀ tok, (s₄.colors tok).card ≤ 1 := by
    rintro ⟨x, b⟩
    by_cases hx : x ∈ (T.insertLeaf u new c hu hfresh).nodes
    · rw [hcol₄ x hx b]; cases (T.insertLeaf u new c hu hfresh).color x <;> simp
    · have hnot : (x, b) ∉ s₄.elems := fun h ↦ hx ((heuler₄.mem_iff x b).mp h)
      rw [s₄.colors_outside _ hnot]; simp
  exact ⟨⟨s₁, s₂, s₃, s₄, hs₁_eq, hs₂_eq, hs₃_eq, hs₄_eq, hv₁, hv₂, hv₃, hv₄, heuler₄, hcol₄,
    hc₁, hc₂, hc₃, hc₄, hbound s₁ hlen₁ hc₁, hbound s₂ hlen₂.le hc₂,
    hbound s₃ hlen₃.le hc₃, hbound s₄ hlen₄.le hc₄⟩⟩

/-- **Lemma 6 (`lem:semi_dynamic_nca`, `main.tex:1062-1068`) — Fully Dynamic Semantic Module**:
reduces `semiDynamicNCASpec ν σ` to `NCALowerSpec ν σ` (colored predecessor over Euler tour plus
`O(1)` per-node ancestor pointers). -/
@[expose] def semiDynamicNCAModule :
    Module (semiDynamicNCASpec ν σ) (NCALowerSpec ν σ) :=
  Module.ofFn semiDynamicNCAMethods NCARep
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨s, m⟩
      cases o with
      | insertLeaf u new c =>
        obtain ⟨hu, hfresh⟩ := hv
        obtain ⟨P⟩ := insertLeaf_prefix_spec hr c hu hfresh
        have hnf₄ : (new, false) ∈ P.s₄.elems :=
          (P.heuler₄.mem_iff new false).mpr (Finset.mem_insert_self _ _)
        have hsp : coloredPredStepFn P.s₄ (.pred (new, false) c) =
            (P.s₄, listPred P.s₄.elems P.s₄.colors (new, false) c) := rfl
        rw [semiDynamicNCAMethods, vh_inl P.hs₁]
        refine ⟨P.hv₁, (vh_inl P.hs₂ _).mpr ⟨P.hv₂, (vh_inl P.hs₃ _).mpr ⟨P.hv₃,
          (vh_inl P.hs₄ _).mpr ⟨P.hv₄, (vh_inl hsp _).mpr ⟨hnf₄, ?_⟩⟩⟩⟩⟩
        cases listPred P.s₄.elems P.s₄.colors (new, false) c with
        | none => exact vh_set P.s₄ m new (some c, none)
        | some tok =>
          obtain ⟨y, b⟩ := tok
          cases b with
          | false => exact vh_set P.s₄ m new (some c, some y)
          | true => exact (vh_get P.s₄ m y _).mpr (vh_set P.s₄ m new (some c, (m y).2))
      | deleteLeaf v =>
        have hleaf : T.IsLeaf v := hv
        have hvf : (v, false) ∈ s.elems := (hr.euler.mem_iff v false).mpr hleaf.1
        have hvt : (v, true) ∈ s.elems.erase (v, false) :=
          (List.mem_erase_of_ne (fun h ↦ by cases h)).mpr ((hr.euler.mem_iff v true).mpr hleaf.1)
        let s₁ := (coloredPredStepFn s (.delete (v, false))).1
        let s₂ := (coloredPredStepFn s₁ (.delete (v, true))).1
        have hs₁ : coloredPredStepFn s (.delete (v, false)) = (s₁, ()) := rfl
        have hs₂ : coloredPredStepFn s₁ (.delete (v, true)) = (s₂, ()) := rfl
        rw [semiDynamicNCAMethods, vh_inl hs₁]
        exact ⟨hvf, (vh_inl hs₂ _).mpr ⟨hvt, vh_set s₂ m v (none, none)⟩⟩
      | nca v c =>
        have hvT : v ∈ T.nodes := hv
        rw [semiDynamicNCAMethods, vh_get]
        split_ifs
        · trivial
        · exact (ncaStrictProgram_spec hr hvT c).1
      | strictNca v c =>
        exact (ncaStrictProgram_spec hr hv c).1)
    (fun {T e} o hr hv ↦ by
      rcases e with ⟨s, m⟩
      cases o with
      | insertLeaf u new c =>
        obtain ⟨hu, hfresh⟩ := hv
        obtain ⟨P⟩ := insertLeaf_prefix_spec hr c hu hfresh
        set T' := T.insertLeaf u new c hu hfresh
        have hmem_col₄ : ∀ x b c', x ∈ T'.nodes →
            (c' ∈ P.s₄.colors (x, b) ↔ T'.color x = some c') :=
          fun x b c' hx ↦ by
            rw [P.hcol₄ x hx b]
            cases T'.color x with
            | none => simp
            | some a => simp [eq_comm]
        have hthm := eulerTour_pred_nca P.heuler₄ hmem_col₄ (Finset.mem_insert_self new T.nodes) c
        have hv' : u ∈ T.nodes ∧ new ∉ T.nodes := ⟨hu, hfresh⟩
        have hstepT : (semiDynamicNCASpec ν σ).stepFn T (.insertLeaf u new c) = (T', ()) := by
          simp only [StateTransitionSpec.stepFn, semiDynamicNCAStepFn_insertLeaf]
          rw [dite_eq_left hv']
        have hsp : coloredPredStepFn P.s₄ (.pred (new, false) c) =
            (P.s₄, listPred P.s₄.elems P.s₄.colors (new, false) c) := rfl
        rw [hstepT, semiDynamicNCAMethods, res_inl P.hs₁, res_inl P.hs₂, res_inl P.hs₃,
          res_inl P.hs₄, res_inl hsp, st_inl P.hs₁, st_inl P.hs₂, st_inl P.hs₃, st_inl P.hs₄,
          st_inl hsp]
        have hfinish : ∀ anc : Option ν, anc = T'.strictNCA new c →
            (NCALowerSpec ν σ).clientResult (P.s₄, m) (setNodeMeta new (some c, anc)) = () ∧
            NCARep T'
              ((NCALowerSpec ν σ).clientState (P.s₄, m) (setNodeMeta new (some c, anc))) := by
          intro anc hanc
          rw [res_set, st_set]
          refine ⟨rfl, P.heuler₄, P.hcol₄, ?_, ?_⟩
          · intro x hx
            dsimp only
            rcases Finset.mem_insert.mp hx with hxeq | hxT
            · subst x; simp [T']
            · have hxn : x ≠ new := fun h ↦ hfresh (h ▸ hxT)
              rw [Function.update_of_ne hxn]
              simp only [T', ColoredTree.insertLeaf_color, Function.update_of_ne hxn]
              exact hr.meta_color x hxT
          · intro x hx c' hxc'
            dsimp only
            rcases Finset.mem_insert.mp hx with hxeq | hxT
            · subst x
              simp only [T', ColoredTree.insertLeaf_color, Function.update_self, Option.some.injEq]
                at hxc' ⊢
              subst hxc'; exact hanc
            · have hxn : x ≠ new := fun h ↦ hfresh (h ▸ hxT)
              rw [Function.update_of_ne hxn]
              simp only [T', ColoredTree.insertLeaf_color, Function.update_of_ne hxn] at hxc'
              rw [hr.meta_prev x hxT c' hxc',
                ← T.strictNCA_insertLeaf_old (c := c) hu hfresh hxT]
        cases hp : listPred P.s₄.elems P.s₄.colors (new, false) c with
        | none =>
          rw [hp] at hthm
          exact hfinish none hthm.symm
        | some tok =>
          obtain ⟨y, b⟩ := tok
          rw [hp] at hthm
          cases b with
          | false => exact hfinish (some y) hthm.symm
          | true =>
            obtain ⟨hyT', hycol', hnca_eq⟩ := hthm
            have hy_ne_new : y ≠ new := by
              intro hyn; subst y
              have hbef := ((listPred_eq_some_iff_beforeIn P.heuler₄.nodup
                ((P.heuler₄.mem_iff new false).mpr (Finset.mem_insert_self _ _))
                P.s₄.colors c (new, true)).mp hp).2.1
              exact BeforeIn.asymm P.heuler₄.nodup
                (P.heuler₄.entry_lt_exit new (Finset.mem_insert_self _ _)) hbef
            have hyT : y ∈ T.nodes := (Finset.mem_insert.mp hyT').resolve_left hy_ne_new
            have hycol : T.color y = some c := by
              simpa [T', Function.update_of_ne hy_ne_new] using hycol'
            have hymeta : (m y).2 = T'.strictNCA new c := by
              rw [hnca_eq, hr.meta_prev y hyT c hycol,
                ← T.strictNCA_insertLeaf_old (c := c) hu hfresh hyT]
            rw [res_get, st_get]
            exact hfinish (m y).2 hymeta
      | deleteLeaf v =>
        have hleaf : T.IsLeaf v := hv
        have hstepT : (semiDynamicNCASpec ν σ).stepFn T (.deleteLeaf v) =
            (T.deleteLeaf v hleaf, ()) := by
          simp only [StateTransitionSpec.stepFn, semiDynamicNCAStepFn_deleteLeaf]
          rw [dite_eq_left hleaf]
        let s₁ := (coloredPredStepFn s (.delete (v, false))).1
        let s₂ := (coloredPredStepFn s₁ (.delete (v, true))).1
        have hs₁ : coloredPredStepFn s (.delete (v, false)) = (s₁, ()) := rfl
        have hs₂ : coloredPredStepFn s₁ (.delete (v, true)) = (s₂, ()) := rfl
        rw [hstepT, semiDynamicNCAMethods, res_inl hs₁, res_inl hs₂, res_set,
          st_inl hs₁, st_inl hs₂, st_set]
        refine ⟨rfl, eulerTourRep_deleteLeaf hr.euler hleaf, ?_, ?_, ?_⟩
        · intro x hx b
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hxT : x ∈ T.nodes := Finset.mem_of_mem_erase hx
          have h1 : (x, b) ≠ (v, true) := fun h ↦ hxv (Prod.mk.inj h).1
          have h2 : (x, b) ≠ (v, false) := fun h ↦ hxv (Prod.mk.inj h).1
          simp only [s₂, s₁, coloredPredStepFn_delete, Function.update_of_ne h1,
            Function.update_of_ne h2, ColoredTree.deleteLeaf_color]
          exact hr.colors_eq x hxT b
        · intro x hx
          dsimp only
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          rw [Function.update_of_ne hxv]
          exact hr.meta_color x (Finset.mem_of_mem_erase hx)
        · intro x hx c hxc
          dsimp only
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          rw [Function.update_of_ne hxv]
          exact hr.meta_prev x (Finset.mem_of_mem_erase hx) c hxc
      | nca v c =>
        have hvT : v ∈ T.nodes := hv
        have hspec := ncaStrictProgram_spec hr hvT c
        rw [semiDynamicNCAMethods, res_get, st_get]
        dsimp only
        rw [hr.meta_color v hvT]
        split_ifs with hcol
        · refine ⟨?_, hr⟩
          simp [StateTransitionSpec.clientResult, StateTransitionSpec.runClient,
            StateTransitionSpec.stepFn, T.inclusiveNCA_eq v c, hcol]
        · refine ⟨?_, by rw [hspec.2.2.1]; exact hr⟩
          rw [hspec.2.1]
          simp [StateTransitionSpec.stepFn, T.inclusiveNCA_eq v c, hcol]
      | strictNca v c =>
        have hspec := ncaStrictProgram_spec hr hv c
        rw [semiDynamicNCAMethods]
        exact ⟨hspec.2.1, by rw [hspec.2.2.1]; exact hr⟩)

/-- Helper: total cost bound of `semiDynamicNCAMethods` under any lower charge bounded by a
monotone function `cpCost` on `≤ 1`-color states. -/
private theorem semiDynamicNCAMethods_cost_le
    (charge : (NCALowerSpec ν σ).State → (NCALowerSpec ν σ).Op → ℕ)
    (cpCost : ℕ → ℕ) (hmono : Monotone cpCost)
    (hcp : ∀ s m o, (∀ x, (s.colors x).card ≤ 1) → charge (s, m) (.inl o) ≤ cpCost s.totalSize)
    (hst : ∀ s m so, charge (s, m) (.inr so) ≤ 1)
    {T : ColoredTree ν σ} {s : ColoredListState (EulerTok ν) σ} {m : ν → Option σ × Option ν}
    (hr : NCARep T (s, m)) (o : SemiDynamicNCAOp ν σ) (hv : semiDynamicNCAValid T o) :
    (NCALowerSpec ν σ).totalCost charge (s, m)
      ((NCALowerSpec ν σ).clientHistory (s, m) (semiDynamicNCAMethods o)) ≤
      5 * cpCost (4 * (T.nodes.card + 1)) + 2 := by
  have ⟨hc0, hsz0⟩ := hr.size_bounds
  have hle0 : cpCost s.totalSize ≤ cpCost (4 * (T.nodes.card + 1)) :=
    hmono (hsz0.trans (by omega))
  cases o with
  | insertLeaf u new c =>
    obtain ⟨hu, hfresh⟩ := hv
    obtain ⟨P⟩ := insertLeaf_prefix_spec hr c hu hfresh
    have hsp : coloredPredStepFn P.s₄ (.pred (new, false) c) =
        (P.s₄, listPred P.s₄.elems P.s₄.colors (new, false) c) := rfl
    have b0 := (hcp s m (.insertAfter (some (u, false)) (new, false)) hc0).trans hle0
    have b1 := (hcp P.s₁ m (.insertAfter (some (new, false)) (new, true)) P.hc₁).trans
      (hmono P.hsz₁)
    have b2 := (hcp P.s₂ m (.color (new, false) c) P.hc₂).trans (hmono P.hsz₂)
    have b3 := (hcp P.s₃ m (.color (new, true) c) P.hc₃).trans (hmono P.hsz₃)
    have b4 := (hcp P.s₄ m (.pred (new, false) c) P.hc₄).trans (hmono P.hsz₄)
    rw [semiDynamicNCAMethods, cost_inl charge P.hs₁, cost_inl charge P.hs₂, cost_inl charge P.hs₃,
      cost_inl charge P.hs₄, cost_inl charge hsp]
    cases listPred P.s₄.elems P.s₄.colors (new, false) c with
    | none =>
      rw [cost_set]
      have := hst P.s₄ m (.set new (some c, none)); omega
    | some tok =>
      obtain ⟨y, b⟩ := tok
      cases b with
      | false =>
        rw [cost_set]
        have := hst P.s₄ m (.set new (some c, some y)); omega
      | true =>
        rw [cost_get, cost_set]
        have := hst P.s₄ m (.get y); have := hst P.s₄ m (.set new (some c, (m y).2)); omega
  | deleteLeaf v =>
    let s₁ := (coloredPredStepFn s (.delete (v, false))).1
    let s₂ := (coloredPredStepFn s₁ (.delete (v, true))).1
    have hs₁ : coloredPredStepFn s (.delete (v, false)) = (s₁, ()) := rfl
    have hs₂ : coloredPredStepFn s₁ (.delete (v, true)) = (s₂, ()) := rfl
    have hc₁ : ∀ x, (s₁.colors x).card ≤ 1 := fun x ↦ by
      simp only [s₁, coloredPredStepFn_delete]
      by_cases hx : x = (v, false)
      · subst hx; simp
      · rw [Function.update_of_ne hx]; exact hc0 x
    have hsz₁ : s₁.totalSize ≤ s.totalSize := by
      simp only [ColoredListState.totalSize_eq_add, s₁, coloredPredStepFn_delete]
      have hlen : (s.elems.erase (v, false)).length ≤ s.elems.length :=
        List.erase_sublist.length_le
      have hsum : ((s.elems.erase (v, false)).map fun x ↦
            (Function.update s.colors (v, false) ∅ x).card).sum ≤
          (s.elems.map fun x ↦ (s.colors x).card).sum := by
        rw [← list_toFinset_sum_eq_map_sum (s.nodup.erase _),
          ← list_toFinset_sum_eq_map_sum s.nodup,
          list_toFinset_erase_of_nodup s.nodup]
        calc (s.elems.toFinset.erase (v, false)).sum
              (fun x ↦ (Function.update s.colors (v, false) ∅ x).card)
            ≤ (s.elems.toFinset.erase (v, false)).sum (fun x ↦ (s.colors x).card) := by
              apply Finset.sum_le_sum; intro x hx
              rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
          _ ≤ s.elems.toFinset.sum (fun x ↦ (s.colors x).card) :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      omega
    have b0 := (hcp s m (.delete (v, false)) hc0).trans hle0
    have b1 := (hcp s₁ m (.delete (v, true)) hc₁).trans ((hmono hsz₁).trans hle0)
    rw [semiDynamicNCAMethods, cost_inl charge hs₁, cost_inl charge hs₂, cost_set]
    have := hst s₂ m (.set v (none, none))
    omega
  | nca v c =>
    have hvT : v ∈ T.nodes := hv
    have hsp := (ncaStrictProgram_spec hr hvT c).2.2.2 charge
    have b0 := (hcp s m (.pred (v, false) c) hc0).trans hle0
    have bg := hst s m (.get v)
    rw [semiDynamicNCAMethods, cost_get]
    split_ifs
    · change charge (s, m) (.inr (.get v)) + 0 ≤ _; omega
    · cases hp : listPred s.elems s.colors (v, false) c with
      | none => rw [hp] at hsp; dsimp only at hsp; omega
      | some tok =>
        obtain ⟨y, b⟩ := tok
        rw [hp] at hsp
        cases b with
        | false => dsimp only at hsp; omega
        | true => dsimp only at hsp; have := hst s m (.get y); omega
  | strictNca v c =>
    have hsp := (ncaStrictProgram_spec hr hv c).2.2.2 charge
    have b0 := (hcp s m (.pred (v, false) c) hc0).trans hle0
    rw [semiDynamicNCAMethods]
    cases hp : listPred s.elems s.colors (v, false) c with
    | none => rw [hp] at hsp; dsimp only at hsp; omega
    | some tok =>
      obtain ⟨y, b⟩ := tok
      rw [hp] at hsp
      cases b with
      | false => dsimp only at hsp; omega
      | true => dsimp only at hsp; have := hst s m (.get y); omega

/-- **Lemma 6 (`lem:semi_dynamic_nca`, `main.tex:1062-1068`) — Parametric Complexity Transport**:
lifting ANY colored predecessor realization `R` whose cost per op on `≤ 1`-color states of total
size `m` is bounded by a monotone function `cpCost m` gives a fully dynamic semi-dynamic NCA
realization running in `≤ 5 * cpCost (4 * (T.nodes.card + 1)) + 2 = O(CP(m, σ))` per operation. -/
theorem lemma6_semi_dynamic_nca_bound {C τ : Type}
    {exec : Execution (coloredPredecessorSpec (EulerTok ν) σ) C τ}
    (R : StateTransitionImpl (coloredPredecessorSpec (EulerTok ν) σ) exec)
    {weight : τ → ℕ} {chargeCP : ColoredListState (EulerTok ν) σ → ColoredPredOp (EulerTok ν) σ → ℕ}
    (B : Bound R weight chargeCP)
    (cpCost : ℕ → ℕ) (hmono : Monotone cpCost)
    (hcp : ∀ s o, (∀ x, (s.colors x).card ≤ 1) → chargeCP s o ≤ cpCost s.totalSize) :
    Bound ((semiDynamicNCAModule (ν := ν) (σ := σ)).realize
        (withStoreImpl R ν (Option σ × Option ν)))
      (total fun t ↦ match t with | .inl tr => weight tr | .inr () => 1)
      (fun T _ ↦ 5 * cpCost (4 * (T.nodes.card + 1)) + 2) := by
  apply (semiDynamicNCAModule (ν := ν) (σ := σ)).bound (withStoreImpl R ν (Option σ × Option ν))
    (withStore_bound B ν (Option σ × Option ν))
  intro T e o hr hv
  rcases e with ⟨s, m⟩
  exact semiDynamicNCAMethods_cost_le _ cpCost hmono (fun st _ op hc ↦ hcp st op hc)
    (fun _ _ _ ↦ le_refl 1) hr o hv

/-- Lift an `IncrNCALowerSpec` client to `NCALowerSpec`. -/
@[expose] def embedIncrNCAClient {α : Type} :
    (IncrNCALowerSpec ν σ).Client α → (NCALowerSpec ν σ).Client α
  | .pure a => .pure a
  | .liftBind (.inl o) k => .liftBind (.inl o.toFull) (fun r ↦ embedIncrNCAClient (k r))
  | .liftBind (.inr o) k => .liftBind (.inr o) (fun r ↦ embedIncrNCAClient (k r))

/-- Incremental strict-NCA subroutine. -/
@[expose] def incrNcaStrictProgram (v : ν) (c : σ) :
    (IncrNCALowerSpec ν σ).Client (Option ν) :=
  PFunctor.FreeM.liftBind (.inl (.pred (v, false) c)) fun r ↦
    match r with
    | none => .pure none
    | some (y, false) => .pure (some y)
    | some (y, true) => PFunctor.FreeM.liftBind (.inr (.get y)) fun metaY ↦ .pure metaY.2

/-- Incremental method suite for `incrSemiDynamicNCASpec ν σ`. -/
@[expose] def incrSemiDynamicNCAMethods :
    Methods (incrSemiDynamicNCASpec ν σ) (IncrNCALowerSpec ν σ)
  | .insertLeaf u new c =>
    PFunctor.FreeM.liftBind (.inl (.insertAfter (some (u, false)) (new, false))) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.insertAfter (some (new, false)) (new, true))) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.color (new, false) c)) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.color (new, true) c)) fun _ ↦
    PFunctor.FreeM.liftBind (.inl (.pred (new, false) c)) fun r ↦
      match r with
      | none => (IncrNCALowerSpec ν σ).call (.inr (.set new (some c, none)))
      | some (y, false) => (IncrNCALowerSpec ν σ).call (.inr (.set new (some c, some y)))
      | some (y, true) =>
        PFunctor.FreeM.liftBind (.inr (.get y)) fun metaY ↦
          (IncrNCALowerSpec ν σ).call (.inr (.set new (some c, metaY.2)))
  | .nca v c =>
    PFunctor.FreeM.liftBind (.inr (.get v)) fun metaV ↦
      if metaV.1 = some c then .pure (some v)
      else incrNcaStrictProgram v c
  | .strictNca v c => incrNcaStrictProgram v c

/-- Embedding an incremental client preserves `runClient`, `ValidHistory`, and `totalCost`. -/
private theorem embedIncrNCAClient_run {α : Type} (e : (IncrNCALowerSpec ν σ).State)
    (p : (IncrNCALowerSpec ν σ).Client α) :
    (IncrNCALowerSpec ν σ).clientResult e p =
      (NCALowerSpec ν σ).clientResult e (embedIncrNCAClient p) ∧
    (IncrNCALowerSpec ν σ).clientState e p =
      (NCALowerSpec ν σ).clientState e (embedIncrNCAClient p) ∧
    ((IncrNCALowerSpec ν σ).ValidHistory e ((IncrNCALowerSpec ν σ).clientHistory e p) ↔
      (NCALowerSpec ν σ).ValidHistory e
        ((NCALowerSpec ν σ).clientHistory e (embedIncrNCAClient p))) ∧
    ∀ (chFull : (NCALowerSpec ν σ).State → (NCALowerSpec ν σ).Op → ℕ),
      (IncrNCALowerSpec ν σ).totalCost
          (fun st o ↦ match o with
            | .inl io => chFull st (.inl io.toFull) | .inr s => chFull st (.inr s))
          e ((IncrNCALowerSpec ν σ).clientHistory e p) =
        (NCALowerSpec ν σ).totalCost chFull e
          ((NCALowerSpec ν σ).clientHistory e (embedIncrNCAClient p)) := by
  induction p generalizing e with
  | pure a =>
    exact ⟨rfl, rfl, Iff.rfl, fun _ ↦ rfl⟩
  | liftBind o k ih =>
    cases o with
    | inl io =>
      have hih := ih ((IncrNCALowerSpec ν σ).stepFn e (.inl io)).2
        ((IncrNCALowerSpec ν σ).stepFn e (.inl io)).1
      exact ⟨hih.1, hih.2.1, and_congr Iff.rfl hih.2.2.1,
        fun chFull ↦ congrArg (_ + ·) (hih.2.2.2 chFull)⟩
    | inr so =>
      cases so with
      | get key =>
        have hih := ih (e.2 key) e
        exact ⟨hih.1, hih.2.1, and_congr Iff.rfl hih.2.2.1,
          fun chFull ↦ congrArg (_ + ·) (hih.2.2.2 chFull)⟩
      | set key val =>
        have hih := ih () (e.1, Function.update e.2 key val)
        exact ⟨hih.1, hih.2.1, and_congr Iff.rfl hih.2.2.1,
          fun chFull ↦ congrArg (_ + ·) (hih.2.2.2 chFull)⟩

/-- Embedding `incrSemiDynamicNCAMethods o` equals `semiDynamicNCAMethods o.toFull`. -/
private theorem embed_incrMethods (o : IncrSemiDynamicNCAOp ν σ) :
    embedIncrNCAClient (incrSemiDynamicNCAMethods o) = semiDynamicNCAMethods o.toFull := by
  cases o with
  | insertLeaf u new c =>
    simp only [incrSemiDynamicNCAMethods, semiDynamicNCAMethods,
      IncrSemiDynamicNCAOp.toFull_insertLeaf, embedIncrNCAClient,
      IncrColoredPredOp.toFull_insertAfter, IncrColoredPredOp.toFull_color,
      IncrColoredPredOp.toFull_pred]
    congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext r
    cases r with
    | none => rfl
    | some tok =>
      obtain ⟨y, b⟩ := tok
      cases b with
      | false => rfl
      | true => rfl
  | nca v c =>
    simp only [incrSemiDynamicNCAMethods, semiDynamicNCAMethods, IncrSemiDynamicNCAOp.toFull_nca,
      embedIncrNCAClient]
    congr 1; funext metaV
    split_ifs
    · rfl
    · simp only [incrNcaStrictProgram, ncaStrictProgram, embedIncrNCAClient,
        IncrColoredPredOp.toFull_pred]
      congr 1; funext r
      cases r with
      | none => rfl
      | some tok => obtain ⟨y, b⟩ := tok; cases b <;> rfl
  | strictNca v c =>
    simp only [incrSemiDynamicNCAMethods, semiDynamicNCAMethods,
      IncrSemiDynamicNCAOp.toFull_strictNca, incrNcaStrictProgram, ncaStrictProgram,
      embedIncrNCAClient, IncrColoredPredOp.toFull_pred]
    congr 1; funext r
    cases r with
    | none => rfl
    | some tok => obtain ⟨y, b⟩ := tok; cases b <;> rfl

/-- **Lemma 6 (`lem:semi_dynamic_nca`, `main.tex:1063-1065`) — Incremental Semantic Module**. -/
@[expose] def incrSemiDynamicNCAModule :
    Module (incrSemiDynamicNCASpec ν σ) (IncrNCALowerSpec ν σ) :=
  Module.ofFn incrSemiDynamicNCAMethods NCARep
    (fun {T e} o hr hv ↦ by
      rw [(embedIncrNCAClient_run e (incrSemiDynamicNCAMethods o)).2.2.1, embed_incrMethods]
      exact ((NCALowerSpec ν σ).demonicValid_iff_validHistory_runClient e _).mp
        ((semiDynamicNCAModule (ν := ν) (σ := σ)).valid o.toFull hr hv))
    (fun {T e} o hr hv ↦ by
      have hrun := embedIncrNCAClient_run e (incrSemiDynamicNCAMethods o)
      rw [hrun.1, hrun.2.1, embed_incrMethods]
      have hval := ((NCALowerSpec ν σ).demonicValid_iff_validHistory_runClient e _).mp
        ((semiDynamicNCAModule (ν := ν) (σ := σ)).valid o.toFull hr hv)
      have hcr := ((NCALowerSpec ν σ).clientRun_iff_runClient e _ _ _ _).mpr
        ⟨hval, rfl, rfl, rfl⟩
      obtain ⟨T', hstep, hr'⟩ := (semiDynamicNCAModule (ν := ν) (σ := σ)).correct o.toFull hr hv hcr
      have heq := ((semiDynamicNCASpec ν σ).step_iff_stepFn T o.toFull T' _).mp hstep
      rcases Prod.mk.inj heq with ⟨rfl, hans⟩
      exact ⟨hans, hr'⟩)

/-- **Lemma 6 (`lem:semi_dynamic_nca`, `main.tex:1063-1065`) — Incremental Complexity Transport**:
lifts ANY incremental colored predecessor realization `R` with bound `cpIncrCost m` to
`≤ 5 * cpIncrCost (4 * (T.nodes.card + 1)) + 2 = O(CP_incr(m, σ))` per operation. -/
theorem lemma6_incr_semi_dynamic_nca_bound {C τ : Type}
    {exec : Execution (incrColoredPredecessorSpec (EulerTok ν) σ) C τ}
    (R : StateTransitionImpl (incrColoredPredecessorSpec (EulerTok ν) σ) exec)
    {weight : τ → ℕ}
    {chargeCP : ColoredListState (EulerTok ν) σ → IncrColoredPredOp (EulerTok ν) σ → ℕ}
    (B : Bound R weight chargeCP)
    (cpIncrCost : ℕ → ℕ) (hmono : Monotone cpIncrCost)
    (hcp : ∀ s o, (∀ x, (s.colors x).card ≤ 1) → chargeCP s o ≤ cpIncrCost s.totalSize) :
    Bound ((incrSemiDynamicNCAModule (ν := ν) (σ := σ)).realize
        (withStoreImpl R ν (Option σ × Option ν)))
      (total fun t ↦ match t with | .inl tr => weight tr | .inr () => 1)
      (fun T _ ↦ 5 * cpIncrCost (4 * (T.nodes.card + 1)) + 2) := by
  apply (incrSemiDynamicNCAModule (ν := ν) (σ := σ)).bound
    (withStoreImpl R ν (Option σ × Option ν))
    (withStore_bound B ν (Option σ × Option ν))
  intro T e o hr hv
  rcases e with ⟨s, m⟩
  let chFull : (NCALowerSpec ν σ).State → (NCALowerSpec ν σ).Op → ℕ := fun st op ↦
    match op with
    | .inl (.insertAfter p n) => chargeCP st.1 (.insertAfter p n)
    | .inl (.color x c) => chargeCP st.1 (.color x c)
    | .inl (.pred x c) => chargeCP st.1 (.pred x c)
    | .inl (.succ x c) => chargeCP st.1 (.succ x c)
    | .inl _ => 0
    | .inr _ => 1
  dsimp only [incrSemiDynamicNCAModule, Module.ofFn]
  refine le_trans (le_of_eq ?_) (semiDynamicNCAMethods_cost_le chFull cpIncrCost hmono
    (fun st _ op hc ↦ by
      cases op with
      | insertAfter p n => exact hcp st (.insertAfter p n) hc
      | color x c => exact hcp st (.color x c) hc
      | pred x c => exact hcp st (.pred x c) hc
      | succ x c => exact hcp st (.succ x c) hc
      | delete _ => exact Nat.zero_le _
      | uncolor _ _ => exact Nat.zero_le _)
    (fun _ _ _ ↦ le_refl 1) hr o.toFull hv)
  rw [← embed_incrMethods,
    ← (embedIncrNCAClient_run (s, m) (incrSemiDynamicNCAMethods o)).2.2.2 chFull]
  congr 1
  funext st op
  cases op with
  | inl io => cases io <;> rfl
  | inr so => rfl

end Lemma6Module

section Lemma6AVL

variable {ν σ : Type} [DecidableEq ν] [LinearOrder σ]

/-- Unconditional concrete AVL realization of the fully dynamic semi-dynamic NCA problem for any
ordered alphabet `[LinearOrder σ]` (Lemma 6 + Lemma 5(3)). -/
abbrev avlSemiDynamicNCAImpl :=
  (semiDynamicNCAModule (ν := ν) (σ := σ)).realize
    (withStoreImpl (avlColoredPredImpl (ι := EulerTok ν) (σ := σ)) ν (Option σ × Option ν))

/-- Unconditional `O(log m)` bound for `avlSemiDynamicNCAImpl`
(`≤ 80 * Nat.log 2 (4*(m+1) + 1) + 2`) under standard Lean axioms. -/
theorem lemma6_avl_semi_dynamic_nca_bound :
    Bound (avlSemiDynamicNCAImpl (ν := ν) (σ := σ))
      (total (Sum.elim id (fun _ ↦ 1)))
      (fun T _ ↦ 5 * (16 * Nat.log 2 (4 * (T.nodes.card + 1) + 1)) + 2) := by
  intro s c o a c' trace hr hv he
  have h := lemma6_semi_dynamic_nca_bound (avlColoredPredImpl (ι := EulerTok ν) (σ := σ))
    lemma5_part3_coloredPred_bound (fun m ↦ 16 * Nat.log 2 (m + 1))
    (fun _ _ h ↦ Nat.mul_le_mul_left 16 (Nat.log_mono_right (Nat.add_le_add_right h 1)))
    (fun s o hc ↦ by
      cases o with
      | delete x =>
        have hx := hc x
        dsimp only
        have h1 : (1 + (s.colors x).card) * (8 * Nat.log 2 (s.totalSize + 1)) ≤
            2 * (8 * Nat.log 2 (s.totalSize + 1)) := Nat.mul_le_mul_right _ (by omega)
        omega
      | _ => dsimp only; omega) hr hv he
  refine le_trans (le_of_eq ?_) h
  congr 1; funext t; cases t <;> rfl

/-- Unconditional concrete AVL realization of the incremental semi-dynamic NCA problem for any
ordered alphabet `[LinearOrder σ]` (Lemma 6 + Lemma 5(3)). -/
abbrev avlIncrSemiDynamicNCAImpl :=
  (incrSemiDynamicNCAModule (ν := ν) (σ := σ)).realize
    (withStoreImpl (avlIncrColoredPredImpl (ι := EulerTok ν) (σ := σ)) ν (Option σ × Option ν))

/-- Unconditional `O(log m)` bound for `avlIncrSemiDynamicNCAImpl`
(`≤ 40 * Nat.log 2 (4*(m+1) + 1) + 2`) under standard Lean axioms. -/
theorem lemma6_avl_incr_semi_dynamic_nca_bound :
    Bound (avlIncrSemiDynamicNCAImpl (ν := ν) (σ := σ))
      (total (Sum.elim id (fun _ ↦ 1)))
      (fun T _ ↦ 5 * (8 * Nat.log 2 (4 * (T.nodes.card + 1) + 1)) + 2) := by
  intro s c o a c' trace hr hv he
  have h := lemma6_incr_semi_dynamic_nca_bound (avlIncrColoredPredImpl (ι := EulerTok ν) (σ := σ))
    lemma5_part3_incr_bound (fun m ↦ 8 * Nat.log 2 (m + 1))
    (fun _ _ h ↦ Nat.mul_le_mul_left 8 (Nat.log_mono_right (Nat.add_le_add_right h 1)))
    (fun _ _ _ ↦ le_refl _) hr hv he
  refine le_trans (le_of_eq ?_) h
  congr 1; funext t; cases t <;> rfl

/-- Non-vacuity witness for Definition 1 and Lemma 6: builds a 4-node tree rooted at `0` (uncolored)
with `1` (color `0`) and `2` (color `1`) under `0`, and `3` (color `0`) under `1`; verifies both
`nca` and `strictNca`, plus `NCARep` and `O(m)` list size. -/
theorem lemma6_nonvacuity_witness :
    let T0 : ColoredTree ℕ (Fin 2) := ColoredTree.singleton 0 none
    let e0 := ncaLowerInit (σ := Fin 2) 0 none
    let r1 := (semiDynamicNCASpec ℕ (Fin 2)).stepFn T0 (.insertLeaf 0 1 0)
    let r2 := (semiDynamicNCASpec ℕ (Fin 2)).stepFn r1.1 (.insertLeaf 0 2 1)
    let r3 := (semiDynamicNCASpec ℕ (Fin 2)).stepFn r2.1 (.insertLeaf 1 3 0)
    let q1 := (semiDynamicNCASpec ℕ (Fin 2)).stepFn r3.1 (.nca 3 0)
    let q2 := (semiDynamicNCASpec ℕ (Fin 2)).stepFn r3.1 (.strictNca 3 0)
    let q3 := (semiDynamicNCASpec ℕ (Fin 2)).stepFn r3.1 (.nca 3 1)
    NCARep T0 e0 ∧ q1.2 = some 3 ∧ q2.2 = some 1 ∧ q3.2 = none ∧ e0.1.totalSize ≤ 4 := by
  refine ⟨ncaRep_init 0 none, ?_, ?_, ?_, ?_⟩
  · simp [StateTransitionSpec.stepFn, ColoredTree.inclusiveNCA_eq_find?,
      ColoredTree.ancList_eq_ancWalk]
  · simp [StateTransitionSpec.stepFn, ColoredTree.strictNCA_eq_find?,
      ColoredTree.strictAncList_eq_tail, ColoredTree.ancList_eq_ancWalk]
  · simp [StateTransitionSpec.stepFn, ColoredTree.inclusiveNCA_eq_find?,
      ColoredTree.ancList_eq_ancWalk]
  · simp [ncaLowerInit, ColoredListState.totalSize_eq_add]

end Lemma6AVL

end Papers.arxiv_2601_16485
