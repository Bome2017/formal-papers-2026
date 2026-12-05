module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00612.WeinerComplexity
public import Papers.arxiv_2607_00612.LinkCutTreeSplit
public import Papers.arxiv_2607_00612.LCSTSpec

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Online Link-Cut Suffix Tree (`LCST`) Core State, Invariant, and Attach Step

This module defines the executable online Link-Cut Suffix Tree (`LCSTState`, `LCSTState.step`,
`LCSTState.buildFrom`, `LCSTState.buildOnline`), its invariant `LCSTInv` and Sleator–Tarjan
potential `lcstPotential`, proves exact `O(1)` dashed-edge leaf-label lookup
(`LCSTInv.dashedLabel_spec`), and proves the base-step and explicit-attach step specifications
(`step_spec_base`, `step_spec_attach`). The edge-split step and Theorem 2
(`thm:lcst_complexity`) are completed in `LCSTOnline.lean`.

## Main definitions

* `Papers.arxiv_2607_00612.LCSTState`, `LCSTState.empty`, `LCSTState.step`,
  `LCSTState.buildOnline`: executable `TimeM ℕ`-instrumented online `LCST` state and step.
* `Papers.arxiv_2607_00612.streeLCSTCfg`, `lcstCfg`, `LCSTInv`, `lcstPotential`:
  represented-tree bridge, full invariant, and potential `2 Φ_splay + 6 Ψ_HL`.

## Main results

* `Papers.arxiv_2607_00612.LCSTInv.dashedLabel_spec`: exact dashed-edge leaf-label semantics.
* `Papers.arxiv_2607_00612.lcst_step_spec_base`, `lcst_step_spec_attach`: base and
  explicit-attachment step correctness and amortized bounds.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Daniel Dominic Sleator and Robert Endre Tarjan, *A data structure for dynamic trees*,
  Journal of Computer and System Sciences 26(3), pp. 362–391, 1983.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.DataStructure.SplayTree

section Definitions

variable {α : Type*} [LinearOrder α]

/-- Online Link-Cut Suffix Tree state: online reversed-prefix suffix tree + superimposed DAWG
paired with a Sleator–Tarjan array-backed link-cut tree. -/
structure LCSTState (α : Type*) where
  /-- Underlying online reversed-prefix suffix tree with superimposed DAWG transitions. -/
  st : OnlineSTree α
  /-- Sleator–Tarjan array-backed link-cut tree storing solid/dashed edges and dashed labels. -/
  lct : LCTState

namespace LCSTState

/-- Initial empty `LCSTState` (root `0` only, text `[]`). -/
@[expose] def empty : LCSTState α :=
  { st := OnlineSTree.empty, lct := LCTState.empty }

/-- Working space of `LCSTState` (suffix-tree + DAWG space plus LCT node/dashed-label arrays). -/
@[expose] def spaceSize (state : LCSTState α) : ℕ :=
  state.st.spaceSize + state.lct.spaceSize

/-- Single online append step of `LCST`: appends character `c` to `state`, updates `STree` via
Weiner's algorithm and updates the link-cut tree via `expose` + `O(1)` root surgery, returning
the updated `LCSTState` and the list of `DiTuple ℕ` tuples `(u, |str(u)|, lastPos_{T_{i-1}}(u))`
for `D_i` (empty at `i = 0` when inserting the leading sentinel). -/
@[expose] def step (state : LCSTState α) (c : α) : TimeM ℕ (LCSTState α × List (DiTuple ℕ)) := do
  let i := state.st.text.size
  let (st', ev) ← OnlineSTree.step state.st c
  if i = 0 then
    TimeM.tick 1
    let lct' := LCTState.attachLeafExposed state.lct 0 0
    pure ({ st := st', lct := lct' }, [])
  else
    match ev with
    | .attach u _ =>
      let expRes := LCTState.expose state.lct u
      let (lct1, j_u, above, _) := expRes.ret
      TimeM.tick (expRes.time + above.length + 2)
      let lct2 := LCTState.attachLeafExposed lct1 u i
      let d_u := (OnlineSTree.getNode st'.nodes u).len
      let tuples : List (DiTuple ℕ) :=
        ⟨u, d_u, j_u⟩ :: above.map (fun pj =>
          ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
      pure ({ st := st', lct := lct2 }, tuples)
    | .split x y u _ =>
      match state.lct.dashedLabel.getD y none with
      | some j_y =>
        let expRes := LCTState.expose state.lct x
        let (lct1, j_x, above, _) := expRes.ret
        let spRes := LCTState.splay lct1 y
        let lct2 := spRes.ret
        TimeM.tick (expRes.time + spRes.time + above.length + 3)
        let lct3 := LCTState.splitEdgeExposed lct2 x y i
        let d_u := (OnlineSTree.getNode st'.nodes u).len
        let d_x := (OnlineSTree.getNode st'.nodes x).len
        let tuples : List (DiTuple ℕ) :=
          ⟨u, d_u, j_y⟩ :: ⟨x, d_x, j_x⟩ :: above.map (fun pj =>
            ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
        pure ({ st := st', lct := lct3 }, tuples)
      | none =>
        let expRes := LCTState.expose state.lct x
        let (lct1, j_x, above, detached) := expRes.ret
        TimeM.tick (expRes.time + above.length + 2)
        let ry := detached.getD y
        let lct2 := LCTState.splitEdgeExposed lct1 x ry i
        let d_u := (OnlineSTree.getNode st'.nodes u).len
        let tuples : List (DiTuple ℕ) :=
          ⟨u, d_u, j_x⟩ :: above.map (fun pj =>
            ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
        pure ({ st := st', lct := lct2 }, tuples)

/-- Stream a list of characters `S` into `LCSTState.step`, accumulating only the current `O(n)`
`LCSTState` (without retaining past `D_i` lists). -/
@[expose] def buildFrom (state : LCSTState α) : List α → TimeM ℕ (LCSTState α)
  | [] => pure state
  | c :: cs => do
    let (state', _) ← step state c
    buildFrom state' cs

/-- Online construction of `LCST(T)` in `O(n)` working space. -/
@[expose] def buildOnline (T : List α) : TimeM ℕ (LCSTState α) :=
  buildFrom empty T

theorem step_ret_st (state : LCSTState α) (c : α) :
    (step state c).ret.1.st = (OnlineSTree.step state.st c).ret.1 := by
  unfold step
  simp only [TimeM.ret_bind]
  split_ifs
  · simp
  · cases (OnlineSTree.step state.st c).ret.2 with
    | attach _ _ => simp
    | split _ y _ _ =>
      dsimp only
      cases state.lct.dashedLabel.getD y none <;> simp

theorem step_of_attach {state : LCSTState α} {c : α} {st' : OnlineSTree α} {u lf : ℕ}
    (hne : state.st.text.size ≠ 0)
    (hstep : (OnlineSTree.step state.st c).ret = (st', .attach u lf)) :
    let expRes := LCTState.expose state.lct u
    let (lct1, j_u, above, _) := expRes.ret
    let lct2 := LCTState.attachLeafExposed lct1 u state.st.text.size
    let tuples : List (DiTuple ℕ) :=
      ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_u⟩ ::
        above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
    (step state c).ret = ({ st := st', lct := lct2 }, tuples) ∧
    (step state c).time =
      (OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) := by
  unfold step
  simp only [hne, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, hstep, TimeM.time_tick,
    TimeM.ret_pure, TimeM.time_pure]
  exact ⟨trivial, by omega⟩

theorem step_of_split_some {state : LCSTState α} {c : α} {st' : OnlineSTree α}
    {x y u lf j_y : ℕ}
    (hne : state.st.text.size ≠ 0)
    (hstep : (OnlineSTree.step state.st c).ret = (st', .split x y u lf))
    (hdl : state.lct.dashedLabel.getD y none = some j_y) :
    let expRes := LCTState.expose state.lct x
    let (lct1, j_x, above, _) := expRes.ret
    let spRes := LCTState.splay lct1 y
    let lct3 := LCTState.splitEdgeExposed spRes.ret x y state.st.text.size
    let tuples : List (DiTuple ℕ) :=
      ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_y⟩ ::
      ⟨x, (OnlineSTree.getNode st'.nodes x).len, j_x⟩ ::
        above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
    (step state c).ret = ({ st := st', lct := lct3 }, tuples) ∧
    (step state c).time =
      (OnlineSTree.step state.st c).time + (expRes.time + spRes.time + above.length + 3) := by
  unfold step
  simp only [hne, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, hstep, hdl, TimeM.time_tick,
    TimeM.ret_pure, TimeM.time_pure]
  exact ⟨trivial, by omega⟩

theorem step_of_split_none {state : LCSTState α} {c : α} {st' : OnlineSTree α} {x y u lf : ℕ}
    (hne : state.st.text.size ≠ 0)
    (hstep : (OnlineSTree.step state.st c).ret = (st', .split x y u lf))
    (hdl : state.lct.dashedLabel.getD y none = none) :
    let expRes := LCTState.expose state.lct x
    let (lct1, j_x, above, detached) := expRes.ret
    let ry := detached.getD y
    let lct2 := LCTState.splitEdgeExposed lct1 x ry state.st.text.size
    let tuples : List (DiTuple ℕ) :=
      ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_x⟩ ::
        above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
    (step state c).ret = ({ st := st', lct := lct2 }, tuples) ∧
    (step state c).time =
      (OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) := by
  unfold step
  simp only [hne, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, hstep, hdl, TimeM.time_tick,
    TimeM.ret_pure, TimeM.time_pure]
  exact ⟨trivial, by omega⟩

theorem buildFrom_nil (state : LCSTState α) : buildFrom state [] = pure state := rfl

theorem buildFrom_cons (state : LCSTState α) (c : α) (cs : List α) :
    buildFrom state (c :: cs) = (do let (state', _) ← step state c; buildFrom state' cs) := rfl

theorem buildOnline_eq (T : List α) : buildOnline T = buildFrom empty T := rfl

end LCSTState

end Definitions

section SpecificationAndHelpers

variable {α : Type*} [LinearOrder α]

/-- Abstract `TreeConfig` of `LCST(T)` for a nonempty string `T` with leading sentinel, indexed by
`OnlineSTree` node IDs `0 .. st.nodes.size - 1`. -/
@[expose] noncomputable def streeLCSTCfg (st : OnlineSTree α) (T : List α) : TreeConfig where
  N := st.nodes.size
  parent v := (OnlineSTree.getNode st.nodes v).parent
  isSolid v := by
    classical
    exact
      match (OnlineSTree.getNode st.nodes v).parent with
      | none => false
      | some p =>
        decide (lcstIsSolid T (T.length - 1) (OnlineSTree.nodeStr st p) (OnlineSTree.nodeStr st v))
  leafLbl v := (nodeLastPos T (OnlineSTree.nodeStr st v)).getD 0

@[simp] theorem streeLCSTCfg_N (st : OnlineSTree α) (T : List α) :
    (streeLCSTCfg st T).N = st.nodes.size := rfl

@[simp] theorem streeLCSTCfg_parent (st : OnlineSTree α) (T : List α) (v : ℕ) :
    (streeLCSTCfg st T).parent v = (OnlineSTree.getNode st.nodes v).parent := rfl

theorem streeLCSTCfg_isSolid_none {st : OnlineSTree α} {T : List α} {v : ℕ}
    (h : (OnlineSTree.getNode st.nodes v).parent = none) :
    (streeLCSTCfg st T).isSolid v = false := by
  unfold streeLCSTCfg; dsimp only; rw [h]

theorem streeLCSTCfg_isSolid_some {st : OnlineSTree α} {T : List α} {v p : ℕ}
    (h : (OnlineSTree.getNode st.nodes v).parent = some p)
    [Decidable (lcstIsSolid T (T.length - 1)
      (OnlineSTree.nodeStr st p) (OnlineSTree.nodeStr st v))] :
    (streeLCSTCfg st T).isSolid v =
      decide (lcstIsSolid T (T.length - 1)
        (OnlineSTree.nodeStr st p) (OnlineSTree.nodeStr st v)) := by
  unfold streeLCSTCfg; dsimp only; rw [h]; simp

@[simp] theorem streeLCSTCfg_leafLbl (st : OnlineSTree α) (T : List α) (v : ℕ) :
    (streeLCSTCfg st T).leafLbl v = (nodeLastPos T (OnlineSTree.nodeStr st v)).getD 0 := rfl

/-- Unified represented-tree configuration for `LCSTState` (handling `T = []` via `emptyCfg`). -/
@[expose] noncomputable def lcstCfg (st : OnlineSTree α) (T : List α) : TreeConfig :=
  if T = [] then emptyCfg else streeLCSTCfg st T

@[simp] theorem lcstCfg_nil (st : OnlineSTree α) : lcstCfg st [] = emptyCfg := rfl

theorem lcstCfg_of_ne_nil {st : OnlineSTree α} {T : List α} (h : T ≠ []) :
    lcstCfg st T = streeLCSTCfg st T := by
  simp [lcstCfg, h]

/-- Full invariant linking an executable `LCSTState` to `OnlineSTree.Inv` and `LCTInv`. -/
structure LCSTInv (state : LCSTState α) (T : List α) : Prop where
  st_inv : OnlineSTree.Inv state.st T
  lct_inv : LCTInv (lcstCfg state.st T) state.lct

/-- Nonnegative Sleator–Tarjan potential `2 Φ_splay + 6 Ψ_HL` for the LCT component of `LCST`. -/
@[expose] noncomputable def lcstPotential (state : LCSTState α) (T : List α) : ℝ :=
  2 * splayPotential (lcstCfg state.st T) state.lct +
    6 * (heavyDashedCount (lcstCfg state.st T) : ℝ)

theorem lcstPotential_eq (state : LCSTState α) (T : List α) :
    lcstPotential state T =
      2 * splayPotential (lcstCfg state.st T) state.lct +
        6 * (heavyDashedCount (lcstCfg state.st T) : ℝ) := rfl

theorem lcstPotential_nonneg (state : LCSTState α) (T : List α) :
    0 ≤ lcstPotential state T := by
  unfold lcstPotential
  have h1 := splayPotential_nonneg (lcstCfg state.st T) state.lct
  have h2 : (0 : ℝ) ≤ (heavyDashedCount (lcstCfg state.st T) : ℝ) := Nat.cast_nonneg _
  linarith

theorem lcstInv_empty :
    LCSTInv (LCSTState.empty : LCSTState α) [] ∧
    lcstPotential (LCSTState.empty : LCSTState α) [] = 0 ∧
    heavyDashedCount (lcstCfg (LCSTState.empty : LCSTState α).st []) = 0 := by
  obtain ⟨hInv, hpot, hhl⟩ := LCTInv_empty
  refine ⟨⟨OnlineSTree.inv_empty, by simpa [lcstCfg, LCSTState.empty] using hInv⟩, ?_, ?_⟩
  · unfold lcstPotential
    simp [lcstCfg, LCSTState.empty, hpot, hhl]
  · simp [lcstCfg, hhl]

theorem LCSTInv.spaceSize_le {state : LCSTState α} {T : List α} (h : LCSTInv state T) :
    state.spaceSize ≤ 14 * T.length + 3 := by
  unfold LCSTState.spaceSize
  rw [LCTState.spaceSize_eq]
  have h1 := h.st_inv.spaceSize_le
  have h2 := h.st_inv.nodes_size_le
  have h3 : state.lct.nodes.size = (lcstCfg state.st T).N := h.lct_inv.nodes_size
  have h4 : state.lct.dashedLabel.size = (lcstCfg state.st T).N := h.lct_inv.dashed_size
  have hN : (lcstCfg state.st T).N ≤ 2 * T.length + 1 := by
    unfold lcstCfg
    split_ifs with hT
    · simp [emptyCfg_N]
    · exact h2
  omega

omit [LinearOrder α] in
/-- Every nonempty prefix `T` of a `HasLeadingSentinel (T ++ [c])` string has a leading sentinel.
-/
theorem hasLeadingSentinel_of_append {T : List α} {c : α} (hne : T ≠ [])
    (hS : HasLeadingSentinel (T ++ [c])) : HasLeadingSentinel T := by
  have hpos : 0 < T.length := List.length_pos_of_ne_nil hne
  have htake : (T ++ [c]).take T.length = T := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  rw [← htake]
  exact hS.take hpos

omit [LinearOrder α] in
/-- Every singleton string `[c]` trivially has a leading sentinel. -/
theorem hasLeadingSentinel_singleton (c : α) : HasLeadingSentinel [c] :=
  hasLeadingSentinel_iff.mpr ⟨c, [], rfl, by simp⟩

/-- `lcstIsSolid` at step `k < T.length` is invariant under extending `T` on the right. -/
theorem lcstIsSolid_append {T : List α} {c : α} :
    ∀ k < T.length, ∀ u v, lcstIsSolid (T ++ [c]) k u v ↔ lcstIsSolid T k u v := by
  intro k
  induction k with
  | zero => intro _ _ _; simp [lcstIsSolid_zero]
  | succ k ih =>
    intro hk u v
    have hleaf : leafStr (T ++ [c]) (k + 1) = leafStr T (k + 1) :=
      leafStr_append_singleton_of_lt (by omega)
    simp only [lcstIsSolid_succ_iff, hleaf]
    by_cases hv : v <+: leafStr T (k + 1)
    · simp [hv]
    · by_cases hu : u <+: leafStr T (k + 1)
      · simp [hv, hu]
      · simp only [hv, hu, ↓reduceIte]
        exact ih (by omega) u v

/-- For a valid `OnlineSTree` of a nonempty string `T`, `nodeLastPos T (nodeStr st v)` is always
`some j` for some `j < T.length`. -/
theorem nodeLastPos_nodeStr_isSome {st : OnlineSTree α} {T : List α} (h : OnlineSTree.Inv st T)
    (hne : T ≠ []) {v : ℕ} (hv : v < st.nodes.size) :
    ∃ j < T.length, nodeLastPos T (OnlineSTree.nodeStr st v) = some j := by
  have hTpos : 0 < T.length := List.length_pos_of_ne_nil hne
  have hne_ep : (endPos T (OnlineSTree.longestWord st v)).Nonempty :=
    (h.longest_mem v hv).2.nonempty
  have hinf : (OnlineSTree.nodeStr st v).reverse <:+: T := by
    simpa [OnlineSTree.reverse_nodeStr] using endPos_nonempty_iff_isInfix.mp hne_ep
  have hsome : (nodeLastPos T (OnlineSTree.nodeStr st v)).isSome := by
    rw [nodeLastPos_eq_lastPos_reverse]
    exact (lastPos_isSome_iff_isInfix hTpos).mpr hinf
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨j, (lastPos_eq_some_iff.mp hj).1, hj⟩

/-- `TreeAnc (streeLCSTCfg st T).parent u v` coincides with `OnlineSTree.IsAncestor st.nodes u v`.
-/
theorem treeAnc_streeLCSTCfg_iff_isAncestor (st : OnlineSTree α) (T : List α) {u v : ℕ} :
    TreeAnc (streeLCSTCfg st T).parent u v ↔ OnlineSTree.IsAncestor st.nodes u v := by
  constructor
  · intro hanc
    induction hanc with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih
  · intro hanc
    induction hanc with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih

/-- `TreeAnc (streeLCSTCfg st T).parent u v` coincides with prefix inclusion
`nodeStr st u <+: nodeStr st v`. -/
theorem treeAnc_streeLCSTCfg_iff_prefix {st : OnlineSTree α} {T : List α}
    (h : OnlineSTree.Inv st T) {u v : ℕ} (hu : u < st.nodes.size) (hv : v < st.nodes.size) :
    TreeAnc (streeLCSTCfg st T).parent u v ↔
      OnlineSTree.nodeStr st u <+: OnlineSTree.nodeStr st v := by
  rw [treeAnc_streeLCSTCfg_iff_isAncestor, h.isAncestor_iff_longestWord_isSuffix hu hv]
  exact ⟨List.reverse_prefix.mpr, fun hp => by
    simpa [OnlineSTree.nodeStr_eq_reverse_longestWord] using List.reverse_suffix.mpr hp⟩

/-- Exact `O(1)` dashed-edge leaf-label lookup specification (Theorem 2, `main.tex:349-351`):
for any non-root node `v < state.st.nodes.size` with parent `p`, `state.lct.dashedLabel.getD v none`
returns `some j` iff `(nodeStr p, nodeStr v)` is dashed in `LCST(T)` and `lastPos_T(v) = some j`,
and `none` iff `(nodeStr p, nodeStr v)` is solid in `LCST(T)`. -/
theorem LCSTInv.dashedLabel_spec {state : LCSTState α} {T : List α} (h : LCSTInv state T)
    (hS : HasLeadingSentinel T) {v p : ℕ} (hv : v < state.st.nodes.size)
    (hp : (OnlineSTree.getNode state.st.nodes v).parent = some p) :
    (∀ j, state.lct.dashedLabel.getD v none = some j ↔
      ¬ lcstIsSolid T (T.length - 1)
          (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st v) ∧
        nodeLastPos T (OnlineSTree.nodeStr state.st v) = some j) ∧
    (state.lct.dashedLabel.getD v none = none ↔
      lcstIsSolid T (T.length - 1)
        (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st v)) := by
  classical
  have hne : T ≠ [] := List.ne_nil_of_length_pos hS.length_pos
  have hv_cfg : v < (lcstCfg state.st T).N := by simp [lcstCfg, hne, streeLCSTCfg, hv]
  have hdl := h.lct_inv.dashed_spec v hv_cfg
  simp only [lcstCfg, hne, ↓reduceIte, streeLCSTCfg, hp] at hdl
  obtain ⟨jv, _, hjv⟩ := nodeLastPos_nodeStr_isSome h.st_inv hne hv
  rw [hjv] at hdl
  simp only [Option.getD_some, reduceCtorEq, or_false, decide_eq_true_eq] at hdl
  constructor
  · intro j
    rw [hdl]
    by_cases hsol : lcstIsSolid T (T.length - 1)
        (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st v)
    · simp [hsol]
    · simp only [hsol, ↓reduceIte, Option.some.injEq, not_false_eq_true, true_and, hjv]
  · rw [hdl]
    by_cases hsol : lcstIsSolid T (T.length - 1)
        (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st v)
    · simp [hsol]
    · simp [hsol]

/-- Conversion from `Real.logb 2 (m : ℝ)` to `(Nat.log 2 m + 1 : ℝ)`. -/
theorem logb_two_le_natLog_add_one {m : ℕ} (hm : 0 < m) :
    Real.logb 2 (m : ℝ) ≤ (Nat.log 2 m + 1 : ℝ) := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast hlt.le
  calc Real.logb 2 (m : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 m + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) hle
    _ = (Nat.log 2 m + 1 : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_cast

theorem logb_two_double_le {n : ℕ} :
    Real.logb 2 (2 * (n + 1) + 2 : ℝ) ≤ (Nat.log 2 (n + 2) + 2 : ℝ) := by
  have h1 : (2 * (n + 1) + 2 : ℝ) = 2 * ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have h2 := logb_two_le_natLog_add_one (m := n + 2) (by omega)
  linarith

omit [LinearOrder α] in
/-- Helper: `prefixOf (T ++ [c]) T.length = T ++ [c]` and `prefixOf (T ++ [c]) (T.length - 1) = T`
for nonempty `T`. -/
theorem prefixOf_append_eq {T : List α} (c : α) (hne : T ≠ []) :
    prefixOf (T ++ [c]) T.length = T ++ [c] ∧
    prefixOf (T ++ [c]) (T.length - 1) = T := by
  have hpos : 0 < T.length := List.length_pos_of_ne_nil hne
  constructor
  · simp only [prefixOf]; exact List.take_of_length_le (by simp)
  · simp only [prefixOf]
    rw [show T.length - 1 + 1 = T.length by omega, List.take_append_of_le_length le_rfl,
      List.take_length]

/-- In a split step, `nodeLastPos T (nodeStr st' u) = nodeLastPos T (nodeStr st y)` because `u`
is an implicit locus on edge `(x, y)` of `STree(T)`. -/
theorem nodeLastPos_split_eq_lower {st st' : OnlineSTree α} {T : List α} {c : α}
    (hST : OnlineSTree.Inv st T) (hST' : OnlineSTree.Inv st' (T ++ [c]))
    (hS' : HasLeadingSentinel (T ++ [c])) (hne : T ≠ [])
    {x y u : ℕ} (hsz : st.nodes.size ≤ st'.nodes.size)
    (hx : x < st.nodes.size) (hy : y < st.nodes.size) (hu : u < st'.nodes.size)
    (hpar_y_old : (OnlineSTree.getNode st.nodes y).parent = some x)
    (hpar_y_new : (OnlineSTree.getNode st'.nodes y).parent = some u)
    (hpar_u_new : (OnlineSTree.getNode st'.nodes u).parent = some x)
    (hstr_x : OnlineSTree.nodeStr st' x = OnlineSTree.nodeStr st x)
    (hstr_y : OnlineSTree.nodeStr st' y = OnlineSTree.nodeStr st y) :
    nodeLastPos T (OnlineSTree.nodeStr st' u) = nodeLastPos T (OnlineSTree.nodeStr st y) := by
  have hS := hasLeadingSentinel_of_append hne hS'
  have hedge_xy : IsSTreeEdge T (OnlineSTree.nodeStr st x) (OnlineSTree.nodeStr st y) :=
    (hST.parent_iff_isSTreeEdge hS hx hy).mp hpar_y_old
  have hedge_xu : IsSTreeEdge (T ++ [c]) (OnlineSTree.nodeStr st x)
      (OnlineSTree.nodeStr st' u) := by
    rw [← hstr_x]; exact (hST'.parent_iff_isSTreeEdge hS' (by omega) hu).mp hpar_u_new
  have hedge_uy : IsSTreeEdge (T ++ [c]) (OnlineSTree.nodeStr st' u)
      (OnlineSTree.nodeStr st y) := by
    rw [← hstr_y]; exact (hST'.parent_iff_isSTreeEdge hS' hu (by omega)).mp hpar_y_new
  exact nodeLastPos_eq_of_on_edge hS hedge_xy hedge_xu.isPrefix hedge_uy.isPrefix hedge_xu.len_lt

end SpecificationAndHelpers

section BaseAndAttachSteps

variable {α : Type*} [LinearOrder α]

/-- Base step (`T = []`, inserting leading sentinel `c`): `LCSTState.step` preserves `LCSTInv`
with `O(1)` LCT work and `ΔΦ_LCT ≤ 2`. -/
theorem lcst_step_spec_base {state : LCSTState α} (h : LCSTInv state []) (c : α) :
    let stRes := OnlineSTree.step state.st c
    let res := LCSTState.step state c
    let state' := res.ret.1
    LCSTInv state' [c] ∧
    res.ret.2 = [] ∧
    res.time = stRes.time + 1 ∧
    (heavyDashedCount (lcstCfg state'.st [c]) : ℝ) ≤
      (heavyDashedCount (lcstCfg state.st []) : ℝ) ∧
    lcstPotential state' [c] - lcstPotential state [] ≤ 2 := by
  have hST_step := OnlineSTree.stepAux_spec h.st_inv c
  obtain ⟨hST', hMet⟩ := hST_step
  have hST'_inv : OnlineSTree.Inv (OnlineSTree.step state.st c).ret.1 [c] := by
    simpa [OnlineSTree.step_ret] using hST'
  have htxt0 : state.st.text.size = 0 := by
    have := congrArg List.length h.st_inv.text_eq; simpa using this
  have hres_ret : (LCSTState.step state c).ret =
      ({ st := (OnlineSTree.step state.st c).ret.1,
         lct := LCTState.attachLeafExposed state.lct 0 0 }, []) := by
    unfold LCSTState.step
    simp [htxt0]
  have hres_time : (LCSTState.step state c).time = (OnlineSTree.step state.st c).time + 1 := by
    unfold LCSTState.step
    simp [htxt0, TimeM.time_bind]
  set st' := (OnlineSTree.step state.st c).ret.1
  set lct' := LCTState.attachLeafExposed state.lct 0 0
  have hlct0 : LCTInv emptyCfg state.lct := by simpa [lcstCfg] using h.lct_inv
  have h0_rt : 0 ∈ auxRoots state.lct := by
    obtain ⟨r, hr, _⟩ := hlct0.cover 0 (by simp [emptyCfg_N])
    have hr0 : r = 0 := by
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      rw [hlct0.nodes_size] at h1; simp [emptyCfg_N] at h1; omega
    rwa [← hr0]
  have h0_pp : (getLCT state.lct.nodes 0).pathParent = none := by
    have h1 := (hlct0.aux_root_spec 0 h0_rt).2.2.1
    rw [h1]; rfl
  have h0_right : (getLCT state.lct.nodes 0).right = none := by
    cases hro : (getLCT state.lct.nodes 0).right with
    | none => rfl
    | some rv =>
      exfalso
      obtain ⟨hrep, hP, _, _⟩ := hlct0.aux_root_spec 0 h0_rt
      cases ht : toAuxTree state.lct.nodes emptyCfg.N (some 0) with
      | nil => have := hrep.rootKey_eq; rw [ht] at this; simp [rootKey] at this
      | node a l r =>
        rw [ht] at hrep
        rcases hrep with ⟨rfl, _, _, _, hr_rep, _, _⟩
        rw [hro] at hr_rep
        have hrv_lt : rv < emptyCfg.N := hr_rep.mem_lt (hr_rep.mem_of_root rfl)
        have hrv0 : rv = 0 := by simp [emptyCfg_N] at hrv_lt; omega
        have hnd := hP.nodup hlct0.wf
        rw [ht] at hnd
        have h0_nr := (nodup_inOrder_node hnd).2.2.2.1
        exact h0_nr (hrv0 ▸ hr_rep.mem_of_root rfl)
  have hatt := LCTState.attachLeafExposed_spec hlct0 h0_rt h0_pp h0_right (leafIdx := 0)
  dsimp only at hatt
  obtain ⟨hInv_att, _, _, hhl_att, hpot_att⟩ := hatt
  have hst0_sz : state.st.nodes.size = 1 := by
    have h1 := h.st_inv.nodes_size_le
    have h2 := h.st_inv.root_pos
    simp at h1; omega
  have hev := hMet.ev_leaf
  have hst'_props : st'.nodes.size = 2 ∧ (OnlineSTree.getNode st'.nodes 0).parent = none ∧
      (OnlineSTree.getNode st'.nodes 1).parent = some 0 := by
    have hst'_eq : st' = (OnlineSTree.stepAux state.st c).ret.1 := rfl
    cases hEv : (OnlineSTree.stepAux state.st c).ret.2.1 with
    | attach u lf =>
      rw [hEv] at hev
      obtain ⟨hlf, hu_lt, hsz, hpar, _, _, _⟩ := hev
      have hu0 : u = 0 := by omega
      have hlf1 : lf = 1 := by omega
      subst hu0; subst hlf1
      exact ⟨by rw [hst'_eq, hsz, hst0_sz], hST'_inv.root_parent, by rw [hst'_eq]; exact hpar⟩
    | split x y u lf =>
      rw [hEv] at hev
      obtain ⟨_, _, _, _, hy_lt, hpar_y, _, _, _, _, _, _, _⟩ := hev
      have hy0 : y = 0 := by omega
      subst hy0; rw [h.st_inv.root_parent] at hpar_y; simp at hpar_y
  have hcfg_eq : (attachLeafCfg emptyCfg 0 0).N = (lcstCfg st' [c]).N ∧
      (attachLeafCfg emptyCfg 0 0).parent = (lcstCfg st' [c]).parent ∧
      (∀ w < (attachLeafCfg emptyCfg 0 0).N,
        (attachLeafCfg emptyCfg 0 0).isSolid w = (lcstCfg st' [c]).isSolid w) ∧
      (∀ w < (attachLeafCfg emptyCfg 0 0).N,
        (attachLeafCfg emptyCfg 0 0).leafLbl w = (lcstCfg st' [c]).leafLbl w) := by
    classical
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [attachLeafCfg_N, emptyCfg_N, lcstCfg, streeLCSTCfg_N, hst'_props.1]
    · funext w
      by_cases hw0 : w = 0
      · subst w
        simp [attachLeafCfg_parent, emptyCfg_N, emptyCfg_parent, lcstCfg, streeLCSTCfg_parent,
          hst'_props.2.1]
      · by_cases hw1 : w = 1
        · subst w
          simp [attachLeafCfg_parent, emptyCfg_N, lcstCfg, streeLCSTCfg_parent, hst'_props.2.2]
        · simp [attachLeafCfg_parent, emptyCfg_N, emptyCfg_parent, lcstCfg, streeLCSTCfg_parent,
            hw1, OnlineSTree.getNode_of_not_lt (show ¬ w < st'.nodes.size by omega)]
    · intro w hw
      have hw2 : w < 2 := by simpa [attachLeafCfg_N, emptyCfg_N] using hw
      by_cases hw0 : w = 0
      · subst w
        simp [attachLeafCfg_isSolid, emptyCfg_N, emptyCfg_isSolid, lcstCfg,
          streeLCSTCfg_isSolid_none hst'_props.2.1]
      · have hw1 : w = 1 := by omega
        subst w
        simp [attachLeafCfg_isSolid, emptyCfg_N, lcstCfg,
          streeLCSTCfg_isSolid_some hst'_props.2.2, lcstIsSolid_zero]
    · intro w hw
      have hw2 : w < 2 := by simpa [attachLeafCfg_N, emptyCfg_N] using hw
      obtain ⟨j, hj_lt, hj_eq⟩ :=
        nodeLastPos_nodeStr_isSome hST'_inv (by simp) (by omega : w < st'.nodes.size)
      have hj0 : j = 0 := by simp at hj_lt; omega
      subst j
      by_cases hw0 : w = 0
      · subst w
        simp [attachLeafCfg_leafLbl, emptyCfg_N, lcstCfg, streeLCSTCfg_leafLbl, TreeAnc.refl,
          hj_eq]
      · have hw1 : w = 1 := by omega
        subst w
        simp [attachLeafCfg_leafLbl, emptyCfg_N, lcstCfg, streeLCSTCfg_leafLbl, hj_eq]
  have hInv_lct' : LCTInv (lcstCfg st' [c]) lct' :=
    hInv_att.congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1 hcfg_eq.2.2.2
  have hhl_eq : heavyDashedCount (lcstCfg st' [c]) =
      heavyDashedCount (attachLeafCfg emptyCfg 0 0) :=
    (heavyDashedCount_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
  have hpot_eq : splayPotential (lcstCfg st' [c]) lct' =
      splayPotential (attachLeafCfg emptyCfg 0 0) lct' :=
    (splayPotential_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
  have hlog2 : Real.logb 2 ((emptyCfg.N : ℝ) + 1) = 1 := by
    simp only [emptyCfg_N, Nat.cast_one]
    norm_num
  refine ⟨?_, ?_, hres_time, ?_, ?_⟩
  · rw [hres_ret]; exact ⟨hST'_inv, hInv_lct'⟩
  · rw [hres_ret]
  · rw [hres_ret]
    change (heavyDashedCount (lcstCfg st' [c]) : ℝ) ≤ (heavyDashedCount (lcstCfg state.st []) : ℝ)
    simp only [lcstCfg, ↓reduceIte, List.cons_ne_self] at hhl_eq ⊢
    rw [hhl_eq]; exact hhl_att
  · rw [hres_ret]
    change lcstPotential ⟨st', lct'⟩ [c] - lcstPotential state [] ≤ 2
    unfold lcstPotential
    have hpot_old : splayPotential (lcstCfg state.st []) state.lct =
        splayPotential emptyCfg state.lct := by simp [lcstCfg]
    have hhl_old : heavyDashedCount (lcstCfg state.st []) = heavyDashedCount emptyCfg := by
      simp [lcstCfg]
    rw [hpot_eq, hhl_eq, hpot_old, hhl_old]
    linarith [hpot_att, hhl_att, hlog2]

/-- Single-step specification for `LCSTState.step` when `T ≠ []` and `ev = .attach u leaf`. -/
theorem lcst_step_spec_attach {state : LCSTState α} {T : List α} {c : α}
    (h : LCSTInv state T) (hne : T ≠ []) (hS' : HasLeadingSentinel (T ++ [c]))
    {u leaf : ℕ} (hev_eq : (OnlineSTree.stepAux state.st c).ret.2.1 = .attach u leaf) :
    let stRes := OnlineSTree.step state.st c
    let res := LCSTState.step state c
    let state' := res.ret.1
    let tuples := res.ret.2
    let N := state.st.nodes.size
    LCSTInv state' (T ++ [c]) ∧
    RepresentsDi (T ++ [c]) T.length (OnlineSTree.nodeStr state'.st) tuples ∧
    (tuples.map DiTuple.node).Nodup ∧
    ((tuples.length : ℝ) +
      ((heavyDashedCount (lcstCfg state'.st (T ++ [c])) : ℝ) -
        (heavyDashedCount (lcstCfg state.st T) : ℝ)) ≤
      2 * Real.logb 2 (N + 2 : ℝ) + 4) ∧
    (((res.time : ℝ) - (stRes.time : ℝ)) +
      (lcstPotential state' (T ++ [c]) - lcstPotential state T) ≤
      38 * Real.logb 2 (N + 2 : ℝ) + 28) := by
  classical
  have hS := hasLeadingSentinel_of_append hne hS'
  have hTpos : 0 < T.length := List.length_pos_of_ne_nil hne
  have hiT : T.length < (T ++ [c]).length := by simp
  have hne' : T ++ [c] ≠ [] := by simp
  have hn : state.st.text.size = T.length := by rw [← h.st_inv.text_eq]; rfl
  obtain ⟨hST', hMet⟩ := OnlineSTree.stepAux_spec h.st_inv c
  have hev_spec := OnlineSTree.stepAux_event_spec h.st_inv c hS' hTpos
  dsimp only at hST' hMet hev_spec
  generalize haux_eq : OnlineSTree.stepAux state.st c = auxRes at hST' hMet hev_spec hev_eq
  generalize hst'_eq : auxRes.ret.1 = st' at hST' hMet hev_spec
  have hev := hMet.ev_leaf
  rw [hev_eq] at hev hev_spec
  dsimp only at hev hev_spec
  obtain ⟨hlf_eq, hu_lt, hsz', hpar_lf, hleaf_get, hins_get, hold⟩ := hev
  obtain ⟨_, _, _, _, hstr_lf, hstr_u⟩ := hev_spec
  set cfg := streeLCSTCfg state.st T
  set cfg' := streeLCSTCfg st' (T ++ [c])
  have hLCT : LCTInv cfg state.lct := by simpa [lcstCfg, hne, cfg] using h.lct_inv
  have hexp := LCTState.expose_spec hLCT (v := u) (by simpa [cfg, streeLCSTCfg] using hu_lt)
  generalize hexp_eq : LCTState.expose state.lct u = expRes at hexp
  rcases hexp_ret : expRes.ret with ⟨lct1, j_u, above, det⟩
  simp only [hexp_ret] at hexp
  obtain ⟨hInv1, hj_u_eq, hu_rt1, hu_pp1, hu_right1, hu_min1, hu_lbl1,
    habove_mem, habove_nd, _, hcnt_exp, htime_exp⟩ := hexp
  set lct2 := LCTState.attachLeafExposed lct1 u T.length
  have hatt := LCTState.attachLeafExposed_spec hInv1 hu_rt1 hu_pp1 hu_right1 (leafIdx := T.length)
  dsimp only at hatt
  obtain ⟨hInv2, _, _, hhl_att, hpot_att⟩ := hatt
  set cfg2 := attachLeafCfg (exposeCfg cfg u) u T.length
  have hpre_eq := prefixOf_append_eq c hne
  have hpref_iff : ∀ w < state.st.nodes.size,
      OnlineSTree.nodeStr st' w <+: leafStr (T ++ [c]) T.length ↔ TreeAnc cfg.parent w u := by
    intro w hw
    rw [treeAnc_streeLCSTCfg_iff_prefix h.st_inv hw hu_lt, ← (hold w hw).2, ← (hold u hu_lt).2]
    have hedge_ul : IsSTreeEdge (T ++ [c]) (OnlineSTree.nodeStr st' u)
        (leafStr (T ++ [c]) T.length) := by
      rw [← hstr_lf]; exact (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_lf
    constructor
    · intro hwl
      have hw_exp := hST'.nodeStr_explicit hS' (by omega : w < st'.nodes.size)
      have hcmp : OnlineSTree.nodeStr st' w <+: OnlineSTree.nodeStr st' u ∨
          OnlineSTree.nodeStr st' u <+: OnlineSTree.nodeStr st' w := by
        have h1 := List.prefix_iff_eq_take.mp hwl
        have h2 := List.prefix_iff_eq_take.mp hedge_ul.isPrefix
        rcases le_total (OnlineSTree.nodeStr st' w).length (OnlineSTree.nodeStr st' u).length with
          hle | hle
        · left; rw [h1, h2]
          have : (leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' w).length =
              ((leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' u).length).take
                (OnlineSTree.nodeStr st' w).length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [this]; exact List.take_prefix _ _
        · right; rw [h1, h2]
          have : (leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' u).length =
              ((leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' w).length).take
                (OnlineSTree.nodeStr st' u).length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [this]; exact List.take_prefix _ _
      rcases hcmp with hwu | huw
      · exact hwu
      · rcases hedge_ul.minimal _ hw_exp huw hwl with hEq | hEq
        · exact hEq ▸ List.prefix_refl _
        · exfalso
          have := hST'.nodeStr_inj (by omega : w < st'.nodes.size)
            (by omega : leaf < st'.nodes.size) (hEq.trans hstr_lf.symm)
          omega
    · intro hwu; exact hwu.trans hedge_ul.isPrefix
  have hcfg_eq : cfg2.N = cfg'.N ∧ cfg2.parent = cfg'.parent ∧
      (∀ w < cfg2.N, cfg2.isSolid w = cfg'.isSolid w) ∧
      (∀ w < cfg2.N, cfg2.leafLbl w = cfg'.leafLbl w) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cfg2, attachLeafCfg_N, exposeCfg_N, cfg, cfg', streeLCSTCfg_N, hsz']
    · funext w
      by_cases hwl : w = state.st.nodes.size
      · subst w
        simp [cfg2, attachLeafCfg_parent, exposeCfg_N, cfg, cfg',
          streeLCSTCfg_N, streeLCSTCfg_parent, ← hlf_eq, hpar_lf]
      · by_cases hw : w < state.st.nodes.size
        · simp [cfg2, attachLeafCfg_parent, exposeCfg_N, exposeCfg_parent, cfg, cfg',
            streeLCSTCfg_N, streeLCSTCfg_parent, hwl, (hold w hw).1]
        · have hge1 : ¬ w < state.st.nodes.size := hw
          have hge2 : ¬ w < st'.nodes.size := by omega
          simp [cfg2, attachLeafCfg_parent, exposeCfg_N, exposeCfg_parent, cfg, cfg',
            streeLCSTCfg_N, streeLCSTCfg_parent, hwl,
            OnlineSTree.getNode_of_not_lt hge1, OnlineSTree.getNode_of_not_lt hge2]
    · intro w hw
      have hw_lt' : w < st'.nodes.size := by
        simpa [cfg2, attachLeafCfg_N, exposeCfg_N, cfg, streeLCSTCfg_N, hsz'] using hw
      have hlen' : (T ++ [c]).length - 1 = (T.length - 1) + 1 := by simp; omega
      have hlen_eq : (T.length - 1) + 1 = T.length := by omega
      by_cases hwl : w = state.st.nodes.size
      · subst w
        simp only [cfg2, attachLeafCfg_isSolid, exposeCfg_N, cfg, cfg', streeLCSTCfg_N,
          ↓reduceIte, streeLCSTCfg_isSolid_some (hlf_eq ▸ hpar_lf), hlen']
        rw [lcstIsSolid_succ_iff, hlen_eq, ← hlf_eq, hstr_lf]
        simp
      · have hw_old : w < state.st.nodes.size := by omega
        by_cases hw0 : w = 0
        · subst w
          simp [cfg2, attachLeafCfg_isSolid, exposeCfg_N, exposeCfg_isSolid, cfg, cfg',
            streeLCSTCfg_N, hwl, streeLCSTCfg_isSolid_none hST'.root_parent]
        · obtain ⟨p, hp⟩ : ∃ p, (OnlineSTree.getNode state.st.nodes w).parent = some p := by
            cases hpar : (OnlineSTree.getNode state.st.nodes w).parent with
            | none => exact absurd ((h.st_inv.parent_wf w hw_old).1.mpr hpar) hw0
            | some p => exact ⟨p, rfl⟩
          have hp_lt : p < state.st.nodes.size := ((h.st_inv.parent_wf w hw_old).2 p hp).1
          have hp' : (OnlineSTree.getNode st'.nodes w).parent = some p := by
            rw [(hold w hw_old).1, hp]
          simp only [cfg2, attachLeafCfg_isSolid, exposeCfg_N, exposeCfg_isSolid, cfg, cfg',
            streeLCSTCfg_N, hwl, hw0, ↓reduceIte, streeLCSTCfg_isSolid_some hp,
            streeLCSTCfg_isSolid_some hp', hlen']
          change (if TreeAnc cfg.parent w u then true
            else if ∃ q, (OnlineSTree.getNode state.st.nodes w).parent = some q ∧
                TreeAnc cfg.parent q u then false
            else decide (lcstIsSolid T (T.length - 1)
              (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st w))) =
            decide (lcstIsSolid (T ++ [c]) ((T.length - 1) + 1)
              (OnlineSTree.nodeStr st' p) (OnlineSTree.nodeStr st' w))
          rw [hp, lcstIsSolid_succ_iff, hlen_eq]
          by_cases hwu : TreeAnc cfg.parent w u
          · have hpref_w := (hpref_iff w hw_old).mpr hwu
            simp [hwu, hpref_w]
          · have hnpref_w : ¬ (OnlineSTree.nodeStr st' w <+: leafStr (T ++ [c]) T.length) := by
              rwa [hpref_iff w hw_old]
            by_cases hpu : TreeAnc cfg.parent p u
            · have hpref_p := (hpref_iff p hp_lt).mpr hpu
              simp [hwu, hpu, hnpref_w, hpref_p]
            · have hnpref_p : ¬ (OnlineSTree.nodeStr st' p <+: leafStr (T ++ [c]) T.length) := by
                rwa [hpref_iff p hp_lt]
              have hsol_eq : lcstIsSolid (T ++ [c]) (T.length - 1)
                  (OnlineSTree.nodeStr st' p) (OnlineSTree.nodeStr st' w) ↔
                  lcstIsSolid T (T.length - 1)
                    (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st w) := by
                rw [(hold p hp_lt).2, (hold w hw_old).2]
                exact lcstIsSolid_append (T.length - 1) (by omega) _ _
              simp [hwu, hpu, hnpref_w, hnpref_p, hsol_eq]
    · intro w hw
      have hw_lt' : w < st'.nodes.size := by
        simpa [cfg2, attachLeafCfg_N, exposeCfg_N, cfg, streeLCSTCfg_N, hsz'] using hw
      have hi_eq : (T.length - 1) + 1 = T.length := by omega
      by_cases hwl : w = state.st.nodes.size
      · subst w
        have hlp := nodeLastPos_step_of_prefix (T := T ++ [c]) (v := OnlineSTree.nodeStr st' leaf)
          (i := T.length - 1) (by omega) (by rw [hi_eq, hstr_lf])
        rw [hi_eq, hpre_eq.1] at hlp
        simp [cfg2, attachLeafCfg_leafLbl, exposeCfg_N, cfg, cfg', streeLCSTCfg_N,
          streeLCSTCfg_leafLbl, ← hlf_eq, hlp]
      · have hw_old : w < state.st.nodes.size := by omega
        have hN : (exposeCfg cfg u).N = state.st.nodes.size := rfl
        simp only [cfg2, attachLeafCfg_leafLbl, exposeCfg_parent, exposeCfg_leafLbl, hN, hwl,
          false_or]
        by_cases hwu : TreeAnc cfg.parent w u
        · have hpref_w := (hpref_iff w hw_old).mpr hwu
          have hlp := nodeLastPos_step_of_prefix (T := T ++ [c]) (v := OnlineSTree.nodeStr st' w)
            (i := T.length - 1) (by omega) (by rw [hi_eq]; exact hpref_w)
          rw [hi_eq, hpre_eq.1] at hlp
          simp [hwu, cfg', streeLCSTCfg_leafLbl, hlp]
        · have hnpref_w : ¬ (OnlineSTree.nodeStr st' w <+: leafStr (T ++ [c]) T.length) := by
            rwa [hpref_iff w hw_old]
          have hlp := nodeLastPos_step_of_not_prefix (T := T ++ [c])
            (v := OnlineSTree.nodeStr st' w) (i := T.length - 1) (by omega)
            (by rw [hi_eq]; exact hnpref_w)
          rw [hi_eq, hpre_eq.1, hpre_eq.2, (hold w hw_old).2] at hlp
          simp [hwu, cfg, cfg', streeLCSTCfg_leafLbl, (hold w hw_old).2, hlp]
  set tuples : List (DiTuple ℕ) :=
    ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_u⟩ ::
      above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
  have hst_step_ret : (OnlineSTree.step state.st c).ret = (st', .attach u leaf) := by
    rw [OnlineSTree.step_ret, haux_eq, hst'_eq, hev_eq]
  have hstep_res := LCSTState.step_of_attach (show state.st.text.size ≠ 0 by omega) hst_step_ret
  have hres_ret : (LCSTState.step state c).ret = (⟨st', lct2⟩, tuples) := by
    simpa only [hn, hexp_eq, hexp_ret] using hstep_res.1
  have hres_time : (LCSTState.step state c).time =
      (OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) := by
    simpa only [hexp_eq, hexp_ret] using hstep_res.2
  have hInv_lct' : LCTInv cfg' lct2 :=
    hInv2.congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1 hcfg_eq.2.2.2
  have hInv' : LCSTInv ⟨st', lct2⟩ (T ++ [c]) :=
    ⟨hST', by simpa [lcstCfg, hne', cfg'] using hInv_lct'⟩
  have hu_exp_T : IsExplicitNode T (insertionPointStr (T ++ [c]) T.length) := by
    rw [← hstr_u, (hold u hu_lt).2]; exact h.st_inv.nodeStr_explicit hS hu_lt
  have hpre_i_eq : prefixOf (T ++ [c]) T.length = T ++ [c] := hpre_eq.1
  have hpre_p_eq : prefixOf (T ++ [c]) (T.length - 1) = T := hpre_eq.2
  have hdi_u : IsInDi (T ++ [c]) T.length (OnlineSTree.nodeStr st' u)
      (OnlineSTree.nodeStr st' leaf) := by
    refine ⟨hTpos, ?_, ?_, ?_⟩
    · rw [hpre_i_eq]; exact (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_lf
    · rw [hstr_lf]
    · rw [hstr_lf, show T.length = (T.length - 1) + 1 by omega]
      exact lcstPreExposeIsSolid_leaf (T ++ [c]) (T.length - 1) _
  have hrep_Di : RepresentsDi (T ++ [c]) T.length (OnlineSTree.nodeStr st') tuples := by
    constructor
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht_map
      · obtain ⟨ju', _, hju'⟩ := nodeLastPos_nodeStr_isSome h.st_inv hne hu_lt
        have hj_eq' : j_u = ju' := by
          rw [hj_u_eq]; simp [cfg, streeLCSTCfg_leafLbl, hju']
        refine ⟨OnlineSTree.nodeStr st' leaf, hdi_u, ?_, ?_⟩
        · rw [OnlineSTree.length_nodeStr, hST'.length_longestWord (v := u) (by omega)]
        · rw [hpre_p_eq, (hold u hu_lt).2, hju', hj_eq']
      · obtain ⟨⟨p, j⟩, hpj_mem, rfl⟩ := List.mem_map.mp ht_map
        obtain ⟨ch, hch_lt, hch_par, hch_ns, hch_anc, rfl⟩ := (habove_mem p j).mp hpj_mem
        have hch_lt' : ch < state.st.nodes.size := by simpa [cfg, streeLCSTCfg_N] using hch_lt
        have hp_lt : p < state.st.nodes.size := ((h.st_inv.parent_wf ch hch_lt').2 p hch_par).1
        have hch_par' : (OnlineSTree.getNode st'.nodes ch).parent = some p := by
          rw [(hold ch hch_lt').1]; exact hch_par
        have hch_ne_lf : OnlineSTree.nodeStr st' ch ≠ leafStr (T ++ [c]) T.length := fun hEq => by
          have := hST'.nodeStr_inj (by omega : ch < st'.nodes.size)
            (by omega : leaf < st'.nodes.size) (hEq.trans hstr_lf.symm)
          omega
        have hnot_sol : ¬ lcstIsSolid T (T.length - 1)
            (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st ch) := by
          change (OnlineSTree.getNode state.st.nodes ch).parent = some p at hch_par
          simp only [cfg, streeLCSTCfg_isSolid_some hch_par, decide_eq_false_iff_not] at hch_ns
          exact hch_ns
        have hpre_ns : ¬ lcstPreExposeIsSolid (T ++ [c]) (T.length - 1)
            (OnlineSTree.nodeStr st' p) (OnlineSTree.nodeStr st' ch) := by
          have hi1 : (T.length - 1) + 1 = T.length := by omega
          rw [lcstPreExposeIsSolid_other_iff (by rwa [hi1])
            (Or.inl (by rwa [hi1, hpre_p_eq])) (Or.inl (by rwa [hi1, hpre_p_eq])),
            (hold p hp_lt).2, (hold ch hch_lt').2]
          rwa [lcstIsSolid_append (T.length - 1) (by omega)]
        obtain ⟨jp', _, hjp'⟩ := nodeLastPos_nodeStr_isSome h.st_inv hne hp_lt
        refine ⟨OnlineSTree.nodeStr st' ch,
          ⟨hTpos,
            by rw [hpre_i_eq]
               exact (hST'.parent_iff_isSTreeEdge hS' (by dsimp only; omega) (by omega)).mp
                 hch_par',
            (hpref_iff ch hch_lt').mpr hch_anc, hpre_ns⟩,
          ?_, ?_⟩
        · rw [OnlineSTree.length_nodeStr, hST'.length_longestWord (v := p) (by omega)]
        · rw [hpre_p_eq, (hold p hp_lt).2, hjp']; simp [cfg, streeLCSTCfg_leafLbl, hjp']
    · intro U V hDi
      obtain ⟨_, hedge, hV_pref, hpre_ns⟩ := hDi
      rw [hpre_i_eq] at hedge
      obtain ⟨p, hp_lt', hp_str⟩ := hST'.exists_node_of_explicit hS' hedge.src_explicit
      obtain ⟨ch, hch_lt', hch_str⟩ := hST'.exists_node_of_explicit hS' hedge.dst_explicit
      have hch_par' : (OnlineSTree.getNode st'.nodes ch).parent = some p :=
        (hST'.parent_iff_isSTreeEdge hS' hp_lt' hch_lt').mpr (by rw [hp_str, hch_str]; exact hedge)
      by_cases hchlf : ch = leaf
      · subst ch
        rw [hpar_lf] at hch_par'; cases Option.some.inj hch_par'
        exact ⟨⟨u, (OnlineSTree.getNode st'.nodes u).len, j_u⟩, List.mem_cons_self, hp_str⟩
      · have hch_old : ch < state.st.nodes.size := by omega
        have hch_par_old : (OnlineSTree.getNode state.st.nodes ch).parent = some p := by
          rwa [← (hold ch hch_old).1]
        have hp_old : p < state.st.nodes.size := ((h.st_inv.parent_wf ch hch_old).2 p hch_par_old).1
        have hch_anc : TreeAnc cfg.parent ch u := (hpref_iff ch hch_old).mp (hch_str ▸ hV_pref)
        have hch_ns : cfg.isSolid ch = false := by
          have hi1 : (T.length - 1) + 1 = T.length := by omega
          have hch_ne_lf : V ≠ leafStr (T ++ [c]) T.length := fun hEq => by
            have := hST'.nodeStr_inj hch_lt' (by omega : leaf < st'.nodes.size)
              (hch_str.trans (hEq.trans hstr_lf.symm))
            exact hchlf this
          rw [lcstPreExposeIsSolid_other_iff (by rwa [hi1])
            (Or.inl (by rwa [hi1, hpre_p_eq])) (Or.inl (by rwa [hi1, hpre_p_eq])),
            ← hp_str, ← hch_str, (hold p hp_old).2, (hold ch hch_old).2,
            lcstIsSolid_append (T.length - 1) (by omega)] at hpre_ns
          simp [cfg, streeLCSTCfg_isSolid_some hch_par_old, hpre_ns]
        have hpj_mem : (p, cfg.leafLbl p) ∈ above :=
          (habove_mem p (cfg.leafLbl p)).mpr ⟨ch, hch_old, hch_par_old, hch_ns, hch_anc, rfl⟩
        exact ⟨⟨p, (OnlineSTree.getNode st'.nodes p).len, cfg.leafLbl p⟩,
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(p, cfg.leafLbl p), hpj_mem, rfl⟩), hp_str⟩
  have hnd_tuples : (tuples.map DiTuple.node).Nodup := by
    have hmap : tuples.map DiTuple.node = u :: above.map Prod.fst := by
      simp [tuples, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_cons]
    refine ⟨?_, habove_nd⟩
    intro hu_in
    obtain ⟨⟨p, j⟩, hpj_mem, hp_eq⟩ := List.mem_map.mp hu_in
    dsimp only at hp_eq; subst hp_eq
    obtain ⟨ch, hch_lt, hch_par, _, hch_anc, _⟩ := (habove_mem p j).mp hpj_mem
    obtain ⟨d, hd⟩ := hLCT.wf.exists_depth
    have h1 := hch_anc.depth_le hLCT.wf hd (by simpa [cfg, streeLCSTCfg] using hu_lt)
    have h2 := hd ch hch_lt p hch_par
    omega
  have hhl_cf : heavyDashedCount cfg' = heavyDashedCount cfg2 :=
    (heavyDashedCount_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
  have hpot_cf : splayPotential cfg' lct2 = splayPotential cfg2 lct2 :=
    (splayPotential_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
  have hN_pos : 0 < (cfg.N : ℝ) := by exact_mod_cast hLCT.wf.root_pos
  have hlog_le1 : Real.logb 2 (cfg.N : ℝ) ≤ Real.logb 2 (cfg.N + 2 : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hN_pos (by linarith)
  have hlog_le2 : Real.logb 2 (cfg.N + 1 : ℝ) ≤ Real.logb 2 (cfg.N + 2 : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.logb 2 (cfg.N + 2 : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlen_tup : (tuples.length : ℝ) = (above.length : ℝ) + 1 := by simp [tuples]
  refine ⟨by rw [hres_ret]; exact hInv', by rw [hres_ret]; exact hrep_Di,
    by rw [hres_ret]; exact hnd_tuples, ?_, ?_⟩
  · rw [hres_ret]
    change (tuples.length : ℝ) +
      ((heavyDashedCount (lcstCfg st' (T ++ [c])) : ℝ) -
        (heavyDashedCount (lcstCfg state.st T) : ℝ)) ≤ _
    simp only [lcstCfg, hne, hne', ↓reduceIte]
    change (tuples.length : ℝ) + ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤ _
    rw [hhl_cf, hlen_tup]
    change _ ≤ 2 * Real.logb 2 (cfg.N + 2 : ℝ) + 4
    linarith [hcnt_exp, hhl_att, hlog_le1]
  · rw [hres_ret, hres_time]
    have hdiff : ((OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) : ℕ) -
        ((OnlineSTree.step state.st c).time : ℝ) =
        (expRes.time : ℝ) + (above.length : ℝ) + 2 := by push_cast; ring
    change (((OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) : ℕ) : ℝ) -
      ((OnlineSTree.step state.st c).time : ℝ) +
      (lcstPotential ⟨st', lct2⟩ (T ++ [c]) - lcstPotential state T) ≤ _
    rw [hdiff]
    unfold lcstPotential
    simp only [lcstCfg, hne, hne', ↓reduceIte]
    change (expRes.time : ℝ) + (above.length : ℝ) + 2 +
      ((2 * splayPotential cfg' lct2 + 6 * (heavyDashedCount cfg' : ℝ)) -
        (2 * splayPotential cfg state.lct + 6 * (heavyDashedCount cfg : ℝ))) ≤
      38 * Real.logb 2 (cfg.N + 2 : ℝ) + 28
    rw [hpot_cf, hhl_cf]
    have hpot_att' : splayPotential cfg2 lct2 - splayPotential (exposeCfg cfg u) lct1 ≤
        Real.logb 2 (cfg.N + 1 : ℝ) := hpot_att
    linarith [htime_exp, hcnt_exp, hpot_att', hhl_att, hlog_le1, hlog_le2, hlog_nn]

end BaseAndAttachSteps

end Papers.arxiv_2607_00612
