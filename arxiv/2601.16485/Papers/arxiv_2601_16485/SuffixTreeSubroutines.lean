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

public import Papers.arxiv_2601_16485.SuffixTreeReduction

/-!
# Suffix-Tree Lower Stepping Lemmas and Subroutine Specifications (Section 4.2)

This module provides non-unfolding stepping lemmas for `STLowerSpec α` together with exact
specifications and lower-call cost bounds for the four core Section 4.2 subroutines:

- `stDllInsertAfter_spec`: `O(1)` Euler-tour token insertion with `DLLRep` preservation.
- `stDllDelete_spec`: `O(1)` Euler-tour token deletion with `DLLRep` preservation.
- `stAttachLeaf_spec`: attaching a fresh suffix-tree leaf under an existing node (Cases A, B1, and
  the second phase of Case B2).
- `stSplitAndAttach_spec`: splitting edge `(parent w_top, w_top)` with `y' = some c :: x'` and
  attaching leaf `Y = some c :: X` under `y'` (Case B2).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section STStepping

variable {α : Type} [DecidableEq α]

/-- Composition lemma for `PFunctor.FreeM.bind` on `STLowerSpec α`. -/
theorem st_bind_spec {β γ : Type} (s : (STLowerSpec α).State)
    (p : (STLowerSpec α).Client β) (f : β → (STLowerSpec α).Client γ) :
    ((STLowerSpec α).ValidHistory s ((STLowerSpec α).clientHistory s (p.bind f)) ↔
      (STLowerSpec α).ValidHistory s ((STLowerSpec α).clientHistory s p) ∧
      (STLowerSpec α).ValidHistory ((STLowerSpec α).clientState s p)
        ((STLowerSpec α).clientHistory ((STLowerSpec α).clientState s p)
          (f ((STLowerSpec α).clientResult s p)))) ∧
    (STLowerSpec α).clientResult s (p.bind f) =
      (STLowerSpec α).clientResult ((STLowerSpec α).clientState s p)
        (f ((STLowerSpec α).clientResult s p)) ∧
    (STLowerSpec α).clientState s (p.bind f) =
      (STLowerSpec α).clientState ((STLowerSpec α).clientState s p)
        (f ((STLowerSpec α).clientResult s p)) ∧
    ∀ ch, (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s (p.bind f)) =
      (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s p) +
      (STLowerSpec α).totalCost ch ((STLowerSpec α).clientState s p)
        ((STLowerSpec α).clientHistory ((STLowerSpec α).clientState s p)
          (f ((STLowerSpec α).clientResult s p))) := by
  induction p generalizing s with
  | pure a =>
    refine ⟨⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩, rfl, rfl, fun ch ↦ ?_⟩
    change (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s (f a)) =
      0 + (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s (f a))
    omega
  | liftBind o k ih =>
    set p' := (STLowerSpec α).stepFn s o
    have hih := ih p'.2 p'.1
    refine ⟨(and_congr Iff.rfl hih.1).trans and_assoc.symm, hih.2.1, hih.2.2.1, fun ch ↦ ?_⟩
    change ch s o + (STLowerSpec α).totalCost ch p'.1
        ((STLowerSpec α).clientHistory p'.1 ((k p'.2).bind f)) =
      (ch s o + (STLowerSpec α).totalCost ch p'.1 ((STLowerSpec α).clientHistory p'.1 (k p'.2))) +
        (STLowerSpec α).totalCost ch ((STLowerSpec α).clientState p'.1 (k p'.2))
          ((STLowerSpec α).clientHistory ((STLowerSpec α).clientState p'.1 (k p'.2))
            (f ((STLowerSpec α).clientResult p'.1 (k p'.2))))
    rw [hih.2.2.2 ch, Nat.add_assoc]

/-- Stepping lemma for `ValidHistory` on a colored-predecessor call in `STLowerSpec α`. -/
theorem st_vh_cp {β : Type} {cp cp' : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : ColoredPredOp (EulerTok (List (Option α))) α}
    {r : (STLowerSpec α).Result (.inl (.inl (.inl o)))}
    (hs : coloredPredStepFn cp o = (cp', r))
    (k : (STLowerSpec α).Result (.inl (.inl (.inl o))) → (STLowerSpec α).Client β) :
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inl (.inl (.inl o))) k)) ↔
    coloredPredValid cp o ∧
      (STLowerSpec α).ValidHistory (((cp', lca), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp', lca), dict), tbl) (k r)) := by
  change coloredPredValid cp o ∧
    (STLowerSpec α).ValidHistory ((((coloredPredStepFn cp o).1, lca), dict), tbl)
      ((STLowerSpec α).clientHistory ((((coloredPredStepFn cp o).1, lca), dict), tbl)
        (k (coloredPredStepFn cp o).2)) ↔ _
  rw [hs]

/-- Stepping lemma for `clientState` on a colored-predecessor call in `STLowerSpec α`. -/
theorem st_st_cp {β : Type} {cp cp' : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : ColoredPredOp (EulerTok (List (Option α))) α}
    {r : (STLowerSpec α).Result (.inl (.inl (.inl o)))}
    (hs : coloredPredStepFn cp o = (cp', r))
    (k : (STLowerSpec α).Result (.inl (.inl (.inl o))) → (STLowerSpec α).Client β) :
    (STLowerSpec α).clientState (((cp, lca), dict), tbl)
      (.liftBind (.inl (.inl (.inl o))) k) =
      (STLowerSpec α).clientState (((cp', lca), dict), tbl) (k r) := by
  change (STLowerSpec α).clientState ((((coloredPredStepFn cp o).1, lca), dict), tbl)
    (k (coloredPredStepFn cp o).2) = _
  rw [hs]

/-- Stepping lemma for `totalCost` on a colored-predecessor call in `STLowerSpec α`. -/
theorem st_cost_cp {β : Type}
    (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    {cp cp' : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : ColoredPredOp (EulerTok (List (Option α))) α}
    {r : (STLowerSpec α).Result (.inl (.inl (.inl o)))}
    (hs : coloredPredStepFn cp o = (cp', r))
    (k : (STLowerSpec α).Result (.inl (.inl (.inl o))) → (STLowerSpec α).Client β) :
    (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inl (.inl (.inl o))) k)) =
    ch (((cp, lca), dict), tbl) (.inl (.inl (.inl o))) +
      (STLowerSpec α).totalCost ch (((cp', lca), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp', lca), dict), tbl) (k r)) := by
  change ch (((cp, lca), dict), tbl) (.inl (.inl (.inl o))) +
    (STLowerSpec α).totalCost ch ((((coloredPredStepFn cp o).1, lca), dict), tbl)
      ((STLowerSpec α).clientHistory ((((coloredPredStepFn cp o).1, lca), dict), tbl)
        (k (coloredPredStepFn cp o).2)) = _
  rw [hs]

/-- Stepping lemma for `ValidHistory` on a dynamic-LCA call in `STLowerSpec α`. -/
theorem st_vh_lca {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca lca' : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : DynamicLCAOp (List (Option α))}
    {r : (STLowerSpec α).Result (.inl (.inl (.inr o)))}
    (hs : dynamicLCAStepFn lca o = (lca', r))
    (k : (STLowerSpec α).Result (.inl (.inl (.inr o))) → (STLowerSpec α).Client β) :
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inl (.inl (.inr o))) k)) ↔
    dynamicLCAValid lca o ∧
      (STLowerSpec α).ValidHistory (((cp, lca'), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp, lca'), dict), tbl) (k r)) := by
  change dynamicLCAValid lca o ∧
    (STLowerSpec α).ValidHistory (((cp, (dynamicLCAStepFn lca o).1), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, (dynamicLCAStepFn lca o).1), dict), tbl)
        (k (dynamicLCAStepFn lca o).2)) ↔ _
  rw [hs]

/-- Stepping lemma for `clientState` on a dynamic-LCA call in `STLowerSpec α`. -/
theorem st_st_lca {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca lca' : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : DynamicLCAOp (List (Option α))}
    {r : (STLowerSpec α).Result (.inl (.inl (.inr o)))}
    (hs : dynamicLCAStepFn lca o = (lca', r))
    (k : (STLowerSpec α).Result (.inl (.inl (.inr o))) → (STLowerSpec α).Client β) :
    (STLowerSpec α).clientState (((cp, lca), dict), tbl)
      (.liftBind (.inl (.inl (.inr o))) k) =
      (STLowerSpec α).clientState (((cp, lca'), dict), tbl) (k r) := by
  change (STLowerSpec α).clientState (((cp, (dynamicLCAStepFn lca o).1), dict), tbl)
    (k (dynamicLCAStepFn lca o).2) = _
  rw [hs]

/-- Stepping lemma for `totalCost` on a dynamic-LCA call in `STLowerSpec α`. -/
theorem st_cost_lca {β : Type}
    (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca lca' : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : DynamicLCAOp (List (Option α))}
    {r : (STLowerSpec α).Result (.inl (.inl (.inr o)))}
    (hs : dynamicLCAStepFn lca o = (lca', r))
    (k : (STLowerSpec α).Result (.inl (.inl (.inr o))) → (STLowerSpec α).Client β) :
    (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inl (.inl (.inr o))) k)) =
    ch (((cp, lca), dict), tbl) (.inl (.inl (.inr o))) +
      (STLowerSpec α).totalCost ch (((cp, lca'), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp, lca'), dict), tbl) (k r)) := by
  change ch (((cp, lca), dict), tbl) (.inl (.inl (.inr o))) +
    (STLowerSpec α).totalCost ch (((cp, (dynamicLCAStepFn lca o).1), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, (dynamicLCAStepFn lca o).1), dict), tbl)
        (k (dynamicLCAStepFn lca o).2)) = _
  rw [hs]

/-- Stepping lemma for `ValidHistory` on a Weiner-dictionary call in `STLowerSpec α`. -/
theorem st_vh_dict {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict dict' : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : EdgeDictOp (List (Option α)) α}
    {r : (STLowerSpec α).Result (.inl (.inr o))}
    (hs : edgeDictStepFn dict o = (dict', r))
    (k : (STLowerSpec α).Result (.inl (.inr o)) → (STLowerSpec α).Client β) :
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inl (.inr o)) k)) ↔
    (STLowerSpec α).ValidHistory (((cp, lca), dict'), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict'), tbl) (k r)) := by
  change True ∧
    (STLowerSpec α).ValidHistory (((cp, lca), (edgeDictStepFn dict o).1), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), (edgeDictStepFn dict o).1), tbl)
        (k (edgeDictStepFn dict o).2)) ↔ _
  rw [hs]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Stepping lemma for `clientState` on a Weiner-dictionary call in `STLowerSpec α`. -/
theorem st_st_dict {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict dict' : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : EdgeDictOp (List (Option α)) α}
    {r : (STLowerSpec α).Result (.inl (.inr o))}
    (hs : edgeDictStepFn dict o = (dict', r))
    (k : (STLowerSpec α).Result (.inl (.inr o)) → (STLowerSpec α).Client β) :
    (STLowerSpec α).clientState (((cp, lca), dict), tbl) (.liftBind (.inl (.inr o)) k) =
      (STLowerSpec α).clientState (((cp, lca), dict'), tbl) (k r) := by
  change (STLowerSpec α).clientState (((cp, lca), (edgeDictStepFn dict o).1), tbl)
    (k (edgeDictStepFn dict o).2) = _
  rw [hs]

/-- Stepping lemma for `totalCost` on a Weiner-dictionary call in `STLowerSpec α`. -/
theorem st_cost_dict {β : Type}
    (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict dict' : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {o : EdgeDictOp (List (Option α)) α}
    {r : (STLowerSpec α).Result (.inl (.inr o))}
    (hs : edgeDictStepFn dict o = (dict', r))
    (k : (STLowerSpec α).Result (.inl (.inr o)) → (STLowerSpec α).Client β) :
    (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inl (.inr o)) k)) =
    ch (((cp, lca), dict), tbl) (.inl (.inr o)) +
      (STLowerSpec α).totalCost ch (((cp, lca), dict'), tbl)
        ((STLowerSpec α).clientHistory (((cp, lca), dict'), tbl) (k r)) := by
  change ch (((cp, lca), dict), tbl) (.inl (.inr o)) +
    (STLowerSpec α).totalCost ch (((cp, lca), (edgeDictStepFn dict o).1), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), (edgeDictStepFn dict o).1), tbl)
        (k (edgeDictStepFn dict o).2)) = _
  rw [hs]

/-- Stepping lemma for `ValidHistory` on a metadata-store `get` in `STLowerSpec α`. -/
theorem st_vh_get {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {k : STMetaKey α} {val : STMetaVal α}
    (hval : tbl k = val) (cont : STMetaVal α → (STLowerSpec α).Client β) :
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inr (.get k)) cont)) ↔
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) (cont val)) := by
  change True ∧ (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
    ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) (cont (tbl k))) ↔ _
  rw [hval]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Stepping lemma for `clientState` on a metadata-store `get` in `STLowerSpec α`. -/
theorem st_st_get {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {k : STMetaKey α} {val : STMetaVal α}
    (hval : tbl k = val) (cont : STMetaVal α → (STLowerSpec α).Client β) :
    (STLowerSpec α).clientState (((cp, lca), dict), tbl) (.liftBind (.inr (.get k)) cont) =
      (STLowerSpec α).clientState (((cp, lca), dict), tbl) (cont val) := by
  change (STLowerSpec α).clientState (((cp, lca), dict), tbl) (cont (tbl k)) = _; rw [hval]

/-- Stepping lemma for `totalCost` on a metadata-store `get` in `STLowerSpec α`. -/
theorem st_cost_get {β : Type}
    (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {k : STMetaKey α} {val : STMetaVal α}
    (hval : tbl k = val) (cont : STMetaVal α → (STLowerSpec α).Client β) :
    (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inr (.get k)) cont)) =
    ch (((cp, lca), dict), tbl) (.inr (.get k)) +
      (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) (cont val)) := by
  change ch (((cp, lca), dict), tbl) (.inr (.get k)) +
    (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) (cont (tbl k))) = _
  rw [hval]

/-- Stepping lemma for `ValidHistory` on a metadata-store `set` in `STLowerSpec α`. -/
theorem st_vh_set {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} (k : STMetaKey α) (v : STMetaVal α)
    (cont : Unit → (STLowerSpec α).Client β) :
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inr (.set k v)) cont)) ↔
    (STLowerSpec α).ValidHistory (((cp, lca), dict), Function.update tbl k v)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), Function.update tbl k v) (cont ())) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Stepping lemma for `clientState` on a metadata-store `set` in `STLowerSpec α`. -/
theorem st_st_set {β : Type} {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} (k : STMetaKey α) (v : STMetaVal α)
    (cont : Unit → (STLowerSpec α).Client β) :
    (STLowerSpec α).clientState (((cp, lca), dict), tbl) (.liftBind (.inr (.set k v)) cont) =
      (STLowerSpec α).clientState (((cp, lca), dict), Function.update tbl k v) (cont ()) := rfl

/-- Stepping lemma for `totalCost` on a metadata-store `set` in `STLowerSpec α`. -/
theorem st_cost_set {β : Type}
    (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} (k : STMetaKey α) (v : STMetaVal α)
    (cont : Unit → (STLowerSpec α).Client β) :
    (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl)
        (.liftBind (.inr (.set k v)) cont)) =
    ch (((cp, lca), dict), tbl) (.inr (.set k v)) +
      (STLowerSpec α).totalCost ch (((cp, lca), dict), Function.update tbl k v)
        ((STLowerSpec α).clientHistory (((cp, lca), dict), Function.update tbl k v) (cont ())) :=
  rfl

/-- `ValidHistory` for a single terminal store `set` call. -/
theorem st_vh_call_set (s : (STLowerSpec α).State) (k : STMetaKey α) (v : STMetaVal α) :
    (STLowerSpec α).ValidHistory s
      ((STLowerSpec α).clientHistory s ((STLowerSpec α).call (.inr (.set k v)))) :=
  ⟨trivial, trivial⟩

/-- `clientState` for a single terminal store `set` call. -/
theorem st_st_call_set {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} (k : STMetaKey α) (v : STMetaVal α) :
    (STLowerSpec α).clientState (((cp, lca), dict), tbl)
      ((STLowerSpec α).call (.inr (.set k v))) =
      (((cp, lca), dict), Function.update tbl k v) := rfl

/-- `clientState` for a pure terminal program. -/
theorem st_st_pure {β : Type} (s : (STLowerSpec α).State) (a : β) :
    (STLowerSpec α).clientState s (.pure a) = s := rfl

/-- `totalCost` for a single terminal store `set` call. -/
theorem st_cost_call_set
    (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ)
    (s : (STLowerSpec α).State) (k : STMetaKey α) (v : STMetaVal α) :
    (STLowerSpec α).totalCost ch s
      ((STLowerSpec α).clientHistory s ((STLowerSpec α).call (.inr (.set k v)))) =
    ch s (.inr (.set k v)) := by
  change ch s (.inr (.set k v)) + 0 = _; omega

end STStepping

section STSubroutineSpecs

variable {α : Type} [DecidableEq α]

/-- Exact specification of `stDllInsertAfter`: inserts `newTok` after `pTok` in `cp` and preserves
`DLLRep`, leaving `lca`, `dict`, `childCountKey`, and `nodesKey` unchanged (`1` cp + `≤ 5`
store). -/
theorem stDllInsertAfter_spec
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {pTok newTok : EulerTok (List (Option α))}
    (hp : pTok ∈ cp.elems) (hfresh : newTok ∉ cp.elems)
    (hD : DLLRep cp.elems (fun t ↦ stDecodeTok (tbl (.prevTokKey t)))
      (fun t ↦ stDecodeTok (tbl (.nextTokKey t)))) :
    let prog := stDllInsertAfter (α := α) pTok newTok
    let cp' := (coloredPredStepFn cp (.insertAfter (some pTok) newTok)).1
    let s' := (STLowerSpec α).clientState (((cp, lca), dict), tbl) prog
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) prog) ∧
    s'.1 = ((cp', lca), dict) ∧
    cp'.elems = insertAfterList (some pTok) newTok cp.elems ∧
    cp'.colors = cp.colors ∧
    DLLRep cp'.elems (fun t ↦ stDecodeTok (s'.2 (.prevTokKey t)))
      (fun t ↦ stDecodeTok (s'.2 (.nextTokKey t))) ∧
    (∀ u, s'.2 (.childCountKey u) = tbl (.childCountKey u)) ∧
    s'.2 .nodesKey = tbl .nodesKey ∧
    ∀ ch (cpCost : ℕ),
      (∀ st op, ch st (.inl (.inl (.inl op))) ≤ cpCost) →
      (∀ st op, ch st (.inr op) ≤ 1) →
      (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) prog) ≤ cpCost + 5 := by
  have hv : coloredPredValid cp (.insertAfter (some pTok) newTok) :=
    ⟨hfresh, fun _ h ↦ Option.some.inj h ▸ hp⟩
  have hstep : coloredPredStepFn cp (.insertAfter (some pTok) newTok) =
      ((coloredPredStepFn cp (.insertAfter (some pTok) newTok)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have hcp_elems : (coloredPredStepFn cp (.insertAfter (some pTok) newTok)).1.elems =
      insertAfterList (some pTok) newTok cp.elems := by
    simp [hfresh, hp]
  have hcp_cols :
      (coloredPredStepFn cp (.insertAfter (some pTok) newTok)).1.colors = cp.colors := by
    simp [hfresh, hp]
  have hdll_upd := dllRep_insertAfter cp.nodup hD hp hfresh
  cases hnxt : stDecodeTok (tbl (.nextTokKey pTok)) with
  | none =>
    refine ⟨?_, ?_, hcp_elems, hcp_cols, ?_, ?_, ?_, ?_⟩
    · rw [stDllInsertAfter_eq_liftBind, st_vh_cp hstep]; refine ⟨hv, ?_⟩
      rw [st_vh_get rfl, st_vh_set, st_vh_set, st_vh_set]; dsimp only; rw [hnxt]; trivial
    · rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt]; rfl
    · rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt]; dsimp only; rw [st_st_pure, hcp_elems]
      have hpeq : (fun t ↦ stDecodeTok ((Function.update (Function.update (Function.update tbl
          (.nextTokKey pTok) (.tok (some newTok))) (.prevTokKey newTok) (.tok (some pTok)))
          (.nextTokKey newTok) (.tok none)) (.prevTokKey t))) =
          Function.update (fun t ↦ stDecodeTok (tbl (.prevTokKey t))) newTok (some pTok) := by
        funext t
        by_cases ht : t = newTok
        · subst ht; simp
        · rw [Function.update_of_ne (by intro h; cases h),
            Function.update_of_ne (fun h ↦ ht (STMetaKey.prevTokKey.inj h)),
            Function.update_of_ne (by intro h; cases h), Function.update_of_ne ht]
      have hneq : (fun t ↦ stDecodeTok ((Function.update (Function.update (Function.update tbl
          (.nextTokKey pTok) (.tok (some newTok))) (.prevTokKey newTok) (.tok (some pTok)))
          (.nextTokKey newTok) (.tok none)) (.nextTokKey t))) =
          Function.update (Function.update (fun t ↦ stDecodeTok (tbl (.nextTokKey t)))
            pTok (some newTok)) newTok none := by
        funext t
        by_cases ht : t = newTok
        · subst ht; simp
        · by_cases htp : t = pTok
          · subst htp
            rw [Function.update_of_ne (fun h ↦ ht (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h), Function.update_self,
              Function.update_of_ne ht, Function.update_self]; rfl
          · rw [Function.update_of_ne (fun h ↦ ht (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ htp (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne ht, Function.update_of_ne htp]
      change DLLRep _ _ _
      rw [hpeq, hneq]
      simpa [hnxt] using hdll_upd
    · intro u
      rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt]; dsimp only
      change (Function.update _ _ _) _ = _
      rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h)]
    · rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt]; dsimp only
      change (Function.update _ _ _) _ = _
      rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h)]
    · intro ch cpCost hcpC hstC
      rw [stDllInsertAfter_eq_liftBind, st_cost_cp ch hstep, st_cost_get ch rfl, st_cost_set,
        st_cost_set, st_cost_set]
      dsimp only; rw [hnxt]
      have h0 : ∀ s,
          (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s (.pure ())) = 0 :=
        fun _ ↦ rfl
      rw [h0]
      refine le_trans ?_ (by omega : cpCost + (1 + (1 + (1 + (1 + 0)))) ≤ cpCost + 5)
      exact add_le_add (hcpC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _)
        (add_le_add (hstC _ _) (add_le_add (hstC _ _) le_rfl))))
  | some q =>
    refine ⟨?_, ?_, hcp_elems, hcp_cols, ?_, ?_, ?_, ?_⟩
    · rw [stDllInsertAfter_eq_liftBind, st_vh_cp hstep]; refine ⟨hv, ?_⟩
      rw [st_vh_get rfl, st_vh_set, st_vh_set, st_vh_set]; dsimp only; rw [hnxt]
      exact st_vh_call_set _ _ _
    · rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt, st_st_call_set]
    · rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt, st_st_call_set]
      rw [hcp_elems]
      have hqn : q ≠ newTok := by
        obtain ⟨idx, hidx, hpi⟩ := List.getElem_of_mem hp
        have h1 := hD.next_eq idx hidx
        rw [hpi, hnxt] at h1
        split_ifs at h1 with hlt
        have hq_eq := Option.some.inj h1.symm
        intro h; subst h; exact hfresh (hq_eq ▸ List.getElem_mem hlt)
      have hpeq : (fun t ↦ stDecodeTok ((Function.update (Function.update (Function.update
          (Function.update tbl (.nextTokKey pTok) (.tok (some newTok)))
          (.prevTokKey newTok) (.tok (some pTok))) (.nextTokKey newTok) (.tok (some q)))
          (.prevTokKey q) (.tok (some newTok))) (.prevTokKey t))) =
          Function.update (Function.update (fun t ↦ stDecodeTok (tbl (.prevTokKey t)))
            q (some newTok)) newTok (some pTok) := by
        funext t
        by_cases htq : t = q
        · subst htq
          rw [Function.update_self, Function.update_of_ne hqn, Function.update_self]; rfl
        · by_cases htn : t = newTok
          · subst htn
            rw [Function.update_of_ne (fun h ↦ htq (STMetaKey.prevTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h), Function.update_self,
              Function.update_self]; rfl
          · rw [Function.update_of_ne (fun h ↦ htq (STMetaKey.prevTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ htn (STMetaKey.prevTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne htn, Function.update_of_ne htq]
      have hneq : (fun t ↦ stDecodeTok ((Function.update (Function.update (Function.update
          (Function.update tbl (.nextTokKey pTok) (.tok (some newTok)))
          (.prevTokKey newTok) (.tok (some pTok))) (.nextTokKey newTok) (.tok (some q)))
          (.prevTokKey q) (.tok (some newTok))) (.nextTokKey t))) =
          Function.update (Function.update (fun t ↦ stDecodeTok (tbl (.nextTokKey t)))
            pTok (some newTok)) newTok (some q) := by
        funext t
        by_cases htn : t = newTok
        · subst htn
          rw [Function.update_of_ne (by intro h; cases h), Function.update_self,
            Function.update_self]; rfl
        · by_cases htp : t = pTok
          · subst htp
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ htn (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h), Function.update_self,
              Function.update_of_ne htn, Function.update_self]; rfl
          · rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ htn (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ htp (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne htn, Function.update_of_ne htp]
      change DLLRep _ _ _
      rw [hpeq, hneq]
      simpa [hnxt] using hdll_upd
    · intro u
      rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt, st_st_call_set]
      change (Function.update _ _ _) _ = _
      rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h)]
    · rw [stDllInsertAfter_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_set, st_st_set,
        st_st_set]
      dsimp only; rw [hnxt, st_st_call_set]
      change (Function.update _ _ _) _ = _
      rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h)]
    · intro ch cpCost hcpC hstC
      rw [stDllInsertAfter_eq_liftBind, st_cost_cp ch hstep, st_cost_get ch rfl, st_cost_set,
        st_cost_set, st_cost_set]
      dsimp only; rw [hnxt, st_cost_call_set]
      refine le_trans ?_ (by omega : cpCost + (1 + (1 + (1 + (1 + 1)))) ≤ cpCost + 5)
      exact add_le_add (hcpC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _)
        (add_le_add (hstC _ _) (add_le_add (hstC _ _) (hstC _ _)))))

/-- Exact specification of `stDllDelete`: erases `tok` from `cp` and preserves `DLLRep`, leaving
`lca`, `dict`, `childCountKey`, and `nodesKey` unchanged (`1` cp + `≤ 4` store). -/
theorem stDllDelete_spec
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {tok : EulerTok (List (Option α))}
    (htok : tok ∈ cp.elems)
    (hD : DLLRep cp.elems (fun t ↦ stDecodeTok (tbl (.prevTokKey t)))
      (fun t ↦ stDecodeTok (tbl (.nextTokKey t)))) :
    let prog := stDllDelete (α := α) tok
    let cp' := (coloredPredStepFn cp (.delete tok)).1
    let s' := (STLowerSpec α).clientState (((cp, lca), dict), tbl) prog
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) prog) ∧
    s'.1 = ((cp', lca), dict) ∧
    cp'.elems = cp.elems.erase tok ∧
    cp'.colors = Function.update cp.colors tok ∅ ∧
    DLLRep cp'.elems (fun t ↦ stDecodeTok (s'.2 (.prevTokKey t)))
      (fun t ↦ stDecodeTok (s'.2 (.nextTokKey t))) ∧
    (∀ u, s'.2 (.childCountKey u) = tbl (.childCountKey u)) ∧
    s'.2 .nodesKey = tbl .nodesKey ∧
    ∀ ch (cpCost : ℕ),
      (∀ st op, ch st (.inl (.inl (.inl op))) ≤ cpCost) →
      (∀ st op, ch st (.inr op) ≤ 1) →
      (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) prog) ≤ cpCost + 4 := by
  have hstep : coloredPredStepFn cp (.delete tok) =
      ((coloredPredStepFn cp (.delete tok)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have hbeq_erase : ∀ (L : List (EulerTok (List (Option α))))
      (t : EulerTok (List (Option α))),
      @List.erase _ instBEqOfDecidableEq L t = L.erase t := by
    intro L t
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨x1, x2⟩; rcases t with ⟨t1, t2⟩
      have hlb : x1.beq t1 = decide (x1 = t1) :=
        Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact beq_iff_eq (a := x1) (b := t1))
      simp [List.erase, ih, BEq.beq, hlb]
  have hcp_elems : (coloredPredStepFn cp (.delete tok)).1.elems = cp.elems.erase tok := by
    simp only [coloredPredStepFn_delete, hbeq_erase]
  have hcp_cols :
      (coloredPredStepFn cp (.delete tok)).1.colors = Function.update cp.colors tok ∅ := by
    rfl
  have hdll_upd := hbeq_erase cp.elems tok ▸ dllRep_erase cp.nodup hD htok
  cases hprv : stDecodeTok (tbl (.prevTokKey tok)) with
  | none =>
    cases hnxt : stDecodeTok (tbl (.nextTokKey tok)) with
    | none =>
      refine ⟨?_, ?_, hcp_elems, hcp_cols, ?_, ?_, ?_, ?_⟩
      · rw [stDllDelete_eq_liftBind, st_vh_cp hstep]; refine ⟨htok, ?_⟩
        rw [st_vh_get rfl, st_vh_get rfl]; dsimp only; rw [hprv, hnxt]; trivial
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]; rfl
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]; dsimp only
        rw [st_st_pure, hcp_elems]; simpa [hprv, hnxt] using hdll_upd
      · intro u
        rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]; rfl
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]; rfl
      · intro ch cpCost hcpC hstC
        rw [stDllDelete_eq_liftBind, st_cost_cp ch hstep, st_cost_get ch rfl, st_cost_get ch rfl]
        dsimp only; rw [hprv, hnxt]
        have h0 : ∀ s,
            (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s (.pure ())) = 0 :=
          fun _ ↦ rfl
        rw [h0]
        refine le_trans ?_ (by omega : cpCost + (1 + (1 + 0)) ≤ cpCost + 4)
        exact add_le_add (hcpC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _) le_rfl))
    | some q =>
      refine ⟨?_, ?_, hcp_elems, hcp_cols, ?_, ?_, ?_, ?_⟩
      · rw [stDllDelete_eq_liftBind, st_vh_cp hstep]; refine ⟨htok, ?_⟩
        rw [st_vh_get rfl, st_vh_get rfl]; dsimp only; rw [hprv, hnxt]
        rw [st_vh_set]; trivial
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set]; rfl
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set]; dsimp only; rw [st_st_pure, hcp_elems]
        have hpeq : (fun t ↦ stDecodeTok ((Function.update tbl (.prevTokKey q) (.tok none))
            (.prevTokKey t))) =
            Function.update (fun t ↦ stDecodeTok (tbl (.prevTokKey t))) q none := by
          funext t
          by_cases ht : t = q
          · subst ht; simp
          · rw [Function.update_of_ne (fun h ↦ ht (STMetaKey.prevTokKey.inj h)),
              Function.update_of_ne ht]
        have hneq : (fun t ↦ stDecodeTok ((Function.update tbl (.prevTokKey q) (.tok none))
            (.nextTokKey t))) = fun t ↦ stDecodeTok (tbl (.nextTokKey t)) := by
          funext t; rw [Function.update_of_ne (by intro h; cases h)]
        change DLLRep _ _ _
        rw [hpeq, hneq]; simpa [hprv, hnxt] using hdll_upd
      · intro u
        rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set]; dsimp only; change (Function.update _ _ _) _ = _
        rw [Function.update_of_ne (by intro h; cases h)]
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set]; dsimp only; change (Function.update _ _ _) _ = _
        rw [Function.update_of_ne (by intro h; cases h)]
      · intro ch cpCost hcpC hstC
        rw [stDllDelete_eq_liftBind, st_cost_cp ch hstep, st_cost_get ch rfl, st_cost_get ch rfl]
        dsimp only; rw [hprv, hnxt, st_cost_set]
        have h0 : ∀ s,
            (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s (.pure ())) = 0 :=
          fun _ ↦ rfl
        rw [h0]
        refine le_trans ?_ (by omega : cpCost + (1 + (1 + (1 + 0))) ≤ cpCost + 4)
        exact add_le_add (hcpC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _)
          (add_le_add (hstC _ _) le_rfl)))
  | some p =>
    cases hnxt : stDecodeTok (tbl (.nextTokKey tok)) with
    | none =>
      refine ⟨?_, ?_, hcp_elems, hcp_cols, ?_, ?_, ?_, ?_⟩
      · rw [stDllDelete_eq_liftBind, st_vh_cp hstep]; refine ⟨htok, ?_⟩
        rw [st_vh_get rfl, st_vh_get rfl]; dsimp only; rw [hprv, hnxt]
        exact st_vh_call_set _ _ _
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_call_set]
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_call_set, hcp_elems]
        have hpeq : (fun t ↦ stDecodeTok ((Function.update tbl (.nextTokKey p) (.tok none))
            (.prevTokKey t))) = fun t ↦ stDecodeTok (tbl (.prevTokKey t)) := by
          funext t; rw [Function.update_of_ne (by intro h; cases h)]
        have hneq : (fun t ↦ stDecodeTok ((Function.update tbl (.nextTokKey p) (.tok none))
            (.nextTokKey t))) =
            Function.update (fun t ↦ stDecodeTok (tbl (.nextTokKey t))) p none := by
          funext t
          by_cases ht : t = p
          · subst ht; simp
          · rw [Function.update_of_ne (fun h ↦ ht (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne ht]
        change DLLRep _ _ _
        rw [hpeq, hneq]; simpa [hprv, hnxt] using hdll_upd
      · intro u
        rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_call_set]
        change (Function.update _ _ _) _ = _; rw [Function.update_of_ne (by intro h; cases h)]
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_call_set]
        change (Function.update _ _ _) _ = _; rw [Function.update_of_ne (by intro h; cases h)]
      · intro ch cpCost hcpC hstC
        rw [stDllDelete_eq_liftBind, st_cost_cp ch hstep, st_cost_get ch rfl, st_cost_get ch rfl]
        dsimp only; rw [hprv, hnxt, st_cost_call_set]
        refine le_trans ?_ (by omega : cpCost + (1 + (1 + 1)) ≤ cpCost + 4)
        exact add_le_add (hcpC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _) (hstC _ _)))
    | some q =>
      refine ⟨?_, ?_, hcp_elems, hcp_cols, ?_, ?_, ?_, ?_⟩
      · rw [stDllDelete_eq_liftBind, st_vh_cp hstep]; refine ⟨htok, ?_⟩
        rw [st_vh_get rfl, st_vh_get rfl]; dsimp only; rw [hprv, hnxt]
        rw [st_vh_set]; exact st_vh_call_set _ _ _
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set, st_st_call_set]
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set, st_st_call_set, hcp_elems]
        have hpeq : (fun t ↦ stDecodeTok ((Function.update (Function.update tbl
            (.prevTokKey q) (.tok (some p))) (.nextTokKey p) (.tok (some q)))
            (.prevTokKey t))) =
            Function.update (fun t ↦ stDecodeTok (tbl (.prevTokKey t))) q (some p) := by
          funext t
          by_cases ht : t = q
          · subst ht; rw [Function.update_of_ne (by intro h; cases h), Function.update_self,
              Function.update_self]; rfl
          · rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (fun h ↦ ht (STMetaKey.prevTokKey.inj h)),
              Function.update_of_ne ht]
        have hneq : (fun t ↦ stDecodeTok ((Function.update (Function.update tbl
            (.prevTokKey q) (.tok (some p))) (.nextTokKey p) (.tok (some q)))
            (.nextTokKey t))) =
            Function.update (fun t ↦ stDecodeTok (tbl (.nextTokKey t))) p (some q) := by
          funext t
          by_cases ht : t = p
          · subst ht; rw [Function.update_self, Function.update_self]; rfl
          · rw [Function.update_of_ne (fun h ↦ ht (STMetaKey.nextTokKey.inj h)),
              Function.update_of_ne (by intro h; cases h), Function.update_of_ne ht]
        change DLLRep _ _ _
        rw [hpeq, hneq]; simpa [hprv, hnxt] using hdll_upd
      · intro u
        rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set, st_st_call_set]; change (Function.update _ _ _) _ = _
        rw [Function.update_of_ne (by intro h; cases h),
          Function.update_of_ne (by intro h; cases h)]
      · rw [stDllDelete_eq_liftBind, st_st_cp hstep, st_st_get rfl, st_st_get rfl]
        dsimp only; rw [hprv, hnxt]
        rw [st_st_set, st_st_call_set]; change (Function.update _ _ _) _ = _
        rw [Function.update_of_ne (by intro h; cases h),
          Function.update_of_ne (by intro h; cases h)]
      · intro ch cpCost hcpC hstC
        rw [stDllDelete_eq_liftBind, st_cost_cp ch hstep, st_cost_get ch rfl, st_cost_get ch rfl]
        dsimp only; rw [hprv, hnxt, st_cost_set, st_cost_call_set]
        refine le_trans ?_ (by omega : cpCost + (1 + (1 + (1 + 1))) ≤ cpCost + 4)
        exact add_le_add (hcpC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _)
          (add_le_add (hstC _ _) (hstC _ _))))

/-- Specification of `stAttachLeaf par Y X c` for attaching fresh leaf `Y = some c :: X` under
existing parent `par` (Cases A and B1, plus the second phase of Case B2). -/
theorem stAttachLeaf_spec {T' : Trie α}
    {cp : ColoredListState (EulerTok (List (Option α))) α}
    {lca : RootedTree (List (Option α))}
    {dict : List (Option α) → α → Option (List (Option α))}
    {tbl : STMetaKey α → STMetaVal α} {S : Finset (List (Option α))}
    {par Y X : List (Option α)} {c : α}
    (hpar_S : par ∈ S) (hY_not : Y ∉ S) (hX_S : X ∈ S) (hY_eq : Y = some c :: X)
    (hnodes' : T'.stNodes = insert Y S)
    (hY_unmk : ∀ b, some b :: Y ∉ T'.stNodes)
    (hpar_Y : T'.stParent Y = some par)
    (hpar_old : ∀ q ∈ S, T'.stParent q = lca.parent q)
    (hS_sub_lca : lca.nodes = S) (hlca_root : lca.root = [])
    (hE_after : STEulerRep T' (insertAfterList (some (Y, false)) (Y, true)
      (insertAfterList (some (par, false)) (Y, false) cp.elems)))
    (hcp_mem : ∀ t, t ∈ cp.elems ↔ t.1 ∈ S)
    (hcp_cols : ∀ t ∈ cp.elems, ∀ b, b ∈ cp.colors t ↔ t.1 ∈ S ∧ some b :: t.1 ∈ S)
    (hdict : ∀ u b, dict u b = if u ∈ S ∧ some b :: u ∈ S then some (some b :: u) else none)
    (hcc : ∀ u ∈ S,
      tbl (.childCountKey u) = .cnt (S.filter fun q ↦ lca.parent q = some u).card)
    (hD : DLLRep cp.elems (fun t ↦ stDecodeTok (tbl (.prevTokKey t)))
      (fun t ↦ stDecodeTok (tbl (.nextTokKey t))))
    (hnd_tbl : tbl .nodesKey = .nodeset S) :
    let prog := stAttachLeaf par Y X c
    (STLowerSpec α).ValidHistory (((cp, lca), dict), tbl)
      ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) prog) ∧
    STRep T' ((STLowerSpec α).clientState (((cp, lca), dict), tbl) prog) ∧
    ∀ ch (cpCost lcaCost dictCost : ℕ),
      (∀ st op, ch st (.inl (.inl (.inl op))) ≤ cpCost) →
      (∀ st op, ch st (.inl (.inl (.inr op))) ≤ lcaCost) →
      (∀ st op, ch st (.inl (.inr op)) ≤ dictCost) →
      (∀ st op, ch st (.inr op) ≤ 1) →
      (STLowerSpec α).totalCost ch (((cp, lca), dict), tbl)
        ((STLowerSpec α).clientHistory (((cp, lca), dict), tbl) prog) ≤
        4 * cpCost + lcaCost + dictCost + 15 := by
  have hlca_v : dynamicLCAValid lca (.insertLeaf par Y) := by
    rw [dynamicLCAValid_insertLeaf, hS_sub_lca]; exact ⟨hpar_S, hY_not⟩
  set lca₁ := lca.insertLeaf par Y (hS_sub_lca ▸ hpar_S) (hS_sub_lca ▸ hY_not)
  have hstep_lca : dynamicLCAStepFn lca (.insertLeaf par Y) = (lca₁, ()) := by
    simp [dite_eq_left (⟨hS_sub_lca ▸ hpar_S, hS_sub_lca ▸ hY_not⟩ :
      par ∈ lca.nodes ∧ Y ∉ lca.nodes), lca₁]
  have hpf_in : (par, false) ∈ cp.elems := (hcp_mem _).mpr hpar_S
  have hYf_not : (Y, false) ∉ cp.elems := fun h ↦ hY_not ((hcp_mem _).mp h)
  have hdll1 := stDllInsertAfter_spec (lca := lca₁) (dict := dict) hpf_in hYf_not hD
  set s₁ := (STLowerSpec α).clientState (((cp, lca₁), dict), tbl)
    (stDllInsertAfter (par, false) (Y, false))
  set cp₁ := (coloredPredStepFn cp (.insertAfter (some (par, false)) (Y, false))).1
  have hs₁_eq : s₁ = (((cp₁, lca₁), dict), s₁.2) := Prod.ext hdll1.2.1 rfl
  have hYf_in₁ : (Y, false) ∈ cp₁.elems := by
    rw [hdll1.2.2.1, mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hpf_in)]
    exact Or.inl rfl
  have hYt_not₁ : (Y, true) ∉ cp₁.elems := by
    rw [hdll1.2.2.1, mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hpf_in)]
    rintro (h | h)
    · simp at h
    · exact hY_not ((hcp_mem _).mp h)
  have hdll2 := stDllInsertAfter_spec (cp := cp₁) (lca := lca₁) (dict := dict) (tbl := s₁.2)
    hYf_in₁ hYt_not₁ hdll1.2.2.2.2.1
  set s₂ := (STLowerSpec α).clientState (((cp₁, lca₁), dict), s₁.2)
    (stDllInsertAfter (Y, false) (Y, true))
  set cp₂ := (coloredPredStepFn cp₁ (.insertAfter (some (Y, false)) (Y, true))).1
  have hs₂_eq : s₂ = (((cp₂, lca₁), dict), s₂.2) := Prod.ext hdll2.2.1 rfl
  have hcp₂_elems : cp₂.elems = insertAfterList (some (Y, false)) (Y, true)
      (insertAfterList (some (par, false)) (Y, false) cp.elems) := by
    rw [hdll2.2.2.1, hdll1.2.2.1]
  have hXf_in₂ : (X, false) ∈ cp₂.elems := by
    rw [hcp₂_elems]; exact (hE_after.mem_iff _).mpr (hnodes' ▸ Finset.mem_insert_of_mem hX_S)
  have hXt_in₂ : (X, true) ∈ cp₂.elems := by
    rw [hcp₂_elems]; exact (hE_after.mem_iff _).mpr (hnodes' ▸ Finset.mem_insert_of_mem hX_S)
  have hstep_col1 : coloredPredStepFn cp₂ (.color (X, false) c) =
      ((coloredPredStepFn cp₂ (.color (X, false) c)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₃ := (coloredPredStepFn cp₂ (.color (X, false) c)).1
  have hcp₃_elems : cp₃.elems = cp₂.elems := by simp [cp₃, hXf_in₂]
  have hcp₃_cols : cp₃.colors =
      Function.update cp₂.colors (X, false) (insert c (cp₂.colors (X, false))) := by
    simp [cp₃, hXf_in₂]
  have hXt_in₃ : (X, true) ∈ cp₃.elems := hcp₃_elems ▸ hXt_in₂
  have hstep_col2 : coloredPredStepFn cp₃ (.color (X, true) c) =
      ((coloredPredStepFn cp₃ (.color (X, true) c)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₄ := (coloredPredStepFn cp₃ (.color (X, true) c)).1
  have hcp₄_elems : cp₄.elems = cp₂.elems := by
    rw [← hcp₃_elems]; simp [cp₄, hXt_in₃]
  have hcp₄_cols : cp₄.colors =
      Function.update (Function.update cp.colors (X, false) (insert c (cp.colors (X, false))))
        (X, true) (insert c (cp.colors (X, true))) := by
    simp [cp₄, hXt_in₃, hcp₃_cols, hdll2.2.2.2.1, hdll1.2.2.2.1]
  have hstep_dict : edgeDictStepFn dict (.insert X c Y) =
      (Function.update dict X (Function.update (dict X) c (some Y)), ()) := rfl
  have hcc_par : s₂.2 (.childCountKey par) =
      .cnt (S.filter fun q ↦ lca.parent q = some par).card := by
    rw [hdll2.2.2.2.2.2.1, hdll1.2.2.2.2.2.1, hcc par hpar_S]
  have hnd_s₂ : s₂.2 .nodesKey = .nodeset S := by
    rw [hdll2.2.2.2.2.2.2.1, hdll1.2.2.2.2.2.2.1, hnd_tbl]
  refine ⟨?_, ?_, ?_⟩
  · rw [stAttachLeaf_eq_liftBind, st_vh_lca hstep_lca]; refine ⟨hlca_v, ?_⟩
    rw [(st_bind_spec _ _ _).1]; refine ⟨hdll1.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₁ ((STLowerSpec α).clientHistory s₁ _)
    rw [hs₁_eq, (st_bind_spec _ _ _).1]; refine ⟨hdll2.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₂ ((STLowerSpec α).clientHistory s₂ _)
    rw [hs₂_eq, st_vh_cp hstep_col1]; refine ⟨hXf_in₂, ?_⟩
    rw [st_vh_cp hstep_col2]; refine ⟨hXt_in₃, ?_⟩
    rw [st_vh_dict hstep_dict, st_vh_get hcc_par, st_vh_set, st_vh_set,
      st_vh_get (by rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h), hnd_s₂])]
    exact st_vh_call_set _ _ _
  · rw [stAttachLeaf_eq_liftBind, st_st_lca hstep_lca, (st_bind_spec _ _ _).2.2.1]
    change STRep T' ((STLowerSpec α).clientState s₁ _)
    rw [hs₁_eq, (st_bind_spec _ _ _).2.2.1]
    change STRep T' ((STLowerSpec α).clientState s₂ _)
    rw [hs₂_eq, st_st_cp hstep_col1, st_st_cp hstep_col2, st_st_dict hstep_dict,
      st_st_get hcc_par, st_st_set, st_st_set,
      st_st_get (by rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h), hnd_s₂]),
      st_st_call_set]
    change STRep T' (((cp₄, lca₁), _), _)
    have hE4 : STEulerRep T' cp₄.elems := by rw [hcp₄_elems, hcp₂_elems]; exact hE_after
    have hpar_ne_Y : par ≠ Y := fun h ↦ hY_not (h ▸ hpar_S)
    have hX_ne_Y : X ≠ Y := fun h ↦ hY_not (h ▸ hX_S)
    have hno_parent_Y : ∀ q ∈ S, lca.parent q ≠ some Y := fun q hq hpq ↦ by
      by_cases hqr : q = lca.root
      · subst hqr; rw [lca.parent_root] at hpq; cases hpq
      · obtain ⟨p, hp, hqp⟩ := lca.parent_mem q (hS_sub_lca ▸ hq) hqr
        rw [hpq] at hqp; exact hY_not (hS_sub_lca ▸ (Option.some.inj hqp ▸ hp))
    refine
      { euler := hE4
        colors_eq := fun t ht b ↦ by
          dsimp only
          rw [hcp₄_cols]
          have ht_in' : t.1 ∈ insert Y S := hnodes' ▸ (hE4.mem_iff t).mp ht
          rcases Finset.mem_insert.mp ht_in' with htY | htS
          · have hne1 : t ≠ (X, false) :=
              fun h ↦ hX_ne_Y (htY.symm.trans (congrArg Prod.fst h)).symm
            have hne2 : t ≠ (X, true) :=
              fun h ↦ hX_ne_Y (htY.symm.trans (congrArg Prod.fst h)).symm
            rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
            have hnotcp : t ∉ cp.elems := fun h ↦ hY_not (htY ▸ (hcp_mem t).mp h)
            rw [cp.colors_outside t hnotcp]
            simp only [Finset.notMem_empty, false_iff, Trie.stIsMarked_iff, htY]
            exact fun h ↦ hY_unmk b h.2
          · have htcp : t ∈ cp.elems := (hcp_mem t).mpr htS
            by_cases htX : t.1 = X
            · have hcol_eq :
                  (Function.update (Function.update cp.colors (X, false)
                    (insert c (cp.colors (X, false))))
                    (X, true) (insert c (cp.colors (X, true)))) t = insert c (cp.colors t) := by
                rcases t with ⟨v, flag⟩; dsimp only at htX; subst htX
                cases flag
                · rw [Function.update_of_ne (by simp), Function.update_self]
                · rw [Function.update_self]
              rw [hcol_eq, Finset.mem_insert, hcp_cols t htcp b]
              simp only [Trie.stIsMarked_iff, hnodes', Finset.mem_insert, htX, hX_S, true_and,
                or_true]
              constructor
              · rintro (rfl | h)
                · exact Or.inl hY_eq.symm
                · exact Or.inr h
              · rintro (h | h)
                · rw [hY_eq] at h
                  exact Or.inl (Option.some.inj (List.cons.inj h).1)
                · exact Or.inr h
            · have hne1 : t ≠ (X, false) := fun h ↦ htX (congrArg Prod.fst h)
              have hne2 : t ≠ (X, true) := fun h ↦ htX (congrArg Prod.fst h)
              rw [Function.update_of_ne hne2, Function.update_of_ne hne1, hcp_cols t htcp b]
              simp only [Trie.stIsMarked_iff, hnodes', Finset.mem_insert, htS, true_and, or_true]
              have hneY : some b :: t.1 ≠ Y := fun h ↦ by
                rw [hY_eq] at h; exact htX (List.cons.inj h).2
              simp [hneY]
        lca_root := hlca_root
        lca_nodes := by simp [lca₁, hS_sub_lca, hnodes']
        lca_parent := fun v hv ↦ by
          rw [hnodes', Finset.mem_insert] at hv
          rcases hv with rfl | hvS
          · simp [lca₁, hpar_Y]
          · have hvY : v ≠ Y := fun h ↦ hY_not (h ▸ hvS)
            simp [lca₁, Function.update_of_ne hvY, hpar_old v hvS]
        dict_eq := fun u b ↦ by
          rw [stWeinerMap_eq_ite]; simp only [Trie.stIsMarked_iff]
          by_cases huX : u = X
          · subst huX
            rw [Function.update_self]
            by_cases hbc : b = c
            · subst hbc
              rw [Function.update_self]
              simp [hnodes', hX_S, hY_eq]
            · rw [Function.update_of_ne hbc, hdict u b]
              have hneY : some b :: u ≠ Y := fun h ↦ by
                rw [hY_eq] at h; exact hbc (Option.some.inj (List.cons.inj h).1)
              by_cases hm : u ∈ S ∧ some b :: u ∈ S <;>
                simp [hm, hnodes', hX_S, hneY]
          · rw [Function.update_of_ne huX, hdict u b]
            by_cases huY : u = Y
            · subst huY
              simp [hY_not, hY_unmk]
            · have hneY : some b :: u ≠ Y := fun h ↦ by
                rw [hY_eq] at h; exact huX (List.cons.inj h).2
              by_cases hm : u ∈ S ∧ some b :: u ∈ S <;>
                simp [hm, hnodes', huY, hneY]
        childCount_eq := fun u hu ↦ by
          dsimp only
          rw [hnodes', Finset.mem_insert] at hu
          rw [Function.update_of_ne (by intro h; cases h)]
          rcases hu with rfl | huS
          · rw [Function.update_self]
            have hempty : T'.stChildren u = ∅ := by
              ext q
              simp only [Trie.stChildren_eq_filter, hnodes', Finset.mem_filter, Finset.mem_insert,
                Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | hqS) hpq
              · rw [hpar_Y] at hpq; exact hpar_ne_Y (Option.some.inj hpq)
              · rw [hpar_old q hqS] at hpq; exact hno_parent_Y q hqS hpq
            rw [hempty, Finset.card_empty]
          · have huY : u ≠ Y := fun h ↦ hY_not (h ▸ huS)
            rw [Function.update_of_ne (fun h ↦ huY (STMetaKey.childCountKey.inj h))]
            by_cases hup : u = par
            · subst hup
              rw [Function.update_self]
              have hch : T'.stChildren u =
                  insert Y (S.filter fun q ↦ lca.parent q = some u) := by
                ext q
                simp only [Trie.stChildren_eq_filter, hnodes', Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hqS, hpq⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hqS, (hpar_old q hqS).symm.trans hpq⟩
                · rintro (rfl | ⟨hqS, hpq⟩)
                  · exact ⟨Or.inl rfl, hpar_Y⟩
                  · exact ⟨Or.inr hqS, (hpar_old q hqS).trans hpq⟩
              rw [hch, Finset.card_insert_of_notMem (fun h ↦ hY_not (Finset.mem_filter.mp h).1)]
              rfl
            · rw [Function.update_of_ne (fun h ↦ hup (STMetaKey.childCountKey.inj h)),
                hdll2.2.2.2.2.2.1, hdll1.2.2.2.2.2.1, hcc u huS]
              have hch : T'.stChildren u = S.filter (fun q ↦ lca.parent q = some u) := by
                ext q
                simp only [Trie.stChildren_eq_filter, hnodes', Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hqS, hpq⟩
                  · rw [hpar_Y] at hpq; exact absurd (Option.some.inj hpq).symm hup
                  · exact ⟨hqS, (hpar_old q hqS).symm.trans hpq⟩
                · rintro ⟨hqS, hpq⟩
                  exact ⟨Or.inr hqS, (hpar_old q hqS).trans hpq⟩
              rw [hch]
        dll := by
          simp only [stDecodeCnt_cnt, stDecodeNodeSet_nodeset]
          have hpeq : (fun t ↦ stDecodeTok ((Function.update (Function.update (Function.update s₂.2
              (.childCountKey par) (.cnt ((S.filter fun q ↦ lca.parent q = some par).card + 1)))
              (.childCountKey Y) (.cnt 0))
              .nodesKey (.nodeset (insert Y S)))
              (.prevTokKey t))) =
              fun t ↦ stDecodeTok (s₂.2 (.prevTokKey t)) := by
            funext t
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
          have hneq : (fun t ↦ stDecodeTok ((Function.update (Function.update (Function.update s₂.2
              (.childCountKey par) (.cnt ((S.filter fun q ↦ lca.parent q = some par).card + 1)))
              (.childCountKey Y) (.cnt 0))
              .nodesKey (.nodeset (insert Y S)))
              (.nextTokKey t))) =
              fun t ↦ stDecodeTok (s₂.2 (.nextTokKey t)) := by
            funext t
            rw [Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h)]
          rw [hcp₄_elems, hpeq, hneq]; exact hdll2.2.2.2.2.1
        nodes_eq := by
          dsimp only
          rw [Function.update_self, stDecodeNodeSet_nodeset, hnodes'] }
  · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
    rw [stAttachLeaf_eq_liftBind, st_cost_lca ch hstep_lca, (st_bind_spec _ _ _).2.2.2 ch]
    change ch _ _ + (_ + (STLowerSpec α).totalCost ch s₁ ((STLowerSpec α).clientHistory s₁ _)) ≤ _
    rw [hs₁_eq, (st_bind_spec _ _ _).2.2.2 ch]
    change ch _ _ + (_ + (_ +
      (STLowerSpec α).totalCost ch s₂ ((STLowerSpec α).clientHistory s₂ _))) ≤ _
    rw [hs₂_eq, st_cost_cp ch hstep_col1, st_cost_cp ch hstep_col2, st_cost_dict ch hstep_dict,
      st_cost_get ch hcc_par, st_cost_set, st_cost_set,
      st_cost_get ch (by rw [Function.update_of_ne (by intro h; cases h),
        Function.update_of_ne (by intro h; cases h), hnd_s₂]),
      st_cost_call_set]
    refine le_trans ?_
      (by omega : lcaCost + ((cpCost + 5) + ((cpCost + 5) + (cpCost + (cpCost + (dictCost +
        (1 + (1 + (1 + (1 + 1))))))))) ≤ 4 * cpCost + lcaCost + dictCost + 15)
    exact add_le_add (hlcaC _ _) (add_le_add (hdll1.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
      (add_le_add (hdll2.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
        (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hdictC _ _)
          (add_le_add (hstC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _)
            (add_le_add (hstC _ _) (hstC _ _))))))))))

/-- Specification of `stSplitAndAttach w_top x' y' Y X c` for Case B2: splits edge
`(parent w_top, w_top)` with fresh internal node `y' = some c :: x'` and attaches leaf
`Y = some c :: X` under `y'` (`≤ 8 * cpCost + 2 * lcaCost + 2 * dictCost + 29`). -/
theorem stSplitAndAttach_spec {T T' : Trie α} {s : (STLowerSpec α).State} (hr : STRep T s)
    {w_top x' y' Y X : List (Option α)} {c : α}
    (hw_mem : w_top ∈ T.stNodes) (hw_ne : w_top ≠ [])
    (hx'_mem : x' ∈ T.stNodes) (hX_mem : X ∈ T.stNodes)
    (hy'_eq : y' = some c :: x') (hY_eq : Y = some c :: X)
    (hy'_not : y' ∉ T.stNodes) (hY_not : Y ∉ T.stNodes) (hY_ne_y' : Y ≠ y')
    (hy'_w : y' <+: w_top) (hy'_Y : y' <+: Y)
    (hnodes' : T'.stNodes = insert Y (insert y' T.stNodes))
    (hY_unmk : ∀ b, some b :: Y ∉ T'.stNodes)
    (hpar_Y : T'.stParent Y = some y')
    (hpar_w : T'.stParent w_top = some y')
    (hpar_y' : T'.stParent y' = T.stParent w_top)
    (hpar_old : ∀ q ∈ T.stNodes, q ≠ w_top → T'.stParent q = T.stParent q)
    (hno_between : ∀ q ∈ T.stNodes, (q <+: y' ↔ q <+: w_top ∧ q ≠ w_top) ∧
      (y' <+: q ↔ w_top <+: q))
    (hmax_Y : ∀ q ∈ T.stNodes, q <+: Y → q <+: y')
    (hY_leaf : ∀ q ∈ T.stNodes, ¬ Y <+: q) :
    let prog := stSplitAndAttach w_top x' y' Y X c
    (STLowerSpec α).ValidHistory s ((STLowerSpec α).clientHistory s prog) ∧
    STRep T' ((STLowerSpec α).clientState s prog) ∧
    ∀ ch (cpCost lcaCost dictCost : ℕ),
      (∀ st op, ch st (.inl (.inl (.inl op))) ≤ cpCost) →
      (∀ st op, ch st (.inl (.inl (.inr op))) ≤ lcaCost) →
      (∀ st op, ch st (.inl (.inr op)) ≤ dictCost) →
      (∀ st op, ch st (.inr op) ≤ 1) →
      (STLowerSpec α).totalCost ch s ((STLowerSpec α).clientHistory s prog) ≤
        8 * cpCost + 2 * lcaCost + 2 * dictCost + 29 := by
  rcases s with ⟨⟨⟨cp, lca⟩, dict⟩, tbl⟩
  have hdict_orig : ∀ u b, dict u b = stWeinerMap T u b := hr.dict_eq
  have hlca_nodes_orig : lca.nodes = T.stNodes := hr.lca_nodes
  have hlca_par_orig : ∀ v ∈ T.stNodes, lca.parent v = T.stParent v := hr.lca_parent
  have hbef_root : BeforeIn cp.elems ([], false) (w_top, false) :=
    (hr.euler.nested [] T.nil_mem_stNodes w_top hw_mem List.nil_prefix hw_ne.symm).1
  obtain ⟨prv, hprv_eq, hprv_in, hprv_bef, hprv_adj⟩ :=
    hr.dll.prev_spec hr.euler.nodup hbef_root
  have hE_after := stEulerRep_splitAndInsert hr.euler hw_mem hy'_not hY_not hY_ne_y' hy'_w hy'_Y
    hnodes' hprv_in hprv_bef hprv_adj hno_between hmax_Y hY_leaf
  have hlw : w_top ∈ lca.nodes := hlca_nodes_orig ▸ hw_mem
  have hlw_ne : w_top ≠ lca.root := hr.lca_root ▸ hw_ne
  have hly'_not : y' ∉ lca.nodes := hlca_nodes_orig ▸ hy'_not
  have hlca_v : dynamicLCAValid lca (.splitEdge w_top y') := by
    rw [dynamicLCAValid_splitEdge]; exact ⟨hlw, hlw_ne, hly'_not⟩
  set lca₁ := lca.splitEdge w_top y' hlw hlw_ne hly'_not
  have hstep_lca : dynamicLCAStepFn lca (.splitEdge w_top y') = (lca₁, ()) := by
    simp [dite_eq_left (⟨hlw, hlw_ne, hly'_not⟩ :
      w_top ∈ lca.nodes ∧ w_top ≠ lca.root ∧ y' ∉ lca.nodes), lca₁]
  have hy'f_not : (y', false) ∉ cp.elems := fun h ↦ hy'_not ((hr.euler.mem_iff _).mp h)
  have hdll1 := stDllInsertAfter_spec (lca := lca₁) (dict := dict) hprv_in hy'f_not hr.dll
  set s₁ := (STLowerSpec α).clientState (((cp, lca₁), dict), tbl)
    (stDllInsertAfter prv (y', false))
  set cp₁ := (coloredPredStepFn cp (.insertAfter (some prv) (y', false))).1
  have hs₁_eq : s₁ = (((cp₁, lca₁), dict), s₁.2) := Prod.ext hdll1.2.1 rfl
  have hwt_in₁ : (w_top, true) ∈ cp₁.elems := by
    rw [hdll1.2.2.1, mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hprv_in)]
    exact Or.inr ((hr.euler.mem_iff _).mpr hw_mem)
  have hy't_not₁ : (y', true) ∉ cp₁.elems := by
    rw [hdll1.2.2.1, mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hprv_in)]
    rintro (h | h)
    · simp at h
    · exact hy'_not ((hr.euler.mem_iff _).mp h)
  have hdll2 := stDllInsertAfter_spec (cp := cp₁) (lca := lca₁) (dict := dict) (tbl := s₁.2)
    hwt_in₁ hy't_not₁ hdll1.2.2.2.2.1
  set s₂ := (STLowerSpec α).clientState (((cp₁, lca₁), dict), s₁.2)
    (stDllInsertAfter (w_top, true) (y', true))
  set cp₂ := (coloredPredStepFn cp₁ (.insertAfter (some (w_top, true)) (y', true))).1
  have hs₂_eq : s₂ = (((cp₂, lca₁), dict), s₂.2) := Prod.ext hdll2.2.1 rfl
  have hcp₂_elems : cp₂.elems = insertAfterList (some (w_top, true)) (y', true)
      (insertAfterList (some prv) (y', false) cp.elems) := by
    rw [hdll2.2.2.1, hdll1.2.2.1]
  have hcp₂_mem : ∀ t, t ∈ cp₂.elems ↔ t.1 ∈ insert y' T.stNodes := fun t ↦ by
    rw [hcp₂_elems,
      mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ (hdll1.2.2.1 ▸ hwt_in₁)),
      mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hprv_in), hr.euler.mem_iff,
      Finset.mem_insert]
    rcases t with ⟨v, b⟩; cases b <;> simp
  have hx'f_in₂ : (x', false) ∈ cp₂.elems := (hcp₂_mem _).mpr (Finset.mem_insert_of_mem hx'_mem)
  have hx't_in₂ : (x', true) ∈ cp₂.elems := (hcp₂_mem _).mpr (Finset.mem_insert_of_mem hx'_mem)
  have hstep_col1 : coloredPredStepFn cp₂ (.color (x', false) c) =
      ((coloredPredStepFn cp₂ (.color (x', false) c)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₃ := (coloredPredStepFn cp₂ (.color (x', false) c)).1
  have hcp₃_elems : cp₃.elems = cp₂.elems := by simp [cp₃, hx'f_in₂]
  have hcp₃_cols : cp₃.colors =
      Function.update cp₂.colors (x', false) (insert c (cp₂.colors (x', false))) := by
    simp [cp₃, hx'f_in₂]
  have hx't_in₃ : (x', true) ∈ cp₃.elems := hcp₃_elems ▸ hx't_in₂
  have hstep_col2 : coloredPredStepFn cp₃ (.color (x', true) c) =
      ((coloredPredStepFn cp₃ (.color (x', true) c)).1, ()) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  set cp₄ := (coloredPredStepFn cp₃ (.color (x', true) c)).1
  have hcp₄_elems : cp₄.elems = cp₂.elems := by
    rw [← hcp₃_elems]; simp [cp₄, hx't_in₃]
  have hcp₄_cols : cp₄.colors =
      Function.update (Function.update cp.colors (x', false) (insert c (cp.colors (x', false))))
        (x', true) (insert c (cp.colors (x', true))) := by
    simp [cp₄, hx't_in₃, hcp₃_cols, hdll2.2.2.2.1, hdll1.2.2.2.1]
  have hstep_dict : edgeDictStepFn dict (.insert x' c y') =
      (Function.update dict x' (Function.update (dict x') c (some y')), ()) := rfl
  set dict₁ := Function.update dict x' (Function.update (dict x') c (some y'))
  have hnd_s₂ : s₂.2 .nodesKey = .nodeset T.stNodes := by
    rw [hdll2.2.2.2.2.2.2.1, hdll1.2.2.2.2.2.2.1, hr.nodes_eq]
  set tbl₁ := Function.update (Function.update s₂.2 (.childCountKey y') (.cnt 1))
    .nodesKey (.nodeset (insert y' T.stNodes))
  set S_mid := insert y' T.stNodes
  have hy'_unmk_mid : ∀ b, some b :: y' ∉ S_mid := fun b hmem ↦ by
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · have := congrArg List.length h1; simp at this
    · exact hy'_not (T.tail_mem_stNodes_of_cons h2)
  have hx'_ne_y' : x' ≠ y' := fun h ↦ hy'_not (h ▸ hx'_mem)
  have hno_parent_y' : ∀ q ∈ T.stNodes, lca.parent q ≠ some y' := fun q hq hpq ↦ by
    by_cases hqr : q = lca.root
    · subst hqr; rw [lca.parent_root] at hpq; cases hpq
    · obtain ⟨p, hp, hqp⟩ := lca.parent_mem q (hlca_nodes_orig ▸ hq) hqr
      rw [hpq] at hqp; exact hy'_not (hlca_nodes_orig ▸ (Option.some.inj hqp ▸ hp))
  have hatt := stAttachLeaf_spec (T' := T') (cp := cp₄) (lca := lca₁) (dict := dict₁)
    (tbl := tbl₁) (S := S_mid) (par := y') (Y := Y) (X := X) (c := c)
    (Finset.mem_insert_self _ _)
    (fun h ↦ (Finset.mem_insert.mp h).elim hY_ne_y' hY_not)
    (Finset.mem_insert_of_mem hX_mem) hY_eq hnodes' hY_unmk hpar_Y
    (fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with hqy' | hqT
      · subst hqy'
        have hwy' : w_top ≠ q := fun h ↦ hy'_not (h ▸ hw_mem)
        simp [lca₁, Function.update_of_ne hwy'.symm, hlca_par_orig w_top hw_mem, hpar_y']
      · by_cases hqw : q = w_top
        · subst hqw; simp [lca₁, hpar_w]
        · have hqy' : q ≠ y' := fun h ↦ hy'_not (h ▸ hqT)
          simp [lca₁, Function.update_of_ne hqw,
            Function.update_of_ne hqy', hlca_par_orig q hqT, hpar_old q hqT hqw])
    (by simp [lca₁, hlca_nodes_orig, S_mid])
    hr.lca_root
    (by rw [hcp₄_elems, hcp₂_elems]; exact hE_after)
    (fun t ↦ by rw [hcp₄_elems]; exact hcp₂_mem t)
    (fun t ht b ↦ by
      rw [hcp₄_cols]
      have ht_mid : t.1 ∈ S_mid := (hcp₂_mem t).mp (hcp₄_elems ▸ ht)
      rcases Finset.mem_insert.mp ht_mid with hty' | htT
      · have hne1 : t ≠ (x', false) :=
          fun h ↦ hx'_ne_y' (hty'.symm.trans (congrArg Prod.fst h)).symm
        have hne2 : t ≠ (x', true) :=
          fun h ↦ hx'_ne_y' (hty'.symm.trans (congrArg Prod.fst h)).symm
        rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
        have hnotcp : t ∉ cp.elems := fun h ↦ hy'_not (hty' ▸ (hr.euler.mem_iff t).mp h)
        rw [cp.colors_outside t hnotcp]
        simp only [Finset.notMem_empty, false_iff, hty']
        exact fun h ↦ hy'_unmk_mid b h.2
      · have htcp : t ∈ cp.elems := (hr.euler.mem_iff t).mpr htT
        by_cases htx' : t.1 = x'
        · have hcol_eq :
              (Function.update (Function.update cp.colors (x', false)
                (insert c (cp.colors (x', false))))
                (x', true) (insert c (cp.colors (x', true)))) t = insert c (cp.colors t) := by
            rcases t with ⟨v, flag⟩; dsimp only at htx'; subst htx'
            cases flag
            · rw [Function.update_of_ne (by simp), Function.update_self]
            · rw [Function.update_self]
          rw [hcol_eq, Finset.mem_insert, hr.colors_eq t htcp b]
          simp only [Trie.stIsMarked_iff, S_mid, Finset.mem_insert, htx', hx'_mem, true_and,
            or_true]
          constructor
          · rintro (rfl | h)
            · exact Or.inl hy'_eq.symm
            · exact Or.inr h
          · rintro (h | h)
            · rw [hy'_eq] at h
              exact Or.inl (Option.some.inj (List.cons.inj h).1)
            · exact Or.inr h
        · have hne1 : t ≠ (x', false) := fun h ↦ htx' (congrArg Prod.fst h)
          have hne2 : t ≠ (x', true) := fun h ↦ htx' (congrArg Prod.fst h)
          rw [Function.update_of_ne hne2, Function.update_of_ne hne1, hr.colors_eq t htcp b]
          simp only [Trie.stIsMarked_iff, S_mid, Finset.mem_insert, htT, true_and, or_true]
          have hney' : some b :: t.1 ≠ y' := fun h ↦ by
            rw [hy'_eq] at h; exact htx' (List.cons.inj h).2
          simp [hney'])
    (fun u b ↦ by
      dsimp only [dict₁]
      by_cases hux' : u = x'
      · subst hux'
        rw [Function.update_self]
        by_cases hbc : b = c
        · subst hbc
          rw [Function.update_self]
          simp [S_mid, hx'_mem, hy'_eq]
        · rw [Function.update_of_ne hbc, hdict_orig u b, stWeinerMap_eq_ite]
          simp only [Trie.stIsMarked_iff]
          have hney' : some b :: u ≠ y' := fun h ↦ by
            rw [hy'_eq] at h; exact hbc (Option.some.inj (List.cons.inj h).1)
          by_cases hm : u ∈ T.stNodes ∧ some b :: u ∈ T.stNodes <;>
            simp [hm, S_mid, hx'_mem, hney']
      · rw [Function.update_of_ne hux', hdict_orig u b, stWeinerMap_eq_ite]
        simp only [Trie.stIsMarked_iff]
        by_cases huy' : u = y'
        · subst huy'
          simp [hy'_not, hy'_unmk_mid]
        · have hney' : some b :: u ≠ y' := fun h ↦ by
            rw [hy'_eq] at h; exact hux' (List.cons.inj h).2
          by_cases hm : u ∈ T.stNodes ∧ some b :: u ∈ T.stNodes <;>
            simp [hm, S_mid, huy', hney'])
    (fun u hu ↦ by
      dsimp only [tbl₁]
      rw [Function.update_of_ne (by intro h; cases h)]
      rcases Finset.mem_insert.mp hu with huy' | huT
      · subst huy'
        rw [Function.update_self]
        have hflt : S_mid.filter (fun q ↦ lca₁.parent q = some u) = {w_top} := by
          ext q
          simp only [S_mid, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hqu | hqT, hpq⟩
            · exfalso
              subst hqu
              have hwy' : w_top ≠ q := fun h ↦ hy'_not (h ▸ hw_mem)
              simp only [lca₁, RootedTree.splitEdge_parent, Function.update_of_ne hwy'.symm,
                Function.update_self] at hpq
              exact hno_parent_y' w_top hw_mem hpq
            · by_cases hqw : q = w_top
              · exact hqw
              · exfalso
                have hqu : q ≠ u := fun h ↦ hy'_not (h ▸ hqT)
                simp only [lca₁, RootedTree.splitEdge_parent, Function.update_of_ne hqw,
                  Function.update_of_ne hqu] at hpq
                exact hno_parent_y' q hqT hpq
          · rintro rfl
            exact ⟨Or.inr hw_mem, by simp [lca₁]⟩
        rw [hflt, Finset.card_singleton]
      · have huy' : u ≠ y' := fun h ↦ hy'_not (h ▸ huT)
        rw [Function.update_of_ne (fun h ↦ huy' (STMetaKey.childCountKey.inj h)),
          hdll2.2.2.2.2.2.1, hdll1.2.2.2.2.2.1, hr.childCount_eq u huT]
        congr 1
        have hch_orig : T.stChildren u = T.stNodes.filter (fun q ↦ lca.parent q = some u) := by
          ext q; simp only [Trie.stChildren_eq_filter, Finset.mem_filter]
          exact ⟨fun ⟨hq, hp⟩ ↦ ⟨hq, (hlca_par_orig q hq).trans hp⟩,
            fun ⟨hq, hp⟩ ↦ ⟨hq, (hlca_par_orig q hq).symm.trans hp⟩⟩
        rw [hch_orig]
        by_cases hpw : lca.parent w_top = some u
        · have hflt : S_mid.filter (fun q ↦ lca₁.parent q = some u) =
              insert y' ((T.stNodes.filter fun q ↦ lca.parent q = some u).erase w_top) := by
            ext q
            simp only [S_mid, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hqy' | hqT, hpq⟩
              · exact Or.inl hqy'
              · by_cases hqw : q = w_top
                · subst hqw
                  simp only [lca₁, RootedTree.splitEdge_parent, Function.update_self] at hpq
                  exact absurd (Option.some.inj hpq).symm huy'
                · have hqy' : q ≠ y' := fun h ↦ hy'_not (h ▸ hqT)
                  simp only [lca₁, RootedTree.splitEdge_parent, Function.update_of_ne hqw,
                    Function.update_of_ne hqy'] at hpq
                  exact Or.inr ⟨hqw, hqT, hpq⟩
            · rintro (hqy' | ⟨hqw, hqT, hpq⟩)
              · subst hqy'
                have hwy' : w_top ≠ q := fun h ↦ hy'_not (h ▸ hw_mem)
                exact ⟨Or.inl rfl, by
                  simp [lca₁, Function.update_of_ne hwy'.symm, hpw]⟩
              · have hqy' : q ≠ y' := fun h ↦ hy'_not (h ▸ hqT)
                exact ⟨Or.inr hqT, by
                  simp [lca₁, Function.update_of_ne hqw,
                    Function.update_of_ne hqy', hpq]⟩
          rw [hflt, Finset.card_insert_of_notMem (fun h ↦ hy'_not (Finset.mem_filter.mp
              (Finset.mem_erase.mp h).2).1),
            Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw_mem, hpw⟩)]
          have hpos : 0 < (T.stNodes.filter fun q ↦ lca.parent q = some u).card :=
            Finset.card_pos.mpr ⟨w_top, Finset.mem_filter.mpr ⟨hw_mem, hpw⟩⟩
          omega
        · have hflt : S_mid.filter (fun q ↦ lca₁.parent q = some u) =
              T.stNodes.filter (fun q ↦ lca.parent q = some u) := by
            ext q
            simp only [S_mid, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hqy' | hqT, hpq⟩
              · exfalso
                subst hqy'
                have hwy' : w_top ≠ q := fun h ↦ hy'_not (h ▸ hw_mem)
                simp only [lca₁, RootedTree.splitEdge_parent, Function.update_of_ne hwy'.symm,
                  Function.update_self] at hpq
                exact hpw hpq
              · by_cases hqw : q = w_top
                · subst hqw
                  simp only [lca₁, RootedTree.splitEdge_parent, Function.update_self] at hpq
                  exact absurd (Option.some.inj hpq).symm huy'
                · have hqy' : q ≠ y' := fun h ↦ hy'_not (h ▸ hqT)
                  simp only [lca₁, RootedTree.splitEdge_parent, Function.update_of_ne hqw,
                    Function.update_of_ne hqy'] at hpq
                  exact ⟨hqT, hpq⟩
            · rintro ⟨hqT, hpq⟩
              have hqw : q ≠ w_top := fun h ↦ hpw (h ▸ hpq)
              have hqy' : q ≠ y' := fun h ↦ hy'_not (h ▸ hqT)
              exact ⟨Or.inr hqT, by
                simp [lca₁, Function.update_of_ne hqw, Function.update_of_ne hqy', hpq]⟩
          rw [hflt])
    (by
      have hpeq : (fun t ↦ stDecodeTok (tbl₁ (.prevTokKey t))) =
          fun t ↦ stDecodeTok (s₂.2 (.prevTokKey t)) := by
        funext t; dsimp only [tbl₁]
        rw [Function.update_of_ne (by intro h; cases h),
          Function.update_of_ne (by intro h; cases h)]
      have hneq : (fun t ↦ stDecodeTok (tbl₁ (.nextTokKey t))) =
          fun t ↦ stDecodeTok (s₂.2 (.nextTokKey t)) := by
        funext t; dsimp only [tbl₁]
        rw [Function.update_of_ne (by intro h; cases h),
          Function.update_of_ne (by intro h; cases h)]
      rw [hcp₄_elems, hpeq, hneq]; exact hdll2.2.2.2.2.1)
    (by dsimp only [tbl₁]; rw [Function.update_self])
  have hnd_upd : Function.update s₂.2 (.childCountKey y') (.cnt 1) .nodesKey =
      .nodeset T.stNodes := by
    rw [Function.update_of_ne (by intro h; cases h), hnd_s₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [stSplitAndAttach_eq_liftBind, st_vh_get rfl]; dsimp only; rw [hprv_eq]
    rw [st_vh_lca hstep_lca]; refine ⟨hlca_v, ?_⟩
    rw [(st_bind_spec _ _ _).1]; refine ⟨hdll1.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₁ ((STLowerSpec α).clientHistory s₁ _)
    rw [hs₁_eq, (st_bind_spec _ _ _).1]; refine ⟨hdll2.1, ?_⟩
    change (STLowerSpec α).ValidHistory s₂ ((STLowerSpec α).clientHistory s₂ _)
    rw [hs₂_eq, st_vh_cp hstep_col1]; refine ⟨hx'f_in₂, ?_⟩
    rw [st_vh_cp hstep_col2]; refine ⟨hx't_in₃, ?_⟩
    rw [st_vh_dict hstep_dict, st_vh_set, st_vh_get hnd_upd, st_vh_set]
    exact hatt.1
  · rw [stSplitAndAttach_eq_liftBind, st_st_get rfl]; dsimp only; rw [hprv_eq]
    rw [st_st_lca hstep_lca, (st_bind_spec _ _ _).2.2.1]
    change STRep T' ((STLowerSpec α).clientState s₁ _)
    rw [hs₁_eq, (st_bind_spec _ _ _).2.2.1]
    change STRep T' ((STLowerSpec α).clientState s₂ _)
    rw [hs₂_eq, st_st_cp hstep_col1, st_st_cp hstep_col2, st_st_dict hstep_dict,
      st_st_set, st_st_get hnd_upd, st_st_set]
    exact hatt.2.1
  · intro ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC
    rw [stSplitAndAttach_eq_liftBind, st_cost_get ch rfl]; dsimp only; rw [hprv_eq]
    rw [st_cost_lca ch hstep_lca, (st_bind_spec _ _ _).2.2.2 ch]
    change _ + (_ + (_ +
      (STLowerSpec α).totalCost ch s₁ ((STLowerSpec α).clientHistory s₁ _))) ≤ _
    rw [hs₁_eq, (st_bind_spec _ _ _).2.2.2 ch]
    change _ + (_ + (_ + (_ +
      (STLowerSpec α).totalCost ch s₂ ((STLowerSpec α).clientHistory s₂ _)))) ≤ _
    rw [hs₂_eq, st_cost_cp ch hstep_col1, st_cost_cp ch hstep_col2, st_cost_dict ch hstep_dict,
      st_cost_set, st_cost_get ch hnd_upd, st_cost_set]
    refine le_trans ?_
      (by omega : 1 + (lcaCost + ((cpCost + 5) + ((cpCost + 5) + (cpCost + (cpCost + (dictCost +
        (1 + (1 + (1 + (4 * cpCost + lcaCost + dictCost + 15)))))))))) ≤
        8 * cpCost + 2 * lcaCost + 2 * dictCost + 29)
    exact add_le_add (hstC _ _) (add_le_add (hlcaC _ _)
      (add_le_add (hdll1.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
        (add_le_add (hdll2.2.2.2.2.2.2.2 ch cpCost hcpC hstC)
          (add_le_add (hcpC _ _) (add_le_add (hcpC _ _) (add_le_add (hdictC _ _)
            (add_le_add (hstC _ _) (add_le_add (hstC _ _) (add_le_add (hstC _ _)
              (hatt.2.2 ch cpCost lcaCost dictCost hcpC hlcaC hdictC hstC))))))))))

end STSubroutineSpecs

end Papers.arxiv_2601_16485
