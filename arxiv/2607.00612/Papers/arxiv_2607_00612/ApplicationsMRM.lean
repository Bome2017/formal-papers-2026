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

public import Papers.arxiv_2607_00612.OnlineMCS

import Mathlib.Data.List.Infix

/-!
# Most Recent Match (MRM) Queries via Link-Cut Suffix Trees (Section 5.2)

This module formalizes Section 5.2 (**Proposition 2**, `prop:mrm`, `main.tex:531-558`) of
Shibata, Umezaki, Mieno, Nakashima, and Inenaga, *Online computation of maximal closed substrings*
(`arXiv:2607.00612`):

* `MRMState` maintains `LCST(⊥ :: T)` online via `MRMState.append` in `O(n log n)` total update
  time and `O(n)` working space.
* `MRMState.find` answers arbitrary pattern queries `P` of length `m` in `O(m log σ)` time
  (more sharply `O(m log min{σ, n})`), returning the starting position of the rightmost occurrence
  of `P` in `T` (or `none` if `P` does not occur in `T`), using Lemma 2
  (`lcst_solid_path_lastpos`), Corollary 1 (`lcst_edge_lastpos`), and `O(1)` dashed-edge labels
  (`LCSTInv.dashedLabel_spec`).

## Main definitions

* `Papers.arxiv_2607_00612.IsRightmostMatch`: exact specification of the starting position of
  the rightmost occurrence of `P` in `T`.
* `Papers.arxiv_2607_00612.MRMState`, `MRMState.init`, `MRMState.append`, `MRMState.buildOnline`,
  `MRMState.find`: executable `TimeM`-instrumented MRM data structure.

## Main results

* `Papers.arxiv_2607_00612.mrm_complexity`: Proposition 2 (`prop:mrm`) — `O(n log n)` total
  append time, `O(n)` working space, exact rightmost-match query semantics, and `O(m log σ)`
  (and `O(m log min{σ, n})`) query time.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* N. Jesper Larsson, *Most recent match queries in on-line suffix trees*, CPM 2014, LNCS 8486,
  pp. 252–261, 2014.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean

section MRM

variable {α : Type*} [LinearOrder α]

/-- Exact specification of the Most Recent Match query `find(P)` on text `T` (`main.tex:535`):
* for `P = []`, returns `some T.length` (rightmost empty match position);
* for `P ≠ []`, returns `some pos` iff `pos` is the maximum starting index (`pos + |P| ≤ |T|`)
  at which `P` occurs in `T`, and `none` iff `P` does not occur in `T`. -/
@[expose] def IsRightmostMatch (T P : List α) (ans : Option ℕ) : Prop :=
  match ans with
  | none => P ≠ [] ∧ ¬ P <:+: T
  | some pos =>
    pos + P.length ≤ T.length ∧
    (T.drop pos).take P.length = P ∧
    ∀ pos', pos' + P.length ≤ T.length → (T.drop pos').take P.length = P → pos' ≤ pos

omit [LinearOrder α] in
private theorem isRightmostMatch_nil (T : List α) :
    IsRightmostMatch T [] (some T.length) := by
  refine ⟨by simp, by simp, fun pos' hle _ => by simpa using hle⟩

private theorem isRightmostMatch_iff_lastPos {T P : List α} (hP : P ≠ []) (ans : Option ℕ) :
    IsRightmostMatch T P ans ↔ ans = (lastPos T P).map (fun j => j + 1 - P.length) := by
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP
  cases hlp : lastPos T P with
  | none =>
    simp only [Option.map_none]
    have hnot : ¬ P <:+: T := by
      intro hinf
      by_cases hT : T = []
      · subst hT
        exact hP (by simpa using hinf.length_le)
      · have hsome := (lastPos_isSome_iff_isInfix (List.length_pos_of_ne_nil hT)).mpr hinf
        rw [hlp] at hsome; simp at hsome
    cases ans with
    | none => simp [IsRightmostMatch, hP, hnot]
    | some pos =>
      simp only [reduceCtorEq, iff_false]
      rintro ⟨hle, heq, _⟩
      have hinf : P <:+: T := by
        have h1 : T.take pos ++ ((T.drop pos).take P.length ++ (T.drop pos).drop P.length) = T := by
          rw [List.take_append_drop, List.take_append_drop]
        rw [heq, List.drop_drop, ← List.append_assoc] at h1
        exact ⟨T.take pos, T.drop (pos + P.length), h1⟩
      exact hnot hinf
  | some j =>
    simp only [Option.map_some]
    obtain ⟨hj, hlen, hslice, hmax⟩ := lastPos_eq_some_iff_slice.mp hlp
    have hocc_j : (T.drop (j + 1 - P.length)).take P.length = P := by
      have h1 : slice T (j + 1 - P.length) j = (T.drop (j + 1 - P.length)).take P.length := by
        simp only [slice_eq_take_drop]; congr 1; omega
      rw [← h1]; exact hslice
    have hmax_pos : ∀ pos', pos' + P.length ≤ T.length → (T.drop pos').take P.length = P →
        pos' ≤ j + 1 - P.length := by
      intro pos' hle' heq'
      set j' := pos' + P.length - 1
      have hj' : j' < T.length := by omega
      have hlen' : P.length ≤ j' + 1 := by omega
      have hidx : j' + 1 - P.length = pos' := by omega
      have hsl' : slice T (j' + 1 - P.length) j' = P := by
        rw [hidx]; simp only [slice_eq_take_drop]
        have h2 : j' + 1 - pos' = P.length := by omega
        rw [h2]; exact heq'
      have := hmax j' hj' hlen' hsl'
      omega
    cases ans with
    | none =>
      simp only [reduceCtorEq, iff_false]
      rintro ⟨_, hnot⟩
      have hinf : P <:+: T :=
        (lastPos_isSome_iff_isInfix (by omega)).mp (by simp [hlp])
      exact hnot hinf
    | some pos =>
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨hle, heq, hmax_p⟩
        exact le_antisymm (hmax_pos pos hle heq) (hmax_p (j + 1 - P.length) (by omega) hocc_j)
      · rintro rfl
        exact ⟨by omega, hocc_j, hmax_pos⟩

/-- Match remaining pattern characters against the suffix-tree edge `(u, v)` whose characters in
`STree(⊥ :: T)` are `text[vEnd - 1 - (uLen + k)]` for `0 ≤ k < vLen - uLen`.
Returns `none` on mismatch, `some []` if the pattern ends on this edge, or `some rem'` if the
edge is fully matched with remaining pattern suffix `rem'`. -/
@[expose] def matchSTreeEdge (text : Array (WithBot α)) (vEnd uLen vLen : ℕ) :
    ℕ → List (WithBot α) → TimeM ℕ (Option (List (WithBot α)))
  | _, [] => pure (some [])
  | offset, a :: rest =>
    if offset < vLen - uLen then do
      TimeM.tick 1
      if text[vEnd - 1 - (uLen + offset)]? == some a then
        matchSTreeEdge text vEnd uLen vLen (offset + 1) rest
      else
        pure none
    else
      pure (some (a :: rest))

private theorem matchSTreeEdge_spec (text : Array (WithBot α)) (vEnd uLen vLen : ℕ)
    (edgeLabel : List (WithBot α)) (hlen : edgeLabel.length = vLen - uLen)
    (hchar : ∀ (k : ℕ) (hk : k < vLen - uLen),
      text[vEnd - 1 - (uLen + k)]? = some (edgeLabel[k]'(by omega))) :
    ∀ (offset : ℕ) (rem : List (WithBot α)), offset ≤ vLen - uLen →
      let res := matchSTreeEdge text vEnd uLen vLen offset rem
      (match res.ret with
      | none => res.time ≤ rem.length ∧
          ¬ (rem <+: edgeLabel.drop offset) ∧ ¬ (edgeLabel.drop offset <+: rem)
      | some [] => res.time = rem.length ∧ rem <+: edgeLabel.drop offset
      | some (b :: bs) =>
          res.time + (b :: bs).length = rem.length ∧
          edgeLabel.drop offset ++ (b :: bs) = rem) := by
  intro offset rem
  induction rem generalizing offset with
  | nil =>
    intro _
    simp [matchSTreeEdge, TimeM.ret_pure, TimeM.time_pure]
  | cons a rest ih =>
    intro hoff
    unfold matchSTreeEdge
    by_cases hlt : offset < vLen - uLen
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hdrop : edgeLabel.drop offset =
          edgeLabel[offset]'(by omega) :: edgeLabel.drop (offset + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hchar offset hlt]
      by_cases ha : edgeLabel[offset]'(by omega) = a
      · simp only [ha, beq_self_eq_true, ↓reduceIte]
        have hrec := ih (offset + 1) (by omega)
        dsimp only at hrec
        cases hret : (matchSTreeEdge text vEnd uLen vLen (offset + 1) rest).ret with
        | none =>
          rw [hret] at hrec
          obtain ⟨ht, hnp1, hnp2⟩ := hrec
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [hdrop, ha, List.cons_prefix_cons]; rintro ⟨_, hp⟩; exact hnp1 hp
          · rw [hdrop, ha, List.cons_prefix_cons]; rintro ⟨_, hp⟩; exact hnp2 hp
        | some rem' =>
          rw [hret] at hrec
          cases rem' with
          | nil =>
            obtain ⟨ht, hp⟩ := hrec
            refine ⟨by simp; omega, ?_⟩
            rw [hdrop, ha]; exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩
          | cons b bs =>
            obtain ⟨ht, heq⟩ := hrec
            refine ⟨by simp at ht ⊢; omega, ?_⟩
            rw [hdrop, ha, List.cons_append, heq]
      · have hbeq : (some (edgeLabel[offset]'(by omega)) == some a) = false := by
          simp [ha]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        refine ⟨by simp, ?_, ?_⟩
        · rw [hdrop, List.cons_prefix_cons]; rintro ⟨heq, _⟩; exact ha heq.symm
        · rw [hdrop, List.cons_prefix_cons]; rintro ⟨heq, _⟩; exact ha heq
    · simp only [hlt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hdrop_nil : edgeLabel.drop offset = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨by simp, by simp [hdrop_nil]⟩

/-- Traverse `STree(⊥ :: T)` from explicit node `u` along reversed pattern suffix `rem`, tracking
the solid-path leaf label `q` via `O(1)` dashed-edge lookups (`main.tex:548-554`). -/
@[expose] def mrmTraverse (st : OnlineSTree (WithBot α)) (lct : LCTState) :
    ℕ → ℕ → ℕ → List (WithBot α) → TimeM ℕ (Option ℕ)
  | _, _, q, [] => pure (some q)
  | 0, _, _, _ :: _ => pure none
  | fuel + 1, u, q, a :: rest => do
    let und := OnlineSTree.getNode st.nodes u
    TimeM.tick (AVLMap.lookupCost a und.children + 1)
    match AVLMap.lookup a und.children with
    | none => pure none
    | some v =>
      let vnd := OnlineSTree.getNode st.nodes v
      let q' := (lct.dashedLabel.getD v none).getD q
      let mRes := matchSTreeEdge st.text vnd.firstEndPos und.len vnd.len 0 (a :: rest)
      TimeM.tick mRes.time
      match mRes.ret with
      | none => pure none
      | some [] => pure (some q')
      | some rem' => mrmTraverse st lct fuel v q' rem'

/-- Executable Most Recent Match (MRM) data structure (`prop:mrm`, `main.tex:531-558`),
maintaining `LCST(⊥ :: T)` online. -/
structure MRMState (α : Type*) where
  /-- Underlying `LCST` state on `withSentinel T = ⊥ :: T.map some`. -/
  lcst : LCSTState (WithBot α)

namespace MRMState

/-- Initial empty-text MRM state holding `LCST([⊥])`. -/
@[expose] def init : MRMState α :=
  { lcst := (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1 }

/-- Working space of `MRMState`. -/
@[expose] def spaceSize (s : MRMState α) : ℕ :=
  s.lcst.spaceSize

/-- `append(c)`: update the text `T` to `T ++ [c]` (`main.tex:534`). -/
@[expose] def append (s : MRMState α) (c : α) : TimeM ℕ (MRMState α) := do
  let (lcst', _) ← LCSTState.step s.lcst (WithBot.some c)
  pure { lcst := lcst' }

/-- Stream characters of `S` via `append`. -/
@[expose] def buildFrom (s : MRMState α) : List α → TimeM ℕ (MRMState α)
  | [] => pure s
  | c :: cs => do
    let s' ← append s c
    buildFrom s' cs

/-- Build `MRMState` online by appending characters of `T` one by one. -/
@[expose] def buildOnline (T : List α) : TimeM ℕ (MRMState α) :=
  buildFrom init T

/-- `find(P)`: return the starting position of the rightmost occurrence of `P` in `T`, or `none`
if `P` does not occur in `T` (`main.tex:535, 548-555`). -/
@[expose] def find (s : MRMState α) (P : List α) : TimeM ℕ (Option ℕ) :=
  if P.isEmpty then do
    TimeM.tick 1
    pure (some (s.lcst.st.text.size - 1))
  else do
    let q0 := s.lcst.st.text.size - 1
    let patRev := (P.map WithBot.some).reverse
    let ans ← mrmTraverse s.lcst.st s.lcst.lct P.length 0 q0 patRev
    pure (ans.map (fun j => j - P.length))

/-- Invariant asserting `s.lcst` represents `LCST(⊥ :: T)`. -/
def Inv (s : MRMState α) (T : List α) : Prop :=
  LCSTInv s.lcst (withSentinel T)

theorem inv_init : Inv (init : MRMState α) [] := by
  have h0 := (lcstInv_empty (α := WithBot α)).1
  have h1 := lcst_step_spec_base h0 (⊥ : WithBot α)
  simpa [Inv, init, withSentinel_nil] using h1.1

theorem Inv.spaceSize_le {s : MRMState α} {T : List α} (h : Inv s T) :
    s.spaceSize ≤ 14 * T.length + 17 := by
  have h1 := LCSTInv.spaceSize_le h
  rw [withSentinel_length] at h1
  unfold spaceSize; omega

/-- Helper: edge character formula relating `OnlineSTree.nodeStr` and `st.text`. -/
private theorem nodeStr_drop_getElem {st : OnlineSTree (WithBot α)} {W : List (WithBot α)}
    (hST : st.Inv W) {u v : ℕ} (hv : v < st.nodes.size)
    (hpar : (OnlineSTree.getNode st.nodes v).parent = some u) :
    let uLen := (OnlineSTree.getNode st.nodes u).len
    let vLen := (OnlineSTree.getNode st.nodes v).len
    let vEnd := (OnlineSTree.getNode st.nodes v).firstEndPos
    let edgeLabel := (OnlineSTree.nodeStr st v).drop uLen
    edgeLabel.length = vLen - uLen ∧
    ∀ (k : ℕ) (hk : k < vLen - uLen),
      st.text[vEnd - 1 - (uLen + k)]? = some (edgeLabel[k]'(by
        simp only [edgeLabel, List.length_drop, OnlineSTree.length_nodeStr,
          hST.length_longestWord hv]; omega)) := by
  have hbounds := hST.bounds v hv
  have hlt_len : (OnlineSTree.getNode st.nodes u).len < (OnlineSTree.getNode st.nodes v).len :=
    ((hST.parent_wf v hv).2 u hpar).2
  have hlen_ns : (OnlineSTree.nodeStr st v).length = (OnlineSTree.getNode st.nodes v).len := by
    rw [OnlineSTree.length_nodeStr, hST.length_longestWord hv]
  have hlen_ed : ((OnlineSTree.nodeStr st v).drop (OnlineSTree.getNode st.nodes u).len).length =
      (OnlineSTree.getNode st.nodes v).len - (OnlineSTree.getNode st.nodes u).len := by
    rw [List.length_drop, hlen_ns]
  refine ⟨hlen_ed, fun k hk => ?_⟩
  have hidx_lt : (OnlineSTree.getNode st.nodes v).firstEndPos - 1 -
      ((OnlineSTree.getNode st.nodes u).len + k) < st.text.size := by
    have htxt : st.text.size = W.length := by rw [← hST.text_eq]; rfl
    omega
  rw [Array.getElem?_eq_getElem hidx_lt]
  congr 1
  rw [List.getElem_drop]
  simp only [OnlineSTree.nodeStr_eq_reverse_longestWord, List.getElem_reverse]
  have hlw_len : (OnlineSTree.longestWord st v).length = (OnlineSTree.getNode st.nodes v).len :=
    hST.length_longestWord hv
  have hpos_lw : (OnlineSTree.longestWord st v).length - 1 -
      ((OnlineSTree.getNode st.nodes u).len + k) < (OnlineSTree.longestWord st v).length := by
    omega
  change st.text[(OnlineSTree.getNode st.nodes v).firstEndPos - 1 -
      ((OnlineSTree.getNode st.nodes u).len + k)]'hidx_lt =
    (OnlineSTree.longestWord st v)[(OnlineSTree.longestWord st v).length - 1 -
      ((OnlineSTree.getNode st.nodes u).len + k)]'hpos_lw
  have hget_lw : (OnlineSTree.longestWord st v)[(OnlineSTree.longestWord st v).length - 1 -
      ((OnlineSTree.getNode st.nodes u).len + k)]'hpos_lw =
      st.text.toList[(OnlineSTree.getNode st.nodes v).firstEndPos -
        (OnlineSTree.getNode st.nodes v).len +
        ((OnlineSTree.longestWord st v).length - 1 -
          ((OnlineSTree.getNode st.nodes u).len + k))]'(by
        have htxt : st.text.toList.length = W.length := by rw [hST.text_eq]
        omega) := by
    simp only [OnlineSTree.longestWord_eq_drop_take, List.getElem_drop, List.getElem_take]
  rw [hget_lw]
  have hget_arr : st.text[(OnlineSTree.getNode st.nodes v).firstEndPos - 1 -
      ((OnlineSTree.getNode st.nodes u).len + k)]'hidx_lt =
      st.text.toList[(OnlineSTree.getNode st.nodes v).firstEndPos - 1 -
        ((OnlineSTree.getNode st.nodes u).len + k)]'(by simpa using hidx_lt) := rfl
  rw [hget_arr]
  congr 1
  omega

/-- Helper: under `LCSTInv ⟨st, lct⟩ W`, updating `q` along suffix-tree edge `(u, v)` yields
exact `nodeLastPos W (nodeStr st v) = some q'`. -/
private theorem dashedLabel_update_spec {st : OnlineSTree (WithBot α)} {lct : LCTState}
    {W : List (WithBot α)} (hInv : LCSTInv ⟨st, lct⟩ W) (hS : HasLeadingSentinel W)
    {u v q : ℕ} (hu : u < st.nodes.size) (hv : v < st.nodes.size)
    (hpar : (OnlineSTree.getNode st.nodes v).parent = some u)
    (hq : nodeLastPos W (OnlineSTree.nodeStr st u) = some q) :
    nodeLastPos W (OnlineSTree.nodeStr st v) = some ((lct.dashedLabel.getD v none).getD q) := by
  have hdl := hInv.dashedLabel_spec hS hv hpar
  cases hget : lct.dashedLabel.getD v none with
  | some j =>
    simp only [Option.getD_some]
    exact ((hdl.1 j).mp hget).2
  | none =>
    simp only [Option.getD_none]
    have hsol : lcstIsSolid W (W.length - 1)
        (OnlineSTree.nodeStr st u) (OnlineSTree.nodeStr st v) := hdl.2.mp hget
    have hWpos : 0 < W.length := hS.length_pos
    have hpreW : prefixOf W (W.length - 1) = W := by
      simp only [prefixOf]; rw [show W.length - 1 + 1 = W.length by omega, List.take_length]
    have hedge : IsSTreeEdge (prefixOf W (W.length - 1))
        (OnlineSTree.nodeStr st u) (OnlineSTree.nodeStr st v) := by
      rw [hpreW]; exact (hInv.st_inv.parent_iff_isSTreeEdge hS hu hv).mp hpar
    have heq := (lcst_edge_lastpos hS (i := W.length - 1) (by omega) hedge).mp hsol
    rw [hpreW] at heq
    exact heq.symm.trans hq

/-- Helper: child lookup in `STree(W)` along first edge character `a` is unique and complete. -/
private theorem child_of_prefix_spec {st : OnlineSTree (WithBot α)} {W : List (WithBot α)}
    (hST : st.Inv W) (hS : HasLeadingSentinel W) {u : ℕ} (hu : u < st.nodes.size)
    {a : WithBot α} {rest : List (WithBot α)}
    (hocc : (endPos W (OnlineSTree.nodeStr st u ++ a :: rest).reverse).Nonempty) :
    ∃ v < st.nodes.size,
      AVLMap.lookup a (OnlineSTree.getNode st.nodes u).children = some v ∧
      (OnlineSTree.getNode st.nodes v).parent = some u ∧
      (OnlineSTree.nodeStr st u ++ a :: rest <+: OnlineSTree.nodeStr st v ∨
        OnlineSTree.nodeStr st v <+: OnlineSTree.nodeStr st u ++ a :: rest) := by
  set pat := OnlineSTree.nodeStr st u ++ a :: rest
  obtain ⟨w, ⟨hw_exp, hpat_w, hwmin⟩, _⟩ := existsUnique_lowerEndpoint hS (w := pat) hocc
  obtain ⟨z, hz_lt, hz_str⟩ := hST.exists_node_of_explicit hS hw_exp
  -- Walk up from `z` while parent has length `> u.len` to find direct child `v` of `u` on `u ⇝ z`.
  have hwalk : ∀ d, ∀ y < st.nodes.size,
      (OnlineSTree.getNode st.nodes y).len - (OnlineSTree.getNode st.nodes u).len ≤ d →
      OnlineSTree.nodeStr st u <+: OnlineSTree.nodeStr st y →
      (OnlineSTree.getNode st.nodes u).len < (OnlineSTree.getNode st.nodes y).len →
      ∃ v < st.nodes.size,
        (OnlineSTree.getNode st.nodes v).parent = some u ∧
        OnlineSTree.nodeStr st v <+: OnlineSTree.nodeStr st y := by
    intro d
    induction d with
    | zero => intro y _ hd _ hlt; omega
    | succ d ih =>
      intro y hy hd huy hlt
      have hy0 : y ≠ 0 := fun h0 => by subst h0; rw [hST.root_len] at hlt; omega
      obtain ⟨p, hp⟩ : ∃ p, (OnlineSTree.getNode st.nodes y).parent = some p := by
        cases hpar : (OnlineSTree.getNode st.nodes y).parent with
        | none => exact absurd ((hST.parent_wf y hy).1.mpr hpar) hy0
        | some p => exact ⟨p, rfl⟩
      have hp_lt := ((hST.parent_wf y hy).2 p hp).1
      have hp_len := ((hST.parent_wf y hy).2 p hp).2
      have hpy : OnlineSTree.nodeStr st p <+: OnlineSTree.nodeStr st y :=
        List.reverse_prefix.mpr (hST.parent_isSuffix y hy p hp)
      rcases List.prefix_or_prefix_of_prefix huy hpy with hup | hpu
      · by_cases hpu_eq : (OnlineSTree.getNode st.nodes p).len =
            (OnlineSTree.getNode st.nodes u).len
        · have hstr_eq : OnlineSTree.nodeStr st u = OnlineSTree.nodeStr st p :=
            hup.eq_of_length (by
              simp [OnlineSTree.length_nodeStr, hST.length_longestWord hu,
                hST.length_longestWord hp_lt, hpu_eq])
          have hpu_id : p = u := hST.nodeStr_inj hp_lt hu hstr_eq.symm
          exact ⟨y, hy, by rw [hp, hpu_id], List.prefix_refl _⟩
        · have hup_lt : (OnlineSTree.getNode st.nodes u).len <
              (OnlineSTree.getNode st.nodes p).len := by
            have := hup.length_le
            simp only [OnlineSTree.length_nodeStr, hST.length_longestWord hu,
              hST.length_longestWord hp_lt] at this
            omega
          obtain ⟨v, hv_lt, hv_par, hvp⟩ := ih p hp_lt (by omega) hup hup_lt
          exact ⟨v, hv_lt, hv_par, hvp.trans hpy⟩
      · have hedge_py := (hST.parent_iff_isSTreeEdge hS hp_lt hy).mp hp
        rcases hedge_py.minimal _ (hST.nodeStr_explicit hS hu) hpu huy with hEq | hEq
        · have hpu_id : p = u := hST.nodeStr_inj hp_lt hu hEq.symm
          exact ⟨y, hy, by rw [hp, hpu_id], List.prefix_refl _⟩
        · exfalso
          have h1 := congrArg List.length hEq
          simp only [OnlineSTree.length_nodeStr, hST.length_longestWord hu,
            hST.length_longestWord hy] at h1
          omega
  have huz : OnlineSTree.nodeStr st u <+: OnlineSTree.nodeStr st z :=
    (List.prefix_append _ _).trans (hz_str.symm ▸ hpat_w)
  have hu_lt_z : (OnlineSTree.getNode st.nodes u).len < (OnlineSTree.getNode st.nodes z).len := by
    have h1 := (hz_str.symm ▸ hpat_w).length_le
    simp only [pat, List.length_append, List.length_cons, OnlineSTree.length_nodeStr,
      hST.length_longestWord hu, hST.length_longestWord hz_lt] at h1
    omega
  obtain ⟨v, hv_lt, hv_par, hvz⟩ := hwalk _ z hz_lt le_rfl huz hu_lt_z
  have hchar_v : W[(OnlineSTree.getNode st.nodes v).firstEndPos -
      (OnlineSTree.getNode st.nodes u).len - 1]? = some a := by
    have hv_ed := nodeStr_drop_getElem hST hv_lt hv_par
    have hlt_v : (OnlineSTree.getNode st.nodes u).len < (OnlineSTree.getNode st.nodes v).len :=
      ((hST.parent_wf v hv_lt).2 u hv_par).2
    have h0 := hv_ed.2 0 (by omega)
    have hidx : (OnlineSTree.getNode st.nodes v).firstEndPos - 1 -
        ((OnlineSTree.getNode st.nodes u).len + 0) =
        (OnlineSTree.getNode st.nodes v).firstEndPos -
        (OnlineSTree.getNode st.nodes u).len - 1 := by omega
    rw [hidx, ← Array.getElem?_toList, hST.text_eq] at h0
    rw [h0]
    congr 1
    simp only [List.getElem_drop, Nat.add_zero]
    have hlen_u : (OnlineSTree.nodeStr st u).length = (OnlineSTree.getNode st.nodes u).len := by
      rw [OnlineSTree.length_nodeStr, hST.length_longestWord hu]
    have hget_z : (OnlineSTree.nodeStr st z)[(OnlineSTree.getNode st.nodes u).len]'(by
        rw [OnlineSTree.length_nodeStr, hST.length_longestWord hz_lt]; omega) =
        (OnlineSTree.nodeStr st v)[(OnlineSTree.getNode st.nodes u).len]'(by
          rw [OnlineSTree.length_nodeStr, hST.length_longestWord hv_lt]; omega) := by
      obtain ⟨t, ht⟩ := hvz
      simp only [← ht]
      exact List.getElem_append_left (by
        rw [OnlineSTree.length_nodeStr, hST.length_longestWord hv_lt]; omega)
    have hget_pat : (OnlineSTree.nodeStr st z)[(OnlineSTree.getNode st.nodes u).len]'(by
        rw [OnlineSTree.length_nodeStr, hST.length_longestWord hz_lt]; omega) = a := by
      have hpw : pat <+: OnlineSTree.nodeStr st z := hz_str.symm ▸ hpat_w
      have h1 : (OnlineSTree.nodeStr st z)[(OnlineSTree.getNode st.nodes u).len]'(by
          rw [OnlineSTree.length_nodeStr, hST.length_longestWord hz_lt]; omega) =
          pat[(OnlineSTree.getNode st.nodes u).len]'(by simp [pat, hlen_u]) := by
        obtain ⟨t, ht⟩ := hpw
        simp only [← ht]
        exact List.getElem_append_left (by simp [pat, hlen_u])
      rw [h1]
      simp [pat, List.getElem_append_right (by omega : (OnlineSTree.nodeStr st u).length ≤
        (OnlineSTree.getNode st.nodes u).len), hlen_u]
    exact hget_z.symm.trans hget_pat
  have hlookup : AVLMap.lookup a (OnlineSTree.getNode st.nodes u).children = some v :=
    (hST.children_spec u hu a v).mpr ⟨hv_lt, hv_par, hchar_v⟩
  exact ⟨v, hv_lt, hlookup, hv_par, List.prefix_or_prefix_of_prefix (hz_str.symm ▸ hpat_w) hvz⟩

/-- Exact correctness and `O(|rem| log (maxOutDeg + 2))` time bound of `mrmTraverse`. -/
private theorem mrmTraverse_spec {st : OnlineSTree (WithBot α)} {lct : LCTState}
    {W : List (WithBot α)} (hInv : LCSTInv ⟨st, lct⟩ W) (hS : HasLeadingSentinel W)
    {D : ℕ} (hD : ∀ v < st.nodes.size, (OnlineSTree.getNode st.nodes v).children.size ≤ D) :
    ∀ (fuel u q : ℕ) (rem : List (WithBot α)),
      rem.length ≤ fuel →
      u < st.nodes.size →
      nodeLastPos W (OnlineSTree.nodeStr st u) = some q →
      let res := mrmTraverse st lct fuel u q rem
      res.ret = nodeLastPos W (OnlineSTree.nodeStr st u ++ rem) ∧
      res.time ≤ rem.length * (2 * Nat.log 2 (D + 1) + 3) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u q rem hrem _ hq
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [mrmTraverse, hq]
  | succ fuel ih =>
    intro u q rem hrem hu hq
    cases rem with
    | nil =>
      simp [mrmTraverse, hq]
    | cons a rest =>
      have hval_ch : (OnlineSTree.getNode st.nodes u).children.Valid :=
        (hInv.st_inv.valid_maps u hu).2
      have hcost_le : AVLMap.lookupCost a (OnlineSTree.getNode st.nodes u).children ≤
          2 * Nat.log 2 (D + 1) + 1 := by
        have h1 := AVLMap.lookupCost_le hval_ch a
        have h2 : (OnlineSTree.getNode st.nodes u).children.size + 1 ≤ D + 1 := by
          have := hD u hu; omega
        have h3 := Nat.log_mono_right (b := 2) h2
        omega
      set C := 2 * Nat.log 2 (D + 1) + 3
      have hC_ge : 3 ≤ C := by omega
      unfold mrmTraverse
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      cases hlu : AVLMap.lookup a (OnlineSTree.getNode st.nodes u).children with
      | none =>
        simp only [TimeM.ret_pure, TimeM.time_pure]
        refine ⟨?_, ?_⟩
        · symm
          rw [nodeLastPos_eq_lastPos_reverse]
          by_contra hne
          have hsome : (lastPos W (OnlineSTree.nodeStr st u ++ a :: rest).reverse).isSome := by
            cases h : lastPos W (OnlineSTree.nodeStr st u ++ a :: rest).reverse with
            | none => exact absurd h hne
            | some _ => rfl
          have hocc : (endPos W (OnlineSTree.nodeStr st u ++ a :: rest).reverse).Nonempty :=
            endPos_nonempty_iff_isInfix.mpr ((lastPos_isSome_iff_isInfix hS.length_pos).mp hsome)
          obtain ⟨v, _, hlu', _, _⟩ := child_of_prefix_spec hInv.st_inv hS hu hocc
          rw [hlu] at hlu'; simp at hlu'
        · have h1 : C ≤ (a :: rest).length * C := Nat.le_mul_of_pos_left C (by simp)
          omega
      | some v =>
        obtain ⟨hv_lt, hpar, _⟩ := (hInv.st_inv.children_spec u hu a v).mp hlu
        have hq' : nodeLastPos W (OnlineSTree.nodeStr st v) =
            some ((lct.dashedLabel.getD v none).getD q) :=
          dashedLabel_update_spec hInv hS hu hv_lt hpar hq
        have hu_lt_v : (OnlineSTree.getNode st.nodes u).len <
            (OnlineSTree.getNode st.nodes v).len :=
          ((hInv.st_inv.parent_wf v hv_lt).2 u hpar).2
        have huv_pref : OnlineSTree.nodeStr st u <+: OnlineSTree.nodeStr st v :=
          List.reverse_prefix.mpr (hInv.st_inv.parent_isSuffix v hv_lt u hpar)
        have hlen_u : (OnlineSTree.nodeStr st u).length = (OnlineSTree.getNode st.nodes u).len := by
          rw [OnlineSTree.length_nodeStr, hInv.st_inv.length_longestWord hu]
        have hns_v_split : OnlineSTree.nodeStr st v =
            OnlineSTree.nodeStr st u ++
              (OnlineSTree.nodeStr st v).drop (OnlineSTree.getNode st.nodes u).len := by
          have h1 := List.prefix_iff_eq_take.mp huv_pref
          rw [hlen_u] at h1
          conv_lhs => rw [← List.take_append_drop (OnlineSTree.getNode st.nodes u).len
            (OnlineSTree.nodeStr st v), ← h1]
        have hed := nodeStr_drop_getElem hInv.st_inv hv_lt hpar
        have hm := matchSTreeEdge_spec st.text (OnlineSTree.getNode st.nodes v).firstEndPos
          (OnlineSTree.getNode st.nodes u).len (OnlineSTree.getNode st.nodes v).len
          ((OnlineSTree.nodeStr st v).drop (OnlineSTree.getNode st.nodes u).len)
          hed.1 hed.2 0 (a :: rest) (Nat.zero_le _)
        simp only [List.drop_zero] at hm
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        cases hmr : (matchSTreeEdge st.text (OnlineSTree.getNode st.nodes v).firstEndPos
            (OnlineSTree.getNode st.nodes u).len (OnlineSTree.getNode st.nodes v).len
            0 (a :: rest)).ret with
        | none =>
          rw [hmr] at hm
          obtain ⟨ht_m, hnp1, hnp2⟩ := hm
          simp only [TimeM.ret_pure, TimeM.time_pure]
          refine ⟨?_, ?_⟩
          · symm; rw [nodeLastPos_eq_lastPos_reverse]
            by_contra hne
            have hsome : (lastPos W (OnlineSTree.nodeStr st u ++ a :: rest).reverse).isSome := by
              cases h : lastPos W (OnlineSTree.nodeStr st u ++ a :: rest).reverse with
              | none => exact absurd h hne
              | some _ => rfl
            have hocc : (endPos W (OnlineSTree.nodeStr st u ++ a :: rest).reverse).Nonempty :=
              endPos_nonempty_iff_isInfix.mpr ((lastPos_isSome_iff_isInfix hS.length_pos).mp hsome)
            obtain ⟨v', _, hlu', _, hcmp⟩ := child_of_prefix_spec hInv.st_inv hS hu hocc
            have hv_eq : v' = v := Option.some.inj (hlu'.symm.trans hlu)
            subst hv_eq
            rw [hns_v_split] at hcmp
            rcases hcmp with h1 | h2
            · exact hnp1 ((List.prefix_append_right_inj _).mp h1)
            · exact hnp2 ((List.prefix_append_right_inj _).mp h2)
          · simp only [List.length_cons] at ht_m ⊢
            have h1 : (rest.length + 1) * C = C + rest.length * C := by ring
            have h2 : rest.length ≤ rest.length * C := Nat.le_mul_of_pos_right _ (by omega)
            omega
        | some rem' =>
          rw [hmr] at hm
          cases rem' with
          | nil =>
            obtain ⟨ht_m, hpref_ed⟩ := hm
            simp only [TimeM.ret_pure, TimeM.time_pure]
            have hpat_v : OnlineSTree.nodeStr st u ++ a :: rest <+: OnlineSTree.nodeStr st v := by
              rw [hns_v_split]
              exact (List.prefix_append_right_inj _).mpr hpref_ed
            have hedge_uv : IsSTreeEdge W (OnlineSTree.nodeStr st u) (OnlineSTree.nodeStr st v) :=
              (hInv.st_inv.parent_iff_isSTreeEdge hS hu hv_lt).mp hpar
            have hlp_eq := nodeLastPos_eq_of_on_edge hS hedge_uv (List.prefix_append _ _) hpat_v
              (by simp)
            refine ⟨hq'.symm.trans hlp_eq.symm, ?_⟩
            simp only [List.length_cons] at ht_m ⊢
            have h1 : (rest.length + 1) * C = C + rest.length * C := by ring
            have h2 : rest.length ≤ rest.length * C := Nat.le_mul_of_pos_right _ (by omega)
            omega
          | cons b bs =>
            obtain ⟨ht_m, hconcat⟩ := hm
            have hlen_ed : 1 ≤ ((OnlineSTree.nodeStr st v).drop
                (OnlineSTree.getNode st.nodes u).len).length := by
              rw [hed.1]
              exact Nat.sub_pos_of_lt hu_lt_v
            have hlen_conc := congrArg List.length hconcat
            simp only [List.length_append, List.length_cons] at hlen_conc
            have hrem'_le : (b :: bs).length ≤ fuel := by simp at hrem ⊢; omega
            have hrec := ih v ((lct.dashedLabel.getD v none).getD q) (b :: bs) hrem'_le hv_lt hq'
            have hpat_eq : OnlineSTree.nodeStr st u ++ a :: rest =
                OnlineSTree.nodeStr st v ++ (b :: bs) := by
              rw [hns_v_split, List.append_assoc, hconcat]
            dsimp only
            refine ⟨hrec.1.trans (by rw [hpat_eq]), ?_⟩
            have hconsumed : 1 ≤
                (matchSTreeEdge st.text (OnlineSTree.getNode st.nodes v).firstEndPos
                  (OnlineSTree.getNode st.nodes u).len (OnlineSTree.getNode st.nodes v).len
                  0 (a :: rest)).time := by
              simp only [List.length_cons] at ht_m; omega
            have ht_rec := hrec.2
            set d := (matchSTreeEdge st.text (OnlineSTree.getNode st.nodes v).firstEndPos
                (OnlineSTree.getNode st.nodes u).len (OnlineSTree.getNode st.nodes v).len
                0 (a :: rest)).time
            have hd_mul : d + (C - 1) ≤ d * C := by
              have : 1 * (C - 1) ≤ d * (C - 1) := Nat.mul_le_mul_right _ hconsumed
              have : d * C = d + d * (C - 1) := by
                have hC1 : C = 1 + (C - 1) := by omega
                conv_lhs => rw [hC1, Nat.mul_add, Nat.mul_one]
              omega
            have hsum_len : d + (b :: bs).length = (a :: rest).length := ht_m
            have hmul_split : (a :: rest).length * C = d * C + (b :: bs).length * C := by
              rw [← hsum_len, Nat.add_mul]
            omega

/-- Exact specification of `MRMState.find` under any out-degree cap `D` (`D = T.toFinset.card + 1`
or `D = Fintype.card α + 1`). -/
theorem find_spec {s : MRMState α} {T : List α} (h : Inv s T) (P : List α)
    {D : ℕ} (hD : ∀ v < s.lcst.st.nodes.size,
      (OnlineSTree.getNode s.lcst.st.nodes v).children.size ≤ D) :
    IsRightmostMatch T P (find s P).ret ∧
    (find s P).time ≤ (P.length + 1) * (2 * Nat.log 2 (D + 1) + 3) := by
  have hS : HasLeadingSentinel (withSentinel T) :=
    hasLeadingSentinel_cons_fresh (fun _ => WithBot.coe_ne_bot) T
  have htxt : s.lcst.st.text.size = T.length + 1 := by
    have := congrArg List.length h.st_inv.text_eq
    simpa [withSentinel_length] using this
  cases P with
  | nil =>
    unfold find
    simp only [List.isEmpty_nil, ↓reduceIte, htxt, Nat.add_sub_cancel, TimeM.ret_bind,
      TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    exact ⟨isRightmostMatch_nil T, by simp only [List.length_nil, zero_add, one_mul]; omega⟩
  | cons p ps =>
    unfold find
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, htxt, Nat.add_sub_cancel,
      TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    have hroot_str : OnlineSTree.nodeStr s.lcst.st 0 = [] :=
      List.eq_nil_of_length_eq_zero (by
        rw [OnlineSTree.length_nodeStr, h.st_inv.length_longestWord h.st_inv.root_pos,
          h.st_inv.root_len])
    have hq0 : nodeLastPos (withSentinel T) (OnlineSTree.nodeStr s.lcst.st 0) = some T.length := by
      rw [hroot_str, nodeLastPos_nil hS.length_pos, withSentinel_length]
      simp
    have htr := mrmTraverse_spec h hS hD (p :: ps).length 0 T.length
      ((p :: ps).map WithBot.some).reverse (by simp) h.st_inv.root_pos hq0
    rw [hroot_str, List.nil_append] at htr
    have hlp_ws : nodeLastPos (withSentinel T) ((p :: ps).map WithBot.some).reverse =
        (lastPos T (p :: ps)).map (· + 1) := by
      rw [nodeLastPos_reverse]
      exact lastPos_withSentinel_map (List.cons_ne_nil p ps)
    refine ⟨?_, ?_⟩
    · rw [isRightmostMatch_iff_lastPos (List.cons_ne_nil p ps), htr.1, hlp_ws, Option.map_map]
      cases lastPos T (p :: ps) with
      | none => rfl
      | some j => simp [Function.comp_def]
    · have h1 := htr.2
      simp only [List.length_reverse, List.length_map, List.length_cons] at h1
      have hle : (ps.length + 1) * (2 * Nat.log 2 (D + 1) + 3) ≤
          (ps.length + 1 + 1) * (2 * Nat.log 2 (D + 1) + 3) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      simpa using h1.trans hle

end MRMState

/-- **Proposition 2 (`prop:mrm`, `main.tex:540-558`)**:
Using the link-cut suffix tree `LCST`, `MRMState` solves the online Most Recent Match (MRM)
problem over any string `T : List α` of length `n` with:
1. `O(n log n)` total update time (`≤ (n + 1) * (78 * Nat.log 2 (n + 3) + 174)`) and `O(n)`
   working space (`≤ 14 * n + 17`) across all character appends;
2. Exact rightmost-match query answers `IsRightmostMatch T P (s.find P).ret` for every pattern
   `P : List α` of length `m`, in `O(m log min{σ, n})` time
   (`≤ (m + 1) * (2 * Nat.log 2 (T.toFinset.card + 2) + 3)`) — and in `O(m log σ)` time
   (`≤ (m + 1) * (2 * Nat.log 2 (Fintype.card α + 2) + 3)`) whenever `[Fintype α]`. -/
theorem mrm_complexity (T : List α) :
    let res := MRMState.buildOnline T
    let sFin := res.ret
    MRMState.Inv sFin T ∧
    sFin.spaceSize ≤ 14 * T.length + 17 ∧
    res.time ≤ (T.length + 1) * (78 * Nat.log 2 (T.length + 3) + 174) ∧
    (∀ P : List α,
      IsRightmostMatch T P (sFin.find P).ret ∧
      (sFin.find P).time ≤ (P.length + 1) * (2 * Nat.log 2 (T.toFinset.card + 2) + 3)) := by
  have hbuild_eq : ∀ (s : MRMState α) (S : List α),
      (MRMState.buildFrom s S).ret.lcst = (LCSTState.buildFrom s.lcst (S.map WithBot.some)).ret ∧
      (MRMState.buildFrom s S).time = (LCSTState.buildFrom s.lcst (S.map WithBot.some)).time := by
    intro s S
    induction S generalizing s with
    | nil => simp [MRMState.buildFrom, LCSTState.buildFrom_nil]
    | cons c cs ih =>
      simp only [MRMState.buildFrom, MRMState.append, List.map_cons, LCSTState.buildFrom_cons,
        TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
      have h1 := ih { lcst := (LCSTState.step s.lcst (WithBot.some c)).ret.1 }
      dsimp only at h1
      exact ⟨h1.1, by omega⟩
  have hlcst_eq : (MRMState.buildOnline T).ret.lcst =
      (LCSTState.buildOnline (withSentinel T)).ret := by
    unfold MRMState.buildOnline MRMState.init
    rw [LCSTState.buildOnline_eq, (hbuild_eq _ T).1, withSentinel_eq_cons_map,
      LCSTState.buildFrom_cons]
    simp [TimeM.ret_bind]
  have htime_le : (MRMState.buildOnline T).time ≤
      (LCSTState.buildOnline (withSentinel T)).time := by
    unfold MRMState.buildOnline MRMState.init
    rw [LCSTState.buildOnline_eq, (hbuild_eq _ T).2, withSentinel_eq_cons_map,
      LCSTState.buildFrom_cons]
    simp [TimeM.time_bind]
  have hThm2 := lcst_online_complexity (withSentinel T)
    (hasLeadingSentinel_cons_fresh (fun _ => WithBot.coe_ne_bot) T)
  have hInv : MRMState.Inv (MRMState.buildOnline T).ret T := by
    unfold MRMState.Inv; rw [hlcst_eq]; exact hThm2.1
  have hlen_ws : (withSentinel T).length = T.length + 1 := withSentinel_length T
  have htime : (MRMState.buildOnline T).time ≤
      (T.length + 1) * (78 * Nat.log 2 (T.length + 3) + 174) := by
    have h1 := hThm2.2.2.1
    rw [hlen_ws] at h1
    exact htime_le.trans (by simpa [Nat.add_assoc] using h1)
  have hD : ∀ v < (MRMState.buildOnline T).ret.lcst.st.nodes.size,
      (OnlineSTree.getNode (MRMState.buildOnline T).ret.lcst.st.nodes v).children.size ≤
        T.toFinset.card + 1 := by
    intro v hv
    have hsub : (OnlineSTree.getNode (MRMState.buildOnline T).ret.lcst.st.nodes v).children.keys ⊆
        insert (⊥ : WithBot α) (T.toFinset.image WithBot.some) := by
      intro x hx
      have hmem := hInv.st_inv.children_keys_mem v hv x hx
      rw [mem_withSentinel_iff] at hmem
      simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
      exact hmem
    have h1 := AVLMap.size_le_card_of_keys_subset (hInv.st_inv.valid_maps v hv).2 hsub
    have hcard : (insert (⊥ : WithBot α) (T.toFinset.image WithBot.some)).card ≤
        T.toFinset.card + 1 := by
      have hci := Finset.card_image_le (f := WithBot.some) (s := T.toFinset)
      exact (Finset.card_insert_le _ _).trans (by omega)
    exact h1.trans hcard
  exact ⟨hInv, hInv.spaceSize_le, htime, fun P => MRMState.find_spec hInv P hD⟩

/-- Finite-alphabet corollary of Proposition 2 (`prop:mrm`, `main.tex:540-542`):
explicit `O(m log σ)` query time bound in terms of `σ = Fintype.card α`. -/
theorem mrm_query_time_fintype [Fintype α] {s : MRMState α} {T : List α}
    (h : MRMState.Inv s T) (P : List α) :
    IsRightmostMatch T P (s.find P).ret ∧
    (s.find P).time ≤ (P.length + 1) * (2 * Nat.log 2 (Fintype.card α + 2) + 3) := by
  have hD : ∀ v < s.lcst.st.nodes.size,
      (OnlineSTree.getNode s.lcst.st.nodes v).children.size ≤ Fintype.card α + 1 := by
    intro v hv
    have hsub : (OnlineSTree.getNode s.lcst.st.nodes v).children.keys ⊆
        insert (⊥ : WithBot α) (Finset.univ.image WithBot.some) := by
      intro x _
      cases x with
      | bot => simp
      | coe a => simp
    have h1 := AVLMap.size_le_card_of_keys_subset (h.st_inv.valid_maps v hv).2 hsub
    have hcard : (insert (⊥ : WithBot α) (Finset.univ.image WithBot.some)).card ≤
        Fintype.card α + 1 :=
      (Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (f := WithBot.some) (s := (Finset.univ : Finset α))
        simpa [Finset.card_univ] using this)
    exact h1.trans hcard
  exact MRMState.find_spec h P hD

end MRM

end Papers.arxiv_2607_00612
