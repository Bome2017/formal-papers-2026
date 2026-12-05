module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.ComplexityNPHard
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Certificate Verifier for the Sregex Word Problem (Section 5, `lem:inNP`)

This module defines the RPN parse-tree reconstruction, certificate format (`FullCert`), canonical
decoder (`fullCertDecoder`), and deterministic polynomial-time verifier (`checkFullCert`) used to
prove Lemma `lem:inNP` (`main.tex:748-753`) in `Papers.arxiv_2608_18007.Complexity`.

## Main definitions

* `Papers.arxiv_2608_18007.RPNNode`, `Papers.arxiv_2608_18007.buildRPNNodes`: parse-tree node
  table reconstructed from `fullToRPN s`.
* `Papers.arxiv_2608_18007.FullCert`, `Papers.arxiv_2608_18007.encFullCert`,
  `Papers.arxiv_2608_18007.fullCertDecoder`: polynomial-size witness encoding and decoder for
  finite partial concretizations plus bottom-up evaluation traces.
* `Papers.arxiv_2608_18007.checkFullCert`: deterministic verifier for full sregex word-problem
  certificates.

## Main results

* `Papers.arxiv_2608_18007.buildRPNNodes_eq_expected`,
  `Papers.arxiv_2608_18007.buildRPNNodes_spec`: exact correspondence between `buildRPNNodes` and
  subexpressions of `s`.
* `Papers.arxiv_2608_18007.computableInPolyTime_checkFullCert`: `checkFullCert` runs in
  polynomial time.

## References

* Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions (extended version)*,
  arXiv:2608.18007, Section 5 (Lemma `lem:inNP`).
-/

public section

namespace Papers.arxiv_2608_18007

open Cslib.Complexity Turing.MultiTapeTM

/-! ### RPN Parse-Tree Node Table -/

section RPNTree

/-- One node of the RPN parse table: `(token, (leftChildIdx, rightChildIdx))`. -/
abbrev RPNNode := ℕ × ℕ × ℕ

/-- Bitstring encoding of an `RPNNode` with binary token and unary child indices. -/
abbrev encRPNNode : RPNNode ↪ List Bool :=
  encPair encNat (encPair encUnary encUnary)

/-- Single stack step building the RPN parse-tree node table. -/
@[expose] def rpnNodesStep : List ℕ × List RPNNode → ℕ × ℕ → List ℕ × List RPNNode
  | (stk, revNodes), (tok, k) =>
    if decide (tok < 4) then
      (k :: stk, (tok, (0, 0)) :: revNodes)
    else if tok == 4 || (decide (6 ≤ tok) && (tok % 2 == 0)) then
      (k :: stk.tail.tail, (tok, (stk.tail.headD 0, stk.headD 0)) :: revNodes)
    else
      (k :: stk.tail, (tok, (stk.headD 0, 0)) :: revNodes)

/-- Reconstruct the RPN parse-tree node table from an RPN token list. -/
@[expose] def buildRPNNodes (ts : List ℕ) : List RPNNode :=
  (ts.zipIdx.foldl rpnNodesStep ([], [])).2.reverse

/-- Subexpressions of `s` listed in exact RPN postorder. -/
@[expose] def rpnSubexprs : FullSRegex Bool ℕ → List (FullSRegex Bool ℕ)
  | .empty => [.empty]
  | .epsilon => [.epsilon]
  | .char a => [.char a]
  | .concat r t => rpnSubexprs r ++ rpnSubexprs t ++ [.concat r t]
  | .up r => rpnSubexprs r ++ [.up r]
  | .alt l r t => rpnSubexprs r ++ rpnSubexprs t ++ [.alt l r t]
  | .star l r => rpnSubexprs r ++ [.star l r]

@[simp] theorem rpnSubexprs_empty : rpnSubexprs .empty = [.empty] := rfl
@[simp] theorem rpnSubexprs_epsilon : rpnSubexprs .epsilon = [.epsilon] := rfl
@[simp] theorem rpnSubexprs_char (a : Bool) : rpnSubexprs (.char a) = [.char a] := rfl
@[simp] theorem rpnSubexprs_concat (r t : FullSRegex Bool ℕ) :
    rpnSubexprs (r.concat t) = rpnSubexprs r ++ rpnSubexprs t ++ [.concat r t] := rfl
@[simp] theorem rpnSubexprs_up (r : FullSRegex Bool ℕ) :
    rpnSubexprs r.up = rpnSubexprs r ++ [.up r] := rfl
@[simp] theorem rpnSubexprs_alt (l : ℕ) (r t : FullSRegex Bool ℕ) :
    rpnSubexprs (.alt l r t) = rpnSubexprs r ++ rpnSubexprs t ++ [.alt l r t] := rfl
@[simp] theorem rpnSubexprs_star (l : ℕ) (r : FullSRegex Bool ℕ) :
    rpnSubexprs (.star l r) = rpnSubexprs r ++ [.star l r] := rfl

/-- The RPN postorder list of subexpressions of `s` has length `s.size`. -/
theorem length_rpnSubexprs (s : FullSRegex Bool ℕ) :
    (rpnSubexprs s).length = s.size := by
  induction s with
  | empty | epsilon | char => rfl
  | concat r t ihr iht => simp [rpnSubexprs, ihr, iht]; omega
  | up r ihr => simp [rpnSubexprs, ihr]
  | alt l r t ihr iht => simp [rpnSubexprs, ihr, iht]; omega
  | star l r ihr => simp [rpnSubexprs, ihr]

/-- The final element of `rpnSubexprs s` is `s` itself. -/
theorem rpnSubexprs_last (s : FullSRegex Bool ℕ) :
    (rpnSubexprs s)[s.size - 1]? = some s := by
  cases s with
  | empty | epsilon | char => rfl
  | concat r t =>
    simp only [rpnSubexprs, FullSRegex.size_concat]
    have hlen : (rpnSubexprs r ++ rpnSubexprs t).length = r.size + t.size := by
      simp [length_rpnSubexprs]
    have hidx : r.size + t.size + 1 - 1 = (rpnSubexprs r ++ rpnSubexprs t).length := by omega
    rw [hidx, List.getElem?_append_right (le_refl _)]
    simp
  | up r =>
    simp only [rpnSubexprs, FullSRegex.size_up]
    have hidx : r.size + 1 - 1 = (rpnSubexprs r).length := by rw [length_rpnSubexprs]; omega
    rw [hidx, List.getElem?_append_right (le_refl _)]
    simp
  | alt l r t =>
    simp only [rpnSubexprs, FullSRegex.size_alt]
    have hlen : (rpnSubexprs r ++ rpnSubexprs t).length = r.size + t.size := by
      simp [length_rpnSubexprs]
    have hidx : r.size + t.size + 1 - 1 = (rpnSubexprs r ++ rpnSubexprs t).length := by omega
    rw [hidx, List.getElem?_append_right (le_refl _)]
    simp
  | star l r =>
    simp only [rpnSubexprs, FullSRegex.size_star]
    have hidx : r.size + 1 - 1 = (rpnSubexprs r).length := by rw [length_rpnSubexprs]; omega
    rw [hidx, List.getElem?_append_right (le_refl _)]
    simp

/-- Specification predicate linking `node` at index `k` to subexpression `subs[k]?`. -/
@[expose] def NodeMatches (subs : List (FullSRegex Bool ℕ)) (base k : ℕ) (node : RPNNode) : Prop :=
  match subs[k]? with
  | some .empty => node.1 = 0
  | some .epsilon => node.1 = 1
  | some (.char false) => node.1 = 2
  | some (.char true) => node.1 = 3
  | some (.concat r t) =>
      node.1 = 4 ∧ base ≤ node.2.1 ∧ base ≤ node.2.2 ∧
        subs[node.2.1 - base]? = some r ∧ subs[node.2.2 - base]? = some t
  | some (.up r) =>
      node.1 = 5 ∧ base ≤ node.2.1 ∧ subs[node.2.1 - base]? = some r
  | some (.alt l r t) =>
      node.1 = 2 * l + 6 ∧ base ≤ node.2.1 ∧ base ≤ node.2.2 ∧
        subs[node.2.1 - base]? = some r ∧ subs[node.2.2 - base]? = some t
  | some (.star l r) =>
      node.1 = 2 * l + 7 ∧ base ≤ node.2.1 ∧ subs[node.2.1 - base]? = some r
  | none => False

/-- Unfolding characterization of `NodeMatches` by lookup in `subs[k]?`. -/
theorem nodeMatches_iff (subs : List (FullSRegex Bool ℕ)) (base k : ℕ) (node : RPNNode) :
    NodeMatches subs base k node ↔
      match subs[k]? with
      | some .empty => node.1 = 0
      | some .epsilon => node.1 = 1
      | some (.char false) => node.1 = 2
      | some (.char true) => node.1 = 3
      | some (.concat r t) =>
          node.1 = 4 ∧ base ≤ node.2.1 ∧ base ≤ node.2.2 ∧
            subs[node.2.1 - base]? = some r ∧ subs[node.2.2 - base]? = some t
      | some (.up r) =>
          node.1 = 5 ∧ base ≤ node.2.1 ∧ subs[node.2.1 - base]? = some r
      | some (.alt l r t) =>
          node.1 = 2 * l + 6 ∧ base ≤ node.2.1 ∧ base ≤ node.2.2 ∧
            subs[node.2.1 - base]? = some r ∧ subs[node.2.2 - base]? = some t
      | some (.star l r) =>
          node.1 = 2 * l + 7 ∧ base ≤ node.2.1 ∧ subs[node.2.1 - base]? = some r
      | none => False := Iff.rfl

private theorem nodeMatches_append_left {subs₁ subs₂ : List (FullSRegex Bool ℕ)}
    {base k : ℕ} {node : RPNNode} (hk : k < subs₁.length)
    (h : NodeMatches subs₁ base k node) :
    NodeMatches (subs₁ ++ subs₂) base k node := by
  unfold NodeMatches at h ⊢
  rw [List.getElem?_append_left hk]
  cases hg : subs₁[k]? with
  | none => rw [hg] at h; exact h
  | some e =>
    rw [hg] at h
    have hlt : ∀ {idx : ℕ} {e' : FullSRegex Bool ℕ},
        subs₁[idx]? = some e' → (subs₁ ++ subs₂)[idx]? = some e' := by
      intro idx e' hidx
      have hidx_lt : idx < subs₁.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hidx
        cases hidx
      rw [List.getElem?_append_left hidx_lt, hidx]
    cases e with
    | empty | epsilon => exact h
    | char a => cases a <;> exact h
    | concat r t => exact ⟨h.1, h.2.1, h.2.2.1, hlt h.2.2.2.1, hlt h.2.2.2.2⟩
    | up r => exact ⟨h.1, h.2.1, hlt h.2.2⟩
    | alt l r t => exact ⟨h.1, h.2.1, h.2.2.1, hlt h.2.2.2.1, hlt h.2.2.2.2⟩
    | star l r => exact ⟨h.1, h.2.1, hlt h.2.2⟩

private theorem nodeMatches_append_right {subs₁ subs₂ : List (FullSRegex Bool ℕ)}
    {base k : ℕ} {node : RPNNode}
    (h : NodeMatches subs₂ (base + subs₁.length) k node) :
    NodeMatches (subs₁ ++ subs₂) base (subs₁.length + k) node := by
  unfold NodeMatches at h ⊢
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  cases hg : subs₂[k]? with
  | none => rw [hg] at h; exact h
  | some e =>
    rw [hg] at h
    have hsh : ∀ {idx : ℕ} {e' : FullSRegex Bool ℕ},
        base + subs₁.length ≤ idx → subs₂[idx - (base + subs₁.length)]? = some e' →
        (subs₁ ++ subs₂)[idx - base]? = some e' := by
      intro idx e' hle hidx
      rw [List.getElem?_append_right (by omega)]
      simpa [Nat.sub_sub] using hidx
    cases e with
    | empty | epsilon => exact h
    | char a => cases a <;> exact h
    | concat r t =>
      exact ⟨h.1, by omega, by omega, hsh h.2.1 h.2.2.2.1, hsh h.2.2.1 h.2.2.2.2⟩
    | up r => exact ⟨h.1, by omega, hsh h.2.1 h.2.2⟩
    | alt l r t =>
      exact ⟨h.1, by omega, by omega, hsh h.2.1 h.2.2.2.1, hsh h.2.2.1 h.2.2.2.2⟩
    | star l r => exact ⟨h.1, by omega, hsh h.2.1 h.2.2⟩

/-- Expected RPN node list for `s` placed at starting index `base`. -/
@[expose] def rpnNodesExpected (base : ℕ) : FullSRegex Bool ℕ → List RPNNode
  | .empty => [(0, (0, 0))]
  | .epsilon => [(1, (0, 0))]
  | .char false => [(2, (0, 0))]
  | .char true => [(3, (0, 0))]
  | .concat r t =>
      rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
        [(4, (base + r.size - 1, base + r.size + t.size - 1))]
  | .up r => rpnNodesExpected base r ++ [(5, (base + r.size - 1, 0))]
  | .alt l r t =>
      rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
        [(2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1))]
  | .star l r => rpnNodesExpected base r ++ [(2 * l + 7, (base + r.size - 1, 0))]

@[simp] theorem rpnNodesExpected_empty (base : ℕ) :
    rpnNodesExpected base .empty = [(0, (0, 0))] := rfl
@[simp] theorem rpnNodesExpected_epsilon (base : ℕ) :
    rpnNodesExpected base .epsilon = [(1, (0, 0))] := rfl
@[simp] theorem rpnNodesExpected_char_false (base : ℕ) :
    rpnNodesExpected base (.char false) = [(2, (0, 0))] := rfl
@[simp] theorem rpnNodesExpected_char_true (base : ℕ) :
    rpnNodesExpected base (.char true) = [(3, (0, 0))] := rfl
@[simp] theorem rpnNodesExpected_concat (base : ℕ) (r t : FullSRegex Bool ℕ) :
    rpnNodesExpected base (r.concat t) =
      rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
        [(4, (base + r.size - 1, base + r.size + t.size - 1))] := rfl
@[simp] theorem rpnNodesExpected_up (base : ℕ) (r : FullSRegex Bool ℕ) :
    rpnNodesExpected base r.up =
      rpnNodesExpected base r ++ [(5, (base + r.size - 1, 0))] := rfl
@[simp] theorem rpnNodesExpected_alt (base l : ℕ) (r t : FullSRegex Bool ℕ) :
    rpnNodesExpected base (.alt l r t) =
      rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
        [(2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1))] := rfl
@[simp] theorem rpnNodesExpected_star (base l : ℕ) (r : FullSRegex Bool ℕ) :
    rpnNodesExpected base (.star l r) =
      rpnNodesExpected base r ++ [(2 * l + 7, (base + r.size - 1, 0))] := rfl

/-- `rpnNodesExpected base s` has length `s.size`. -/
theorem length_rpnNodesExpected (base : ℕ) (s : FullSRegex Bool ℕ) :
    (rpnNodesExpected base s).length = s.size := by
  induction s generalizing base with
  | empty | epsilon => rfl
  | char a => cases a <;> rfl
  | concat r t ihr iht => simp [rpnNodesExpected, ihr, iht]; omega
  | up r ihr => simp [rpnNodesExpected, ihr]
  | alt l r t ihr iht => simp [rpnNodesExpected, ihr, iht]; omega
  | star l r ihr => simp [rpnNodesExpected, ihr]

private theorem foldl_rpnNodesStep_fullToRPN (s : FullSRegex Bool ℕ) :
    ∀ (base : ℕ) (stk : List ℕ) (revNodes : List RPNNode),
      ((fullToRPN s).zipIdx base).foldl rpnNodesStep (stk, revNodes) =
        ((base + s.size - 1) :: stk, (rpnNodesExpected base s).reverse ++ revNodes) := by
  induction s with
  | empty =>
    intro base stk revNodes
    simp [rpnNodesStep, rpnNodesExpected]
  | epsilon =>
    intro base stk revNodes
    simp [rpnNodesStep, rpnNodesExpected]
  | char a =>
    intro base stk revNodes
    cases a <;> simp [rpnNodesStep, rpnNodesExpected]
  | concat r t ihr iht =>
    intro base stk revNodes
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    have htpos : 1 ≤ t.size := FullSRegex.size_pos t
    rw [fullToRPN_concat, List.zipIdx_append, List.zipIdx_append, List.length_append,
      List.foldl_append, List.foldl_append, length_fullToRPN r, length_fullToRPN t, ihr, iht]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    rw [rpnNodesStep]
    simp only [rpnNodesExpected, show decide (4 < 4) = false by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or,
      List.tail_cons, List.headD_cons, FullSRegex.size_concat]
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1
    · dsimp only; simp [List.reverse_append, List.append_assoc]
  | up r ihr =>
    intro base stk revNodes
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    rw [fullToRPN_up, List.zipIdx_append, List.foldl_append, length_fullToRPN r, ihr]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    rw [rpnNodesStep]
    simp only [rpnNodesExpected, show decide (5 < 4) = false by decide,
      show (5 == 4) = false by decide, show (5 % 2 == 0) = false by decide,
      Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, FullSRegex.size_up]
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1
    · dsimp only; simp [List.reverse_append]
  | alt l r t ihr iht =>
    intro base stk revNodes
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    have htpos : 1 ≤ t.size := FullSRegex.size_pos t
    rw [fullToRPN_alt, List.zipIdx_append, List.zipIdx_append, List.length_append,
      List.foldl_append, List.foldl_append, length_fullToRPN r, length_fullToRPN t, ihr, iht]
    have hlt4 : decide (2 * l + 6 < 4) = false := decide_eq_false (by omega)
    have hge6 : decide (6 ≤ 2 * l + 6) = true := decide_eq_true (by omega)
    have hev : ((2 * l + 6) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    rw [rpnNodesStep]
    simp only [rpnNodesExpected, hlt4, hge6, hev,
      Bool.and_true, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, FullSRegex.size_alt]
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1
    · dsimp only; simp [List.reverse_append, List.append_assoc]
  | star l r ihr =>
    intro base stk revNodes
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    rw [fullToRPN_star, List.zipIdx_append, List.foldl_append, length_fullToRPN r, ihr]
    have hlt4 : decide (2 * l + 7 < 4) = false := decide_eq_false (by omega)
    have hne4 : (2 * l + 7 == 4) = false := beq_false_of_ne (by omega)
    have hodd : ((2 * l + 7) % 2 == 0) = false := beq_false_of_ne (by omega)
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    rw [rpnNodesStep]
    simp only [rpnNodesExpected, hlt4, hne4, hodd, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, FullSRegex.size_star]
    refine Prod.ext ?_ ?_
    · dsimp only; congr 1
    · dsimp only; simp [List.reverse_append]

/-- `buildRPNNodes (fullToRPN s)` produces the exact table `rpnNodesExpected 0 s`. -/
theorem buildRPNNodes_eq_expected (s : FullSRegex Bool ℕ) :
    buildRPNNodes (fullToRPN s) = rpnNodesExpected 0 s := by
  simp [buildRPNNodes, foldl_rpnNodesStep_fullToRPN]

private theorem rpnNodesExpected_nodeMatches (s : FullSRegex Bool ℕ) :
    ∀ (base k : ℕ) (hk : k < s.size),
      NodeMatches (rpnSubexprs s) base k
        ((rpnNodesExpected base s)[k]'(by rw [length_rpnNodesExpected]; exact hk)) := by
  induction s with
  | empty =>
    intro base k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [NodeMatches, rpnSubexprs, rpnNodesExpected]
  | epsilon =>
    intro base k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [NodeMatches, rpnSubexprs, rpnNodesExpected]
  | char a =>
    intro base k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; cases a <;> simp [NodeMatches, rpnSubexprs, rpnNodesExpected]
  | concat r t ihr iht =>
    intro base k hk
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    have htpos : 1 ≤ t.size := FullSRegex.size_pos t
    simp only [FullSRegex.size_concat] at hk
    by_cases hk1 : k < r.size
    · have hget : (rpnNodesExpected base (.concat r t))[k]'(by
          rw [length_rpnNodesExpected]; simp; omega) =
          (rpnNodesExpected base r)[k]'(by rw [length_rpnNodesExpected]; exact hk1) := by
        simp only [rpnNodesExpected]
        rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
          List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hk1)]
      rw [hget, rpnSubexprs]
      exact nodeMatches_append_left (subs₂ := [.concat r t]) (by simp [length_rpnSubexprs]; omega)
        (nodeMatches_append_left (subs₂ := rpnSubexprs t) (by rw [length_rpnSubexprs]; exact hk1)
          (ihr base k hk1))
    · by_cases hk2 : k < r.size + t.size
      · have hget : (rpnNodesExpected base (.concat r t))[k]'(by
            rw [length_rpnNodesExpected]; simp; omega) =
            (rpnNodesExpected (base + r.size) t)[k - r.size]'(by
              rw [length_rpnNodesExpected]; omega) := by
          simp only [rpnNodesExpected]
          rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem_append_right (by rw [length_rpnNodesExpected]; omega)]
          simp [length_rpnNodesExpected]
        rw [hget, rpnSubexprs]
        have hsh := nodeMatches_append_right (subs₁ := rpnSubexprs r) (base := base)
          (k := k - r.size) (by
            rw [length_rpnSubexprs]; exact iht (base + r.size) (k - r.size) (by omega))
        have hkeq : (rpnSubexprs r).length + (k - r.size) = k := by
          rw [length_rpnSubexprs]; omega
        rw [hkeq] at hsh
        exact nodeMatches_append_left (subs₂ := [.concat r t])
          (by simp [length_rpnSubexprs]; omega) hsh
      · have hkl : k = r.size + t.size := by omega
        subst hkl
        have hget : (rpnNodesExpected base (.concat r t))[r.size + t.size]'(by
            rw [length_rpnNodesExpected]; simp) =
            (4, (base + r.size - 1, base + r.size + t.size - 1)) := by
          simp only [rpnNodesExpected]
          rw [List.getElem_append_right (by simp [length_rpnNodesExpected])]
          simp [length_rpnNodesExpected]
        rw [hget]
        unfold NodeMatches
        have htop : (rpnSubexprs (.concat r t))[r.size + t.size]? = some (.concat r t) := by
          simpa using rpnSubexprs_last (.concat r t)
        rw [htop]
        dsimp only
        refine ⟨rfl, by omega, by omega, ?_, ?_⟩
        · rw [show base + r.size - 1 - base = r.size - 1 by omega, rpnSubexprs,
            List.getElem?_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem?_append_left (by rw [length_rpnSubexprs]; omega)]
          exact rpnSubexprs_last r
        · rw [show base + r.size + t.size - 1 - base = r.size + (t.size - 1) by omega,
            rpnSubexprs, List.getElem?_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem?_append_right (by rw [length_rpnSubexprs]; omega),
            length_rpnSubexprs, Nat.add_sub_cancel_left]
          exact rpnSubexprs_last t
  | up r ihr =>
    intro base k hk
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    simp only [FullSRegex.size_up] at hk
    by_cases hk1 : k < r.size
    · have hget : (rpnNodesExpected base (.up r))[k]'(by
          rw [length_rpnNodesExpected]; simp; omega) =
          (rpnNodesExpected base r)[k]'(by rw [length_rpnNodesExpected]; exact hk1) := by
        simp only [rpnNodesExpected]
        exact List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hk1)
      rw [hget, rpnSubexprs]
      exact nodeMatches_append_left (subs₂ := [.up r]) (by rw [length_rpnSubexprs]; exact hk1)
        (ihr base k hk1)
    · have hkl : k = r.size := by omega
      subst hkl
      have hget : (rpnNodesExpected base (.up r))[r.size]'(by
          rw [length_rpnNodesExpected]; simp) =
          (5, (base + r.size - 1, 0)) := by
        simp only [rpnNodesExpected]
        rw [List.getElem_append_right (by rw [length_rpnNodesExpected])]
        simp [length_rpnNodesExpected]
      rw [hget]
      unfold NodeMatches
      have htop : (rpnSubexprs (.up r))[r.size]? = some (.up r) := by
        simpa using rpnSubexprs_last (.up r)
      rw [htop]
      dsimp only
      refine ⟨rfl, by omega, ?_⟩
      rw [show base + r.size - 1 - base = r.size - 1 by omega, rpnSubexprs,
        List.getElem?_append_left (by rw [length_rpnSubexprs]; omega)]
      exact rpnSubexprs_last r
  | alt l r t ihr iht =>
    intro base k hk
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    have htpos : 1 ≤ t.size := FullSRegex.size_pos t
    simp only [FullSRegex.size_alt] at hk
    by_cases hk1 : k < r.size
    · have hget : (rpnNodesExpected base (.alt l r t))[k]'(by
          rw [length_rpnNodesExpected]; simp; omega) =
          (rpnNodesExpected base r)[k]'(by rw [length_rpnNodesExpected]; exact hk1) := by
        simp only [rpnNodesExpected]
        rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
          List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hk1)]
      rw [hget, rpnSubexprs]
      exact nodeMatches_append_left (subs₂ := [.alt l r t]) (by simp [length_rpnSubexprs]; omega)
        (nodeMatches_append_left (subs₂ := rpnSubexprs t) (by rw [length_rpnSubexprs]; exact hk1)
          (ihr base k hk1))
    · by_cases hk2 : k < r.size + t.size
      · have hget : (rpnNodesExpected base (.alt l r t))[k]'(by
            rw [length_rpnNodesExpected]; simp; omega) =
            (rpnNodesExpected (base + r.size) t)[k - r.size]'(by
              rw [length_rpnNodesExpected]; omega) := by
          simp only [rpnNodesExpected]
          rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem_append_right (by rw [length_rpnNodesExpected]; omega)]
          simp [length_rpnNodesExpected]
        rw [hget, rpnSubexprs]
        have hsh := nodeMatches_append_right (subs₁ := rpnSubexprs r) (base := base)
          (k := k - r.size) (by
            rw [length_rpnSubexprs]; exact iht (base + r.size) (k - r.size) (by omega))
        have hkeq : (rpnSubexprs r).length + (k - r.size) = k := by
          rw [length_rpnSubexprs]; omega
        rw [hkeq] at hsh
        exact nodeMatches_append_left (subs₂ := [.alt l r t])
          (by simp [length_rpnSubexprs]; omega) hsh
      · have hkl : k = r.size + t.size := by omega
        subst hkl
        have hget : (rpnNodesExpected base (.alt l r t))[r.size + t.size]'(by
            rw [length_rpnNodesExpected]; simp) =
            (2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1)) := by
          simp only [rpnNodesExpected]
          rw [List.getElem_append_right (by simp [length_rpnNodesExpected])]
          simp [length_rpnNodesExpected]
        rw [hget]
        unfold NodeMatches
        have htop : (rpnSubexprs (.alt l r t))[r.size + t.size]? = some (.alt l r t) := by
          simpa using rpnSubexprs_last (.alt l r t)
        rw [htop]
        dsimp only
        refine ⟨rfl, by omega, by omega, ?_, ?_⟩
        · rw [show base + r.size - 1 - base = r.size - 1 by omega, rpnSubexprs,
            List.getElem?_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem?_append_left (by rw [length_rpnSubexprs]; omega)]
          exact rpnSubexprs_last r
        · rw [show base + r.size + t.size - 1 - base = r.size + (t.size - 1) by omega,
            rpnSubexprs, List.getElem?_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem?_append_right (by rw [length_rpnSubexprs]; omega),
            length_rpnSubexprs, Nat.add_sub_cancel_left]
          exact rpnSubexprs_last t
  | star l r ihr =>
    intro base k hk
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    simp only [FullSRegex.size_star] at hk
    by_cases hk1 : k < r.size
    · have hget : (rpnNodesExpected base (.star l r))[k]'(by
          rw [length_rpnNodesExpected]; simp; omega) =
          (rpnNodesExpected base r)[k]'(by rw [length_rpnNodesExpected]; exact hk1) := by
        simp only [rpnNodesExpected]
        exact List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hk1)
      rw [hget, rpnSubexprs]
      exact nodeMatches_append_left (subs₂ := [.star l r]) (by rw [length_rpnSubexprs]; exact hk1)
        (ihr base k hk1)
    · have hkl : k = r.size := by omega
      subst hkl
      have hget : (rpnNodesExpected base (.star l r))[r.size]'(by
          rw [length_rpnNodesExpected]; simp) =
          (2 * l + 7, (base + r.size - 1, 0)) := by
        simp only [rpnNodesExpected]
        rw [List.getElem_append_right (by rw [length_rpnNodesExpected])]
        simp [length_rpnNodesExpected]
      rw [hget]
      unfold NodeMatches
      have htop : (rpnSubexprs (.star l r))[r.size]? = some (.star l r) := by
        simpa using rpnSubexprs_last (.star l r)
      rw [htop]
      dsimp only
      refine ⟨rfl, by omega, ?_⟩
      rw [show base + r.size - 1 - base = r.size - 1 by omega, rpnSubexprs,
        List.getElem?_append_left (by rw [length_rpnSubexprs]; omega)]
      exact rpnSubexprs_last r

/-- Every entry of `buildRPNNodes (fullToRPN s)` matches the corresponding subexpression of `s`. -/
theorem buildRPNNodes_spec (s : FullSRegex Bool ℕ) :
    (buildRPNNodes (fullToRPN s)).length = s.size ∧
    ∀ k < s.size,
      NodeMatches (rpnSubexprs s) 0 k
        ((buildRPNNodes (fullToRPN s)).getD k (0, (0, 0))) := by
  rw [buildRPNNodes_eq_expected]
  refine ⟨length_rpnNodesExpected 0 s, fun k hk => ?_⟩
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_rpnNodesExpected]; exact hk), Option.getD_some]
  exact rpnNodesExpected_nodeMatches s 0 k hk

private abbrev encRPNAcc : (List ℕ × List RPNNode) ↪ List Bool :=
  encPair (encList encUnary) (encList encRPNNode)

private abbrev encRPNItem : (ℕ × ℕ) ↪ List Bool :=
  encPair encNat encUnary

private theorem computableInPolyTime_rpnNodesStep :
    ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => rpnNodesStep p.1 p.2)
      (encPair encRPNAcc encRPNItem) encRPNAcc := by
  unfold rpnNodesStep
  have hstk : ComputableInPolyTime (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.1.1)
      (encPair encRPNAcc encRPNItem) (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) (encList encRPNNode)).comp'
      (ComputableInPolyTime.fst encRPNAcc encRPNItem)
  have hrev : ComputableInPolyTime (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.1.2)
      (encPair encRPNAcc encRPNItem) (encList encRPNNode) :=
    (ComputableInPolyTime.snd (encList encUnary) (encList encRPNNode)).comp'
      (ComputableInPolyTime.fst encRPNAcc encRPNItem)
  have htok : ComputableInPolyTime (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.2.1)
      (encPair encRPNAcc encRPNItem) encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp'
      (ComputableInPolyTime.snd encRPNAcc encRPNItem)
  have hk : ComputableInPolyTime (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.2.2)
      (encPair encRPNAcc encRPNItem) encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp'
      (ComputableInPolyTime.snd encRPNAcc encRPNItem)
  have htl : ComputableInPolyTime (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.1.1.tail)
      (encPair encRPNAcc encRPNItem) (encList encUnary) :=
    (ComputableInPolyTime.listTail encUnary).comp' hstk
  have htl2 : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.1.1.tail.tail)
      (encPair encRPNAcc encRPNItem) (encList encUnary) :=
    (ComputableInPolyTime.listTail encUnary).comp' htl
  have hhd : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.1.1.headD 0)
      (encPair encRPNAcc encRPNItem) encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp' hstk
  have hhd2 : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => p.1.1.tail.headD 0)
      (encPair encRPNAcc encRPNItem) encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp' htl
  have hc1 : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => decide (p.2.1 < 4))
      (encPair encRPNAcc encRPNItem) encBool :=
    ComputableInPolyTime.binary_lt' htok (ComputableInPolyTime.const 4)
  have hc2 : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) =>
        p.2.1 == 4 || (decide (6 ≤ p.2.1) && (p.2.1 % 2 == 0)))
      (encPair encRPNAcc encRPNItem) encBool := by
    have heq4 := ComputableInPolyTime.beq htok (ComputableInPolyTime.const 4)
    have hge6 : ComputableInPolyTime
        (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => decide (6 ≤ p.2.1))
        (encPair encRPNAcc encRPNItem) encBool := by
      have hlt := ComputableInPolyTime.binary_lt' htok (ComputableInPolyTime.const 6)
      have hnot := ComputableInPolyTime.bool_not.comp' hlt
      have heq : (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) => !decide (p.2.1 < 6)) =
          (fun p => decide (6 ≤ p.2.1)) := by
        funext p; by_cases h : p.2.1 < 6 <;> simp [h, show (6 ≤ p.2.1) ↔ ¬ (p.2.1 < 6) by omega]
      rwa [heq] at hnot
    have hmod := ComputableInPolyTime.beq
      (ComputableInPolyTime.binary_mod' htok (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.bool_or' heq4 (ComputableInPolyTime.bool_and' hge6 hmod)
  have hb1 : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) =>
        (p.2.2 :: p.1.1, (p.2.1, (0, 0)) :: p.1.2))
      (encPair encRPNAcc encRPNItem) encRPNAcc :=
    (ComputableInPolyTime.cons' hk hstk).prod
      (ComputableInPolyTime.cons'
        (htok.prod ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 0))) hrev)
  have hb2 : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) =>
        (p.2.2 :: p.1.1.tail.tail, (p.2.1, (p.1.1.tail.headD 0, p.1.1.headD 0)) :: p.1.2))
      (encPair encRPNAcc encRPNItem) encRPNAcc :=
    (ComputableInPolyTime.cons' hk htl2).prod
      (ComputableInPolyTime.cons' (htok.prod (hhd2.prod hhd)) hrev)
  have hb3 : ComputableInPolyTime
      (fun p : (List ℕ × List RPNNode) × (ℕ × ℕ) =>
        (p.2.2 :: p.1.1.tail, (p.2.1, (p.1.1.headD 0, 0)) :: p.1.2))
      (encPair encRPNAcc encRPNItem) encRPNAcc :=
    (ComputableInPolyTime.cons' hk htl).prod
      (ComputableInPolyTime.cons' (htok.prod (hhd.prod (ComputableInPolyTime.const 0))) hrev)
  exact ComputableInPolyTime.ite hc1 hb1 (ComputableInPolyTime.ite hc2 hb2 hb3)

/-- `buildRPNNodes` is computable in polynomial time. -/
theorem computableInPolyTime_buildRPNNodes :
    ComputableInPolyTime buildRPNNodes (encList encNat) (encList encRPNNode) := by
  let inv : List ℕ → List (ℕ × ℕ) → List ℕ × List RPNNode → Prop := fun ts consumed acc =>
    (∀ x ∈ acc.1, x ≤ ts.length) ∧
    acc.1.length ≤ consumed.length ∧
    acc.2.length ≤ consumed.length ∧
    ∀ e ∈ acc.2, (encNat e.1).length ≤ (encList encNat ts).length ∧
      e.2.1 ≤ ts.length ∧ e.2.2 ≤ ts.length
  have hsz : PolyBounded (fun ts : List ℕ => (encList encNat ts).length)
      (fun ts => 20 * (encList encNat ts).length ^ 2 + 20 * (encList encNat ts).length + 10) :=
    (((PolyBounded.const 20).mul (PolyBounded.self.pow 2)).add
      ((PolyBounded.const 20).mul PolyBounded.self)).add (.const 10)
  have hfold := (ComputableInPolyTime.foldl_spec
    (encIn := encList encNat) (encA := encRPNItem) (encB := encRPNAcc) (encL := encList encRPNItem)
    (ComputableInPolyTime.zipIdx encNat) (ComputableInPolyTime.const ([], []))
    computableInPolyTime_rpnNodesStep
    inv (fun _ => ⟨by simp, by simp, by simp, by simp⟩)
    (fun ts consumed acc item hpref hinv => by
      have hmem_zip : item ∈ ts.zipIdx := hpref.subset (by simp)
      have hzip := List.mem_zipIdx hmem_zip
      have hmem_ts : item.1 ∈ ts := by
        rw [hzip.2.2]; exact List.getElem_mem _
      have hk_le : item.2 ≤ ts.length := by
        have := hzip.2.1; omega
      have htok_le : (encNat item.1).length ≤ (encList encNat ts).length :=
        SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) ts item.1 hmem_ts
      have hhd_le : acc.1.headD 0 ≤ ts.length := by
        cases h1 : acc.1 with
        | nil => simp
        | cons a _ => exact hinv.1 a (by rw [h1]; exact List.mem_cons_self)
      have hhd2_le : acc.1.tail.headD 0 ≤ ts.length := by
        cases h1 : acc.1 with
        | nil => simp
        | cons a l =>
          cases l with
          | nil => simp
          | cons b _ => exact hinv.1 b (by rw [h1]; simp)
      have htl_mem : ∀ x ∈ acc.1.tail, x ≤ ts.length := fun x hx =>
        hinv.1 x (List.mem_of_mem_tail hx)
      have htl2_mem : ∀ x ∈ acc.1.tail.tail, x ≤ ts.length := fun x hx =>
        htl_mem x (List.mem_of_mem_tail hx)
      have hlen_tl : acc.1.tail.length ≤ acc.1.length := by simp
      have hlen_tl2 : acc.1.tail.tail.length ≤ acc.1.length := by simp; omega
      rw [rpnNodesStep]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hk_le
        · exact hinv.1 x hx'
      · simp; omega
      · simp; omega
      · intro e he; rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨htok_le, Nat.zero_le _, Nat.zero_le _⟩
        · exact hinv.2.2.2 e he'
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hk_le
        · exact htl2_mem x hx'
      · simp; omega
      · simp; omega
      · intro e he; rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨htok_le, hhd2_le, hhd_le⟩
        · exact hinv.2.2.2 e he'
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hk_le
        · exact htl_mem x hx'
      · simp; omega
      · simp; omega
      · intro e he; rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨htok_le, hhd_le, Nat.zero_le _⟩
        · exact hinv.2.2.2 e he')
    hsz fun ts consumed acc hpref hinv => by
      set L := (encList encNat ts).length
      have hts_len : ts.length ≤ L :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) ts
      have hcon_len : consumed.length ≤ L := by
        have := hpref.length_le; simp at this; omega
      have hstk_len : (encList encUnary acc.1).length ≤ L * (2 * L + 1) := by
        have h1 := length_encList_le encUnary acc.1 (b := L) fun x hx => by
          simp only [encUnary_apply, List.length_replicate]; exact (hinv.1 x hx).trans hts_len
        exact h1.trans (Nat.mul_le_mul_right _ (hinv.2.1.trans hcon_len))
      have hnod_len : (encList encRPNNode acc.2).length ≤ L * (10 * L + 5) := by
        have h1 := length_encList_le encRPNNode acc.2 (b := 5 * L + 2) fun e he => by
          have ⟨he1, he2, he3⟩ := hinv.2.2.2 e he
          simp only [encRPNNode, length_encPair, encUnary_apply, List.length_replicate]
          omega
        have h2 := Nat.mul_le_mul_right (2 * (5 * L + 2) + 1) (hinv.2.2.1.trans hcon_len)
        nlinarith
      simp only [encRPNAcc, length_encPair]
      nlinarith).1
  exact (ComputableInPolyTime.listReverse encRPNNode).comp'
    ((ComputableInPolyTime.snd (encList encUnary) (encList encRPNNode)).comp' hfold)

end RPNTree

/-! ### Certificate Encoding, Decoder, and Polynomial-Time Verifier -/

section CertVerifier

/-- Table entry `((label, world), choiceBit)` for partial-concretization alternations. -/
abbrev AltEntry := (ℕ × ℕ) × Bool

/-- Table entry `((label, world), childWorlds)` for partial-concretization stars. -/
abbrev StarEntry := (ℕ × ℕ) × List ℕ

/-- Table entry `(childWorld, parentWorld)` for parent pointers. -/
abbrev ParEntry := ℕ × ℕ

/-- Evaluation-trace entry `((rpnNodeIdx, world), word)`. -/
abbrev StepEntry := (ℕ × ℕ) × List Bool

/-- NP certificate for full sregex membership: `(init, alts, stars, pars, steps)`. -/
abbrev FullCert :=
  ℕ × List AltEntry × List StarEntry × List ParEntry × List StepEntry

/-- Bitstring encoding of `AltEntry`. -/
abbrev encAltEntry : AltEntry ↪ List Bool :=
  encPair (encPair encNat encNat) encBool

/-- Bitstring encoding of `StarEntry`. -/
abbrev encStarEntry : StarEntry ↪ List Bool :=
  encPair (encPair encNat encNat) (encList encNat)

/-- Bitstring encoding of `ParEntry`. -/
abbrev encParEntry : ParEntry ↪ List Bool :=
  encPair encNat encNat

/-- Bitstring encoding of `StepEntry`. -/
abbrev encStepEntry : StepEntry ↪ List Bool :=
  encPair (encPair encUnary encNat) encBits

/-- Bitstring encoding of `FullCert`. -/
abbrev encFullCert : FullCert ↪ List Bool :=
  encPair encNat
    (encPair (encList encAltEntry)
      (encPair (encList encStarEntry)
        (encPair (encList encParEntry) (encList encStepEntry))))

/-- Polynomial-time decoder for `encFullCert`. -/
def fullCertDecoder : Decoder encFullCert :=
  Decoder.pair Decoder.nat
    (Decoder.pair (Decoder.list (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) Decoder.bool))
      (Decoder.pair
        (Decoder.list (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat)
          (Decoder.list Decoder.nat)))
        (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
          (Decoder.list (Decoder.pair (Decoder.pair Decoder.unary Decoder.nat) Decoder.bits)))))

/-- Look up alternation `(l, i)` in `alts`. -/
@[expose] def findAlt (alts : List AltEntry) (l i : ℕ) : Option Bool :=
  (alts.find? fun e => e.1.1 == l && e.1.2 == i).map Prod.snd

/-- Look up star children for `(l, i)` in `stars`. -/
@[expose] def findStar (stars : List StarEntry) (l i : ℕ) : Option (List ℕ) :=
  (stars.find? fun e => e.1.1 == l && e.1.2 == i).map Prod.snd

/-- Look up parent of world `j` in `pars`. -/
@[expose] def findParent (pars : List ParEntry) (j : ℕ) : Option ℕ :=
  (pars.find? fun e => e.1 == j).map Prod.snd

/-- Look up verified evaluation for `(nodeIdx, world)` in `verified`. -/
@[expose] def findStep (verified : List StepEntry) (k i : ℕ) : Option (List Bool) :=
  (verified.find? fun e => e.1.1 == k && e.1.2 == i).map Prod.snd

/-- Check that `pars` witnesses injectivity of all star-transition edges in `stars`. -/
@[expose] def checkParentConsistency (stars : List StarEntry) (pars : List ParEntry) : Bool :=
  (stars.all fun e =>
    e.2.all fun j => (findParent pars j).elim false fun p => p == e.1.2) &&
  (pars.all fun pe =>
    stars.any fun e =>
      (e.1.2 == pe.2) &&
      (e.2.any fun j => j == pe.1) &&
      ((findStar stars e.1.1 e.1.2).elim false fun js => js == e.2))

/-- Concatenate the verified words of node `c₁` across child worlds `js`. -/
@[expose] def starConcatWords (verified : List StepEntry) (c₁ : ℕ) (js : List ℕ) : List Bool :=
  js.foldl (fun buf j => buf ++ (findStep verified c₁ j).getD []) []

/-- Verify a single bottom-up evaluation step `st` against already-verified entries `verified`. -/
@[expose] def checkOneStep (nodes : List RPNNode) (alts : List AltEntry) (stars : List StarEntry)
    (pars : List ParEntry) (verified : List StepEntry) (st : StepEntry) : Bool :=
  let k := st.1.1
  let i := st.1.2
  let u := st.2
  if !decide (k < nodes.length) then false
  else
    let nd := nodes.getD k (0, (0, 0))
    let tok := nd.1
    let c₁ := nd.2.1
    let c₂ := nd.2.2
    if tok == 0 then false
    else if tok == 1 then u == []
    else if tok == 2 then u == [false]
    else if tok == 3 then u == [true]
    else if tok == 4 then
      (findStep verified c₁ i).elim false fun u₁ =>
        (findStep verified c₂ i).elim false fun u₂ => u == u₁ ++ u₂
    else if tok == 5 then
      (findParent pars i).elim false fun p =>
        (findStep verified c₁ p).elim false fun u₁ => u == u₁
    else if tok % 2 == 0 then
      (findAlt alts ((tok - 6) / 2) i).elim false fun b =>
        if b then (findStep verified c₂ i).elim false fun u₂ => u == u₂
        else (findStep verified c₁ i).elim false fun u₁ => u == u₁
    else
      (findStar stars ((tok - 7) / 2) i).elim false fun js =>
        (js.all fun j => (findStep verified c₁ j).isSome) &&
          (u == starConcatWords verified c₁ js)

/-- Deterministic NP verifier for the full sregex word problem. -/
@[expose] def checkFullCert (x : (FullSRegex Bool ℕ × List Bool) × FullCert) : Bool :=
  let s := x.1.1
  let w := x.1.2
  let init := x.2.1
  let alts := x.2.2.1
  let stars := x.2.2.2.1
  let pars := x.2.2.2.2.1
  let steps := x.2.2.2.2.2
  let nodes := buildRPNNodes (fullToRPN s)
  if !decide (0 < nodes.length) then false
  else if !checkParentConsistency stars pars then false
  else
    let res := steps.foldl
      (fun acc st =>
        if acc.1 && checkOneStep nodes alts stars pars acc.2 st then (true, st :: acc.2)
        else (false, acc.2))
      (true, [])
    res.1 && ((findStep res.2 (nodes.length - 1) init).elim false fun u => u == w)

/-- Lookup equation for `findAlt`. -/
theorem findAlt_eq_find (alts : List AltEntry) (l i : ℕ) :
    findAlt alts l i = (alts.find? fun e => e.1.1 == l && e.1.2 == i).map Prod.snd := rfl

/-- Lookup equation for `findStar`. -/
theorem findStar_eq_find (stars : List StarEntry) (l i : ℕ) :
    findStar stars l i = (stars.find? fun e => e.1.1 == l && e.1.2 == i).map Prod.snd := rfl

/-- Lookup equation for `findParent`. -/
theorem findParent_eq_find (pars : List ParEntry) (j : ℕ) :
    findParent pars j = (pars.find? fun e => e.1 == j).map Prod.snd := rfl

/-- Lookup equation for `findStep`. -/
theorem findStep_eq_find (verified : List StepEntry) (k i : ℕ) :
    findStep verified k i = (verified.find? fun e => e.1.1 == k && e.1.2 == i).map Prod.snd := rfl

/-- Expansion of `checkParentConsistency`. -/
theorem checkParentConsistency_eq (stars : List StarEntry) (pars : List ParEntry) :
    checkParentConsistency stars pars =
      ((stars.all fun e =>
        e.2.all fun j => (findParent pars j).elim false fun p => p == e.1.2) &&
      (pars.all fun pe =>
        stars.any fun e =>
          (e.1.2 == pe.2) &&
          (e.2.any fun j => j == pe.1) &&
          ((findStar stars e.1.1 e.1.2).elim false fun js => js == e.2))) := rfl

/-- Fold equation for `starConcatWords`. -/
theorem starConcatWords_eq_foldl (verified : List StepEntry) (c₁ : ℕ) (js : List ℕ) :
    starConcatWords verified c₁ js =
      js.foldl (fun buf j => buf ++ (findStep verified c₁ j).getD []) [] := rfl

/-- Expansion of `checkOneStep`. -/
theorem checkOneStep_eq (nodes : List RPNNode) (alts : List AltEntry) (stars : List StarEntry)
    (pars : List ParEntry) (verified : List StepEntry) (st : StepEntry) :
    checkOneStep nodes alts stars pars verified st =
      (let k := st.1.1
       let i := st.1.2
       let u := st.2
       if !decide (k < nodes.length) then false
       else
         let nd := nodes.getD k (0, (0, 0))
         let tok := nd.1
         let c₁ := nd.2.1
         let c₂ := nd.2.2
         if tok == 0 then false
         else if tok == 1 then u == []
         else if tok == 2 then u == [false]
         else if tok == 3 then u == [true]
         else if tok == 4 then
           (findStep verified c₁ i).elim false fun u₁ =>
             (findStep verified c₂ i).elim false fun u₂ => u == u₁ ++ u₂
         else if tok == 5 then
           (findParent pars i).elim false fun p =>
             (findStep verified c₁ p).elim false fun u₁ => u == u₁
         else if tok % 2 == 0 then
           (findAlt alts ((tok - 6) / 2) i).elim false fun b =>
             if b then (findStep verified c₂ i).elim false fun u₂ => u == u₂
             else (findStep verified c₁ i).elim false fun u₁ => u == u₁
         else
           (findStar stars ((tok - 7) / 2) i).elim false fun js =>
             (js.all fun j => (findStep verified c₁ j).isSome) &&
               (u == starConcatWords verified c₁ js)) := rfl

/-- Expansion of `checkFullCert`. -/
theorem checkFullCert_eq (x : (FullSRegex Bool ℕ × List Bool) × FullCert) :
    checkFullCert x =
      (let s := x.1.1
       let w := x.1.2
       let init := x.2.1
       let alts := x.2.2.1
       let stars := x.2.2.2.1
       let pars := x.2.2.2.2.1
       let steps := x.2.2.2.2.2
       let nodes := buildRPNNodes (fullToRPN s)
       if !decide (0 < nodes.length) then false
       else if !checkParentConsistency stars pars then false
       else
         let res := steps.foldl
           (fun acc st =>
             if acc.1 && checkOneStep nodes alts stars pars acc.2 st then (true, st :: acc.2)
             else (false, acc.2))
           (true, [])
         res.1 && ((findStep res.2 (nodes.length - 1) init).elim false fun u => u == w)) := rfl

private theorem computableInPolyTime_findAlt {γ : Type} {encIn : γ ↪ List Bool}
    {alts : γ → List AltEntry} {l i : γ → ℕ}
    (ha : ComputableInPolyTime alts encIn (encList encAltEntry))
    (hl : ComputableInPolyTime l encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => findAlt (alts x) (l x) (i x)) encIn (encOption encBool) := by
  unfold findAlt
  have hfind : ComputableInPolyTime
      (fun x => (alts x).find? fun e => e.1.1 == l x && e.1.2 == i x)
      encIn (encOption encAltEntry) :=
    ComputableInPolyTime.findWithInput ha <| by
      have hx := ComputableInPolyTime.fst encIn encAltEntry
      have he := ComputableInPolyTime.snd encIn encAltEntry
      have he1 := (ComputableInPolyTime.fst (encPair encNat encNat) encBool).comp' he
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.fst encNat encNat).comp' he1) (hl.comp' hx))
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encNat encNat).comp' he1) (hi.comp' hx))
  exact ComputableInPolyTime.optionMapWithInput hfind
    ((ComputableInPolyTime.snd (encPair encNat encNat) encBool).comp'
      (ComputableInPolyTime.snd encIn encAltEntry))

private theorem computableInPolyTime_findStar {γ : Type} {encIn : γ ↪ List Bool}
    {stars : γ → List StarEntry} {l i : γ → ℕ}
    (hs : ComputableInPolyTime stars encIn (encList encStarEntry))
    (hl : ComputableInPolyTime l encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => findStar (stars x) (l x) (i x))
      encIn (encOption (encList encNat)) := by
  unfold findStar
  have hfind : ComputableInPolyTime
      (fun x => (stars x).find? fun e => e.1.1 == l x && e.1.2 == i x)
      encIn (encOption encStarEntry) :=
    ComputableInPolyTime.findWithInput hs <| by
      have hx := ComputableInPolyTime.fst encIn encStarEntry
      have he := ComputableInPolyTime.snd encIn encStarEntry
      have he1 := (ComputableInPolyTime.fst (encPair encNat encNat) (encList encNat)).comp' he
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.fst encNat encNat).comp' he1) (hl.comp' hx))
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encNat encNat).comp' he1) (hi.comp' hx))
  exact ComputableInPolyTime.optionMapWithInput hfind
    ((ComputableInPolyTime.snd (encPair encNat encNat) (encList encNat)).comp'
      (ComputableInPolyTime.snd encIn encStarEntry))

private theorem computableInPolyTime_findParent {γ : Type} {encIn : γ ↪ List Bool}
    {pars : γ → List ParEntry} {j : γ → ℕ}
    (hp : ComputableInPolyTime pars encIn (encList encParEntry))
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => findParent (pars x) (j x)) encIn (encOption encNat) := by
  unfold findParent
  have hfind : ComputableInPolyTime
      (fun x => (pars x).find? fun e => e.1 == j x) encIn (encOption encParEntry) :=
    ComputableInPolyTime.findWithInput hp <|
      ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encNat).comp'
          (ComputableInPolyTime.snd encIn encParEntry))
        (hj.comp' (ComputableInPolyTime.fst encIn encParEntry))
  exact ComputableInPolyTime.optionMapWithInput hfind
    ((ComputableInPolyTime.snd encNat encNat).comp' (ComputableInPolyTime.snd encIn encParEntry))

private theorem computableInPolyTime_findStep {γ : Type} {encIn : γ ↪ List Bool}
    {verified : γ → List StepEntry} {k i : γ → ℕ}
    (hv : ComputableInPolyTime verified encIn (encList encStepEntry))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => findStep (verified x) (k x) (i x))
      encIn (encOption encBits) := by
  unfold findStep
  have hfind : ComputableInPolyTime
      (fun x => (verified x).find? fun e => e.1.1 == k x && e.1.2 == i x)
      encIn (encOption encStepEntry) :=
    ComputableInPolyTime.findWithInput hv <| by
      have hx := ComputableInPolyTime.fst encIn encStepEntry
      have he := ComputableInPolyTime.snd encIn encStepEntry
      have he1 := (ComputableInPolyTime.fst (encPair encUnary encNat) encBits).comp' he
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.fst encUnary encNat).comp' he1) (hk.comp' hx))
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encUnary encNat).comp' he1) (hi.comp' hx))
  exact ComputableInPolyTime.optionMapWithInput hfind
    ((ComputableInPolyTime.snd (encPair encUnary encNat) encBits).comp'
      (ComputableInPolyTime.snd encIn encStepEntry))

private abbrev encParCtx : (List StarEntry × List ParEntry) ↪ List Bool :=
  encPair (encList encStarEntry) (encList encParEntry)

private abbrev encParQ1 : (((List StarEntry × List ParEntry) × StarEntry) × ℕ) ↪ List Bool :=
  encPair (encPair encParCtx encStarEntry) encNat

private abbrev encParQ2 :
    (((List StarEntry × List ParEntry) × ParEntry) × StarEntry) ↪ List Bool :=
  encPair (encPair encParCtx encParEntry) encStarEntry

private theorem computableInPolyTime_checkParentConsistency :
    ComputableInPolyTime (fun p : List StarEntry × List ParEntry =>
      checkParentConsistency p.1 p.2)
      encParCtx encBool := by
  unfold checkParentConsistency
  have h1 : ComputableInPolyTime
      (fun p : List StarEntry × List ParEntry =>
        p.1.all fun e => e.2.all fun j => (findParent p.2 j).elim false fun q => q == e.1.2)
      encParCtx encBool := by
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.fst (encList encStarEntry) (encList encParEntry)) ?_
    refine ComputableInPolyTime.allWithInput
      ((ComputableInPolyTime.snd (encPair encNat encNat) (encList encNat)).comp'
        (ComputableInPolyTime.snd encParCtx encStarEntry)) ?_
    have hfp := computableInPolyTime_findParent (encIn := encParQ1)
      ((ComputableInPolyTime.snd (encList encStarEntry) (encList encParEntry)).comp'
        ((ComputableInPolyTime.fst encParCtx encStarEntry).comp'
          (ComputableInPolyTime.fst (encPair encParCtx encStarEntry) encNat)))
      (ComputableInPolyTime.snd (encPair encParCtx encStarEntry) encNat)
    refine ComputableInPolyTime.optionElimWithInput hfp (ComputableInPolyTime.const false) ?_
    exact ComputableInPolyTime.beq (ComputableInPolyTime.snd encParQ1 encNat)
      ((ComputableInPolyTime.snd encNat encNat).comp'
        ((ComputableInPolyTime.fst (encPair encNat encNat) (encList encNat)).comp'
          ((ComputableInPolyTime.snd encParCtx encStarEntry).comp'
            ((ComputableInPolyTime.fst (encPair encParCtx encStarEntry) encNat).comp'
              (ComputableInPolyTime.fst encParQ1 encNat)))))
  have h2 : ComputableInPolyTime
      (fun p : List StarEntry × List ParEntry =>
        p.2.all fun pe => p.1.any fun e =>
          (e.1.2 == pe.2) && (e.2.any fun j => j == pe.1) &&
          ((findStar p.1 e.1.1 e.1.2).elim false fun js => js == e.2))
      encParCtx encBool := by
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.snd (encList encStarEntry) (encList encParEntry)) ?_
    refine ComputableInPolyTime.anyWithInput
      ((ComputableInPolyTime.fst (encList encStarEntry) (encList encParEntry)).comp'
        (ComputableInPolyTime.fst encParCtx encParEntry)) ?_
    have hp := (ComputableInPolyTime.fst encParCtx encParEntry).comp'
      (ComputableInPolyTime.fst (encPair encParCtx encParEntry) encStarEntry)
    have hpe := (ComputableInPolyTime.snd encParCtx encParEntry).comp'
      (ComputableInPolyTime.fst (encPair encParCtx encParEntry) encStarEntry)
    have he := ComputableInPolyTime.snd (encPair encParCtx encParEntry) encStarEntry
    have he1 := (ComputableInPolyTime.fst (encPair encNat encNat) (encList encNat)).comp' he
    have he2 := (ComputableInPolyTime.snd (encPair encNat encNat) (encList encNat)).comp' he
    have ha : ComputableInPolyTime
        (fun q : ((List StarEntry × List ParEntry) × ParEntry) × StarEntry => q.2.1.2 == q.1.2.2)
        encParQ2 encBool :=
      ComputableInPolyTime.beq ((ComputableInPolyTime.snd encNat encNat).comp' he1)
        ((ComputableInPolyTime.snd encNat encNat).comp' hpe)
    have hb : ComputableInPolyTime
        (fun q : ((List StarEntry × List ParEntry) × ParEntry) × StarEntry =>
          q.2.2.any fun j => j == q.1.2.1)
        encParQ2 encBool :=
      ComputableInPolyTime.anyWithInput he2 <|
        ComputableInPolyTime.beq (ComputableInPolyTime.snd encParQ2 encNat)
          ((ComputableInPolyTime.fst encNat encNat).comp'
            (hpe.comp' (ComputableInPolyTime.fst encParQ2 encNat)))
    have hfs := computableInPolyTime_findStar (encIn := encParQ2)
      ((ComputableInPolyTime.fst (encList encStarEntry) (encList encParEntry)).comp' hp)
      ((ComputableInPolyTime.fst encNat encNat).comp' he1)
      ((ComputableInPolyTime.snd encNat encNat).comp' he1)
    have hc : ComputableInPolyTime
        (fun q : ((List StarEntry × List ParEntry) × ParEntry) × StarEntry =>
          (findStar q.1.1.1 q.2.1.1 q.2.1.2).elim false fun js => js == q.2.2)
        encParQ2 encBool :=
      ComputableInPolyTime.optionElimWithInput hfs (ComputableInPolyTime.const false) <|
        ComputableInPolyTime.beq (ComputableInPolyTime.snd encParQ2 (encList encNat))
          (he2.comp' (ComputableInPolyTime.fst encParQ2 (encList encNat)))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' ha hb) hc
  exact ComputableInPolyTime.bool_and' h1 h2

private abbrev encStarCatPar : (List StepEntry × ℕ) ↪ List Bool :=
  encPair (encList encStepEntry) encUnary

private abbrev encStarCatIn : ((List StepEntry × ℕ) × List ℕ) ↪ List Bool :=
  encPair encStarCatPar (encList encNat)

private abbrev encStarCatQ : (((List StepEntry × ℕ) × List Bool) × ℕ) ↪ List Bool :=
  encPair (encPair encStarCatPar encBits) encNat

private theorem computableInPolyTime_starConcatWords :
    ComputableInPolyTime
      (fun p : (List StepEntry × ℕ) × List ℕ => starConcatWords p.1.1 p.1.2 p.2)
      encStarCatIn encBits := by
  have hstep : ComputableInPolyTime
      (fun q : ((List StepEntry × ℕ) × List Bool) × ℕ =>
        q.1.2 ++ (findStep q.1.1.1 q.1.1.2 q.2).getD [])
      encStarCatQ encBits := by
    have hpar := (ComputableInPolyTime.fst encStarCatPar encBits).comp'
      (ComputableInPolyTime.fst (encPair encStarCatPar encBits) encNat)
    have hbuf := (ComputableInPolyTime.snd encStarCatPar encBits).comp'
      (ComputableInPolyTime.fst (encPair encStarCatPar encBits) encNat)
    have hfs := computableInPolyTime_findStep (encIn := encStarCatQ)
      ((ComputableInPolyTime.fst (encList encStepEntry) encUnary).comp' hpar)
      ((ComputableInPolyTime.snd (encList encStepEntry) encUnary).comp' hpar)
      (ComputableInPolyTime.snd (encPair encStarCatPar encBits) encNat)
    exact ComputableInPolyTime.bitsAppend hbuf
      (ComputableInPolyTime.optionGetDWithInput hfs (ComputableInPolyTime.const []))
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encStarCatIn) (encP := encStarCatPar) (encA := encNat) (encB := encBits)
    (encL := encList encNat)
    (step := fun (par : List StepEntry × ℕ) (buf : List Bool) (j : ℕ) =>
      buf ++ (findStep par.1 par.2 j).getD [])
    (ComputableInPolyTime.fst encStarCatPar (encList encNat))
    (ComputableInPolyTime.snd encStarCatPar (encList encNat))
    (ComputableInPolyTime.const []) hstep
    (growth := fun p => (encStarCatIn p).length) PolyBounded.self fun p buf j _ => ?_
  simp only [encBits_apply, List.length_append]
  have hword_le : ((findStep p.1.1 p.1.2 j).getD []).length ≤ (encStarCatIn p).length := by
    unfold findStep
    cases hf : p.1.1.find? (fun e => e.1.1 == p.1.2 && e.1.2 == j) with
    | none => simp
    | some e =>
      have he : e ∈ p.1.1 := List.mem_of_find?_eq_some hf
      have h1 := length_le_encPair_right (encPair encUnary encNat) encBits e
      have h2 := SizedListEncoding.length_elem_le (encA := encStepEntry)
        (encL := encList encStepEntry) p.1.1 e he
      have h3 := length_le_encPair_left (encList encStepEntry) encUnary p.1
      have h4 := length_le_encPair_left encStarCatPar (encList encNat) p
      simp only [Option.map_some, Option.getD_some, encBits_apply] at h1 ⊢
      change (encStepEntry e).length ≤ _ at h2
      change (encPair (encPair encUnary encNat) encBits e).length ≤ _ at h2
      change (encList encStepEntry p.1.1).length ≤ (encStarCatPar p.1).length at h3
      change (encStarCatPar p.1).length ≤ (encStarCatIn p).length at h4
      omega
  omega

private abbrev StepCtx :=
  List RPNNode × List AltEntry × List StarEntry × List ParEntry

private abbrev encStepCtx : StepCtx ↪ List Bool :=
  encPair (encList encRPNNode)
    (encPair (encList encAltEntry) (encPair (encList encStarEntry) (encList encParEntry)))

private abbrev encStepQ : ((StepCtx × List StepEntry) × StepEntry) ↪ List Bool :=
  encPair (encPair encStepCtx (encList encStepEntry)) encStepEntry

private theorem computableInPolyTime_checkOneStep :
    ComputableInPolyTime
      (fun q : (StepCtx × List StepEntry) × StepEntry =>
        checkOneStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2)
      encStepQ encBool := by
  have hctx := (ComputableInPolyTime.fst encStepCtx (encList encStepEntry)).comp'
    (ComputableInPolyTime.fst (encPair encStepCtx (encList encStepEntry)) encStepEntry)
  have hnodes := (ComputableInPolyTime.fst (encList encRPNNode) _).comp' hctx
  have hrest1 := (ComputableInPolyTime.snd (encList encRPNNode) _).comp' hctx
  have halts := (ComputableInPolyTime.fst (encList encAltEntry) _).comp' hrest1
  have hrest2 := (ComputableInPolyTime.snd (encList encAltEntry) _).comp' hrest1
  have hstars :=
    (ComputableInPolyTime.fst (encList encStarEntry) (encList encParEntry)).comp' hrest2
  have hpars :=
    (ComputableInPolyTime.snd (encList encStarEntry) (encList encParEntry)).comp' hrest2
  have hver := (ComputableInPolyTime.snd encStepCtx (encList encStepEntry)).comp'
    (ComputableInPolyTime.fst (encPair encStepCtx (encList encStepEntry)) encStepEntry)
  have hst := ComputableInPolyTime.snd (encPair encStepCtx (encList encStepEntry)) encStepEntry
  have hki := (ComputableInPolyTime.fst (encPair encUnary encNat) encBits).comp' hst
  have hk := (ComputableInPolyTime.fst encUnary encNat).comp' hki
  have hi := (ComputableInPolyTime.snd encUnary encNat).comp' hki
  have hu := (ComputableInPolyTime.snd (encPair encUnary encNat) encBits).comp' hst
  have hnd := ComputableInPolyTime.listGetDWithInput hnodes hk (0, (0, 0))
  have htok := (ComputableInPolyTime.fst encNat (encPair encUnary encUnary)).comp' hnd
  have hcs := (ComputableInPolyTime.snd encNat (encPair encUnary encUnary)).comp' hnd
  have hc1 := (ComputableInPolyTime.fst encUnary encUnary).comp' hcs
  have hc2 := (ComputableInPolyTime.snd encUnary encUnary).comp' hcs
  have hbounds := ComputableInPolyTime.bool_not.comp'
    (ComputableInPolyTime.unary_lt' hk ((ComputableInPolyTime.length_list encRPNNode).comp' hnodes))
  have h4 : ComputableInPolyTime
      (fun q : (StepCtx × List StepEntry) × StepEntry =>
        (findStep q.1.2 (q.1.1.1.getD q.2.1.1 (0, (0, 0))).2.1 q.2.1.2).elim false fun u₁ =>
          (findStep q.1.2 (q.1.1.1.getD q.2.1.1 (0, (0, 0))).2.2 q.2.1.2).elim false fun u₂ =>
            q.2.2 == u₁ ++ u₂)
      encStepQ encBool := by
    refine ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_findStep hver hc1 hi) (ComputableInPolyTime.const false) ?_
    have hq := ComputableInPolyTime.fst encStepQ encBits
    refine ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_findStep (hver.comp' hq) (hc2.comp' hq) (hi.comp' hq))
      (ComputableInPolyTime.const false) ?_
    have hq2 := ComputableInPolyTime.fst (encPair encStepQ encBits) encBits
    exact ComputableInPolyTime.beq (hu.comp' (hq.comp' hq2))
      (ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.snd encStepQ encBits).comp' hq2)
        (ComputableInPolyTime.snd (encPair encStepQ encBits) encBits))
  have h5 : ComputableInPolyTime
      (fun q : (StepCtx × List StepEntry) × StepEntry =>
        (findParent q.1.1.2.2.2 q.2.1.2).elim false fun p =>
          (findStep q.1.2 (q.1.1.1.getD q.2.1.1 (0, (0, 0))).2.1 p).elim false fun u₁ =>
            q.2.2 == u₁)
      encStepQ encBool := by
    refine ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_findParent hpars hi) (ComputableInPolyTime.const false) ?_
    have hq := ComputableInPolyTime.fst encStepQ encNat
    refine ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_findStep (hver.comp' hq) (hc1.comp' hq)
        (ComputableInPolyTime.snd encStepQ encNat))
      (ComputableInPolyTime.const false) ?_
    exact ComputableInPolyTime.beq
      (hu.comp' (hq.comp' (ComputableInPolyTime.fst (encPair encStepQ encNat) encBits)))
      (ComputableInPolyTime.snd (encPair encStepQ encNat) encBits)
  have halt : ComputableInPolyTime
      (fun q : (StepCtx × List StepEntry) × StepEntry =>
        (findAlt q.1.1.2.1 (((q.1.1.1.getD q.2.1.1 (0, (0, 0))).1 - 6) / 2) q.2.1.2).elim
          false fun b =>
          if b then
            (findStep q.1.2 (q.1.1.1.getD q.2.1.1 (0, (0, 0))).2.2 q.2.1.2).elim false
              fun u₂ => q.2.2 == u₂
          else
            (findStep q.1.2 (q.1.1.1.getD q.2.1.1 (0, (0, 0))).2.1 q.2.1.2).elim false
              fun u₁ => q.2.2 == u₁)
      encStepQ encBool := by
    have hl := ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub' htok (ComputableInPolyTime.const 6))
      (ComputableInPolyTime.const 2)
    refine ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_findAlt halts hl hi) (ComputableInPolyTime.const false) ?_
    have hq := ComputableInPolyTime.fst encStepQ encBool
    have hR : ComputableInPolyTime
        (fun p : ((StepCtx × List StepEntry) × StepEntry) × Bool =>
          (findStep p.1.1.2 (p.1.1.1.1.getD p.1.2.1.1 (0, (0, 0))).2.2 p.1.2.1.2).elim false
            fun u₂ => p.1.2.2 == u₂)
        (encPair encStepQ encBool) encBool :=
      ComputableInPolyTime.optionElimWithInput
        (computableInPolyTime_findStep (hver.comp' hq) (hc2.comp' hq) (hi.comp' hq))
        (ComputableInPolyTime.const false) <|
          ComputableInPolyTime.beq
            (hu.comp' (hq.comp' (ComputableInPolyTime.fst (encPair encStepQ encBool) encBits)))
            (ComputableInPolyTime.snd (encPair encStepQ encBool) encBits)
    have hL : ComputableInPolyTime
        (fun p : ((StepCtx × List StepEntry) × StepEntry) × Bool =>
          (findStep p.1.1.2 (p.1.1.1.1.getD p.1.2.1.1 (0, (0, 0))).2.1 p.1.2.1.2).elim false
            fun u₁ => p.1.2.2 == u₁)
        (encPair encStepQ encBool) encBool :=
      ComputableInPolyTime.optionElimWithInput
        (computableInPolyTime_findStep (hver.comp' hq) (hc1.comp' hq) (hi.comp' hq))
        (ComputableInPolyTime.const false) <|
          ComputableInPolyTime.beq
            (hu.comp' (hq.comp' (ComputableInPolyTime.fst (encPair encStepQ encBool) encBits)))
            (ComputableInPolyTime.snd (encPair encStepQ encBool) encBits)
    exact ComputableInPolyTime.ite (ComputableInPolyTime.snd encStepQ encBool) hR hL
  have hstar : ComputableInPolyTime
      (fun q : (StepCtx × List StepEntry) × StepEntry =>
        (findStar q.1.1.2.2.1 (((q.1.1.1.getD q.2.1.1 (0, (0, 0))).1 - 7) / 2) q.2.1.2).elim
          false fun js =>
          (js.all fun j =>
            (findStep q.1.2 (q.1.1.1.getD q.2.1.1 (0, (0, 0))).2.1 j).isSome) &&
          (q.2.2 == starConcatWords q.1.2 (q.1.1.1.getD q.2.1.1 (0, (0, 0))).2.1 js))
      encStepQ encBool := by
    have hl := ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub' htok (ComputableInPolyTime.const 7))
      (ComputableInPolyTime.const 2)
    refine ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_findStar hstars hl hi) (ComputableInPolyTime.const false) ?_
    have hq := ComputableInPolyTime.fst encStepQ (encList encNat)
    have hjs := ComputableInPolyTime.snd encStepQ (encList encNat)
    have hall : ComputableInPolyTime
        (fun p : ((StepCtx × List StepEntry) × StepEntry) × List ℕ =>
          p.2.all fun j =>
            (findStep p.1.1.2 (p.1.1.1.1.getD p.1.2.1.1 (0, (0, 0))).2.1 j).isSome)
        (encPair encStepQ (encList encNat)) encBool :=
      ComputableInPolyTime.allWithInput hjs <|
        ComputableInPolyTime.optionIsSome
          (computableInPolyTime_findStep
            (hver.comp' (hq.comp' (ComputableInPolyTime.fst
              (encPair encStepQ (encList encNat)) encNat)))
            (hc1.comp' (hq.comp' (ComputableInPolyTime.fst
              (encPair encStepQ (encList encNat)) encNat)))
            (ComputableInPolyTime.snd (encPair encStepQ (encList encNat)) encNat))
    have hcat := computableInPolyTime_starConcatWords.comp'
      (((hver.comp' hq).prod (hc1.comp' hq)).prod hjs)
    exact ComputableInPolyTime.bool_and' hall (ComputableInPolyTime.beq (hu.comp' hq) hcat)
  unfold checkOneStep
  exact ComputableInPolyTime.ite hbounds (ComputableInPolyTime.const false) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const false) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.beq hu (ComputableInPolyTime.const [])) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.beq hu (ComputableInPolyTime.const [false])) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.beq hu (ComputableInPolyTime.const [true])) <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 4)) h4 <|
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htok (ComputableInPolyTime.const 5)) h5 <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.binary_mod' htok (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const 0)) halt hstar

private abbrev encCheckX : ((FullSRegex Bool ℕ × List Bool) × FullCert) ↪ List Bool :=
  encPair encFullWordInstance encFullCert

private abbrev encCheckAcc : (Bool × List StepEntry) ↪ List Bool :=
  encPair encBool (encList encStepEntry)

/-- The certificate verifier `checkFullCert` is computable in polynomial time. -/
theorem computableInPolyTime_checkFullCert :
    ComputableInPolyTime checkFullCert (encPair encFullWordInstance encFullCert) encBool := by
  have hinst := ComputableInPolyTime.fst encFullWordInstance encFullCert
  have hcert := ComputableInPolyTime.snd encFullWordInstance encFullCert
  have hs := (ComputableInPolyTime.fst encFullSRegex encBits).comp' hinst
  have hw := (ComputableInPolyTime.snd encFullSRegex encBits).comp' hinst
  have hinit := (ComputableInPolyTime.fst encNat _).comp' hcert
  have hc1 := (ComputableInPolyTime.snd encNat _).comp' hcert
  have halts := (ComputableInPolyTime.fst (encList encAltEntry) _).comp' hc1
  have hc2 := (ComputableInPolyTime.snd (encList encAltEntry) _).comp' hc1
  have hstars := (ComputableInPolyTime.fst (encList encStarEntry) _).comp' hc2
  have hc3 := (ComputableInPolyTime.snd (encList encStarEntry) _).comp' hc2
  have hpars :=
    (ComputableInPolyTime.fst (encList encParEntry) (encList encStepEntry)).comp' hc3
  have hsteps :=
    (ComputableInPolyTime.snd (encList encParEntry) (encList encStepEntry)).comp' hc3
  have hnodes :=
    computableInPolyTime_buildRPNNodes.comp' (computableInPolyTime_fullToRPN.comp' hs)
  have hctx : ComputableInPolyTime
      (fun x : (FullSRegex Bool ℕ × List Bool) × FullCert =>
        (buildRPNNodes (fullToRPN x.1.1), x.2.2.1, x.2.2.2.1, x.2.2.2.2.1))
      encCheckX encStepCtx :=
    hnodes.prod (halts.prod (hstars.prod hpars))
  have hfoldStep : ComputableInPolyTime
      (fun q : (StepCtx × Bool × List StepEntry) × StepEntry =>
        if q.1.2.1 && checkOneStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2.2 q.2 then
          (true, q.2 :: q.1.2.2)
        else (false, q.1.2.2))
      (encPair (encPair encStepCtx encCheckAcc) encStepEntry) encCheckAcc := by
    have hq1 := ComputableInPolyTime.fst (encPair encStepCtx encCheckAcc) encStepEntry
    have hst := ComputableInPolyTime.snd (encPair encStepCtx encCheckAcc) encStepEntry
    have hc := (ComputableInPolyTime.fst encStepCtx encCheckAcc).comp' hq1
    have ha := (ComputableInPolyTime.snd encStepCtx encCheckAcc).comp' hq1
    have hb := (ComputableInPolyTime.fst encBool (encList encStepEntry)).comp' ha
    have hv := (ComputableInPolyTime.snd encBool (encList encStepEntry)).comp' ha
    have hchk := computableInPolyTime_checkOneStep.comp' ((hc.prod hv).prod hst)
    exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_and' hb hchk)
      ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.cons' hst hv))
      ((ComputableInPolyTime.const false).prod hv)
  let inv : ((FullSRegex Bool ℕ × List Bool) × FullCert) → List StepEntry →
      Bool × List StepEntry → Prop := fun _ consumed acc =>
    (encList encStepEntry acc.2).length ≤ (encList encStepEntry consumed).length
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encCheckX) (encP := encStepCtx) (encA := encStepEntry) (encB := encCheckAcc)
    (encL := encList encStepEntry)
    (step := fun (ctx : StepCtx) (acc : Bool × List StepEntry) (st : StepEntry) =>
      if acc.1 && checkOneStep ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2 acc.2 st then (true, st :: acc.2)
      else (false, acc.2))
    hctx hsteps (ComputableInPolyTime.const (true, [])) hfoldStep
    inv (fun _ => by simp [inv])
    (fun _ consumed acc st _ hinv => by
      dsimp only [inv] at hinv ⊢
      split_ifs
      · simp only [encList_cons, encList_append, encList_nil, List.length_append, List.length_nil]
        omega
      · simp only [encList_append, encList_cons, encList_nil, List.length_append, List.length_nil]
        omega)
    (size := fun x => (encCheckX x).length + 4) (PolyBounded.self.add (.const 4))
    fun x consumed acc hpref hinv => by
      dsimp only [inv] at hinv
      have hsub : (encList encStepEntry consumed).length ≤
          (encList encStepEntry x.2.2.2.2.2).length :=
        length_encList_sublist encStepEntry hpref.sublist
      have h1 := length_le_encPair_right (encList encParEntry) (encList encStepEntry) x.2.2.2.2
      have h2 := length_le_encPair_right (encList encStarEntry)
        (encPair (encList encParEntry) (encList encStepEntry)) x.2.2.2
      have h3 := length_le_encPair_right (encList encAltEntry)
        (encPair (encList encStarEntry) (encPair (encList encParEntry) (encList encStepEntry)))
        x.2.2
      have h4 := length_le_encPair_right encNat
        (encPair (encList encAltEntry)
          (encPair (encList encStarEntry) (encPair (encList encParEntry) (encList encStepEntry))))
        x.2
      have h5 := length_le_encPair_right encFullWordInstance encFullCert x
      simp only [encCheckAcc, encCheckX, length_encPair, encBool_apply, List.length_singleton]
      omega).1
  have hpos := ComputableInPolyTime.bool_not.comp'
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
      ((ComputableInPolyTime.length_list encRPNNode).comp' hnodes))
  have hparC := ComputableInPolyTime.bool_not.comp'
    (computableInPolyTime_checkParentConsistency.comp' (hstars.prod hpars))
  have hres1 := (ComputableInPolyTime.fst encBool (encList encStepEntry)).comp' hfold
  have hres2 := (ComputableInPolyTime.snd encBool (encList encStepEntry)).comp' hfold
  have hlastIdx := ComputableInPolyTime.unary_sub'
    ((ComputableInPolyTime.length_list encRPNNode).comp' hnodes) (ComputableInPolyTime.const 1)
  have hfinal : ComputableInPolyTime
      (fun x : (FullSRegex Bool ℕ × List Bool) × FullCert =>
        let res := x.2.2.2.2.2.foldl
          (fun acc st =>
            if acc.1 && checkOneStep (buildRPNNodes (fullToRPN x.1.1))
                x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 acc.2 st then (true, st :: acc.2)
            else (false, acc.2))
          (true, [])
        (findStep res.2 ((buildRPNNodes (fullToRPN x.1.1)).length - 1) x.2.1).elim
          false fun u => u == x.1.2)
      encCheckX encBool :=
    ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_findStep hres2 hlastIdx hinit)
      (ComputableInPolyTime.const false) <|
        ComputableInPolyTime.beq (ComputableInPolyTime.snd encCheckX encBits)
          (hw.comp' (ComputableInPolyTime.fst encCheckX encBits))
  unfold checkFullCert
  exact ComputableInPolyTime.ite hpos (ComputableInPolyTime.const false) <|
    ComputableInPolyTime.ite hparC (ComputableInPolyTime.const false) <|
    ComputableInPolyTime.bool_and' hres1 hfinal

end CertVerifier

end Papers.arxiv_2608_18007

end
