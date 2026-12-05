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

public import Papers.arxiv_2608_18007.PSPACENFA
public import Papers.arxiv_2608_18007.ComplexityVerifier

/-!
# Single-World Partial Evaluation and Task Matching for PSPACE Decidability

This module defines the post-order subexpression table `pureSubexprs`, label-consistent single-world
partial evaluation (`altConsistent`, `pevalTable`), and executable simultaneous-task matching
(`matchAtoms`, `matchAllTasks`, `filterStarTasks`) used in Appendix A (`sec:lemma:inPSPACE`,
`main.tex:975-1064`) for Theorem `lemma:inPSPACE`.

## Main definitions

* `Papers.arxiv_2608_18007.pureSubexprs`: post-order subexpression table for `PureSRegex Bool ℕ`.
* `Papers.arxiv_2608_18007.altConsistent`, `Papers.arxiv_2608_18007.pevalTable`: single-world
  partial evaluation into letters and top-level star obligations.
* `Papers.arxiv_2608_18007.matchAtoms`, `Papers.arxiv_2608_18007.matchAllTasks`,
  `Papers.arxiv_2608_18007.filterStarTasks`: executable matching against an ε-NFA.

## Main results

* `Papers.arxiv_2608_18007.buildRPNNodes_pure_spec`: 1:1 alignment of `buildRPNNodes` with
  `pureSubexprs`.
* `Papers.arxiv_2608_18007.pevalTable_spec`: exact semantic equivalence and size-weight bound
  for `pevalTable`.
* `Papers.arxiv_2608_18007.foldl_matchAtomStep_spec`: exact specification of `matchAtomStep`.
-/

public section

namespace Papers.arxiv_2608_18007

/-! ### Pure RPN Subexpression Table -/

section PureSubexprs

/-- Post-order list of all subexpressions of a `PureSRegex Bool ℕ`, aligned with `pureToRPN`. -/
@[expose] def pureSubexprs : PureSRegex Bool ℕ → List (PureSRegex Bool ℕ)
  | .empty => [.empty]
  | .epsilon => [.epsilon]
  | .char a => [.char a]
  | .concat r t => pureSubexprs r ++ pureSubexprs t ++ [.concat r t]
  | .alt l r t => pureSubexprs r ++ pureSubexprs t ++ [.alt l r t]
  | .star l r => pureSubexprs r ++ [.star l r]

@[simp] theorem pureSubexprs_empty : pureSubexprs .empty = [.empty] := rfl
@[simp] theorem pureSubexprs_epsilon : pureSubexprs .epsilon = [.epsilon] := rfl
@[simp] theorem pureSubexprs_char (a : Bool) : pureSubexprs (.char a) = [.char a] := rfl
@[simp] theorem pureSubexprs_concat (r t : PureSRegex Bool ℕ) :
    pureSubexprs (r.concat t) = pureSubexprs r ++ pureSubexprs t ++ [.concat r t] := rfl
@[simp] theorem pureSubexprs_alt (l : ℕ) (r t : PureSRegex Bool ℕ) :
    pureSubexprs (.alt l r t) = pureSubexprs r ++ pureSubexprs t ++ [.alt l r t] := rfl
@[simp] theorem pureSubexprs_star (l : ℕ) (r : PureSRegex Bool ℕ) :
    pureSubexprs (.star l r) = pureSubexprs r ++ [.star l r] := rfl

/-- `pureSubexprs s` has length `s.size`. -/
theorem length_pureSubexprs (s : PureSRegex Bool ℕ) : (pureSubexprs s).length = s.size := by
  induction s with
  | empty | epsilon | char _ => simp [pureSubexprs]
  | concat r t ihr iht => simp [pureSubexprs, ihr, iht]; omega
  | alt l r t ihr iht => simp [pureSubexprs, ihr, iht]; omega
  | star l r ihr => simp [pureSubexprs, ihr]

/-- The final element of `pureSubexprs s` is `s` itself. -/
theorem pureSubexprs_last (s : PureSRegex Bool ℕ) :
    (pureSubexprs s)[s.size - 1]? = some s := by
  cases s with
  | empty | epsilon | char _ => simp [pureSubexprs]
  | concat r t =>
    simp only [pureSubexprs, PureSRegex.size_concat, Nat.add_sub_cancel]
    rw [List.getElem?_append_right (by simp [length_pureSubexprs])]
    simp [length_pureSubexprs]
  | alt l r t =>
    simp only [pureSubexprs, PureSRegex.size_alt, Nat.add_sub_cancel]
    rw [List.getElem?_append_right (by simp [length_pureSubexprs])]
    simp [length_pureSubexprs]
  | star l r =>
    simp only [pureSubexprs, PureSRegex.size_star, Nat.add_sub_cancel]
    rw [List.getElem?_append_right (by simp [length_pureSubexprs])]
    simp [length_pureSubexprs]

/-- Mapping `FullSRegex.ofPure` over `pureSubexprs s` yields `rpnSubexprs (FullSRegex.ofPure s)`. -/
theorem map_ofPure_pureSubexprs (s : PureSRegex Bool ℕ) :
    (pureSubexprs s).map FullSRegex.ofPure = rpnSubexprs (FullSRegex.ofPure s) := by
  induction s with
  | empty | epsilon | char _ => simp [pureSubexprs]
  | concat r t ihr iht => simp [pureSubexprs, ihr, iht]
  | alt l r t ihr iht => simp [pureSubexprs, ihr, iht]
  | star l r ihr => simp [pureSubexprs, ihr]

/-- Exact node-to-subexpression correspondence for `PureSRegex Bool ℕ`. -/
@[expose] def PureNodeMatches (s : PureSRegex Bool ℕ) (k : ℕ) (nd : RPNNode) : Prop :=
  match (pureSubexprs s)[k]? with
  | none => False
  | some .empty => nd.1 = 0
  | some .epsilon => nd.1 = 1
  | some (.char false) => nd.1 = 2
  | some (.char true) => nd.1 = 3
  | some (.concat r t) =>
    nd.1 = 4 ∧ nd.2.1 < k ∧ nd.2.2 < k ∧
    (pureSubexprs s)[nd.2.1]? = some r ∧ (pureSubexprs s)[nd.2.2]? = some t
  | some (.alt l r t) =>
    nd.1 = 2 * l + 6 ∧ nd.2.1 < k ∧ nd.2.2 < k ∧
    (pureSubexprs s)[nd.2.1]? = some r ∧ (pureSubexprs s)[nd.2.2]? = some t
  | some (.star l r) =>
    nd.1 = 2 * l + 7 ∧ nd.2.1 < k ∧ (pureSubexprs s)[nd.2.1]? = some r

/-- Unfolding characterization of `PureNodeMatches` by lookup in `(pureSubexprs s)[k]?`. -/
theorem pureNodeMatches_iff (s : PureSRegex Bool ℕ) (k : ℕ) (nd : RPNNode) :
    PureNodeMatches s k nd ↔
      match (pureSubexprs s)[k]? with
      | none => False
      | some .empty => nd.1 = 0
      | some .epsilon => nd.1 = 1
      | some (.char false) => nd.1 = 2
      | some (.char true) => nd.1 = 3
      | some (.concat r t) =>
        nd.1 = 4 ∧ nd.2.1 < k ∧ nd.2.2 < k ∧
        (pureSubexprs s)[nd.2.1]? = some r ∧ (pureSubexprs s)[nd.2.2]? = some t
      | some (.alt l r t) =>
        nd.1 = 2 * l + 6 ∧ nd.2.1 < k ∧ nd.2.2 < k ∧
        (pureSubexprs s)[nd.2.1]? = some r ∧ (pureSubexprs s)[nd.2.2]? = some t
      | some (.star l r) =>
        nd.1 = 2 * l + 7 ∧ nd.2.1 < k ∧ (pureSubexprs s)[nd.2.1]? = some r := Iff.rfl

private theorem pureSRegex_ofPure_injective :
    Function.Injective (FullSRegex.ofPure : PureSRegex Bool ℕ → FullSRegex Bool ℕ) := by
  intro a
  induction a with
  | empty => intro b h; cases b <;> cases h; rfl
  | epsilon => intro b h; cases b <;> cases h; rfl
  | char x => intro b h; cases b <;> cases h; rfl
  | concat r t ihr iht =>
    intro b h
    cases b with
    | concat r' t' =>
      simp only [FullSRegex.ofPure_concat, FullSRegex.concat.injEq] at h
      exact congrArg₂ _ (ihr h.1) (iht h.2)
    | _ => simp at h
  | alt l r t ihr iht =>
    intro b h
    cases b with
    | alt l' r' t' =>
      simp only [FullSRegex.ofPure_alt, FullSRegex.alt.injEq] at h
      rw [h.1, ihr h.2.1, iht h.2.2]
    | _ => simp at h
  | star l r ihr =>
    intro b h
    cases b with
    | star l' r' =>
      simp only [FullSRegex.ofPure_star, FullSRegex.star.injEq] at h
      rw [h.1, ihr h.2]
    | _ => simp at h

private theorem rpnNodesExpected_children_lt (base : ℕ) (s : FullSRegex Bool ℕ) :
    ∀ k < s.size,
      let nd := (rpnNodesExpected base s).getD k (0, (0, 0))
      (nd.1 = 4 ∨ 6 ≤ nd.1 → nd.2.1 < base + k) ∧
      (nd.1 = 4 ∨ (6 ≤ nd.1 ∧ nd.1 % 2 = 0) → nd.2.2 < base + k) := by
  induction s generalizing base with
  | empty | epsilon =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | char a =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; cases a <;> simp
  | concat r t ihr iht =>
    intro k hk
    have hrp := FullSRegex.size_pos r
    have htp := FullSRegex.size_pos t
    simp only [rpnNodesExpected_concat, FullSRegex.size_concat] at hk ⊢
    by_cases h1 : k < r.size
    · have hget : (rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
          [(4, (base + r.size - 1, base + r.size + t.size - 1))]).getD k (0, (0, 0)) =
          (rpnNodesExpected base r).getD k (0, (0, 0)) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [length_rpnNodesExpected]; omega),
          List.getElem?_append_left (by rw [length_rpnNodesExpected]; exact h1),
          ← List.getD_eq_getElem?_getD]
      rw [hget]; exact ihr base k h1
    · by_cases h2 : k < r.size + t.size
      · have hget : (rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
            [(4, (base + r.size - 1, base + r.size + t.size - 1))]).getD k (0, (0, 0)) =
            (rpnNodesExpected (base + r.size) t).getD (k - r.size) (0, (0, 0)) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem?_append_right (by rw [length_rpnNodesExpected]; omega),
            length_rpnNodesExpected, ← List.getD_eq_getElem?_getD]
        rw [hget]
        have ih' := iht (base + r.size) (k - r.size) (by omega)
        have heq : base + r.size + (k - r.size) = base + k := by omega
        simpa only [heq] using ih'
      · have hk_eq : k = r.size + t.size := by omega
        subst hk_eq
        have hget : (rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
            [(4, (base + r.size - 1, base + r.size + t.size - 1))]).getD (r.size + t.size)
            (0, (0, 0)) = (4, (base + r.size - 1, base + r.size + t.size - 1)) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [length_rpnNodesExpected]),
            List.length_append, length_rpnNodesExpected, length_rpnNodesExpected,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hget]
        exact ⟨fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
  | up r ihr =>
    intro k hk
    have hrp := FullSRegex.size_pos r
    simp only [rpnNodesExpected_up, FullSRegex.size_up] at hk ⊢
    by_cases h1 : k < r.size
    · have hget : (rpnNodesExpected base r ++ [(5, (base + r.size - 1, 0))]).getD k
          (0, (0, 0)) = (rpnNodesExpected base r).getD k (0, (0, 0)) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [length_rpnNodesExpected]; exact h1),
          ← List.getD_eq_getElem?_getD]
      rw [hget]; exact ihr base k h1
    · have hk_eq : k = r.size := by omega
      subst hk_eq
      have hget : (rpnNodesExpected base r ++ [(5, (base + r.size - 1, 0))]).getD r.size
          (0, (0, 0)) = (5, (base + r.size - 1, 0)) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [length_rpnNodesExpected]),
          length_rpnNodesExpected, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hget]; simp
  | alt l r t ihr iht =>
    intro k hk
    have hrp := FullSRegex.size_pos r
    have htp := FullSRegex.size_pos t
    simp only [rpnNodesExpected_alt, FullSRegex.size_alt] at hk ⊢
    by_cases h1 : k < r.size
    · have hget : (rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
          [(2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1))]).getD k (0, (0, 0)) =
          (rpnNodesExpected base r).getD k (0, (0, 0)) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [length_rpnNodesExpected]; omega),
          List.getElem?_append_left (by rw [length_rpnNodesExpected]; exact h1),
          ← List.getD_eq_getElem?_getD]
      rw [hget]; exact ihr base k h1
    · by_cases h2 : k < r.size + t.size
      · have hget : (rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
            [(2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1))]).getD k (0, (0, 0)) =
            (rpnNodesExpected (base + r.size) t).getD (k - r.size) (0, (0, 0)) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem?_append_right (by rw [length_rpnNodesExpected]; omega),
            length_rpnNodesExpected, ← List.getD_eq_getElem?_getD]
        rw [hget]
        have ih' := iht (base + r.size) (k - r.size) (by omega)
        have heq : base + r.size + (k - r.size) = base + k := by omega
        simpa only [heq] using ih'
      · have hk_eq : k = r.size + t.size := by omega
        subst hk_eq
        have hget : (rpnNodesExpected base r ++ rpnNodesExpected (base + r.size) t ++
            [(2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1))]).getD (r.size + t.size)
            (0, (0, 0)) = (2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1)) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [length_rpnNodesExpected]),
            List.length_append, length_rpnNodesExpected, length_rpnNodesExpected,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hget]
        exact ⟨fun _ => by dsimp only; omega, fun _ => by dsimp only; omega⟩
  | star l r ihr =>
    intro k hk
    have hrp := FullSRegex.size_pos r
    simp only [rpnNodesExpected_star, FullSRegex.size_star] at hk ⊢
    by_cases h1 : k < r.size
    · have hget : (rpnNodesExpected base r ++ [(2 * l + 7, (base + r.size - 1, 0))]).getD k
          (0, (0, 0)) = (rpnNodesExpected base r).getD k (0, (0, 0)) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [length_rpnNodesExpected]; exact h1),
          ← List.getD_eq_getElem?_getD]
      rw [hget]; exact ihr base k h1
    · have hk_eq : k = r.size := by omega
      subst hk_eq
      have hget : (rpnNodesExpected base r ++ [(2 * l + 7, (base + r.size - 1, 0))]).getD r.size
          (0, (0, 0)) = (2 * l + 7, (base + r.size - 1, 0)) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [length_rpnNodesExpected]),
          length_rpnNodesExpected, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hget]
      exact ⟨fun _ => by dsimp only; omega,
        fun h => by dsimp only at h; rcases h with h4 | ⟨_, hev⟩ <;> omega⟩

/-- `buildRPNNodes (pureToRPN s)` has length `s.size` and matches `pureSubexprs s` everywhere. -/
theorem buildRPNNodes_pure_spec (s : PureSRegex Bool ℕ) :
    (buildRPNNodes (pureToRPN s)).length = s.size ∧
    ∀ k < s.size,
      PureNodeMatches s k ((buildRPNNodes (pureToRPN s)).getD k (0, (0, 0))) := by
  have hfull := buildRPNNodes_spec (FullSRegex.ofPure s)
  have hexp := buildRPNNodes_eq_expected (FullSRegex.ofPure s)
  rw [fullToRPN_ofPure, FullSRegex.size_ofPure] at hfull
  rw [fullToRPN_ofPure] at hexp
  refine ⟨hfull.1, fun k hk => ?_⟩
  have hm := hfull.2 k hk
  have hch := rpnNodesExpected_children_lt 0 (FullSRegex.ofPure s) k
    (by rw [FullSRegex.size_ofPure]; exact hk)
  rw [← hexp, Nat.zero_add] at hch
  have hget : (pureSubexprs s)[k]? =
      some ((pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk)) :=
    List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact hk)
  have hmap : ∀ (j : ℕ), (rpnSubexprs (FullSRegex.ofPure s))[j]? =
      ((pureSubexprs s)[j]?).map FullSRegex.ofPure := by
    intro j
    rw [← map_ofPure_pureSubexprs, List.getElem?_map]
  have hrecover : ∀ (j : ℕ) (e : PureSRegex Bool ℕ),
      ((pureSubexprs s)[j - 0]?).map FullSRegex.ofPure = some (FullSRegex.ofPure e) →
      (pureSubexprs s)[j]? = some e := by
    intro j e hj
    rw [Nat.sub_zero] at hj
    cases hsub : (pureSubexprs s)[j]? with
    | none => simp [hsub] at hj
    | some e' =>
      simp only [hsub, Option.map_some, Option.some.injEq] at hj
      rw [pureSRegex_ofPure_injective hj]
  simp only [nodeMatches_iff, hmap, hget, Option.map_some] at hm
  simp only [PureNodeMatches, hget]
  cases hcur : (pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk) with
  | empty => simpa [hcur] using hm
  | epsilon => simpa [hcur] using hm
  | char a => cases a <;> simpa [hcur] using hm
  | concat r t =>
    simp only [hcur, FullSRegex.ofPure_concat] at hm
    exact ⟨hm.1, hch.1 (Or.inl hm.1), hch.2 (Or.inl hm.1),
      hrecover _ _ hm.2.2.2.1, hrecover _ _ hm.2.2.2.2⟩
  | alt l r t =>
    simp only [hcur, FullSRegex.ofPure_alt] at hm
    exact ⟨hm.1, hch.1 (Or.inr (by omega)), hch.2 (Or.inr ⟨by omega, by omega⟩),
      hrecover _ _ hm.2.2.2.1, hrecover _ _ hm.2.2.2.2⟩
  | star l r =>
    simp only [hcur, FullSRegex.ofPure_star] at hm
    exact ⟨hm.1, hch.1 (Or.inr (by omega)), hrecover _ _ hm.2.2⟩

/-- Every subexpression in `pureSubexprs s` has positive size. -/
theorem pureSubexprs_size_pos (s : PureSRegex Bool ℕ) {k : ℕ} (hk : k < s.size) :
    0 < ((pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk)).size :=
  PureSRegex.size_pos _

end PureSubexprs

/-! ### Single-World Partial Evaluation -/

section PartialEval

/-- Check whether `altBits` assigns the same branch choice to all alternation nodes sharing a
token (hence sharing a synchronization label). -/
@[expose] def altConsistent (nodes : List RPNNode) (altBits : List Bool) : Bool :=
  (List.range nodes.length).all fun k₁ =>
    (List.range nodes.length).all fun k₂ =>
      if decide (6 ≤ (nodes.getD k₁ (0, (0, 0))).1) &&
          ((nodes.getD k₁ (0, (0, 0))).1 % 2 == 0) &&
          ((nodes.getD k₁ (0, (0, 0))).1 == (nodes.getD k₂ (0, (0, 0))).1) then
        altBits.getD k₁ false == altBits.getD k₂ false
      else true

/-- Compute the partial-evaluation atom list of a single node `nd` at index `k` given already
computed entries `dp` for all indices `< k`. Atoms are `(0, 0)` for `char false`, `(0, 1)` for
`char true`, and `(1, k)` for a top-level star node at index `k`. -/
@[expose] def pevalNodeAux (nd : RPNNode) (altBit : Bool)
    (dp : List (Option (List (ℕ × ℕ)))) (k : ℕ) : Option (List (ℕ × ℕ)) :=
  if nd.1 == 0 then none
  else if nd.1 == 1 then some []
  else if nd.1 == 2 then some [(0, 0)]
  else if nd.1 == 3 then some [(0, 1)]
  else if nd.1 == 4 then
    (dp.getD nd.2.1 none).elim none fun a₁ =>
      (dp.getD nd.2.2 none).elim none fun a₂ => some (a₁ ++ a₂)
  else if nd.1 == 5 then none
  else if nd.1 % 2 == 0 then
    if altBit then dp.getD nd.2.2 none else dp.getD nd.2.1 none
  else some [(1, k)]

/-- Expansion of `pevalNodeAux`. -/
theorem pevalNodeAux_eq (nd : RPNNode) (altBit : Bool)
    (dp : List (Option (List (ℕ × ℕ)))) (k : ℕ) :
    pevalNodeAux nd altBit dp k =
      (if nd.1 == 0 then none
       else if nd.1 == 1 then some []
       else if nd.1 == 2 then some [(0, 0)]
       else if nd.1 == 3 then some [(0, 1)]
       else if nd.1 == 4 then
         (dp.getD nd.2.1 none).elim none fun a₁ =>
           (dp.getD nd.2.2 none).elim none fun a₂ => some (a₁ ++ a₂)
       else if nd.1 == 5 then none
       else if nd.1 % 2 == 0 then
         if altBit then dp.getD nd.2.2 none else dp.getD nd.2.1 none
       else some [(1, k)]) := rfl

/-- Bottom-up dynamic-programming partial evaluation table over `nodes` for `altBits`. -/
@[expose] def pevalTable (nodes : List RPNNode) (altBits : List Bool) :
    List (Option (List (ℕ × ℕ))) :=
  (List.range nodes.length).foldl
    (fun dp k =>
      dp ++ [pevalNodeAux (nodes.getD k (0, (0, 0))) (altBits.getD k false) dp k])
    []

/-- Prefix-stability of `pevalTable` fold: appending future entries preserves earlier indices. -/
theorem pevalTable_fold_spec (nodes : List RPNNode) (altBits : List Bool) (m : ℕ) :
    ((List.range m).foldl
      (fun dp k =>
        dp ++ [pevalNodeAux (nodes.getD k (0, (0, 0))) (altBits.getD k false) dp k])
      []).length = m ∧
    ∀ k < m,
      ((List.range m).foldl
        (fun dp j =>
          dp ++ [pevalNodeAux (nodes.getD j (0, (0, 0))) (altBits.getD j false) dp j])
        []).getD k none =
      pevalNodeAux (nodes.getD k (0, (0, 0))) (altBits.getD k false)
        ((List.range k).foldl
          (fun dp j =>
            dp ++ [pevalNodeAux (nodes.getD j (0, (0, 0))) (altBits.getD j false) dp j])
          []) k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set dp := (List.range m).foldl
      (fun dp j => dp ++ [pevalNodeAux (nodes.getD j (0, (0, 0))) (altBits.getD j false) dp j]) []
    have hdp_len : dp.length = m := ih.1
    refine ⟨by simp [hdp_len], fun k hk => ?_⟩
    by_cases hlt : k < m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdp_len]; exact hlt),
        ← List.getD_eq_getElem?_getD]
      exact ih.2 k hlt
    · have hkm : k = m := by omega
      subst hkm
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hdp_len]), hdp_len,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- `pevalTable` has length `nodes.length`. -/
theorem length_pevalTable (nodes : List RPNNode) (altBits : List Bool) :
    (pevalTable nodes altBits).length = nodes.length :=
  (pevalTable_fold_spec nodes altBits nodes.length).1

/-- Lookups in `pevalTable` at index `k < nodes.length` satisfy the DP recurrence directly against
`pevalTable` itself whenever child pointers are `< k`. -/
theorem pevalTable_getD_eq (nodes : List RPNNode) (altBits : List Bool) {k : ℕ}
    (hk : k < nodes.length)
    (h1 : (nodes.getD k (0, (0, 0))).2.1 < k →
      ((List.range k).foldl
        (fun dp j => dp ++ [pevalNodeAux (nodes.getD j (0, (0, 0))) (altBits.getD j false) dp j])
        []).getD (nodes.getD k (0, (0, 0))).2.1 none =
      (pevalTable nodes altBits).getD (nodes.getD k (0, (0, 0))).2.1 none)
    (h2 : (nodes.getD k (0, (0, 0))).2.2 < k →
      ((List.range k).foldl
        (fun dp j => dp ++ [pevalNodeAux (nodes.getD j (0, (0, 0))) (altBits.getD j false) dp j])
        []).getD (nodes.getD k (0, (0, 0))).2.2 none =
      (pevalTable nodes altBits).getD (nodes.getD k (0, (0, 0))).2.2 none)
    (hc1 : (nodes.getD k (0, (0, 0))).1 = 4 ∨
      (6 ≤ (nodes.getD k (0, (0, 0))).1 ∧ (nodes.getD k (0, (0, 0))).1 % 2 = 0) →
      (nodes.getD k (0, (0, 0))).2.1 < k ∧ (nodes.getD k (0, (0, 0))).2.2 < k) :
    (pevalTable nodes altBits).getD k none =
      pevalNodeAux (nodes.getD k (0, (0, 0))) (altBits.getD k false)
        (pevalTable nodes altBits) k := by
  have hsp := (pevalTable_fold_spec nodes altBits nodes.length).2 k hk
  change (pevalTable nodes altBits).getD k none = _ at hsp
  rw [hsp]
  set dp := (List.range k).foldl
    (fun dp j => dp ++ [pevalNodeAux (nodes.getD j (0, (0, 0))) (altBits.getD j false) dp j]) []
  unfold pevalNodeAux
  rcases htok : (nodes.getD k (0, (0, 0))).1 with _ | _ | _ | _ | _ | _ | t
  · rfl
  · rfl
  · rfl
  · rfl
  · have hlt := hc1 (Or.inl htok)
    simp only [show (4 == 0) = false by decide, show (4 == 1) = false by decide,
      show (4 == 2) = false by decide, show (4 == 3) = false by decide, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [h1 hlt.1, h2 hlt.2]
  · rfl
  · have hne0 : (t + 6 == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (t + 6 == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (t + 6 == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (t + 6 == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (t + 6 == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (t + 6 == 5) = false := beq_false_of_ne (by omega)
    simp only [hne0, hne1, hne2, hne3, hne4, hne5, Bool.false_eq_true, ↓reduceIte]
    by_cases hev : (t + 6) % 2 = 0
    · have hlt := hc1 (Or.inr ⟨by rw [htok]; omega, by rw [htok]; exact hev⟩)
      simp only [beq_iff_eq.mpr hev, ↓reduceIte]
      cases altBits.getD k false
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact h1 hlt.1
      · simp only [↓reduceIte]; exact h2 hlt.2
    · simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte]

/-- Prefix lookup agreement between partial `pevalTable` folds and the full `pevalTable`. -/
theorem pevalTable_prefix_getD (nodes : List RPNNode) (altBits : List Bool)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ nodes.length) :
    ((List.range k).foldl
      (fun dp i => dp ++ [pevalNodeAux (nodes.getD i (0, (0, 0))) (altBits.getD i false) dp i])
      []).getD j none =
    (pevalTable nodes altBits).getD j none := by
  rw [(pevalTable_fold_spec nodes altBits k).2 j hjk]
  have h2 := (pevalTable_fold_spec nodes altBits nodes.length).2 j (lt_of_lt_of_le hjk hk)
  exact h2.symm

/-- Size weight of an atom `(tag, val)` relative to `pureSubexprs s`: letters weigh `1`, while a
top-level star atom `(1, j)` weighs `(pureSubexprs s)[j].size`. -/
@[expose] def atomWeight (s : PureSRegex Bool ℕ) (a : ℕ × ℕ) : ℕ :=
  if a.1 == 1 then ((pureSubexprs s).getD a.2 .empty).size else 1

/-- Semantic meaning of an atom list in a concretization `C` at world `i`: every atom is valid and
the flattened per-atom words equal `w`. -/
@[expose] def AtomsMatch {I : Type*} (C : Concretization I ℕ) (s : PureSRegex Bool ℕ) (i : I)
    (atoms : List (ℕ × ℕ)) (w : List Bool) : Prop :=
  ∃ (ws : List (List Bool)) (hlen : ws.length = atoms.length),
    w = ws.flatten ∧
    ∀ idx (hidx : idx < atoms.length),
      (atoms[idx]'hidx = (0, 0) → ws[idx]'(hlen.symm ▸ hidx) = [false]) ∧
      (atoms[idx]'hidx = (0, 1) → ws[idx]'(hlen.symm ▸ hidx) = [true]) ∧
      (∀ j, atoms[idx]'hidx = (1, j) →
        ∃ (hj : j < s.size),
          C.evalPure ((pureSubexprs s)[j]'(by rw [length_pureSubexprs]; exact hj)) i =
            some (ws[idx]'(hlen.symm ▸ hidx)))

/-- Every atom produced by `pevalTable` on `buildRPNNodes (pureToRPN s)` is well-formed, its total
weight is at most `sub[k].size`, and `pevalTable` matches `C.evalPure` whenever `altBits` agrees
with `C.alt · i` on alternation nodes. -/
theorem pevalTable_spec (s : PureSRegex Bool ℕ) (altBits : List Bool) :
    let nodes := buildRPNNodes (pureToRPN s)
    let tbl := pevalTable nodes altBits
    ∀ k (hk : k < s.size),
      (∀ atoms, tbl.getD k none = some atoms →
        (∀ a ∈ atoms,
          a = (0, 0) ∨ a = (0, 1) ∨
          (a.1 = 1 ∧ a.2 < s.size ∧
            ∃ l body, (pureSubexprs s)[a.2]? = some (.star l body))) ∧
        (atoms.map (atomWeight s)).sum ≤
          ((pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk)).size) ∧
      (∀ {I : Type} (C : Concretization I ℕ) (i : I),
        (∀ j < s.size, ∀ l r t, (pureSubexprs s)[j]? = some (.alt l r t) →
          altBits.getD j false = match C.alt l i with | .left => false | .right => true) →
        ∀ w, C.evalPure ((pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk)) i = some w ↔
          ∃ atoms, tbl.getD k none = some atoms ∧ AtomsMatch C s i atoms w) := by
  intro nodes tbl
  obtain ⟨hlen, hmatch⟩ := buildRPNNodes_pure_spec s
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hk_nd : k < nodes.length := by rw [hlen]; exact hk
    have hcur_eq : (pureSubexprs s)[k]? =
        some ((pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk)) :=
      List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact hk)
    have hm : PureNodeMatches s k (nodes.getD k (0, (0, 0))) := hmatch k hk
    simp only [PureNodeMatches, hcur_eq] at hm
    have hrec : tbl.getD k none =
        pevalNodeAux (nodes.getD k (0, (0, 0))) (altBits.getD k false) tbl k := by
      refine pevalTable_getD_eq nodes altBits hk_nd
        (fun hlt => pevalTable_prefix_getD nodes altBits hlt (le_of_lt hk_nd))
        (fun hlt => pevalTable_prefix_getD nodes altBits hlt (le_of_lt hk_nd)) ?_
      intro hcase
      cases he : (pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk) with
      | empty | epsilon => simp only [he] at hm; rcases hcase with h4 | ⟨h6, _⟩ <;> omega
      | char a => cases a <;> (simp only [he] at hm; rcases hcase with h4 | ⟨h6, _⟩ <;> omega)
      | concat r t => simp only [he] at hm; exact ⟨hm.2.1, hm.2.2.1⟩
      | alt l r t => simp only [he] at hm; exact ⟨hm.2.1, hm.2.2.1⟩
      | star l r => simp only [he] at hm; rcases hcase with h4 | ⟨h6, hev⟩ <;> omega
    cases he : (pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk) with
    | empty =>
      simp only [he] at hm
      have htbl : tbl.getD k none = none := by rw [hrec, pevalNodeAux, hm]; rfl
      refine ⟨fun atoms ha => (by rw [htbl] at ha; cases ha), fun C i _ w => ?_⟩
      simp only [htbl, Concretization.evalPure_empty, reduceCtorEq, false_iff, not_exists,
        not_and]
      intro _ h; cases h
    | epsilon =>
      simp only [he] at hm
      have htbl : tbl.getD k none = some [] := by rw [hrec, pevalNodeAux, hm]; rfl
      refine ⟨fun atoms ha => ?_, fun C i _ w => ?_⟩
      · rw [htbl] at ha; cases ha; simp
      · simp only [htbl, Option.some.injEq, exists_eq_left', Concretization.evalPure_epsilon]
        constructor
        · intro hw; rw [← hw]; exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
        · rintro ⟨ws, hlen_ws, hw, _⟩
          have hnil : ws = [] := List.eq_nil_of_length_eq_zero hlen_ws
          rw [hw, hnil]; rfl
    | char a =>
      cases a
      · simp only [he] at hm
        have htbl : tbl.getD k none = some [(0, 0)] := by rw [hrec, pevalNodeAux, hm]; rfl
        refine ⟨fun atoms ha => ?_, fun C i _ w => ?_⟩
        · rw [htbl] at ha; cases ha; simp [atomWeight]
        · simp only [htbl, Option.some.injEq, exists_eq_left', Concretization.evalPure_char]
          constructor
          · intro hw; rw [← hw]
            exact ⟨[[false]], rfl, rfl, fun idx hidx => by
              have h0 : idx = 0 := by simp at hidx; omega
              subst h0; simp⟩
          · rintro ⟨ws, hlen_ws, hw, hws⟩
            cases ws with
            | nil => simp at hlen_ws
            | cons x xs =>
              have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_ws)
              subst hxs
              have hx := (hws 0 (by simp)).1 rfl
              simp only [List.getElem_cons_zero] at hx
              rw [hw, hx]; rfl
      · simp only [he] at hm
        have htbl : tbl.getD k none = some [(0, 1)] := by rw [hrec, pevalNodeAux, hm]; rfl
        refine ⟨fun atoms ha => ?_, fun C i _ w => ?_⟩
        · rw [htbl] at ha; cases ha; simp [atomWeight]
        · simp only [htbl, Option.some.injEq, exists_eq_left', Concretization.evalPure_char]
          constructor
          · intro hw; rw [← hw]
            exact ⟨[[true]], rfl, rfl, fun idx hidx => by
              have h0 : idx = 0 := by simp at hidx; omega
              subst h0; simp⟩
          · rintro ⟨ws, hlen_ws, hw, hws⟩
            cases ws with
            | nil => simp at hlen_ws
            | cons x xs =>
              have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_ws)
              subst hxs
              have hx := (hws 0 (by simp)).2.1 rfl
              simp only [List.getElem_cons_zero] at hx
              rw [hw, hx]; rfl
    | concat r t =>
      simp only [he] at hm
      rcases hm with ⟨htok, hl_lt, hr_lt, hsub_l, hsub_r⟩
      set lIdx := (nodes.getD k (0, (0, 0))).2.1
      set rIdx := (nodes.getD k (0, (0, 0))).2.2
      have hl_s : lIdx < s.size := lt_trans hl_lt hk
      have hr_s : rIdx < s.size := lt_trans hr_lt hk
      have hr_eq : (pureSubexprs s)[lIdx]'(by rw [length_pureSubexprs]; exact hl_s) = r := by
        have h1 := List.getElem?_eq_getElem (l := pureSubexprs s) (i := lIdx)
          (by rw [length_pureSubexprs]; exact hl_s)
        rw [hsub_l] at h1; exact (Option.some.inj h1).symm
      have ht_eq : (pureSubexprs s)[rIdx]'(by rw [length_pureSubexprs]; exact hr_s) = t := by
        have h1 := List.getElem?_eq_getElem (l := pureSubexprs s) (i := rIdx)
          (by rw [length_pureSubexprs]; exact hr_s)
        rw [hsub_r] at h1; exact (Option.some.inj h1).symm
      obtain ⟨ih_l1, ih_l2⟩ := ih lIdx hl_lt hl_s
      obtain ⟨ih_r1, ih_r2⟩ := ih rIdx hr_lt hr_s
      rw [hr_eq] at ih_l1 ih_l2
      rw [ht_eq] at ih_r1 ih_r2
      have htbl : tbl.getD k none =
          (tbl.getD lIdx none).elim none fun a₁ =>
            (tbl.getD rIdx none).elim none fun a₂ => some (a₁ ++ a₂) := by
        rw [hrec, pevalNodeAux, htok]
        simp only [show (4 == 0) = false by decide, show (4 == 1) = false by decide,
          show (4 == 2) = false by decide, show (4 == 3) = false by decide, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, lIdx, rIdx]
      refine ⟨fun atoms ha => ?_, fun C i hagree w => ?_⟩
      · rw [htbl] at ha
        cases ha1 : tbl.getD lIdx none with
        | none => simp only [ha1, Option.elim_none] at ha; cases ha
        | some a₁ =>
          cases ha2 : tbl.getD rIdx none with
          | none => simp only [ha1, ha2, Option.elim_some, Option.elim_none] at ha; cases ha
          | some a₂ =>
            simp only [ha1, ha2, Option.elim_some, Option.some.injEq] at ha
            subst ha
            obtain ⟨hwf1, hwt1⟩ := ih_l1 a₁ ha1
            obtain ⟨hwf2, hwt2⟩ := ih_r1 a₂ ha2
            refine ⟨fun a ha => ?_, ?_⟩
            · rcases List.mem_append.mp ha with h1 | h2
              · exact hwf1 a h1
              · exact hwf2 a h2
            · simp only [List.map_append, List.sum_append, PureSRegex.size_concat]; omega
      · rw [Concretization.evalPure_concat_eq_some]
        constructor
        · rintro ⟨w₁, w₂, hw₁, hw₂, rfl⟩
          obtain ⟨a₁, ha₁, ws₁, hlen1, hw1_eq, hws1⟩ := (ih_l2 C i hagree w₁).mp hw₁
          obtain ⟨a₂, ha₂, ws₂, hlen2, hw2_eq, hws2⟩ := (ih_r2 C i hagree w₂).mp hw₂
          refine ⟨a₁ ++ a₂, by rw [htbl, ha₁, ha₂]; rfl, ws₁ ++ ws₂, by simp [hlen1, hlen2],
            by simp [hw1_eq, hw2_eq], fun idx hidx => ?_⟩
          by_cases h1 : idx < a₁.length
          · rw [List.getElem_append_left h1, List.getElem_append_left (by omega : idx < ws₁.length)]
            exact hws1 idx h1
          · have h2 : idx - a₁.length < a₂.length := by simp at hidx; omega
            rw [List.getElem_append_right (by omega : a₁.length ≤ idx),
              List.getElem_append_right (by omega : ws₁.length ≤ idx)]
            have hsub_eq : idx - ws₁.length = idx - a₁.length := by omega
            simpa [hsub_eq] using hws2 (idx - a₁.length) h2
        · rintro ⟨atoms, hatoms, ws, hlen_ws, hw_eq, hws⟩
          rw [htbl] at hatoms
          cases ha1 : tbl.getD lIdx none with
          | none => simp only [ha1, Option.elim_none] at hatoms; cases hatoms
          | some a₁ =>
            cases ha2 : tbl.getD rIdx none with
            | none =>
              simp only [ha1, ha2, Option.elim_some, Option.elim_none] at hatoms; cases hatoms
            | some a₂ =>
              simp only [ha1, ha2, Option.elim_some, Option.some.injEq] at hatoms
              subst hatoms
              let ws₁ := ws.take a₁.length
              let ws₂ := ws.drop a₁.length
              have hlen1 : ws₁.length = a₁.length := by simp [ws₁, hlen_ws]
              have hlen2 : ws₂.length = a₂.length := by simp [ws₂, hlen_ws]
              refine ⟨ws₁.flatten, ws₂.flatten, ?_, ?_, ?_⟩
              · refine (ih_l2 C i hagree ws₁.flatten).mpr ⟨a₁, ha1, ws₁, hlen1, rfl, ?_⟩
                intro idx hidx
                have h := hws idx (by simp; omega)
                rw [List.getElem_append_left hidx] at h
                simpa [ws₁, List.getElem_take] using h
              · refine (ih_r2 C i hagree ws₂.flatten).mpr ⟨a₂, ha2, ws₂, hlen2, rfl, ?_⟩
                intro idx hidx
                have h := hws (a₁.length + idx) (by simp; omega)
                rw [List.getElem_append_right (by omega : a₁.length ≤ a₁.length + idx)] at h
                simpa [ws₂, List.getElem_drop, Nat.add_sub_cancel_left] using h
              · rw [hw_eq, ← List.flatten_append, List.take_append_drop]
    | alt l r t =>
      simp only [he] at hm
      rcases hm with ⟨htok, hl_lt, hr_lt, hsub_l, hsub_r⟩
      set lIdx := (nodes.getD k (0, (0, 0))).2.1
      set rIdx := (nodes.getD k (0, (0, 0))).2.2
      have hl_s : lIdx < s.size := lt_trans hl_lt hk
      have hr_s : rIdx < s.size := lt_trans hr_lt hk
      have hr_eq : (pureSubexprs s)[lIdx]'(by rw [length_pureSubexprs]; exact hl_s) = r := by
        have h1 := List.getElem?_eq_getElem (l := pureSubexprs s) (i := lIdx)
          (by rw [length_pureSubexprs]; exact hl_s)
        rw [hsub_l] at h1; exact (Option.some.inj h1).symm
      have ht_eq : (pureSubexprs s)[rIdx]'(by rw [length_pureSubexprs]; exact hr_s) = t := by
        have h1 := List.getElem?_eq_getElem (l := pureSubexprs s) (i := rIdx)
          (by rw [length_pureSubexprs]; exact hr_s)
        rw [hsub_r] at h1; exact (Option.some.inj h1).symm
      obtain ⟨ih_l1, ih_l2⟩ := ih lIdx hl_lt hl_s
      obtain ⟨ih_r1, ih_r2⟩ := ih rIdx hr_lt hr_s
      rw [hr_eq] at ih_l1 ih_l2
      rw [ht_eq] at ih_r1 ih_r2
      have hne0 : (2 * l + 6 == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (2 * l + 6 == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (2 * l + 6 == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (2 * l + 6 == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (2 * l + 6 == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (2 * l + 6 == 5) = false := beq_false_of_ne (by omega)
      have hev : ((2 * l + 6) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      have htbl : tbl.getD k none =
          if altBits.getD k false then tbl.getD rIdx none else tbl.getD lIdx none := by
        rw [hrec]
        simp only [pevalNodeAux, htok, hne0, hne1, hne2, hne3, hne4, hne5, hev,
          Bool.false_eq_true, ↓reduceIte, lIdx, rIdx]
      refine ⟨fun atoms ha => ?_, fun C i hagree w => ?_⟩
      · rw [htbl] at ha
        split_ifs at ha
        · obtain ⟨hwf, hwt⟩ := ih_r1 atoms ha
          exact ⟨hwf, hwt.trans (by simp; omega)⟩
        · obtain ⟨hwf, hwt⟩ := ih_l1 atoms ha
          exact ⟨hwf, hwt.trans (by simp; omega)⟩
      · have hbit := hagree k hk l r t (by rw [hcur_eq, he])
        rw [Concretization.evalPure_alt_eq]
        cases hch : C.alt l i with
        | left =>
          simp only [hch] at hbit
          simp only [htbl, hbit, Bool.false_eq_true, ↓reduceIte]
          exact ih_l2 C i hagree w
        | right =>
          simp only [hch] at hbit
          simp only [htbl, hbit, ↓reduceIte]
          exact ih_r2 C i hagree w
    | star l r =>
      simp only [he] at hm
      rcases hm with ⟨htok, _, _⟩
      have hne0 : (2 * l + 7 == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (2 * l + 7 == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (2 * l + 7 == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (2 * l + 7 == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (2 * l + 7 == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (2 * l + 7 == 5) = false := beq_false_of_ne (by omega)
      have hodd : ((2 * l + 7) % 2 == 0) = false := beq_false_of_ne (by omega)
      have htbl : tbl.getD k none = some [(1, k)] := by
        rw [hrec]
        simp only [pevalNodeAux, htok, hne0, hne1, hne2, hne3, hne4, hne5, hodd,
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun atoms ha => ?_, fun C i _ w => ?_⟩
      · rw [htbl] at ha; cases ha
        refine ⟨fun a hm' => ?_, ?_⟩
        · rw [List.mem_singleton] at hm'; subst hm'
          exact Or.inr (Or.inr ⟨rfl, hk, l, r, by rw [hcur_eq, he]⟩)
        · simp [atomWeight, List.getD_eq_getElem?_getD, hcur_eq, he]
      · simp only [htbl, Option.some.injEq, exists_eq_left']
        constructor
        · intro hw
          refine ⟨[w], rfl, by simp, fun idx hidx => ?_⟩
          have h0 : idx = 0 := by simp at hidx; omega
          subst h0
          refine ⟨fun h => (by cases h), fun h => (by cases h), fun j hj => ?_⟩
          cases hj
          exact ⟨hk, by rw [he]; exact hw⟩
        · rintro ⟨ws, hlen_ws, hw, hws⟩
          cases ws with
          | nil => simp at hlen_ws
          | cons x xs =>
            have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_ws)
            subst hxs
            obtain ⟨hj, hev⟩ := (hws 0 (by simp)).2.2 k rfl
            simp only [List.getElem_cons_zero] at hev
            rw [he] at hev
            simpa [hw] using hev

/-- Every atom list produced by `pevalTable` has length at most `sub[k].size`. -/
theorem length_le_of_pevalTable (s : PureSRegex Bool ℕ) (altBits : List Bool) {k : ℕ}
    (hk : k < s.size) {atoms : List (ℕ × ℕ)}
    (ha : (pevalTable (buildRPNNodes (pureToRPN s)) altBits).getD k none = some atoms) :
    atoms.length ≤ ((pureSubexprs s)[k]'(by rw [length_pureSubexprs]; exact hk)).size := by
  have hwt := ((pevalTable_spec s altBits k hk).1 atoms ha).2
  have h1 : ∀ as : List (ℕ × ℕ), as.length ≤ (as.map (atomWeight s)).sum := by
    intro as
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hpos : 1 ≤ atomWeight s a := by
        unfold atomWeight
        split_ifs
        · exact PureSRegex.size_pos _
        · exact le_rfl
      omega
  exact (h1 atoms).trans hwt

/-- Extracting a concrete `ℕ → Choice` function from a label-consistent `altBits` vector. -/
theorem exists_altFn_of_altConsistent (s : PureSRegex Bool ℕ) (altBits : List Bool)
    (hcons : altConsistent (buildRPNNodes (pureToRPN s)) altBits = true) :
    ∃ altFn : ℕ → Choice,
      ∀ j < s.size, ∀ l r t, (pureSubexprs s)[j]? = some (.alt l r t) →
        altBits.getD j false = match altFn l with | .left => false | .right => true := by
  classical
  set nodes := buildRPNNodes (pureToRPN s)
  obtain ⟨hlen, hmatch⟩ := buildRPNNodes_pure_spec s
  refine ⟨fun l =>
    match (List.range s.size).find? (fun k => (nodes.getD k (0, (0, 0))).1 == 2 * l + 6) with
    | none => .left
    | some k => if altBits.getD k false then .right else .left, ?_⟩
  intro j hj l r t hsub
  have hm := hmatch j hj
  simp only [PureNodeMatches, hsub] at hm
  have hfind_isSome :
      ((List.range s.size).find? (fun k => (nodes.getD k (0, (0, 0))).1 == 2 * l + 6)).isSome :=
    List.find?_isSome.mpr ⟨j, List.mem_range.mpr hj, beq_iff_eq.mpr hm.1⟩
  rcases Option.isSome_iff_exists.mp hfind_isSome with ⟨k₀, hk₀⟩
  dsimp only
  rw [hk₀]
  have hk₀_lt : k₀ < s.size := List.mem_range.mp (List.mem_of_find?_eq_some hk₀)
  have hk₀_tok : (nodes.getD k₀ (0, (0, 0))).1 = 2 * l + 6 := by
    have h1 := List.find?_some hk₀
    exact beq_iff_eq.mp h1
  simp only [altConsistent, List.all_eq_true] at hcons
  have hlen' : nodes.length = s.size := hlen
  have hpair := hcons k₀ (List.mem_range.mpr (by rw [hlen']; exact hk₀_lt))
    j (List.mem_range.mpr (by rw [hlen']; exact hj))
  have hcond : (decide (6 ≤ (nodes.getD k₀ (0, (0, 0))).1) &&
      ((nodes.getD k₀ (0, (0, 0))).1 % 2 == 0) &&
      ((nodes.getD k₀ (0, (0, 0))).1 == (nodes.getD j (0, (0, 0))).1)) = true := by
    rw [hk₀_tok, hm.1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  simp only [hcond, ↓reduceIte, beq_iff_eq] at hpair
  rw [← hpair]
  cases hbit : altBits.getD k₀ false <;> (dsimp only; rw [hbit]; rfl)

/-- Conversely, the `altBits` vector induced by any `altFn : ℕ → Choice` has length `s.size` and
satisfies `altConsistent`. -/
theorem altConsistent_of_altFn (s : PureSRegex Bool ℕ) (altFn : ℕ → Choice) :
    let nodes := buildRPNNodes (pureToRPN s)
    let altBits := (List.range s.size).map fun k =>
      match altFn (((nodes.getD k (0, (0, 0))).1 - 6) / 2) with
      | .left => false
      | .right => true
    altBits.length = s.size ∧
    altConsistent nodes altBits = true ∧
    ∀ j < s.size, ∀ l r t, (pureSubexprs s)[j]? = some (.alt l r t) →
      altBits.getD j false = match altFn l with | .left => false | .right => true := by
  intro nodes altBits
  obtain ⟨hlen, hmatch⟩ := buildRPNNodes_pure_spec s
  refine ⟨by simp [altBits], ?_, ?_⟩
  · simp only [altConsistent, List.all_eq_true]
    intro k₁ hk₁ k₂ hk₂
    rw [List.mem_range, hlen] at hk₁ hk₂
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have h1 : altBits.getD k₁ false =
          match altFn (((nodes.getD k₁ (0, (0, 0))).1 - 6) / 2) with
          | .left => false | .right => true := by
        simp [altBits, List.getD_eq_getElem?_getD, List.getElem?_range hk₁]
      have h2 : altBits.getD k₂ false =
          match altFn (((nodes.getD k₂ (0, (0, 0))).1 - 6) / 2) with
          | .left => false | .right => true := by
        simp [altBits, List.getD_eq_getElem?_getD, List.getElem?_range hk₂]
      rw [h1, h2, hc.2]; exact beq_self_eq_true _
    · rfl
  · intro j hj l r t hsub
    have hm : PureNodeMatches s j (nodes.getD j (0, (0, 0))) := hmatch j hj
    simp only [PureNodeMatches, hsub] at hm
    have hdiv : (2 * l + 6 - 6) / 2 = l := by omega
    simp only [altBits, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
    rw [show nodes[j]?.getD (0, (0, 0)) = nodes.getD j (0, (0, 0)) from
      (List.getD_eq_getElem?_getD ..).symm, hm.1, hdiv]

end PartialEval

/-! ### Executable Task Matching and Star Filtering -/

section TaskMatching

/-- Well-formedness of an ε-NFA table `A = (n, (o, f), eps, fe, te)`. -/
@[expose] def NFAWF (A : NFAData) : Prop :=
  1 ≤ A.1 ∧ A.2.1.1 < A.1 ∧ A.2.1.2 < A.1 ∧
  (∀ e ∈ A.2.2.1, e.1 < A.1 ∧ e.2 < A.1) ∧
  (∀ e ∈ A.2.2.2.1, e.1 < A.1 ∧ e.2 < A.1) ∧
  (∀ e ∈ A.2.2.2.2, e.1 < A.1 ∧ e.2 < A.1)

/-- `thompsonNFA (regexToRPN α)` always satisfies `NFAWF`. -/
theorem nfaWF_thompsonNFA (α : RegularExpression Bool) :
    NFAWF (thompsonNFA (regexToRPN α)) := by
  have h := thompsonNFA_spec α
  rcases h with ⟨_, ho, hf, heps, hfe, hte, _⟩
  exact ⟨by omega, ho, hf, heps, hfe, hte⟩

/-- Well-formedness of a simultaneous task list `tasks` of `(nodeIdx, (o, f))` triples. -/
@[expose] def TaskWF (A : NFAData) (s : PureSRegex Bool ℕ) (tasks : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ tasks, t.1 < s.size ∧ t.2.1 < A.1 ∧ t.2.2 < A.1

/-- Total subexpression-size potential `Φ(tasks) = ∑ t ∈ tasks, sub[t.1].size`. -/
@[expose] def taskPotential (s : PureSRegex Bool ℕ) (tasks : List (ℕ × ℕ × ℕ)) : ℕ :=
  (tasks.map fun t => ((pureSubexprs s).getD t.1 .empty).size).sum

/-- One step of matching a nonempty atom list `atoms` from `o` to `f` using `guesses`. -/
@[expose] def matchAtomStep (A : NFAData) (atoms : List (ℕ × ℕ)) (f : ℕ)
    (acc : Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) (idx : ℕ) :
    Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ) :=
  if idx + 1 == atoms.length then
    if (atoms.getD idx (0, 0)).1 == 0 then
      (acc.1 && charReach A.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2
        ((atoms.getD idx (0, 0)).2 == 1) acc.2.1 f,
       f, acc.2.2.1, acc.2.2.2)
    else
      (acc.1, f, acc.2.2.1, acc.2.2.2 ++ [((atoms.getD idx (0, 0)).2, acc.2.1, f)])
  else
    if (atoms.getD idx (0, 0)).1 == 0 then
      (acc.1 && charReach A.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2
        ((atoms.getD idx (0, 0)).2 == 1) acc.2.1 (acc.2.2.1.headD 0),
       acc.2.2.1.headD 0, acc.2.2.1.tail, acc.2.2.2)
    else
      (acc.1, acc.2.2.1.headD 0, acc.2.2.1.tail,
       acc.2.2.2 ++ [((atoms.getD idx (0, 0)).2, acc.2.1, acc.2.2.1.headD 0)])

/-- Match a single atom list `atoms` from NFA state `o` to `f`, consuming `atoms.length - 1`
intermediate states from `guesses` and appending discovered top-level star obligations. -/
@[expose] def matchAtoms (A : NFAData) (o f : ℕ) (atoms : List (ℕ × ℕ)) (guesses : List ℕ) :
    Bool × List ℕ × List (ℕ × ℕ × ℕ) :=
  if atoms.length == 0 then
    (epsReach A.1 A.2.2.1 o f, guesses, [])
  else
    let res := (List.range atoms.length).foldl (matchAtomStep A atoms f) (true, o, guesses, [])
    (res.1, res.2.2.1, res.2.2.2)

/-- Match every `(k, (o, f))` task in `tasks` against the partial-evaluation table `tbl`, consuming
intermediate NFA states from `guesses` and collecting all pending `(starNodeIdx, (o', f'))`
obligations. -/
@[expose] def matchAllTasks (A : NFAData) (tbl : List (Option (List (ℕ × ℕ))))
    (tasks : List (ℕ × ℕ × ℕ)) (guesses : List ℕ) : Bool × List (ℕ × ℕ × ℕ) :=
  let res := tasks.foldl
    (fun (acc : Bool × List ℕ × List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) =>
      if !acc.1 then acc
      else (tbl.getD t.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
        let r := matchAtoms A t.2.1 t.2.2 atoms acc.2.1
        (r.1, r.2.1, acc.2.2 ++ r.2.2))
    (true, guesses, [])
  (res.1, res.2.2)

/-- Filter `pendingStars` to those star nodes whose RPN token equals `tok`, replacing each star
node index `j` with its body node index `(nodes.getD j _).2.1`. -/
@[expose] def filterStarTasks (nodes : List RPNNode) (pendingStars : List (ℕ × ℕ × ℕ))
    (tok : ℕ) : List (ℕ × ℕ × ℕ) :=
  (pendingStars.filter fun st => (nodes.getD st.1 (0, (0, 0))).1 == tok).map fun st =>
    ((nodes.getD st.1 (0, (0, 0))).2.1, st.2.1, st.2.2)

/-- Sum formula for `taskPotential`. -/
theorem taskPotential_eq_sum (s : PureSRegex Bool ℕ) (tasks : List (ℕ × ℕ × ℕ)) :
    taskPotential s tasks =
      (tasks.map fun t => ((pureSubexprs s).getD t.1 .empty).size).sum := rfl

@[simp] theorem taskPotential_nil (s : PureSRegex Bool ℕ) : taskPotential s [] = 0 := rfl

@[simp] theorem taskPotential_cons (s : PureSRegex Bool ℕ) (t : ℕ × ℕ × ℕ)
    (ts : List (ℕ × ℕ × ℕ)) :
    taskPotential s (t :: ts) =
      ((pureSubexprs s).getD t.1 .empty).size + taskPotential s ts := rfl

/-- Expansion of `matchAtomStep`. -/
theorem matchAtomStep_eq (A : NFAData) (atoms : List (ℕ × ℕ)) (f : ℕ)
    (acc : Bool × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) (idx : ℕ) :
    matchAtomStep A atoms f acc idx =
      (if idx + 1 == atoms.length then
         if (atoms.getD idx (0, 0)).1 == 0 then
           (acc.1 && charReach A.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2
             ((atoms.getD idx (0, 0)).2 == 1) acc.2.1 f,
            f, acc.2.2.1, acc.2.2.2)
         else
           (acc.1, f, acc.2.2.1, acc.2.2.2 ++ [((atoms.getD idx (0, 0)).2, acc.2.1, f)])
       else
         if (atoms.getD idx (0, 0)).1 == 0 then
           (acc.1 && charReach A.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2
             ((atoms.getD idx (0, 0)).2 == 1) acc.2.1 (acc.2.2.1.headD 0),
            acc.2.2.1.headD 0, acc.2.2.1.tail, acc.2.2.2)
         else
           (acc.1, acc.2.2.1.headD 0, acc.2.2.1.tail,
            acc.2.2.2 ++ [((atoms.getD idx (0, 0)).2, acc.2.1, acc.2.2.1.headD 0)])) := rfl

/-- Expansion of `matchAtoms`. -/
theorem matchAtoms_eq (A : NFAData) (o f : ℕ) (atoms : List (ℕ × ℕ)) (guesses : List ℕ) :
    matchAtoms A o f atoms guesses =
      (if atoms.length == 0 then
         (epsReach A.1 A.2.2.1 o f, guesses, [])
       else
         let res := (List.range atoms.length).foldl (matchAtomStep A atoms f) (true, o, guesses, [])
         (res.1, res.2.2.1, res.2.2.2)) := rfl

/-- Expansion of `matchAllTasks`. -/
theorem matchAllTasks_eq (A : NFAData) (tbl : List (Option (List (ℕ × ℕ))))
    (tasks : List (ℕ × ℕ × ℕ)) (guesses : List ℕ) :
    matchAllTasks A tbl tasks guesses =
      (let res := tasks.foldl
         (fun (acc : Bool × List ℕ × List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) =>
           if !acc.1 then acc
           else (tbl.getD t.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
             let r := matchAtoms A t.2.1 t.2.2 atoms acc.2.1
             (r.1, r.2.1, acc.2.2 ++ r.2.2))
         (true, guesses, [])
       (res.1, res.2.2)) := rfl

/-- Map-filter expansion of `filterStarTasks`. -/
theorem filterStarTasks_eq_map (nodes : List RPNNode) (pendingStars : List (ℕ × ℕ × ℕ))
    (tok : ℕ) :
    filterStarTasks nodes pendingStars tok =
      ((pendingStars.filter fun st => (nodes.getD st.1 (0, (0, 0))).1 == tok).map fun st =>
        ((nodes.getD st.1 (0, (0, 0))).2.1, st.2.1, st.2.2)) := rfl

/-- Exact specification of `matchAtoms` on a prefix of length `m ≤ atoms.length` for
`atoms ≠ []`. -/
theorem foldl_matchAtomStep_spec (A : NFAData) (hA : NFAWF A) (s : PureSRegex Bool ℕ)
    (atoms : List (ℕ × ℕ)) (hatoms_wf : ∀ a ∈ atoms, a = (0, 0) ∨ a = (0, 1) ∨
      (a.1 = 1 ∧ a.2 < s.size))
    (o f : ℕ) (ho : o < A.1) (hf : f < A.1) (hne : 0 < atoms.length) :
    ∀ (m : ℕ) (hm : m ≤ atoms.length) (guesses : List ℕ),
      atoms.length ≤ guesses.length →
      (∀ q ∈ guesses, q < A.1) →
      let res := (List.range m).foldl (matchAtomStep A atoms f) (true, o, guesses, [])
      let stateAt (idx : ℕ) : ℕ :=
        if idx = 0 then o
        else if idx = atoms.length then f
        else guesses.getD (idx - 1) 0
      (res.2.1 = stateAt m ∧
       res.2.2.1 = guesses.drop (if m = atoms.length then atoms.length - 1 else m) ∧
       (∀ st ∈ res.2.2.2, st.1 < s.size ∧ st.2.1 < A.1 ∧ st.2.2 < A.1) ∧
       (res.2.2.2.map (fun st => ((pureSubexprs s).getD st.1 .empty).size)).sum ≤
         ((atoms.take m).map (atomWeight s)).sum ∧
       (∀ j o' f', (j, o', f') ∈ res.2.2.2 ↔
         ∃ (idx : ℕ) (hidx : idx < m),
           atoms[idx]'(lt_of_lt_of_le hidx hm) = (1, j) ∧
           o' = stateAt idx ∧ f' = stateAt (idx + 1)) ∧
       (res.1 = true ↔
         ∀ idx (hidx : idx < m),
           (atoms[idx]'(lt_of_lt_of_le hidx hm) = (0, 0) →
             NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 (stateAt idx) (stateAt (idx + 1)) [false]) ∧
           (atoms[idx]'(lt_of_lt_of_le hidx hm) = (0, 1) →
             NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 (stateAt idx)
               (stateAt (idx + 1)) [true]))) := by
  intro m
  induction m with
  | zero =>
    intro _ guesses _ _
    refine ⟨rfl, by simp [show 0 ≠ atoms.length by omega], fun _ h => (by cases h), by simp,
      fun _ _ _ => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by omega)⟩,
      ⟨fun _ _ h => (by omega), fun _ => rfl⟩⟩
  | succ m ihm =>
    intro hm guesses hglen hgbd
    obtain ⟨hst, hdrop, hwf_st, hwt_st, hmem_st, hok_st⟩ := ihm (by omega) guesses hglen hgbd
    set res0 := (List.range m).foldl (matchAtomStep A atoms f) (true, o, guesses, [])
    set stateAt : ℕ → ℕ := fun idx =>
      if idx = 0 then o else if idx = atoms.length then f else guesses.getD (idx - 1) 0
    have hstate_lt : ∀ idx ≤ atoms.length, stateAt idx < A.1 := by
      intro idx hidx
      simp only [stateAt]
      split_ifs with h0 h1
      · exact ho
      · exact hf
      · have hlt : idx - 1 < guesses.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hgbd _ (List.getElem_mem hlt)
    have hcur_eq : res0.2.1 = stateAt m := hst
    have hdrop0 : res0.2.2.1 = guesses.drop m := by
      simpa [show m ≠ atoms.length by omega] using hdrop
    have hhead : res0.2.2.1.headD 0 = guesses.getD m 0 := by
      rw [hdrop0, List.headD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero,
        ← List.getD_eq_getElem?_getD]
    have htail : res0.2.2.1.tail = guesses.drop (m + 1) := by
      rw [hdrop0, List.tail_drop]
    have hatom_get : atoms.getD m (0, 0) = atoms[m]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hatom_wf := hatoms_wf (atoms[m]'(by omega)) (List.getElem_mem _)
    have hstep_fold :
        (List.range (m + 1)).foldl (matchAtomStep A atoms f) (true, o, guesses, []) =
        matchAtomStep A atoms f res0 m := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hnext_eq : (if m + 1 = atoms.length then f else guesses.getD m 0) = stateAt (m + 1) := by
      simp only [stateAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have htake_succ : atoms.take (m + 1) = atoms.take m ++ [atoms[m]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [hstep_fold]
    unfold matchAtomStep
    rw [hatom_get, hcur_eq, hhead, htail]
    have hlt_cur := hstate_lt m (by omega)
    have hlt_nxt := hstate_lt (m + 1) hm
    rcases hatom_wf with h00 | h01 | ⟨h1a, h2a⟩
    · -- Atom `(0, 0)` = `char false`
      have htag0 : (atoms[m]'(by omega)).1 = 0 := by rw [h00]
      have hval0 : ((atoms[m]'(by omega)).2 == 1) = false := by rw [h00]; rfl
      by_cases hlast : m + 1 = atoms.length
      · have hnxt_f : f = stateAt (m + 1) := by simpa [hlast] using hnext_eq
        simp only [beq_iff_eq.mpr hlast, htag0, beq_self_eq_true, hval0, ↓reduceIte]
        refine ⟨hnxt_f, by rw [hdrop0]; simp only [hlast, ↓reduceIte]; congr 1; omega,
          hwf_st, ?_, ?_, ?_⟩
        · rw [htake_succ, List.map_append, List.sum_append]
          exact hwt_st.trans (Nat.le_add_right _ _)
        · intro j o' f'
          rw [hmem_st]
          constructor
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            exact ⟨idx, by omega, h1, h2, h3⟩
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            by_cases hlt : idx < m
            · exact ⟨idx, hlt, h1, h2, h3⟩
            · have heq : idx = m := by omega
              subst heq; rw [h00] at h1; cases h1
        · rw [Bool.and_eq_true, hok_st, hnxt_f,
            charReach_eq_true_iff hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2 hlt_cur hlt_nxt]
          constructor
          · rintro ⟨hprev, hnow⟩ idx hidx
            by_cases hlt : idx < m
            · exact hprev idx hlt
            · have heq : idx = m := by omega
              subst heq; exact ⟨fun _ => hnow, fun h => by rw [h00] at h; cases h⟩
          · intro hall
            exact ⟨fun idx hidx => hall idx (by omega), (hall m (Nat.lt_succ_self m)).1 h00⟩
      · have hnxt_g : guesses.getD m 0 = stateAt (m + 1) := by simpa [hlast] using hnext_eq
        simp only [beq_false_of_ne hlast, Bool.false_eq_true, htag0, beq_self_eq_true, hval0,
          ↓reduceIte]
        refine ⟨hnxt_g, by simp [hlast], hwf_st, ?_, ?_, ?_⟩
        · rw [htake_succ, List.map_append, List.sum_append]
          exact hwt_st.trans (Nat.le_add_right _ _)
        · intro j o' f'
          rw [hmem_st]
          constructor
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            exact ⟨idx, by omega, h1, h2, h3⟩
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            by_cases hlt : idx < m
            · exact ⟨idx, hlt, h1, h2, h3⟩
            · have heq : idx = m := by omega
              subst heq; rw [h00] at h1; cases h1
        · rw [Bool.and_eq_true, hok_st, hnxt_g,
            charReach_eq_true_iff hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2 hlt_cur hlt_nxt]
          constructor
          · rintro ⟨hprev, hnow⟩ idx hidx
            by_cases hlt : idx < m
            · exact hprev idx hlt
            · have heq : idx = m := by omega
              subst heq; exact ⟨fun _ => hnow, fun h => by rw [h00] at h; cases h⟩
          · intro hall
            exact ⟨fun idx hidx => hall idx (by omega), (hall m (Nat.lt_succ_self m)).1 h00⟩
    · -- Atom `(0, 1)` = `char true`
      have htag0 : (atoms[m]'(by omega)).1 = 0 := by rw [h01]
      have hval1 : ((atoms[m]'(by omega)).2 == 1) = true := by rw [h01]; rfl
      by_cases hlast : m + 1 = atoms.length
      · have hnxt_f : f = stateAt (m + 1) := by simpa [hlast] using hnext_eq
        simp only [beq_iff_eq.mpr hlast, htag0, beq_self_eq_true, hval1, ↓reduceIte]
        refine ⟨hnxt_f, by rw [hdrop0]; simp only [hlast, ↓reduceIte]; congr 1; omega,
          hwf_st, ?_, ?_, ?_⟩
        · rw [htake_succ, List.map_append, List.sum_append]
          exact hwt_st.trans (Nat.le_add_right _ _)
        · intro j o' f'
          rw [hmem_st]
          constructor
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            exact ⟨idx, by omega, h1, h2, h3⟩
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            by_cases hlt : idx < m
            · exact ⟨idx, hlt, h1, h2, h3⟩
            · have heq : idx = m := by omega
              subst heq; rw [h01] at h1; cases h1
        · rw [Bool.and_eq_true, hok_st, hnxt_f,
            charReach_eq_true_iff hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2 hlt_cur hlt_nxt]
          constructor
          · rintro ⟨hprev, hnow⟩ idx hidx
            by_cases hlt : idx < m
            · exact hprev idx hlt
            · have heq : idx = m := by omega
              subst heq; exact ⟨fun h => (by rw [h01] at h; cases h), fun _ => hnow⟩
          · intro hall
            exact ⟨fun idx hidx => hall idx (by omega), (hall m (Nat.lt_succ_self m)).2 h01⟩
      · have hnxt_g : guesses.getD m 0 = stateAt (m + 1) := by simpa [hlast] using hnext_eq
        simp only [beq_false_of_ne hlast, Bool.false_eq_true, htag0, beq_self_eq_true, hval1,
          ↓reduceIte]
        refine ⟨hnxt_g, by simp [hlast], hwf_st, ?_, ?_, ?_⟩
        · rw [htake_succ, List.map_append, List.sum_append]
          exact hwt_st.trans (Nat.le_add_right _ _)
        · intro j o' f'
          rw [hmem_st]
          constructor
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            exact ⟨idx, by omega, h1, h2, h3⟩
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            by_cases hlt : idx < m
            · exact ⟨idx, hlt, h1, h2, h3⟩
            · have heq : idx = m := by omega
              subst heq; rw [h01] at h1; cases h1
        · rw [Bool.and_eq_true, hok_st, hnxt_g,
            charReach_eq_true_iff hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2 hlt_cur hlt_nxt]
          constructor
          · rintro ⟨hprev, hnow⟩ idx hidx
            by_cases hlt : idx < m
            · exact hprev idx hlt
            · have heq : idx = m := by omega
              subst heq; exact ⟨fun h => (by rw [h01] at h; cases h), fun _ => hnow⟩
          · intro hall
            exact ⟨fun idx hidx => hall idx (by omega), (hall m (Nat.lt_succ_self m)).2 h01⟩
    · -- Atom `(1, j)` = top-level star at node index `j`
      have htag1 : ((atoms[m]'(by omega)).1 == 0) = false := beq_false_of_ne (by omega)
      have hatom_pair : atoms[m]'(by omega) = (1, (atoms[m]'(by omega)).2) :=
        Prod.ext h1a rfl
      by_cases hlast : m + 1 = atoms.length
      · have hnxt_f : f = stateAt (m + 1) := by simpa [hlast] using hnext_eq
        simp only [beq_iff_eq.mpr hlast, htag1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hnxt_f, by rw [hdrop0]; simp only [hlast, ↓reduceIte]; congr 1; omega,
          ?_, ?_, ?_, ?_⟩
        · intro st hst
          rcases List.mem_append.mp hst with h1 | h2
          · exact hwf_st st h1
          · rw [List.mem_singleton] at h2; subst h2; exact ⟨h2a, hlt_cur, hf⟩
        · rw [htake_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
          simp only [List.map_singleton, List.sum_singleton, atomWeight, h1a, beq_self_eq_true,
            ↓reduceIte]
          omega
        · intro j o' f'
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hmem_st]
          constructor
          · rintro (⟨idx, hidx, h1, h2, h3⟩ | ⟨rfl, rfl, rfl⟩)
            · exact ⟨idx, by omega, h1, h2, h3⟩
            · exact ⟨m, Nat.lt_succ_self m, hatom_pair, rfl, hnxt_f⟩
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            by_cases hlt : idx < m
            · exact Or.inl ⟨idx, hlt, h1, h2, h3⟩
            · have heq : idx = m := by omega
              subst heq
              refine Or.inr ⟨?_, h2, by rw [h3, ← hnxt_f]⟩
              rw [h1]
        · rw [hok_st]
          constructor
          · intro hprev idx hidx
            by_cases hlt : idx < m
            · exact hprev idx hlt
            · have heq : idx = m := by omega
              subst heq
              exact ⟨fun h => (by rw [h] at h1a; cases h1a),
                fun h => (by rw [h] at h1a; cases h1a)⟩
          · intro hall idx hidx; exact hall idx (by omega)
      · have hnxt_g : guesses.getD m 0 = stateAt (m + 1) := by simpa [hlast] using hnext_eq
        simp only [beq_false_of_ne hlast, Bool.false_eq_true, htag1, ↓reduceIte]
        refine ⟨hnxt_g, by simp [hlast], ?_, ?_, ?_, ?_⟩
        · intro st hst
          rcases List.mem_append.mp hst with h1 | h2
          · exact hwf_st st h1
          · rw [List.mem_singleton] at h2; subst h2; rw [hnxt_g]; exact ⟨h2a, hlt_cur, hlt_nxt⟩
        · rw [htake_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
          simp only [List.map_singleton, List.sum_singleton, atomWeight, h1a, beq_self_eq_true,
            ↓reduceIte]
          omega
        · intro j o' f'
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hmem_st]
          constructor
          · rintro (⟨idx, hidx, h1, h2, h3⟩ | ⟨rfl, rfl, rfl⟩)
            · exact ⟨idx, by omega, h1, h2, h3⟩
            · exact ⟨m, Nat.lt_succ_self m, hatom_pair, rfl, hnxt_g⟩
          · rintro ⟨idx, hidx, h1, h2, h3⟩
            by_cases hlt : idx < m
            · exact Or.inl ⟨idx, hlt, h1, h2, h3⟩
            · have heq : idx = m := by omega
              subst heq
              refine Or.inr ⟨?_, h2, by rw [h3, ← hnxt_g]⟩
              rw [h1]
        · rw [hok_st]
          constructor
          · intro hprev idx hidx
            by_cases hlt : idx < m
            · exact hprev idx hlt
            · have heq : idx = m := by omega
              subst heq
              exact ⟨fun h => (by rw [h] at h1a; cases h1a),
                fun h => (by rw [h] at h1a; cases h1a)⟩
          · intro hall idx hidx; exact hall idx (by omega)

end TaskMatching


end Papers.arxiv_2608_18007

end
