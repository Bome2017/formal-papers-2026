module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskii, "Semiring
   identities in the semigroup $B_2$", arXiv:2604.01706, https://arxiv.org/abs/2604.01706.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01706.Defs
public import Papers.arxiv_2604_01706.EdgeClosure

/-!
# Syntactic Completeness of $\Sigma$ for the $B_2$-Invariants

This module proves the syntactic completeness half of the characterization of identities in the
$5$-element Brandt semiring $B_2$ from Section 2 of Vyacheslav Yu. Shaprynskii,
*"Semiring identities in the semigroup $B_2$"* (`arXiv:2604.01706`), showing that every identity
$\mathbf{p} \approx \mathbf{q}$ sharing the four edge-closure invariants $c$, $\rho$,
$\mathrm{Init}$, and $\mathrm{Term}$ is derivable from the finite axiom system $\Sigma$ within the
variety of constant-free additively idempotent semirings (under standard Lean axioms):

1. **Syntactic reversal duality**: invariance of `DerivesSigma` and `DerivesSigmaLE` under
   `FirstOrder.Language.Term.reverse` (`DerivesSigma.reverse`, `DerivesSigmaLE.reverse`), using
   closure of `aiAxioms`, `rookFinEquations`, and `crossingFinEquations` under reversal.
2. **Word-level crossing and rook derivation rules**: transport of `derivesSigmaLE_crossing` and
   `derivesSigmaLE_rook` to `FreeSemigroup` words described by list decompositions.
3. **Witness extraction from edge-closure invariants**:
   - `exists_head_derivesSigmaLE_of_mem_initClass`: if $(x, 1) \in \mathrm{Init}(\mathbf{p})$,
     then there exists a word beginning with $x$ that lies $\le_\Sigma \mathbf{p}$;
   - `exists_last_derivesSigmaLE_of_mem_termClass`: dual witness for
     $(x, 2) \in \mathrm{Term}(\mathbf{p})$;
   - `exists_hasAdjPair_derivesSigmaLE_of_rho`: if $((x, 2), (y, 1)) \in \rho(\mathbf{p})$, then
     there exists a word containing contiguous subword $xy$ that lies $\le_\Sigma \mathbf{p}$.
4. **Syntactic completeness (`derivesSigma_of_sameB2Invariants`)**: if `SameB2Invariants p q`,
   then `DerivesSigma p q`.

## Main declarations

- `Papers.arxiv_2604_01706.DerivesSigma.reverse`,
  `Papers.arxiv_2604_01706.DerivesSigmaLE.reverse`,
  `Papers.arxiv_2604_01706.DerivesSigma.reverse_iff`,
  `Papers.arxiv_2604_01706.DerivesSigmaLE.reverse_iff`.
- `Papers.arxiv_2604_01706.exists_head_derivesSigmaLE_of_mem_initClass`.
- `Papers.arxiv_2604_01706.exists_last_derivesSigmaLE_of_mem_termClass`.
- `Papers.arxiv_2604_01706.exists_hasAdjPair_derivesSigmaLE_of_rho`.
- `Papers.arxiv_2604_01706.derivesSigma_of_sameB2Invariants`.

## Source correspondence

- Source file: `B2-id.tex` (`arXiv:2604.01706`).
- Section 2, lines 288–333 (Lemma `\label{first letters}`):
  `exists_head_derivesSigmaLE_of_mem_initClass`.
- Section 2, lines 335–340 (Corollary `\label{last letters}`):
  `exists_last_derivesSigmaLE_of_mem_termClass`, proved via `DerivesSigmaLE.reverse`.
- Section 2, lines 342–385 (Lemma `\label{inner letters}`):
  `exists_hasAdjPair_derivesSigmaLE_of_rho`.
- Section 2, lines 387–407 (Lemma `\label{final}`): `derivesSigma_of_sameB2Invariants`.

## Formalization Notes

None in the statements formalized in this module (in the prose proof of `\label{inner letters}`,
Case 1 on line 355 prints `\rho_2(\mathbf{p})` where `\rho_1(\mathbf{p})` is meant for the edge
`((z_{k-1}, 1), (y, 1))`, and the word-pattern shorthand `x\mathbf{w}` / `\mathbf{w}x` /
`\mathbf{w}_1 xy \mathbf{w}_2` allows empty contexts `\mathbf{w}, \mathbf{w}_1, \mathbf{w}_2`,
matching the `FreeSemigroup` formulation used here).
-/

public section

namespace Papers.arxiv_2604_01706

open FirstOrder FirstOrder.Language

/-! ### 1. List and `FreeSemigroup` Decomposition Helpers -/

section ListWordHelpers
variable {α : Type*}

private lemma list_dropLast_append_getLast :
    ∀ (l : List α) (hl : l ≠ []), l.dropLast ++ [l.getLast hl] = l
  | [], hl => (hl rfl).elim
  | [_], _ => rfl
  | a :: b :: t, _ => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    rw [List.dropLast_cons_of_ne_nil hbt, List.cons_append,
      List.getLast_cons hbt, list_dropLast_append_getLast (b :: t) hbt]

private lemma list_take_add_one_of_lt :
    ∀ (l : List α) (n : ℕ) (hn : n < l.length),
      l.take (n + 1) = l.take n ++ [l[n]'hn]
  | [], _, hn => by simp at hn
  | a :: _, 0, _ => rfl
  | a :: t, n + 1, hn => by
    have hn' : n < t.length := Nat.lt_of_succ_lt_succ (by simpa using hn)
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (a :: ·) (list_take_add_one_of_lt t n hn')

private lemma word_toList_eq_head_cons_tail (w : FreeSemigroup α) :
    w.toList = [w.head] ++ w.tail := by
  rw [FreeSemigroup.toList_def]; rfl

private lemma word_toList_eq_dropLast_append_last (w : FreeSemigroup α) :
    w.toList = w.toList.dropLast ++ [w.last] := by
  rw [FreeSemigroup.last_def]
  exact (list_dropLast_append_getLast w.toList w.toList_ne_nil).symm

private lemma exists_word_of_toList_eq (l : List α) (hl : l ≠ []) :
    ∃ w : FreeSemigroup α, w.toList = l :=
  ⟨FreeSemigroup.ofList l hl, FreeSemigroup.toList_ofList l hl⟩

private lemma exists_word_of_toList_eq_append {l₁ l₂ : List α} (h : l₁ ≠ [] ∨ l₂ ≠ []) :
    ∃ w : FreeSemigroup α, w.toList = l₁ ++ l₂ :=
  exists_word_of_toList_eq (l₁ ++ l₂) (by
    rcases h with h1 | h2
    · exact List.append_ne_nil_of_left_ne_nil h1 l₂
    · exact List.append_ne_nil_of_right_ne_nil l₁ h2)

end ListWordHelpers

/-! ### 2. Word-Support Bridges for Optional Term Constructors -/

section WordTermBridge
variable {α : Type*}

private def listToOptTerm : List α → Option (addIdempSemiring.Term α)
  | [] => none
  | a :: t => some (FreeSemigroup.toTerm ⟨a, t⟩)

private lemma listToOptTerm_nil : listToOptTerm ([] : List α) = none := rfl

private lemma listToOptTerm_cons (a : α) (t : List α) :
    listToOptTerm (a :: t) = some (FreeSemigroup.toTerm ⟨a, t⟩) := rfl

private lemma isSome_listToOptTerm (l : List α) :
    (listToOptTerm l).isSome = true ↔ l ≠ [] := by
  cases l with
  | nil => simp [listToOptTerm_nil]
  | cons a t => simp [listToOptTerm_cons]

private lemma wordSupport_mulTerm_singleton [DecidableEq α]
    {t₁ t₂ : addIdempSemiring.Term α} {u v : FreeSemigroup α}
    (h₁ : t₁.wordSupport = {u}) (h₂ : t₂.wordSupport = {v}) :
    (AddIdempSemiring.mulTerm t₁ t₂).wordSupport = {u * v} := by
  rw [Term.wordSupport_mulTerm, h₁, h₂]
  ext w
  simp [AddIdempSemiring.mem_mulFinset, eq_comm]

private lemma wordSupport_optSandwich_listToOptTerm [DecidableEq α]
    (l : List α) (y : FreeSemigroup α) (r : List α) {w : FreeSemigroup α}
    (hw : w.toList = l ++ y.toList ++ r) :
    (optSandwich (listToOptTerm l) y.toTerm (listToOptTerm r)).wordSupport = {w} := by
  cases l with
  | nil =>
    cases r with
    | nil =>
      rw [listToOptTerm_nil, optSandwich_none_none, Term.wordSupport_toTerm]
      have hyw : y = w := FreeSemigroup.toList_injective (by simpa using hw.symm)
      rw [hyw]
    | cons b s =>
      rw [listToOptTerm_nil, listToOptTerm_cons, optSandwich_none_some,
        wordSupport_mulTerm_singleton (Term.wordSupport_toTerm y)
          (Term.wordSupport_toTerm ⟨b, s⟩)]
      congr 1
      apply FreeSemigroup.toList_injective
      rw [FreeSemigroup.toList_mul, hw]
      rfl
  | cons a t =>
    cases r with
    | nil =>
      rw [listToOptTerm_cons, listToOptTerm_nil, optSandwich_some_none,
        wordSupport_mulTerm_singleton (Term.wordSupport_toTerm ⟨a, t⟩)
          (Term.wordSupport_toTerm y)]
      congr 1
      apply FreeSemigroup.toList_injective
      rw [FreeSemigroup.toList_mul, hw]
      simp [FreeSemigroup.toList_def]
    | cons b s =>
      rw [listToOptTerm_cons, listToOptTerm_cons, optSandwich_some_some]
      rw [wordSupport_mulTerm_singleton
        (wordSupport_mulTerm_singleton (Term.wordSupport_toTerm ⟨a, t⟩)
          (Term.wordSupport_toTerm y))
        (Term.wordSupport_toTerm ⟨b, s⟩)]
      congr 1
      apply FreeSemigroup.toList_injective
      rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_mul, hw]
      rfl

private lemma wordSupport_optConcat_listToOptTerm [DecidableEq α]
    (l r : List α) (h : (listToOptTerm l).isSome = true ∨ (listToOptTerm r).isSome = true)
    {w : FreeSemigroup α} (hw : w.toList = l ++ r) :
    (optConcat (listToOptTerm l) (listToOptTerm r) h).wordSupport = {w} := by
  cases l with
  | nil =>
    cases r with
    | nil => simp [listToOptTerm_nil] at h
    | cons b s =>
      have h_eq : optConcat (listToOptTerm []) (listToOptTerm (b :: s)) h =
          FreeSemigroup.toTerm ⟨b, s⟩ := rfl
      rw [h_eq, Term.wordSupport_toTerm]
      congr 1
      apply FreeSemigroup.toList_injective
      rw [hw]
      rfl
  | cons a t =>
    cases r with
    | nil =>
      have h_eq : optConcat (listToOptTerm (a :: t)) (listToOptTerm []) h =
          FreeSemigroup.toTerm ⟨a, t⟩ := rfl
      rw [h_eq, Term.wordSupport_toTerm]
      congr 1
      apply FreeSemigroup.toList_injective
      rw [hw]
      simp [FreeSemigroup.toList_def]
    | cons b s =>
      have h_eq : optConcat (listToOptTerm (a :: t)) (listToOptTerm (b :: s)) h =
          AddIdempSemiring.mulTerm (FreeSemigroup.toTerm ⟨a, t⟩)
            (FreeSemigroup.toTerm ⟨b, s⟩) := rfl
      rw [h_eq, wordSupport_mulTerm_singleton (Term.wordSupport_toTerm ⟨a, t⟩)
        (Term.wordSupport_toTerm ⟨b, s⟩)]
      congr 1
      apply FreeSemigroup.toList_injective
      rw [FreeSemigroup.toList_mul, hw]
      rfl

private lemma derivesSigmaLE_of_wordSupport_singleton [DecidableEq α]
    {p t : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (ht : t.wordSupport = {w}) (hw : DerivesSigmaLE w.toTerm p) :
    DerivesSigmaLE t p :=
  (DerivesSigmaLE.of_derivesSigma
    (DerivesSigma.of_wordSupport_eq (ht.trans (Term.wordSupport_toTerm w).symm))).trans hw

private lemma derivesSigmaLE_word_of_term [DecidableEq α]
    {p t : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (ht : t.wordSupport = {w}) (htp : DerivesSigmaLE t p) :
    DerivesSigmaLE w.toTerm p :=
  (DerivesSigmaLE.of_derivesSigma
    (DerivesSigma.of_wordSupport_eq ((Term.wordSupport_toTerm w).trans ht.symm))).trans htp

end WordTermBridge

/-! ### 3. Word-Level Crossing and Rook Rules -/

section WordRules
variable {α : Type*}

private lemma derivesSigmaLE_word_crossing {p : addIdempSemiring.Term α}
    (x1 x2 : List α) (y : FreeSemigroup α) (z1 z2 : List α)
    {w12 w11 w22 : FreeSemigroup α}
    (hw12 : w12.toList = x1 ++ y.toList ++ z2)
    (hw11 : w11.toList = x1 ++ y.toList ++ z1)
    (hw22 : w22.toList = x2 ++ y.toList ++ z2)
    (h11 : DerivesSigmaLE w11.toTerm p)
    (h22 : DerivesSigmaLE w22.toTerm p) :
    DerivesSigmaLE w12.toTerm p := by
  classical
  let ox1 := listToOptTerm x1
  let ox2 := listToOptTerm x2
  let oz1 := listToOptTerm z1
  let oz2 := listToOptTerm z2
  have hc := derivesSigmaLE_crossing ox1 ox2 y.toTerm oz1 oz2
  have h11' : DerivesSigmaLE (optSandwich ox1 y.toTerm oz1) p :=
    derivesSigmaLE_of_wordSupport_singleton
      (wordSupport_optSandwich_listToOptTerm x1 y z1 hw11) h11
  have h22' : DerivesSigmaLE (optSandwich ox2 y.toTerm oz2) p :=
    derivesSigmaLE_of_wordSupport_singleton
      (wordSupport_optSandwich_listToOptTerm x2 y z2 hw22) h22
  exact derivesSigmaLE_word_of_term
    (wordSupport_optSandwich_listToOptTerm x1 y z2 hw12)
    (hc.trans (DerivesSigmaLE.add_lub h11' h22'))

private lemma derivesSigmaLE_word_rook {p : addIdempSemiring.Term α}
    (x1 x2 z1 z2 : List α) (h : (x1 ≠ [] ∧ x2 ≠ []) ∨ (z1 ≠ [] ∧ z2 ≠ []))
    {w22 w11 w12 w21 : FreeSemigroup α}
    (hw22 : w22.toList = x2 ++ z2)
    (hw11 : w11.toList = x1 ++ z1)
    (hw12 : w12.toList = x1 ++ z2)
    (hw21 : w21.toList = x2 ++ z1)
    (h11 : DerivesSigmaLE w11.toTerm p)
    (h12 : DerivesSigmaLE w12.toTerm p)
    (h21 : DerivesSigmaLE w21.toTerm p) :
    DerivesSigmaLE w22.toTerm p := by
  classical
  let ox1 := listToOptTerm x1
  let ox2 := listToOptTerm x2
  let oz1 := listToOptTerm z1
  let oz2 := listToOptTerm z2
  have hvalid : ValidRookFlags ox1.isSome ox2.isSome oz1.isSome oz2.isSome := by
    rcases h with ⟨hx1, hx2⟩ | ⟨hz1, hz2⟩
    · exact Or.inl ⟨(isSome_listToOptTerm x1).mpr hx1, (isSome_listToOptTerm x2).mpr hx2⟩
    · exact Or.inr ⟨(isSome_listToOptTerm z1).mpr hz1, (isSome_listToOptTerm z2).mpr hz2⟩
  have hrook := derivesSigmaLE_rook ox1 ox2 oz1 oz2 hvalid
  have h11' : DerivesSigmaLE (optConcat ox1 oz1 (validRookFlags_iff_four_nonempty.mp hvalid).2.1)
      p :=
    derivesSigmaLE_of_wordSupport_singleton
      (wordSupport_optConcat_listToOptTerm x1 z1 _ hw11) h11
  have h12' : DerivesSigmaLE (optConcat ox1 oz2 (validRookFlags_iff_four_nonempty.mp hvalid).2.2.1)
      p :=
    derivesSigmaLE_of_wordSupport_singleton
      (wordSupport_optConcat_listToOptTerm x1 z2 _ hw12) h12
  have h21' : DerivesSigmaLE (optConcat ox2 oz1 (validRookFlags_iff_four_nonempty.mp hvalid).2.2.2)
      p :=
    derivesSigmaLE_of_wordSupport_singleton
      (wordSupport_optConcat_listToOptTerm x2 z1 _ hw21) h21
  exact derivesSigmaLE_word_of_term
    (wordSupport_optConcat_listToOptTerm x2 z2 _ hw22)
    (hrook.trans (DerivesSigmaLE.add_lub (DerivesSigmaLE.add_lub h11' h12') h21'))

end WordRules

/-! ### 4. Syntactic Reversal Duality for $\approx_\Sigma$ and $\le_\Sigma$ -/

section ReversalDuality

private lemma boolVar_eq {α : Type*} (b : Bool) (a : α) :
    boolVar b a = if b then some (.var a) else none := rfl

private lemma boolVar_isSome {α : Type*} (b : Bool) (a : α) :
    (boolVar b a).isSome = b := by
  cases b <;> rfl

private lemma boolVar_map_reverse {α : Type*} (b : Bool) (a : α) :
    (boolVar b a).map Term.reverse = boolVar b a := by
  cases b <;> rfl

private lemma validRookFlags_symm {bx1 bx2 bz1 bz2 : Bool}
    (h : ValidRookFlags bx1 bx2 bz1 bz2) : ValidRookFlags bz1 bz2 bx1 bx2 := by
  cases bx1 <;> cases bx2 <;> cases bz1 <;> cases bz2 <;>
    simp_all [validRookFlags_iff_four_nonempty]

private lemma wordSupport_optSandwich_reverse {α : Type*} [DecidableEq α]
    (ox : Option (addIdempSemiring.Term α)) (y : addIdempSemiring.Term α)
    (oz : Option (addIdempSemiring.Term α)) :
    (optSandwich ox y oz).reverse.wordSupport =
      (optSandwich (oz.map Term.reverse) y.reverse (ox.map Term.reverse)).wordSupport := by
  cases ox <;> cases oz <;>
    simp [Term.wordSupport_mulTerm, AddIdempSemiring.mulFinset_assoc]

private lemma wordSupport_optConcat_boolVar_reverse {α : Type*} [DecidableEq α]
    (b1 b2 : Bool) (i1 i2 : α)
    (h : (boolVar b1 i1).isSome = true ∨ (boolVar b2 i2).isSome = true)
    (h' : (boolVar b2 i2).isSome = true ∨ (boolVar b1 i1).isSome = true) :
    (optConcat (boolVar b1 i1) (boolVar b2 i2) h).reverse.wordSupport =
      (optConcat (boolVar b2 i2) (boolVar b1 i1) h').wordSupport := by
  cases b1 <;> cases b2
  · simp [boolVar_isSome] at h
  · rfl
  · rfl
  · rfl

private lemma rookFinEq_eq (bx1 bx2 bz1 bz2 : Bool)
    (h : ValidRookFlags bx1 bx2 bz1 bz2) :
    let h4 := validRookFlags_iff_four_nonempty.mp h
    let w22 := optConcat (boolVar bx2 1) (boolVar bz2 3) (by simpa [boolVar_isSome] using h4.1)
    let w11 := optConcat (boolVar bx1 0) (boolVar bz1 2) (by simpa [boolVar_isSome] using h4.2.1)
    let w12 := optConcat (boolVar bx1 0) (boolVar bz2 3) (by simpa [boolVar_isSome] using h4.2.2.1)
    let w21 := optConcat (boolVar bx2 1) (boolVar bz1 2) (by simpa [boolVar_isSome] using h4.2.2.2)
    rookFinEq bx1 bx2 bz1 bz2 h = ⟨4, AddIdempSemiring.absorbEq w22
      (AddIdempSemiring.addTerm (AddIdempSemiring.addTerm w11 w12) w21)⟩ := by
  cases bx1 <;> cases bx2 <;> cases bz1 <;> cases bz2 <;>
    first | exact absurd h (by decide) | rfl

private lemma crossingFinEq_eq (bx1 bx2 bz1 bz2 : Bool) :
    crossingFinEq bx1 bx2 bz1 bz2 =
      ⟨5, AddIdempSemiring.absorbEq
        (optSandwich (boolVar bx1 0) (.var 2) (boolVar bz2 4))
        (AddIdempSemiring.addTerm
          (optSandwich (boolVar bx1 0) (.var 2) (boolVar bz1 3))
          (optSandwich (boolVar bx2 1) (.var 2) (boolVar bz2 4)))⟩ := rfl

private lemma derivesSigma_reverse_rookFinEq (bx1 bx2 bz1 bz2 : Bool)
    (h : ValidRookFlags bx1 bx2 bz1 bz2) :
    DerivesSigma (rookFinEq bx1 bx2 bz1 bz2 h).2.1.reverse
      (rookFinEq bx1 bx2 bz1 bz2 h).2.2.reverse := by
  rw [rookFinEq_eq bx1 bx2 bz1 bz2 h]
  dsimp only [AddIdempSemiring.absorbEq_def]
  rw [Term.reverse_addTerm]
  have h4 := validRookFlags_iff_four_nonempty.mp h
  have hvalid : ValidRookFlags (boolVar bz1 (2 : Fin 4)).isSome (boolVar bz2 (3 : Fin 4)).isSome
      (boolVar bx1 (0 : Fin 4)).isSome (boolVar bx2 (1 : Fin 4)).isSome := by
    simpa [boolVar_isSome] using validRookFlags_symm h
  have h4' := validRookFlags_iff_four_nonempty.mp hvalid
  have hr := derivesSigmaLE_rook (boolVar bz1 (2 : Fin 4)) (boolVar bz2 (3 : Fin 4))
    (boolVar bx1 (0 : Fin 4)) (boolVar bx2 (1 : Fin 4)) hvalid
  rw [derivesSigmaLE_def] at hr
  have hlhs : DerivesSigma
      (optConcat (boolVar bx2 (1 : Fin 4)) (boolVar bz2 (3 : Fin 4))
        (by simpa [boolVar_isSome] using h4.1)).reverse
      (optConcat (boolVar bz2 (3 : Fin 4)) (boolVar bx2 (1 : Fin 4)) h4'.1) :=
    DerivesSigma.of_wordSupport_eq (wordSupport_optConcat_boolVar_reverse _ _ _ _ _ h4'.1)
  have hrhs : DerivesSigma
      (AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm
          (optConcat (boolVar bx1 (0 : Fin 4)) (boolVar bz1 (2 : Fin 4))
            (by simpa [boolVar_isSome] using h4.2.1))
          (optConcat (boolVar bx1 (0 : Fin 4)) (boolVar bz2 (3 : Fin 4))
            (by simpa [boolVar_isSome] using h4.2.2.1)))
        (optConcat (boolVar bx2 (1 : Fin 4)) (boolVar bz1 (2 : Fin 4))
          (by simpa [boolVar_isSome] using h4.2.2.2))).reverse
      (AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm
          (optConcat (boolVar bz1 (2 : Fin 4)) (boolVar bx1 (0 : Fin 4)) h4'.2.1)
          (optConcat (boolVar bz1 (2 : Fin 4)) (boolVar bx2 (1 : Fin 4)) h4'.2.2.1))
        (optConcat (boolVar bz2 (3 : Fin 4)) (boolVar bx1 (0 : Fin 4)) h4'.2.2.2)) :=
    DerivesSigma.of_wordSupport_eq <| by
      rw [Term.reverse_addTerm, Term.reverse_addTerm,
        Term.wordSupport_addTerm, Term.wordSupport_addTerm,
        Term.wordSupport_addTerm, Term.wordSupport_addTerm,
        wordSupport_optConcat_boolVar_reverse _ _ _ _ _ h4'.2.1,
        wordSupport_optConcat_boolVar_reverse _ _ _ _ _ h4'.2.2.2,
        wordSupport_optConcat_boolVar_reverse _ _ _ _ _ h4'.2.2.1]
      ac_rfl
  exact ((DerivesSigma.add hlhs hrhs).trans hr).trans hrhs.symm

private lemma derivesSigma_reverse_crossingFinEq (bx1 bx2 bz1 bz2 : Bool) :
    DerivesSigma (crossingFinEq bx1 bx2 bz1 bz2).2.1.reverse
      (crossingFinEq bx1 bx2 bz1 bz2).2.2.reverse := by
  rw [crossingFinEq_eq bx1 bx2 bz1 bz2]
  dsimp only [AddIdempSemiring.absorbEq_def]
  rw [Term.reverse_addTerm]
  have hc := derivesSigmaLE_crossing (boolVar bz2 4) (boolVar bz1 3) (.var (2 : Fin 5))
    (boolVar bx2 1) (boolVar bx1 0)
  rw [derivesSigmaLE_def] at hc
  have hlhs : DerivesSigma
      (optSandwich (boolVar bx1 0) (.var (2 : Fin 5)) (boolVar bz2 4)).reverse
      (optSandwich (boolVar bz2 4) (.var (2 : Fin 5)) (boolVar bx1 0)) :=
    DerivesSigma.of_wordSupport_eq <| by
      rw [wordSupport_optSandwich_reverse, boolVar_map_reverse, boolVar_map_reverse,
        Term.reverse_var]
  have hrhs : DerivesSigma
      (AddIdempSemiring.addTerm
        (optSandwich (boolVar bx1 0) (.var (2 : Fin 5)) (boolVar bz1 3)).reverse
        (optSandwich (boolVar bx2 1) (.var (2 : Fin 5)) (boolVar bz2 4)).reverse)
      (AddIdempSemiring.addTerm
        (optSandwich (boolVar bz2 4) (.var (2 : Fin 5)) (boolVar bx2 1))
        (optSandwich (boolVar bz1 3) (.var (2 : Fin 5)) (boolVar bx1 0))) :=
    DerivesSigma.of_wordSupport_eq <| by
      rw [Term.wordSupport_addTerm, Term.wordSupport_addTerm,
        wordSupport_optSandwich_reverse, wordSupport_optSandwich_reverse,
        boolVar_map_reverse, boolVar_map_reverse, boolVar_map_reverse, boolVar_map_reverse,
        Term.reverse_var, Finset.union_comm]
  exact ((DerivesSigma.add hlhs hrhs).trans hc).trans hrhs.symm

private lemma derivesSigma_reverse_b2BasisAxioms :
    ∀ e ∈ b2BasisAxioms, DerivesSigma e.2.1.reverse e.2.2.reverse := by
  intro e he
  rw [b2BasisAxioms_def, Finset.mem_union] at he
  rcases he with hai | hsig
  · have hws : e.2.1.wordSupport = e.2.2.wordSupport := by
      have hsat := AddIdempSemiring.satisfies_aiAxioms
        (S := AddIdempSemiring.NonemptyFinLang (Fin e.1)) e hai
        AddIdempSemiring.NonemptyFinLang.single
      have hc := congrArg Subtype.val hsat
      rwa [Term.realize_nonemptyFinLang_single, Term.realize_nonemptyFinLang_single] at hc
    exact DerivesSigma.of_wordSupport_eq <| by
      rw [Term.wordSupport_reverse, Term.wordSupport_reverse, hws]
  · rw [sigmaAxioms_def, Finset.mem_union] at hsig
    rcases hsig with hr | hc
    · rcases Finset.mem_image.mp hr with ⟨⟨⟨bx1, bx2, bz1, bz2⟩, h⟩, _, rfl⟩
      exact derivesSigma_reverse_rookFinEq bx1 bx2 bz1 bz2 h
    · rcases Finset.mem_image.mp hc with ⟨⟨bx1, bx2, bz1, bz2⟩, _, rfl⟩
      exact derivesSigma_reverse_crossingFinEq bx1 bx2 bz1 bz2

/-- Syntactic reversal invariance of equational derivability $\approx_\Sigma$:
if $\mathbf{p} \approx_\Sigma \mathbf{q}$, then $\mathbf{p}^{\mathrm{rev}} \approx_\Sigma
\mathbf{q}^{\mathrm{rev}}$. -/
theorem DerivesSigma.reverse {α : Type*} {p q : addIdempSemiring.Term α}
    (h : DerivesSigma p q) : DerivesSigma p.reverse q.reverse := by
  rw [derivesSigma_def] at h ⊢
  refine (AddIdempSemiring.derives_reverse h).cut ?_
  rintro _ ⟨e, he, rfl⟩
  exact derivesSigma_reverse_b2BasisAxioms e (Finset.mem_coe.mp he)

/-- Characterization of $\approx_\Sigma$ under syntactic reversal. -/
theorem DerivesSigma.reverse_iff {α : Type*} {p q : addIdempSemiring.Term α} :
    DerivesSigma p.reverse q.reverse ↔ DerivesSigma p q :=
  ⟨fun h ↦ by simpa only [Term.reverse_reverse] using h.reverse, DerivesSigma.reverse⟩

/-- Syntactic reversal invariance of $\le_\Sigma$:
if $\mathbf{p} \le_\Sigma \mathbf{q}$, then $\mathbf{p}^{\mathrm{rev}} \le_\Sigma
\mathbf{q}^{\mathrm{rev}}$. -/
theorem DerivesSigmaLE.reverse {α : Type*} {p q : addIdempSemiring.Term α}
    (h : DerivesSigmaLE p q) : DerivesSigmaLE p.reverse q.reverse := by
  rw [derivesSigmaLE_def] at h ⊢
  simpa only [Term.reverse_addTerm] using DerivesSigma.reverse h

/-- Characterization of $\le_\Sigma$ under syntactic reversal. -/
theorem DerivesSigmaLE.reverse_iff {α : Type*} {p q : addIdempSemiring.Term α} :
    DerivesSigmaLE p.reverse q.reverse ↔ DerivesSigmaLE p q :=
  ⟨fun h ↦ by simpa only [Term.reverse_reverse] using h.reverse, DerivesSigmaLE.reverse⟩

end ReversalDuality

/-! ### 5. Initial, Terminal, and Adjacent-Pair Word Witness Extraction -/

section HeadBridge

private lemma derivesSigmaLE_head_bridge {α : Type*} {p : addIdempSemiring.Term α}
    {u v w' : FreeSemigroup α} {u1 u2 v1 v2 : List α} {z2 z1 x : α}
    (hu : u.toList = u1 ++ [z2, z1] ++ u2) (hup : DerivesSigmaLE u.toTerm p)
    (hv : v.toList = v1 ++ [z2, x] ++ v2) (hvp : DerivesSigmaLE v.toTerm p)
    (hw' : w'.head = z1) (hw'p : DerivesSigmaLE w'.toTerm p) :
    ∃ res : FreeSemigroup α, res.head = x ∧ DerivesSigmaLE res.toTerm p := by
  obtain ⟨uxv, huxv⟩ := exists_word_of_toList_eq_append (l₁ := u1 ++ [z2]) (l₂ := x :: v2)
    (Or.inl (by simp))
  obtain ⟨zu2, hzu2⟩ := exists_word_of_toList_eq_append (l₁ := [z1]) (l₂ := u2)
    (Or.inl (by simp))
  obtain ⟨xv2, hxv2⟩ := exists_word_of_toList_eq_append (l₁ := [x]) (l₂ := v2)
    (Or.inl (by simp))
  have huxv_le : DerivesSigmaLE uxv.toTerm p :=
    derivesSigmaLE_word_crossing u1 v1 (FreeSemigroup.of z2) (z1 :: u2) (x :: v2)
      (by simpa [List.append_assoc] using huxv)
      (by simpa [List.append_assoc] using hu)
      (by simpa [List.append_assoc] using hv)
      hup hvp
  have hzu2_le : DerivesSigmaLE zu2.toTerm p :=
    derivesSigmaLE_word_crossing [] (u1 ++ [z2]) (FreeSemigroup.of z1) w'.tail u2
      (by simpa [List.append_assoc] using hzu2)
      (by simp [FreeSemigroup.toList_def, hw'])
      (by simpa [List.append_assoc] using hu)
      hw'p hup
  have hxv2_le : DerivesSigmaLE xv2.toTerm p :=
    derivesSigmaLE_word_rook (u1 ++ [z2]) [] (z1 :: u2) (x :: v2)
      (Or.inr ⟨by simp, by simp⟩)
      (by simpa [List.append_assoc] using hxv2)
      (by simpa [List.append_assoc] using hu)
      (by simpa [List.append_assoc] using huxv)
      (by simpa [List.append_assoc] using hzu2)
      hup huxv_le hzu2_le
  have hhead : xv2.head = x := by
    have hcons := hxv2
    rw [FreeSemigroup.toList_def] at hcons
    exact (List.cons.inj hcons).1
  exact ⟨xv2, hhead, hxv2_le⟩

end HeadBridge

section WitnessExtraction
variable {α : Type*} [DecidableEq α]

private lemma exists_head_derivesSigmaLE_of_isRhoSeq {p : addIdempSemiring.Term α} :
    ∀ k : ℕ, ∀ (s : List (α × EndTag)) (hs : s ≠ []),
      s.length = k → IsRhoSeq p s →
      (∃ w0 ∈ p.wordSupport, (w0.head, .one) = s.head hs) →
      ∀ {x : α}, s.getLast hs = (x, .one) →
      ∃ u : FreeSemigroup α, u.head = x ∧ DerivesSigmaLE u.toTerm p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs hk hseq hhead x hlast
    have hk1 : 1 ≤ k := hk ▸ List.length_pos_of_ne_nil hs
    by_cases hk_eq : k = 1
    · subst hk_eq
      rcases hhead with ⟨w0, hw0, hhw0⟩
      have hlen1 : s.length = 1 := hk
      have hhe : s.head hs = s[0] := List.head_eq_getElem hs
      have hla : s.getLast hs = s[0] := by rw [List.getLast_eq_getElem]; simp [hlen1]
      have hx : w0.head = x := congrArg Prod.fst (hhw0.trans (hhe.trans (hla.symm.trans hlast)))
      exact ⟨w0, hx, DerivesSigmaLE.of_mem_wordSupport hw0⟩
    · have hk2 : 2 ≤ k := by omega
      let S : Finset ℕ :=
        (Finset.range (k - 1)).filter (fun i ↦ (s[i]?).map Prod.snd = some .one)
      have h0S : 0 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hlt0 : 0 < s.length := by omega
        rw [List.getElem?_eq_getElem hlt0, Option.map_some, ← List.head_eq_getElem hs]
        rcases hhead with ⟨_, _, hhw0⟩
        rw [← hhw0]
      let t : ℕ := S.max' ⟨0, h0S⟩
      have ht_mem : t ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have ht_lt : t < k - 1 := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
      have ht_len : t < s.length := by omega
      have ht_tag : s[t].2 = .one := by
        have hm := (Finset.mem_filter.mp ht_mem).2
        rw [List.getElem?_eq_getElem ht_len, Option.map_some, Option.some.injEq] at hm
        exact hm
      have hmax : ∀ (j : ℕ) (_ : t < j) (hjk : j < k - 1),
          (s[j]'(by omega)).2 = .two := by
        intro j htj hjk
        have hj_not : j ∉ S := fun hjS ↦
          Nat.not_lt_of_ge (Finset.le_max' S j hjS) htj
        rw [Finset.mem_filter, Finset.mem_range, not_and] at hj_not
        have hj_ne : (s[j]'(by omega)).2 ≠ .one := by
          intro h1
          apply hj_not hjk
          rw [List.getElem?_eq_getElem (by omega), Option.map_some, h1]
        cases htag : (s[j]'(by omega)).2 with
        | one => exact (hj_ne htag).elim
        | two => rfl
      have hlast_idx : s[k - 1]'(by omega) = (x, .one) := by
        have hlen : s.length - 1 = k - 1 := by omega
        have hla := List.getLast_eq_getElem hs
        simpa [hlen, hlast] using hla.symm
      by_cases ht1 : t = k - 2
      · have hk2_lt : (k - 2) + 1 < s.length := by omega
        have htag_k2_one : (s[k - 2]'(by omega)).2 = .one := by simpa only [ht1] using ht_tag
        have hrho1 : rho1 p s[k - 2] s[(k - 2) + 1] :=
          (hseq.rho1_iff hk2_lt).mpr ⟨htag_k2_one, by simp [show k - 2 + 1 = k - 1 by omega,
            hlast_idx]⟩
        rcases (rho1_iff p _ _).mp hrho1 with ⟨_, _, _, ⟨w, hw, hw_head⟩⟩
        have hfst : s[(k - 2) + 1].1 = x := by
          simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]
        exact ⟨w, hw_head.trans hfst, DerivesSigmaLE.of_mem_wordSupport hw⟩
      · have ih_prefix : ∀ (m : ℕ) (hm : m < k - 1), (s[m]'(by omega)).2 = .one →
            ∃ w' : FreeSemigroup α, w'.head = (s[m]'(by omega)).1 ∧
              DerivesSigmaLE w'.toTerm p := by
          intro m hm htagm
          let s' := s.take (m + 1)
          have hm_pos : 0 < m + 1 := Nat.succ_pos m
          have hs'_seq : IsRhoSeq p s' := hseq.take hm_pos
          have hs'_len : s'.length = m + 1 := by
            simp [s', List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ s.length)]
          have hs'_head : ∃ w0 ∈ p.wordSupport, (w0.head, .one) = s'.head hs'_seq.1 := by
            rcases hhead with ⟨w0, hw0, hhw0⟩
            refine ⟨w0, hw0, hhw0.trans ?_⟩
            rw [List.head_eq_getElem hs, List.head_eq_getElem hs'_seq.1]
            simp [s']
          have hs'_last : s'.getLast hs'_seq.1 = ((s[m]'(by omega)).1, .one) := by
            rw [List.getLast_eq_getElem]
            have hidx : s'.length - 1 = m := by rw [hs'_len]; omega
            simp only [s', hidx, List.getElem_take]
            exact Prod.ext rfl htagm
          exact ih (m + 1) (by omega) s' hs'_seq.1 hs'_len hs'_seq hs'_head hs'_last
        by_cases ht2 : t = k - 3
        · have hk3 : 3 ≤ k := by omega
          have htag_k2 : (s[k - 2]'(by omega)).2 = .two := hmax (k - 2) (by omega) (by omega)
          have htag_k3 : (s[k - 3]'(by omega)).2 = .one := by simpa only [ht2] using ht_tag
          obtain ⟨w', hw'_head, hw'_le⟩ := ih_prefix (k - 3) (by omega) htag_k3
          have hk3_lt : (k - 3) + 1 < s.length := by omega
          have hrho3i : rho3Inv p s[k - 3] s[(k - 3) + 1] :=
            (hseq.rho3Inv_iff hk3_lt).mpr ⟨htag_k3, by
              simpa [show k - 3 + 1 = k - 2 by omega] using htag_k2⟩
          have hk2_lt : (k - 2) + 1 < s.length := by omega
          have hrho3 : rho3 p s[k - 2] s[(k - 2) + 1] :=
            (hseq.rho3_iff hk2_lt).mpr ⟨htag_k2, by
              simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]⟩
          rcases (rho3_iff p _ _).mp ((rho3Inv_iff p _ _).mp hrho3i) with ⟨_, _, u, hu, hadju⟩
          rcases (rho3_iff p _ _).mp hrho3 with ⟨_, _, v, hv, hadjv⟩
          rcases (hasAdjPair_iff_exists_append u _ _).mp hadju with ⟨u1, u2, hu_list⟩
          rcases (hasAdjPair_iff_exists_append v _ _).mp hadjv with ⟨v1, v2, hv_list⟩
          have hu_list' : u.toList = u1 ++ [(s[k - 2]'(by omega)).1,
              (s[k - 3]'(by omega)).1] ++ u2 := by
            simpa [show k - 3 + 1 = k - 2 by omega] using hu_list
          have hfstx : s[(k - 2) + 1].1 = x := by
            simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]
          have hv_list' : v.toList = v1 ++ [(s[k - 2]'(by omega)).1, x] ++ v2 := by
            simpa [hfstx] using hv_list
          exact derivesSigmaLE_head_bridge hu_list' (DerivesSigmaLE.of_mem_wordSupport hu)
            hv_list' (DerivesSigmaLE.of_mem_wordSupport hv) hw'_head hw'_le
        · have hk4 : 4 ≤ k := by omega
          have htk4 : t + 2 ≤ k - 2 := by omega
          obtain ⟨w3, hw3_head, hw3_le⟩ := ih_prefix t (by omega) ht_tag
          have htag_t1 : (s[t + 1]'(by omega)).2 = .two := hmax (t + 1) (by omega) (by omega)
          have htag_t2 : (s[t + 2]'(by omega)).2 = .two := hmax (t + 2) (by omega) (by omega)
          have htag_k3 : (s[k - 3]'(by omega)).2 = .two := hmax (k - 3) (by omega) (by omega)
          have htag_k2 : (s[k - 2]'(by omega)).2 = .two := hmax (k - 2) (by omega) (by omega)
          have hrho2_t : rho2 p s[t + 1] s[(t + 1) + 1] :=
            (hseq.rho2_iff (by omega)).mpr ⟨htag_t1, htag_t2⟩
          have hrho2_k : rho2 p s[k - 3] s[(k - 3) + 1] :=
            (hseq.rho2_iff (by omega)).mpr
              ⟨htag_k3, by simpa [show k - 3 + 1 = k - 2 by omega] using htag_k2⟩
          rcases (rho2_iff p _ _).mp hrho2_t with ⟨_, _, ⟨wt1, hwt1, hwt1_last⟩, _⟩
          rcases (rho2_iff p _ _).mp hrho2_k with ⟨_, _, _, ⟨wk2, hwk2, hwk2_last⟩⟩
          have hrho3i : rho3Inv p s[t] s[t + 1] :=
            (hseq.rho3Inv_iff (by omega)).mpr ⟨ht_tag, htag_t1⟩
          have hrho3 : rho3 p s[k - 2] s[(k - 2) + 1] :=
            (hseq.rho3_iff (by omega)).mpr
              ⟨htag_k2, by simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]⟩
          rcases (rho3_iff p _ _).mp ((rho3Inv_iff p _ _).mp hrho3i) with ⟨_, _, u, hu, hadju⟩
          rcases (rho3_iff p _ _).mp hrho3 with ⟨_, _, v, hv, hadjv⟩
          rcases (hasAdjPair_iff_exists_append u _ _).mp hadju with ⟨u1, u2, hu_list⟩
          rcases (hasAdjPair_iff_exists_append v _ _).mp hadjv with ⟨v1, v2, hv_list⟩
          let zt := s[t].1
          let zt1 := s[t + 1].1
          let zk2 := s[k - 2].1
          have hwt1_list : wt1.toList = wt1.toList.dropLast ++ [zt1] := by
            have hlast_t1 : wt1.last = zt1 := hwt1_last
            rw [← hlast_t1]; exact word_toList_eq_dropLast_append_last wt1
          have hwk2_list : wk2.toList = wk2.toList.dropLast ++ [zk2] := by
            have hlast_k2 : wk2.last = zk2 := by
              simpa [zk2, show k - 3 + 1 = k - 2 by omega] using hwk2_last
            rw [← hlast_k2]; exact word_toList_eq_dropLast_append_last wk2
          have hfstx : s[(k - 2) + 1].1 = x := by
            simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]
          have hv_list' : v.toList = v1 ++ [zk2, x] ++ v2 := by simpa [zk2, hfstx] using hv_list
          obtain ⟨u1zt1, hu1zt1⟩ := exists_word_of_toList_eq_append (l₁ := u1) (l₂ := [zt1])
            (Or.inr (by simp))
          obtain ⟨wk2ztu2, hwk2ztu2⟩ := exists_word_of_toList_eq_append
            (l₁ := wk2.toList.dropLast ++ [zk2, zt]) (l₂ := u2) (Or.inl (by simp))
          have hu1zt1_le : DerivesSigmaLE u1zt1.toTerm p :=
            derivesSigmaLE_word_crossing u1 wt1.toList.dropLast (FreeSemigroup.of zt1)
              (zt :: u2) []
              (by simpa [List.append_assoc] using hu1zt1)
              (by simpa [List.append_assoc] using hu_list)
              (by simpa [List.append_assoc] using hwt1_list)
              (DerivesSigmaLE.of_mem_wordSupport hu)
              (DerivesSigmaLE.of_mem_wordSupport hwt1)
          have hwk2ztu2_le : DerivesSigmaLE wk2ztu2.toTerm p :=
            derivesSigmaLE_word_rook (u1 ++ [zt1]) (wk2.toList.dropLast ++ [zk2])
              [] (zt :: u2) (Or.inl ⟨by simp, by simp⟩)
              (by simpa [List.append_assoc] using hwk2ztu2)
              (by simpa [List.append_assoc] using hu1zt1)
              (by simpa [List.append_assoc] using hu_list)
              (by simpa [List.append_assoc] using hwk2_list)
              hu1zt1_le (DerivesSigmaLE.of_mem_wordSupport hu)
              (DerivesSigmaLE.of_mem_wordSupport hwk2)
          exact derivesSigmaLE_head_bridge (by simpa [List.append_assoc] using hwk2ztu2)
            hwk2ztu2_le hv_list' (DerivesSigmaLE.of_mem_wordSupport hv) hw3_head hw3_le

/-- If $(x, 1) \in \mathrm{Init}(\mathbf{p})$, then there exists a word $u$ starting with $x$
such that $u \le_\Sigma \mathbf{p}$. -/
theorem exists_head_derivesSigmaLE_of_mem_initClass {p : addIdempSemiring.Term α} {x : α}
    (hinit : (x, .one) ∈ initClass p) :
    ∃ u : FreeSemigroup α, u.head = x ∧ DerivesSigmaLE u.toTerm p := by
  rcases (mem_initClass_iff (p := p) (u := (x, .one))).mp hinit with ⟨w0, hw0, hr⟩
  rcases (rho_iff_exists_isRhoSeq p (w0.head, .one) (x, .one)).mp hr with
    ⟨_, _, s, hs, hhead, hlast, hstep⟩
  exact exists_head_derivesSigmaLE_of_isRhoSeq s.length s hs rfl ⟨hs, hstep⟩
    ⟨w0, hw0, hhead.symm⟩ hlast

/-- If $(x, 2) \in \mathrm{Term}(\mathbf{p})$, then there exists a word $u$ ending with $x$
such that $u \le_\Sigma \mathbf{p}$. -/
theorem exists_last_derivesSigmaLE_of_mem_termClass {p : addIdempSemiring.Term α} {x : α}
    (hterm : (x, .two) ∈ termClass p) :
    ∃ u : FreeSemigroup α, u.last = x ∧ DerivesSigmaLE u.toTerm p := by
  have hinit : (x, .one) ∈ initClass p.reverse :=
    (one_mem_initClass_reverse_iff p x).mpr hterm
  obtain ⟨u, hu_head, hu_le⟩ := exists_head_derivesSigmaLE_of_mem_initClass hinit
  have hrev_le : DerivesSigmaLE u.toTerm.reverse p := by
    simpa only [Term.reverse_reverse] using DerivesSigmaLE.reverse hu_le
  refine ⟨u.reverse, ?_, derivesSigmaLE_word_of_term ?_ hrev_le⟩
  · rw [FreeSemigroup.last_reverse, hu_head]
  · rw [Term.wordSupport_reverse, Term.wordSupport_toTerm, Finset.image_singleton]

private lemma exists_hasAdjPair_derivesSigmaLE_of_isRhoSeq {p : addIdempSemiring.Term α} :
    ∀ k : ℕ, ∀ (s : List (α × EndTag)) (hs : s ≠ []),
      s.length = k → 2 ≤ k → IsRhoSeq p s → ∀ {x y : α},
      s.head hs = (x, .two) → s.getLast hs = (y, .one) →
      ∃ u : FreeSemigroup α, HasAdjPair u x y ∧ DerivesSigmaLE u.toTerm p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs hk h2 hseq x y hhead hlast
    have hhead0 : s[0]'(by omega) = (x, .two) := by
      simpa only [List.head_eq_getElem] using hhead
    have hlast_idx : s[k - 1]'(by omega) = (y, .one) := by
      have hlen : s.length - 1 = k - 1 := by omega
      have hla := List.getLast_eq_getElem hs
      simpa [hlen, hlast] using hla.symm
    by_cases hk2 : k = 2
    · subst hk2
      have hrho3 : rho3 p s[0] s[1] :=
        (hseq.rho3_iff (by omega)).mpr ⟨by simp [hhead0], by simp [hlast_idx]⟩
      rcases (rho3_iff p _ _).mp hrho3 with ⟨_, _, w, hw, hadj⟩
      have hadj' : HasAdjPair w x y := by simpa [hhead0, hlast_idx] using hadj
      exact ⟨w, hadj', DerivesSigmaLE.of_mem_wordSupport hw⟩
    · have hk3 : 3 ≤ k := by omega
      cases htag_k2 : (s[k - 2]'(by omega)).2 with
      | one =>
        let s' := s.take (k - 1)
        have hs'_seq : IsRhoSeq p s' := hseq.take (by omega : 0 < k - 1)
        have hs'_len : s'.length = k - 1 := by
          simp [s', List.length_take, Nat.min_eq_left (by omega : k - 1 ≤ s.length)]
        have hs'_head : s'.head hs'_seq.1 = (x, .two) := by
          rw [List.head_eq_getElem hs'_seq.1]
          simpa [s'] using hhead0
        let z1 := (s[k - 2]'(by omega)).1
        have hs'_last : s'.getLast hs'_seq.1 = (z1, .one) := by
          rw [List.getLast_eq_getElem]
          have hidx : s'.length - 1 = k - 2 := by rw [hs'_len]; omega
          simp only [s', hidx, List.getElem_take]
          exact Prod.ext rfl htag_k2
        obtain ⟨u, hadju, hu_le⟩ := ih (k - 1) (by omega) s' hs'_seq.1 hs'_len
          (by omega) hs'_seq hs'_head hs'_last
        rcases (hasAdjPair_iff_exists_append u x z1).mp hadju with ⟨u1, u2, hu_list⟩
        have hrho1 : rho1 p s[k - 2] s[(k - 2) + 1] :=
          (hseq.rho1_iff (by omega)).mpr
            ⟨htag_k2, by simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]⟩
        rcases (rho1_iff p _ _).mp hrho1 with ⟨_, _, ⟨w1, hw1, hw1_head⟩, ⟨w2, hw2, hw2_head⟩⟩
        have hw1_h : w1.head = z1 := hw1_head
        have hw2_h : w2.head = y := by
          simpa [show k - 2 + 1 = k - 1 by omega, hlast_idx] using hw2_head
        obtain ⟨zu2, hzu2⟩ := exists_word_of_toList_eq_append (l₁ := [z1]) (l₂ := u2)
          (Or.inl (by simp))
        obtain ⟨res, hres⟩ := exists_word_of_toList_eq_append
          (l₁ := u1 ++ [x]) (l₂ := y :: w2.tail) (Or.inl (by simp))
        have hzu2_le : DerivesSigmaLE zu2.toTerm p :=
          derivesSigmaLE_word_crossing [] (u1 ++ [x]) (FreeSemigroup.of z1) w1.tail u2
            (by simpa [List.append_assoc] using hzu2)
            (by simp [FreeSemigroup.toList_def, hw1_h])
            (by simpa [List.append_assoc] using hu_list)
            (DerivesSigmaLE.of_mem_wordSupport hw1) hu_le
        have hres_le : DerivesSigmaLE res.toTerm p :=
          derivesSigmaLE_word_rook [] (u1 ++ [x]) (z1 :: u2) (y :: w2.tail)
            (Or.inr ⟨by simp, by simp⟩)
            (by simpa [List.append_assoc] using hres)
            (by simpa [List.append_assoc] using hzu2)
            (by simp [FreeSemigroup.toList_def, hw2_h])
            (by simpa [List.append_assoc] using hu_list)
            hzu2_le (DerivesSigmaLE.of_mem_wordSupport hw2) hu_le
        have hadj_res : HasAdjPair res x y :=
          (hasAdjPair_iff_exists_append res x y).mpr
            ⟨u1, w2.tail, by simpa [List.append_assoc] using hres⟩
        exact ⟨res, hadj_res, hres_le⟩
      | two =>
        cases htag_k3 : (s[k - 3]'(by omega)).2 with
        | two =>
          let z1 := (s[k - 2]'(by omega)).1
          have hrho2 : rho2 p s[k - 3] s[(k - 3) + 1] :=
            (hseq.rho2_iff (by omega)).mpr
              ⟨htag_k3, by simpa [show k - 3 + 1 = k - 2 by omega] using htag_k2⟩
          rcases (rho2_iff p _ _).mp hrho2 with ⟨_, _, _, ⟨v, hv, hv_last⟩⟩
          have hv_l : v.last = z1 := by
            simpa [show k - 3 + 1 = k - 2 by omega] using hv_last
          have hx_content : (s.head hs).1 ∈ content p := by
            rw [List.head_eq_getElem hs]
            exact (rhoStep_mem_content (hseq.2 0 (by omega))).1
          have hrho_x_z1 : rho p (x, .two) (z1, .two) := by
            have hr := hseq.rho_head_getElem hx_content (i := k - 2) (by omega)
            rw [hhead] at hr
            simpa only [z1, Prod.mk.eta, ← htag_k2] using hr
          have hx_term : (x, .two) ∈ termClass p :=
            (mem_termClass_iff (p := p) (u := (x, .two))).mpr
              ⟨v, hv, rho_trans (by simpa [hv_l] using rho_refl_of_mem_content hrho_x_z1.2.1)
                (rho_symm hrho_x_z1)⟩
          obtain ⟨u, hu_last, hu_le⟩ := exists_last_derivesSigmaLE_of_mem_termClass hx_term
          have hrho3 : rho3 p s[k - 2] s[(k - 2) + 1] :=
            (hseq.rho3_iff (by omega)).mpr
              ⟨htag_k2, by simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]⟩
          rcases (rho3_iff p _ _).mp hrho3 with ⟨_, _, w, hw, hadjw⟩
          have hadjw' : HasAdjPair w z1 y := by
            simpa [z1, show k - 2 + 1 = k - 1 by omega, hlast_idx] using hadjw
          rcases (hasAdjPair_iff_exists_append w z1 y).mp hadjw' with ⟨w1, w2, hw_list⟩
          have hv_list : v.toList = v.toList.dropLast ++ [z1] := by
            rw [← hv_l]; exact word_toList_eq_dropLast_append_last v
          have hu_list : u.toList = u.toList.dropLast ++ [x] := by
            rw [← hu_last]; exact word_toList_eq_dropLast_append_last u
          obtain ⟨vzy, hvzy⟩ := exists_word_of_toList_eq_append
            (l₁ := v.toList.dropLast ++ [z1]) (l₂ := y :: w2) (Or.inl (by simp))
          obtain ⟨res, hres⟩ := exists_word_of_toList_eq_append
            (l₁ := u.toList.dropLast ++ [x]) (l₂ := y :: w2) (Or.inl (by simp))
          have hvzy_le : DerivesSigmaLE vzy.toTerm p :=
            derivesSigmaLE_word_crossing v.toList.dropLast w1 (FreeSemigroup.of z1) [] (y :: w2)
              (by simpa [List.append_assoc] using hvzy)
              (by simpa [List.append_assoc] using hv_list)
              (by simpa [List.append_assoc] using hw_list)
              (DerivesSigmaLE.of_mem_wordSupport hv)
              (DerivesSigmaLE.of_mem_wordSupport hw)
          have hres_le : DerivesSigmaLE res.toTerm p :=
            derivesSigmaLE_word_rook (v.toList.dropLast ++ [z1]) (u.toList.dropLast ++ [x])
              [] (y :: w2) (Or.inl ⟨by simp, by simp⟩)
              (by simpa [List.append_assoc] using hres)
              (by simpa [List.append_assoc] using hv_list)
              (by simpa [List.append_assoc] using hvzy)
              (by simpa [List.append_assoc] using hu_list)
              (DerivesSigmaLE.of_mem_wordSupport hv) hvzy_le hu_le
          have hadj_res : HasAdjPair res x y :=
            (hasAdjPair_iff_exists_append res x y).mpr
              ⟨u.toList.dropLast, w2, by simpa [List.append_assoc] using hres⟩
          exact ⟨res, hadj_res, hres_le⟩
        | one =>
          have hk4 : 4 ≤ k := by
            by_contra hk_lt
            have hk_eq3 : k = 3 := by omega
            subst hk_eq3
            simp [hhead0] at htag_k3
          let s' := s.take (k - 2)
          have hs'_seq : IsRhoSeq p s' := hseq.take (by omega : 0 < k - 2)
          have hs'_len : s'.length = k - 2 := by
            simp [s', List.length_take, Nat.min_eq_left (by omega : k - 2 ≤ s.length)]
          have hs'_head : s'.head hs'_seq.1 = (x, .two) := by
            rw [List.head_eq_getElem hs'_seq.1]
            simpa [s'] using hhead0
          let z2 := (s[k - 3]'(by omega)).1
          let z1 := (s[k - 2]'(by omega)).1
          have hs'_last : s'.getLast hs'_seq.1 = (z2, .one) := by
            rw [List.getLast_eq_getElem]
            have hidx : s'.length - 1 = k - 3 := by rw [hs'_len]; omega
            simp only [s', hidx, List.getElem_take]
            exact Prod.ext rfl htag_k3
          obtain ⟨u, hadju, hu_le⟩ := ih (k - 2) (by omega) s' hs'_seq.1 hs'_len
            (by omega) hs'_seq hs'_head hs'_last
          rcases (hasAdjPair_iff_exists_append u x z2).mp hadju with ⟨u1, u2, hu_list⟩
          have hrho3i : rho3Inv p s[k - 3] s[(k - 3) + 1] :=
            (hseq.rho3Inv_iff (by omega)).mpr
              ⟨htag_k3, by simpa [show k - 3 + 1 = k - 2 by omega] using htag_k2⟩
          have hrho3 : rho3 p s[k - 2] s[(k - 2) + 1] :=
            (hseq.rho3_iff (by omega)).mpr
              ⟨htag_k2, by simp [show k - 2 + 1 = k - 1 by omega, hlast_idx]⟩
          rcases (rho3_iff p _ _).mp ((rho3Inv_iff p _ _).mp hrho3i) with ⟨_, _, v, hv, hadjv⟩
          rcases (rho3_iff p _ _).mp hrho3 with ⟨_, _, w, hw, hadjw⟩
          have hadjv' : HasAdjPair v z1 z2 := by
            simpa [z1, z2, show k - 3 + 1 = k - 2 by omega] using hadjv
          have hadjw' : HasAdjPair w z1 y := by
            simpa [z1, show k - 2 + 1 = k - 1 by omega, hlast_idx] using hadjw
          rcases (hasAdjPair_iff_exists_append v z1 z2).mp hadjv' with ⟨v1, v2, hv_list⟩
          rcases (hasAdjPair_iff_exists_append w z1 y).mp hadjw' with ⟨w1, w2, hw_list⟩
          obtain ⟨vz1z2u2, hvz1z2u2⟩ := exists_word_of_toList_eq_append
            (l₁ := v1 ++ [z1, z2]) (l₂ := u2) (Or.inl (by simp))
          obtain ⟨vz1yw2, hvz1yw2⟩ := exists_word_of_toList_eq_append
            (l₁ := v1 ++ [z1, y]) (l₂ := w2) (Or.inl (by simp))
          obtain ⟨res, hres⟩ := exists_word_of_toList_eq_append
            (l₁ := u1 ++ [x, y]) (l₂ := w2) (Or.inl (by simp))
          have hvz1z2u2_le : DerivesSigmaLE vz1z2u2.toTerm p :=
            derivesSigmaLE_word_crossing (v1 ++ [z1]) (u1 ++ [x]) (FreeSemigroup.of z2) v2 u2
              (by simpa [List.append_assoc] using hvz1z2u2)
              (by simpa [List.append_assoc] using hv_list)
              (by simpa [List.append_assoc] using hu_list)
              (DerivesSigmaLE.of_mem_wordSupport hv) hu_le
          have hvz1yw2_le : DerivesSigmaLE vz1yw2.toTerm p :=
            derivesSigmaLE_word_crossing v1 w1 (FreeSemigroup.of z1) (z2 :: u2) (y :: w2)
              (by simpa [List.append_assoc] using hvz1yw2)
              (by simpa [List.append_assoc] using hvz1z2u2)
              (by simpa [List.append_assoc] using hw_list)
              hvz1z2u2_le (DerivesSigmaLE.of_mem_wordSupport hw)
          have hres_le : DerivesSigmaLE res.toTerm p :=
            derivesSigmaLE_word_rook (v1 ++ [z1]) (u1 ++ [x]) (z2 :: u2) (y :: w2)
              (Or.inl ⟨by simp, by simp⟩)
              (by simpa [List.append_assoc] using hres)
              (by simpa [List.append_assoc] using hvz1z2u2)
              (by simpa [List.append_assoc] using hvz1yw2)
              (by simpa [List.append_assoc] using hu_list)
              hvz1z2u2_le hvz1yw2_le hu_le
          have hadj_res : HasAdjPair res x y :=
            (hasAdjPair_iff_exists_append res x y).mpr
              ⟨u1, w2, by simpa [List.append_assoc] using hres⟩
          exact ⟨res, hadj_res, hres_le⟩

/-- If $((x, 2), (y, 1)) \in \rho(\mathbf{p})$, then there exists a word $u$ containing the
contiguous subword $xy$ such that $u \le_\Sigma \mathbf{p}$. -/
theorem exists_hasAdjPair_derivesSigmaLE_of_rho {p : addIdempSemiring.Term α} {x y : α}
    (hrho : rho p (x, .two) (y, .one)) :
    ∃ u : FreeSemigroup α, HasAdjPair u x y ∧ DerivesSigmaLE u.toTerm p := by
  rcases exists_isRhoSeq_of_rho_of_ne hrho (by simp) with
    ⟨s, hs, h2, hhead, hlast, hstep⟩
  exact exists_hasAdjPair_derivesSigmaLE_of_isRhoSeq s.length s hs rfl h2 ⟨hs, hstep⟩
    hhead hlast

end WitnessExtraction

/-! ### 6. Completeness of $\Sigma$ from $B_2$-Invariants -/

section CompletenessTheorem
variable {α : Type*} [DecidableEq α]

private lemma derivesSigmaLE_word_of_sameB2Invariants {p q : addIdempSemiring.Term α}
    (h : SameB2Invariants p q) {w : FreeSemigroup α} (hw : w ∈ p.wordSupport) :
    DerivesSigmaLE w.toTerm q := by
  have hpref : ∀ n : ℕ, n < w.toList.length →
      ∃ (w1 : FreeSemigroup α) (w' : List α),
        w1.toList = w.toList.take (n + 1) ∧
          DerivesSigmaLE (FreeSemigroup.appendList w1 w').toTerm q := by
    intro n
    induction n with
    | zero =>
      intro _
      have hinit_p : (w.head, .one) ∈ initClass p := head_one_mem_initClass_of_mem_wordSupport hw
      have hinit_q : (w.head, .one) ∈ initClass q := h.2.2.1 ▸ hinit_p
      obtain ⟨u, hu_head, hu_le⟩ := exists_head_derivesSigmaLE_of_mem_initClass hinit_q
      refine ⟨FreeSemigroup.of w.head, u.tail, ?_, ?_⟩
      · rw [FreeSemigroup.toList_of, word_toList_eq_head_cons_tail w]; rfl
      · have hu_eq : FreeSemigroup.appendList (FreeSemigroup.of w.head) u.tail = u := by
          apply FreeSemigroup.toList_injective
          rw [FreeSemigroup.toList_appendList, FreeSemigroup.toList_of, FreeSemigroup.toList_def,
            hu_head]; rfl
        rwa [hu_eq]
    | succ n ih =>
      intro hn
      obtain ⟨w1', w', hw1', hw'_le⟩ := ih (Nat.lt_of_succ_lt hn)
      let y := w.toList[n]
      let x := w.toList[n + 1]
      have hrho_p : rho p (y, .two) (x, .one) :=
        rho_of_rho3 (rho3_of_mem_wordSupport_getElem hw hn)
      have hrho_q : rho q (y, .two) (x, .one) := h.2.1 ▸ hrho_p
      obtain ⟨u, hadju, hu_le⟩ := exists_hasAdjPair_derivesSigmaLE_of_rho hrho_q
      rcases (hasAdjPair_iff_exists_append u y x).mp hadju with ⟨u1, u2, hu_list⟩
      obtain ⟨w1, hw1⟩ := exists_word_of_toList_eq (w.toList.take (n + 2)) (by simp)
      obtain ⟨res, hres⟩ := exists_word_of_toList_eq_append
        (l₁ := w.toList.take (n + 2)) (l₂ := u2) (Or.inl (by simp))
      have htake1 : w.toList.take (n + 1) = w.toList.take n ++ [y] :=
        list_take_add_one_of_lt w.toList n (Nat.lt_of_succ_lt hn)
      have htake2 : w.toList.take (n + 2) = w.toList.take n ++ [y, x] := by
        rw [list_take_add_one_of_lt w.toList (n + 1) hn, htake1, List.append_assoc]; rfl
      have hres_le : DerivesSigmaLE res.toTerm q :=
        derivesSigmaLE_word_crossing (w.toList.take n) u1 (FreeSemigroup.of y) w' (x :: u2)
          (by simpa [htake2, List.append_assoc] using hres)
          (by simp only [FreeSemigroup.toList_appendList, FreeSemigroup.toList_of, hw1', htake1,
            List.append_assoc])
          (by simpa [List.append_assoc] using hu_list)
          hw'_le hu_le
      have hres_eq : FreeSemigroup.appendList w1 u2 = res :=
        FreeSemigroup.toList_injective (by
          rw [FreeSemigroup.toList_appendList, hw1, hres])
      exact ⟨w1, u2, hw1, hres_eq ▸ hres_le⟩
  have hlen_pos : 0 < w.toList.length := List.length_pos_of_ne_nil w.toList_ne_nil
  obtain ⟨w1, w', hw1, hw'_le⟩ := hpref (w.toList.length - 1) (Nat.sub_lt hlen_pos Nat.one_pos)
  have hw1_eq : w1 = w := FreeSemigroup.toList_injective <| by
    rw [hw1, show w.toList.length - 1 + 1 = w.toList.length by omega, List.take_length]
  rw [hw1_eq] at hw'_le
  have hterm_p : (w.last, .two) ∈ termClass p := last_two_mem_termClass_of_mem_wordSupport hw
  have hterm_q : (w.last, .two) ∈ termClass q := h.2.2.2 ▸ hterm_p
  obtain ⟨u, hu_last, hu_le⟩ := exists_last_derivesSigmaLE_of_mem_termClass hterm_q
  have hw_list : w.toList = w.toList.dropLast ++ [w.last] := word_toList_eq_dropLast_append_last w
  have hu_list : u.toList = u.toList.dropLast ++ [w.last] := by
    rw [← hu_last]; exact word_toList_eq_dropLast_append_last u
  exact derivesSigmaLE_word_crossing w.toList.dropLast u.toList.dropLast
    (FreeSemigroup.of w.last) w' []
    (by simpa [List.append_assoc] using hw_list)
    (by
      rw [FreeSemigroup.toList_appendList, FreeSemigroup.toList_of]
      conv_lhs => rw [hw_list])
    (by simpa [List.append_assoc] using hu_list)
    hw'_le hu_le

/-- **Completeness of $\Sigma$**: if polynomials $\mathbf{p}$ and $\mathbf{q}$
have identical $B_2$-invariants (`SameB2Invariants p q`), then $\mathbf{p} \approx_\Sigma
\mathbf{q}$. -/
theorem derivesSigma_of_sameB2Invariants {p q : addIdempSemiring.Term α}
    (h : SameB2Invariants p q) : DerivesSigma p q :=
  DerivesSigma.of_forall_wordSupport
    (fun _ hw ↦ derivesSigmaLE_word_of_sameB2Invariants h hw)
    (fun _ hw ↦ derivesSigmaLE_word_of_sameB2Invariants (sameB2Invariants_symm h) hw)

end CompletenessTheorem

end Papers.arxiv_2604_01706
