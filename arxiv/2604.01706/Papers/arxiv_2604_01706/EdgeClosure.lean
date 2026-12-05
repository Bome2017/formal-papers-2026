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

public import PaperLib.Algebra.Semiring.Flat
public import Mathlib.Logic.Relation

/-!
# Edge-Closure Invariants and Deduction Sequences for $B_2$ Semiring Identities

This module formalizes the edge-closure invariants associated with constant-free additively
idempotent semiring polynomials (`FirstOrder.Language.addIdempSemiring.Term α`), their quotient
carriers, syntactic reversal duality, finite decidability, and the deduction-sequence
characterization used in the equational theory of the $5$-element Brandt semiring $B_2$.

## Main declarations

- `Papers.arxiv_2604_01706.EndTag`, `Papers.arxiv_2604_01706.EndTag.swap`,
  `Papers.arxiv_2604_01706.swapEnd`: the two-element endpoint tag type $\{1, 2\}$ and its
  involution.
- `Papers.arxiv_2604_01706.content`: the variable content $c(\mathbf{p})$ of a polynomial
  $\mathbf{p}$.
- `Papers.arxiv_2604_01706.HasAdjPair`: adjacent two-letter contiguous subwords $xy$ in a
  nonempty word $\mathbf{w} \in \mathrm{FreeSemigroup}\,\alpha$, with context decomposition via
  `FreeSemigroup.wrapList`, concatenation splitting, and reversal duality.
- `Papers.arxiv_2604_01706.rho1`, `Papers.arxiv_2604_01706.rho2`,
  `Papers.arxiv_2604_01706.rho3`, `Papers.arxiv_2604_01706.rho3Inv`,
  `Papers.arxiv_2604_01706.rhoStep`, `Papers.arxiv_2604_01706.rho`: the generating edge
  relations $\rho_1(\mathbf{p}), \rho_2(\mathbf{p}), \rho_3(\mathbf{p})$ and equivalence closure
  $\rho(\mathbf{p})$ on $c(\mathbf{p}) \times \{1, 2\}$.
- `Papers.arxiv_2604_01706.rhoSetoid`, `Papers.arxiv_2604_01706.RhoQuotient`,
  `Papers.arxiv_2604_01706.rhoClass`: the quotient carrier $(c(\mathbf{p}) \times \{1, 2\}) /
  \rho(\mathbf{p})$ and equivalence classes $(x, i)\rho(\mathbf{p})$.
- `Papers.arxiv_2604_01706.initClass`, `Papers.arxiv_2604_01706.termClass`,
  `Papers.arxiv_2604_01706.initQuot`, `Papers.arxiv_2604_01706.termQuot`,
  `Papers.arxiv_2604_01706.SameB2Invariants`: initial and terminal $\rho(\mathbf{p})$-classes
  $\mathrm{Init}(\mathbf{p})$ and $\mathrm{Term}(\mathbf{p})$, canonical quotient representatives,
  and the four-condition invariant equivalence of polynomials, together with decidability and
  reversal duality.
- `Papers.arxiv_2604_01706.IsRhoSeq`,
  `Papers.arxiv_2604_01706.exists_isRhoSeq_of_rho_of_ne`,
  `Papers.arxiv_2604_01706.rho_iff_exists_isRhoSeq`,
  `Papers.arxiv_2604_01706.rho1_iff_of_rhoStep`,
  `Papers.arxiv_2604_01706.rho2_iff_of_rhoStep`,
  `Papers.arxiv_2604_01706.rho3_iff_of_rhoStep`,
  `Papers.arxiv_2604_01706.rho3Inv_iff_of_rhoStep`: deduction sequences and endpoint-tag step
  classification.

## Source correspondence

- Source file: `B2-id.tex` (`arXiv:2604.01706`).
- Lines 134–140, 204: content $c(\mathbf{p})$, relations $\rho_1(\mathbf{p})$, $\rho_2(\mathbf{p})$,
  $\rho_3(\mathbf{p})$, equivalence closure $\rho(\mathbf{p})$, equivalence classes
  $(x, i)\rho(\mathbf{p})$, and initial/terminal classes $\mathrm{Init}(\mathbf{p})$,
  $\mathrm{Term}(\mathbf{p})$.
- `\label{main2}` (conditions 1–4, lines 144–149) and line 152: `SameB2Invariants` and decidability
  of the four invariant conditions.
- `\label{phi}` (Eq. (6), line 219): quotient carrier `RhoQuotient` for
  $(c(\mathbf{q}) \times \{1, 2\}) / \rho(\mathbf{q})$.
- `\label{easy}` and `\label{deduction}` (Eq. (8), lines 257–284): deduction sequences `IsRhoSeq`,
  `exists_isRhoSeq_of_rho_of_ne`, `rho_iff_exists_isRhoSeq`, and endpoint-tag step characterizations
  `rho1_iff_of_rhoStep`, `rho2_iff_of_rhoStep`, `rho3_iff_of_rhoStep`, `rho3Inv_iff_of_rhoStep`.

## Formalization Notes

None.
-/

public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_01706

/-! ### Endpoint Tags `{1, 2}` -/

/-- Two-element endpoint tag type representing $\{1, 2\}$ in $c(\mathbf{p}) \times \{1, 2\}$. -/
inductive EndTag : Type
  /-- First-endpoint tag $1$ (left/row/initial endpoint). -/
  | one : EndTag
  /-- Second-endpoint tag $2$ (right/column/terminal endpoint). -/
  | two : EndTag
  deriving DecidableEq

/-- `Fintype` instance on `EndTag` with universe `{.one, .two}`. -/
instance instFintypeEndTag : Fintype EndTag :=
  ⟨{.one, .two}, fun x ↦ by cases x <;> simp⟩

/-- `EndTag` is inhabited by `.one`. -/
instance instInhabitedEndTag : Inhabited EndTag := ⟨.one⟩

@[simp] theorem EndTag.card : Fintype.card EndTag = 2 := rfl

/-- Involution on `EndTag` swapping `.one` and `.two`. -/
@[expose] def EndTag.swap : EndTag → EndTag
  | .one => .two
  | .two => .one

theorem EndTag.swap_def (i : EndTag) :
    i.swap = match i with | .one => .two | .two => .one := rfl
@[simp, grind =] theorem EndTag.swap_one : EndTag.one.swap = .two := rfl
@[simp, grind =] theorem EndTag.swap_two : EndTag.two.swap = .one := rfl
@[simp, grind =] theorem EndTag.swap_swap (i : EndTag) : i.swap.swap = i := by cases i <;> rfl
@[simp] theorem EndTag.swap_eq_one_iff {i : EndTag} : i.swap = .one ↔ i = .two := by
  cases i <;> simp
@[simp] theorem EndTag.swap_eq_two_iff {i : EndTag} : i.swap = .two ↔ i = .one := by
  cases i <;> simp

theorem EndTag.swap_injective : Function.Injective EndTag.swap := fun _ _ h ↦ by
  simpa using congrArg EndTag.swap h

/-- Endpoint-tag swap on pairs `(x, i) : α × EndTag`, sending `(x, i)` to `(x, i.swap)`. -/
@[expose] def swapEnd {α : Type*} (u : α × EndTag) : α × EndTag := (u.1, u.2.swap)

theorem swapEnd_def {α : Type*} (u : α × EndTag) : swapEnd u = (u.1, u.2.swap) := rfl
@[simp, grind =] theorem swapEnd_fst {α : Type*} (u : α × EndTag) : (swapEnd u).1 = u.1 := rfl
@[simp, grind =] theorem swapEnd_snd {α : Type*} (u : α × EndTag) : (swapEnd u).2 = u.2.swap := rfl
@[simp, grind =] theorem swapEnd_mk {α : Type*} (x : α) (i : EndTag) :
    swapEnd (x, i) = (x, i.swap) := rfl
@[simp, grind =] theorem swapEnd_swapEnd {α : Type*} (u : α × EndTag) :
    swapEnd (swapEnd u) = u := by rcases u with ⟨_, _⟩; simp

theorem swapEnd_injective {α : Type*} : Function.Injective (swapEnd (α := α)) := fun _ _ h ↦ by
  simpa using congrArg swapEnd h

/-! ### Polynomial Content $c(\mathbf{p})$ -/

section Content
variable {α : Type*} [DecidableEq α]

/-- Content $c(\mathbf{p})$ of an `addIdempSemiring`-polynomial $\mathbf{p}$: the finite set of all
variables occurring in $\mathbf{p}$. -/
@[expose] def content (p : addIdempSemiring.Term α) : Finset α := p.varFinset

theorem content_def (p : addIdempSemiring.Term α) : content p = p.varFinset := rfl
@[simp, grind =] theorem mem_content_iff {p : addIdempSemiring.Term α} {x : α} :
    x ∈ content p ↔ x ∈ p.varFinset := Iff.rfl
@[simp, grind =] theorem content_var (a : α) :
    content (Term.var a : addIdempSemiring.Term α) = {a} := by simp [content_def, Term.varFinset]
@[simp, grind =] theorem content_addTerm (p q : addIdempSemiring.Term α) :
    content (AddIdempSemiring.addTerm p q) = content p ∪ content q :=
  AddIdempSemiring.varFinset_addTerm p q
@[simp, grind =] theorem content_mulTerm (p q : addIdempSemiring.Term α) :
    content (AddIdempSemiring.mulTerm p q) = content p ∪ content q :=
  AddIdempSemiring.varFinset_mulTerm p q
@[simp, grind =] theorem content_reverse (p : addIdempSemiring.Term α) :
    content p.reverse = content p := Term.varFinset_reverse p
@[simp, grind =] theorem content_toTerm (w : FreeSemigroup α) :
    content w.toTerm = w.vars := FreeSemigroup.varFinset_toTerm w

/-- The content $c(\mathbf{p})$ of every polynomial $\mathbf{p}$ is nonempty. -/
theorem content_nonempty (p : addIdempSemiring.Term α) : (content p).Nonempty :=
  AddIdempSemiring.varFinset_nonempty p

/-- A letter $x$ belongs to $c(\mathbf{p})$ iff $x$ occurs in `w.toList` for some word
$\mathbf{w} \in \mathrm{wordSupport}(\mathbf{p})$. -/
theorem mem_content_iff_exists_wordSupport {p : addIdempSemiring.Term α} {x : α} :
    x ∈ content p ↔ ∃ w ∈ p.wordSupport, x ∈ w.toList := by
  rw [content_def, Term.varFinset_eq_biUnion_vars, Finset.mem_biUnion]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ FreeSemigroup.mem_vars

/-- The first letter `w.head` of any word `w ∈ p.wordSupport` belongs to `content p`. -/
theorem head_mem_content_of_mem_wordSupport {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) : w.head ∈ content p :=
  mem_content_iff_exists_wordSupport.mpr ⟨w, hw, by rw [FreeSemigroup.toList_def]; simp⟩

/-- The last letter `w.last` of any word `w ∈ p.wordSupport` belongs to `content p`. -/
theorem last_mem_content_of_mem_wordSupport {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) : w.last ∈ content p :=
  mem_content_iff_exists_wordSupport.mpr
    ⟨w, hw, by rw [FreeSemigroup.last_def]; exact List.getLast_mem w.toList_ne_nil⟩

end Content

/-! ### Contiguous Two-Letter Subwords (`HasAdjPair`) -/

section HasAdjPair
variable {α : Type*}

/-- Predicate stating that the two-letter word $xy$ occurs as a contiguous subword of
$w \in \mathrm{FreeSemigroup}\,\alpha$, i.e., `[x, y] <:+: w.toList`. -/
@[expose] def HasAdjPair (w : FreeSemigroup α) (x y : α) : Prop := [x, y] <:+: w.toList

theorem hasAdjPair_def (w : FreeSemigroup α) (x y : α) :
    HasAdjPair w x y = ([x, y] <:+: w.toList) := rfl
@[simp, grind =] theorem hasAdjPair_iff (w : FreeSemigroup α) (x y : α) :
    HasAdjPair w x y ↔ [x, y] <:+: w.toList := Iff.rfl

/-- Decidability of `HasAdjPair w x y` when `α` has decidable equality. -/
instance instDecidableHasAdjPair [DecidableEq α] (w : FreeSemigroup α) (x y : α) :
    Decidable (HasAdjPair w x y) := inferInstanceAs (Decidable ([x, y] <:+: w.toList))

/-- `HasAdjPair w x y` is equivalent to `(of x * of y).IsSubword w`. -/
theorem hasAdjPair_iff_isSubword (w : FreeSemigroup α) (x y : α) :
    HasAdjPair w x y ↔ (FreeSemigroup.of x * FreeSemigroup.of y).IsSubword w := by
  rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
    FreeSemigroup.toList_of]; rfl

/-- Monotonicity of `HasAdjPair` along contiguous subwords `u.IsSubword w`. -/
theorem HasAdjPair.of_isSubword {u w : FreeSemigroup α} {x y : α}
    (h : HasAdjPair u x y) (huw : u.IsSubword w) : HasAdjPair w x y :=
  List.IsInfix.trans h huw

/-- `HasAdjPair w x y` holds iff `w.toList = u ++ [x, y] ++ v` for some `u, v : List α`. -/
theorem hasAdjPair_iff_exists_append (w : FreeSemigroup α) (x y : α) :
    HasAdjPair w x y ↔ ∃ u v : List α, w.toList = u ++ [x, y] ++ v :=
  ⟨fun ⟨u, v, h⟩ ↦ ⟨u, v, h.symm⟩, fun ⟨u, v, h⟩ ↦ ⟨u, v, h.symm⟩⟩

/-- `HasAdjPair w x y` holds iff `w` decomposes as `wrapList u₁ (of x * of y) u₂` for some possibly
empty word contexts `u₁, u₂ : List α`. -/
theorem hasAdjPair_iff_exists_wrapList (w : FreeSemigroup α) (x y : α) :
    HasAdjPair w x y ↔
      ∃ u₁ u₂ : List α,
        w = FreeSemigroup.wrapList u₁ (FreeSemigroup.of x * FreeSemigroup.of y) u₂ := by
  rw [hasAdjPair_iff_exists_append]
  refine exists_congr fun u₁ ↦ exists_congr fun u₂ ↦ ?_
  rw [← FreeSemigroup.toList_injective.eq_iff, FreeSemigroup.toList_wrapList,
    FreeSemigroup.toList_mul, FreeSemigroup.toList_of, FreeSemigroup.toList_of]; rfl

/-- Extract word contexts `u₁, u₂ : List α` witnessing `w = wrapList u₁ (of x * of y) u₂` from
`HasAdjPair w x y`. -/
theorem HasAdjPair.exists_wrapList {w : FreeSemigroup α} {x y : α} (h : HasAdjPair w x y) :
    ∃ u₁ u₂ : List α,
      w = FreeSemigroup.wrapList u₁ (FreeSemigroup.of x * FreeSemigroup.of y) u₂ :=
  (hasAdjPair_iff_exists_wrapList w x y).mp h

/-- `HasAdjPair w x y` holds iff `x` and `y` appear at consecutive indices `i, i + 1` in
`w.toList`. -/
theorem hasAdjPair_iff_exists_index (w : FreeSemigroup α) (x y : α) :
    HasAdjPair w x y ↔
      ∃ (i : ℕ) (h : i + 1 < w.toList.length), w.toList[i] = x ∧ w.toList[i + 1] = y := by
  rw [hasAdjPair_iff_exists_append]
  constructor
  · rintro ⟨u, v, h⟩
    have hw : w.toList = u ++ (x :: y :: v) := by simpa [List.append_assoc] using h
    have hi : u.length + 1 < w.toList.length := by rw [hw, List.length_append]; simp
    exact ⟨u.length, hi, by simp [hw], by simp [hw, List.getElem_append_right (Nat.le_succ _)]⟩
  · rintro ⟨i, hi, hx, hy⟩
    refine ⟨w.toList.take i, w.toList.drop (i + 2), ?_⟩
    have hsplit := (List.take_append_drop i w.toList).symm
    have hc1 := List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hi)
    have hc2 := List.drop_eq_getElem_cons hi
    rw [hc1, hc2, hx, hy] at hsplit
    simpa [List.append_assoc] using hsplit

theorem not_hasAdjPair_of (a x y : α) : ¬ HasAdjPair (FreeSemigroup.of a) x y := by
  rintro ⟨u, v, h⟩; have hlen := congrArg List.length h; simp at hlen; omega

theorem hasAdjPair_of_mul_of_iff (a b x y : α) :
    HasAdjPair (FreeSemigroup.of a * FreeSemigroup.of b) x y ↔ a = x ∧ b = y := by
  rw [hasAdjPair_iff_exists_append]
  refine ⟨fun ⟨u, v, h⟩ ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨[], [], rfl⟩⟩
  have hlen : [a, b].length = (u ++ [x, y] ++ v).length := congrArg List.length (by simpa using h)
  simp only [List.length_cons, List.length_nil, List.length_append] at hlen
  have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hu hv; simpa using h

/-- Left letter of an adjacent pair in `w` belongs to `w.toList`. -/
theorem HasAdjPair.mem_toList_left {w : FreeSemigroup α} {x y : α} (h : HasAdjPair w x y) :
    x ∈ w.toList := by rcases (hasAdjPair_iff_exists_append w x y).mp h with ⟨u, v, hw⟩; simp [hw]

/-- Right letter of an adjacent pair in `w` belongs to `w.toList`. -/
theorem HasAdjPair.mem_toList_right {w : FreeSemigroup α} {x y : α} (h : HasAdjPair w x y) :
    y ∈ w.toList := by rcases (hasAdjPair_iff_exists_append w x y).mp h with ⟨u, v, hw⟩; simp [hw]

private lemma infix_pair_append_iff {l₁ l₂ : List α} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) (x y : α) :
    [x, y] <:+: l₁ ++ l₂ ↔
      [x, y] <:+: l₁ ∨ [x, y] <:+: l₂ ∨ (l₁.getLast hl₁ = x ∧ l₂.head hl₂ = y) := by
  induction l₁ with
  | nil => exact (hl₁ rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact (hl₂ rfl).elim
      | cons b s =>
        have hnot : ¬ ([x, y] <:+: [a]) := by
          rintro ⟨u, v, h⟩; have hlen := congrArg List.length h; simp at hlen; omega
        simp only [List.singleton_append, List.infix_cons_iff, List.cons_prefix_cons,
          List.nil_prefix, and_true, hnot, false_or, List.getLast_singleton, List.head_cons]
        tauto
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [List.cons_append, List.infix_cons_iff, ih ht, List.getLast_cons ht]
      conv_rhs => rw [List.infix_cons_iff]
      simp only [List.cons_append, List.cons_prefix_cons, List.nil_prefix, and_true]; tauto

/-- Concatenation splitting for `HasAdjPair`: `xy` occurs in `w₁ * w₂` iff it occurs in `w₁`, in
`w₂`, or across the boundary (`w₁.last = x ∧ w₂.head = y`). -/
theorem hasAdjPair_mul_iff (w₁ w₂ : FreeSemigroup α) (x y : α) :
    HasAdjPair (w₁ * w₂) x y ↔
      HasAdjPair w₁ x y ∨ HasAdjPair w₂ x y ∨ (w₁.last = x ∧ w₂.head = y) := by
  have hw₂_head : w₂.toList.head w₂.toList_ne_nil = w₂.head := rfl
  simpa only [hasAdjPair_iff, FreeSemigroup.toList_mul, FreeSemigroup.last_def, hw₂_head] using
    infix_pair_append_iff w₁.toList_ne_nil w₂.toList_ne_nil x y

/-- Reversal swaps the order of letters in `HasAdjPair`: `xy` occurs in `w.reverse` iff `yx`
occurs in `w`. -/
@[grind =] theorem hasAdjPair_reverse_iff (w : FreeSemigroup α) (x y : α) :
    HasAdjPair w.reverse x y ↔ HasAdjPair w y x := by
  rw [hasAdjPair_iff, hasAdjPair_iff, FreeSemigroup.toList_reverse]
  simpa using (@List.reverse_infix α [y, x] w.toList)

end HasAdjPair

/-! ### Edge Relations $\rho_1, \rho_2, \rho_3$, Equivalence Closure $\rho$, and Quotients -/

section EdgeRelations
variable {α : Type*} [DecidableEq α]

/-- Relation $\rho_1(\mathbf{p})$ on $\alpha \times \mathrm{EndTag}$: pairs $((x, 1), (y, 1))$
where $x$ and $y$ are first letters of words in $\mathbf{p}$. -/
@[expose] def rho1 (p : addIdempSemiring.Term α) (u v : α × EndTag) : Prop :=
  u.2 = .one ∧ v.2 = .one ∧
    (∃ w₁ ∈ p.wordSupport, w₁.head = u.1) ∧ (∃ w₂ ∈ p.wordSupport, w₂.head = v.1)

theorem rho1_def (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho1 p u v = (u.2 = .one ∧ v.2 = .one ∧
      (∃ w₁ ∈ p.wordSupport, w₁.head = u.1) ∧ (∃ w₂ ∈ p.wordSupport, w₂.head = v.1)) := rfl
@[simp, grind =] theorem rho1_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho1 p u v ↔ u.2 = .one ∧ v.2 = .one ∧
      (∃ w₁ ∈ p.wordSupport, w₁.head = u.1) ∧ (∃ w₂ ∈ p.wordSupport, w₂.head = v.1) := Iff.rfl

/-- Characterization of `rho1 p` via `Term.headVars`. -/
theorem rho1_iff_mem_headVars (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho1 p u v ↔ u.2 = .one ∧ v.2 = .one ∧ u.1 ∈ p.headVars ∧ v.1 ∈ p.headVars := by
  rw [rho1_iff, Term.headVars_eq_image_wordSupport, Finset.mem_image, Finset.mem_image]

/-- Relation $\rho_2(\mathbf{p})$ on $\alpha \times \mathrm{EndTag}$: pairs $((x, 2), (y, 2))$
where $x$ and $y$ are last letters of words in $\mathbf{p}$. -/
@[expose] def rho2 (p : addIdempSemiring.Term α) (u v : α × EndTag) : Prop :=
  u.2 = .two ∧ v.2 = .two ∧
    (∃ w₁ ∈ p.wordSupport, w₁.last = u.1) ∧ (∃ w₂ ∈ p.wordSupport, w₂.last = v.1)

theorem rho2_def (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho2 p u v = (u.2 = .two ∧ v.2 = .two ∧
      (∃ w₁ ∈ p.wordSupport, w₁.last = u.1) ∧ (∃ w₂ ∈ p.wordSupport, w₂.last = v.1)) := rfl
@[simp, grind =] theorem rho2_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho2 p u v ↔ u.2 = .two ∧ v.2 = .two ∧
      (∃ w₁ ∈ p.wordSupport, w₁.last = u.1) ∧ (∃ w₂ ∈ p.wordSupport, w₂.last = v.1) := Iff.rfl

/-- Characterization of `rho2 p` via `Term.lastVars`. -/
theorem rho2_iff_mem_lastVars (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho2 p u v ↔ u.2 = .two ∧ v.2 = .two ∧ u.1 ∈ p.lastVars ∧ v.1 ∈ p.lastVars := by
  rw [rho2_iff, Term.lastVars_eq_image_wordSupport, Finset.mem_image, Finset.mem_image]

/-- Relation $\rho_3(\mathbf{p})$ on $\alpha \times \mathrm{EndTag}$: pairs $((x, 2), (y, 1))$
where $xy$ is a contiguous two-letter subword of a word in $\mathbf{p}$. -/
@[expose] def rho3 (p : addIdempSemiring.Term α) (u v : α × EndTag) : Prop :=
  u.2 = .two ∧ v.2 = .one ∧ ∃ w ∈ p.wordSupport, HasAdjPair w u.1 v.1

theorem rho3_def (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho3 p u v = (u.2 = .two ∧ v.2 = .one ∧ ∃ w ∈ p.wordSupport, HasAdjPair w u.1 v.1) := rfl
@[simp, grind =] theorem rho3_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho3 p u v ↔ u.2 = .two ∧ v.2 = .one ∧ ∃ w ∈ p.wordSupport, HasAdjPair w u.1 v.1 := Iff.rfl

/-- Converse relation $\rho_3(\mathbf{p})^{-1}$ on $\alpha \times \mathrm{EndTag}$. -/
@[expose] def rho3Inv (p : addIdempSemiring.Term α) (u v : α × EndTag) : Prop := rho3 p v u

theorem rho3Inv_def (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho3Inv p u v = rho3 p v u := rfl
@[simp, grind =] theorem rho3Inv_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho3Inv p u v ↔ rho3 p v u := Iff.rfl

/-- Generating union $\rho_1(\mathbf{p}) \cup \rho_2(\mathbf{p}) \cup \rho_3(\mathbf{p})$. -/
@[expose] def rhoGen (p : addIdempSemiring.Term α) (u v : α × EndTag) : Prop :=
  rho1 p u v ∨ rho2 p u v ∨ rho3 p u v

theorem rhoGen_def (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rhoGen p u v = (rho1 p u v ∨ rho2 p u v ∨ rho3 p u v) := rfl
@[simp, grind =] theorem rhoGen_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rhoGen p u v ↔ rho1 p u v ∨ rho2 p u v ∨ rho3 p u v := Iff.rfl

/-- Symmetric one-step relation $\rho_1(\mathbf{p}) \cup \rho_2(\mathbf{p}) \cup
\rho_3(\mathbf{p}) \cup \rho_3(\mathbf{p})^{-1}$. -/
@[expose] def rhoStep (p : addIdempSemiring.Term α) (u v : α × EndTag) : Prop :=
  rho1 p u v ∨ rho2 p u v ∨ rho3 p u v ∨ rho3Inv p u v

theorem rhoStep_def (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rhoStep p u v = (rho1 p u v ∨ rho2 p u v ∨ rho3 p u v ∨ rho3Inv p u v) := rfl
@[simp, grind =] theorem rhoStep_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rhoStep p u v ↔ rho1 p u v ∨ rho2 p u v ∨ rho3 p u v ∨ rho3Inv p u v := Iff.rfl

/-- Symmetry of $\rho_1(\mathbf{p})$. -/
theorem rho1_symm {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho1 p u v) :
    rho1 p v u := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry of $\rho_2(\mathbf{p})$. -/
theorem rho2_symm {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho2 p u v) :
    rho2 p v u := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry of `rhoStep p`. -/
theorem rhoStep_symm {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rhoStep p u v) :
    rhoStep p v u := by
  rcases h with h1 | h2 | h3 | h3i
  · exact Or.inl (rho1_symm h1)
  · exact Or.inr (Or.inl (rho2_symm h2))
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h3i))

/-- `rhoStep p u v` is equivalent to `rhoGen p u v ∨ rhoGen p v u`. -/
theorem rhoStep_iff_rhoGen_or_symm (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rhoStep p u v ↔ rhoGen p u v ∨ rhoGen p v u := by
  constructor
  · rintro (h1 | h2 | h3 | h3i)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inl (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inr h3i))
  · rintro ((h1 | h2 | h3) | (h1 | h2 | h3))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inl (rho1_symm h1)
    · exact Or.inr (Or.inl (rho2_symm h2))
    · exact Or.inr (Or.inr (Or.inr h3))

/-- Every pair in $\rho_1(\mathbf{p})$ has both variables in $c(\mathbf{p})$. -/
theorem rho1_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho1 p u v) :
    u.1 ∈ content p ∧ v.1 ∈ content p := by
  rcases u with ⟨x, i⟩; rcases v with ⟨y, j⟩
  rcases h with ⟨_, _, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩⟩
  exact ⟨head_mem_content_of_mem_wordSupport hw₁, head_mem_content_of_mem_wordSupport hw₂⟩

/-- Every pair in $\rho_2(\mathbf{p})$ has both variables in $c(\mathbf{p})$. -/
theorem rho2_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho2 p u v) :
    u.1 ∈ content p ∧ v.1 ∈ content p := by
  rcases u with ⟨x, i⟩; rcases v with ⟨y, j⟩
  rcases h with ⟨_, _, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩⟩
  exact ⟨last_mem_content_of_mem_wordSupport hw₁, last_mem_content_of_mem_wordSupport hw₂⟩

/-- Every pair in $\rho_3(\mathbf{p})$ has both variables in $c(\mathbf{p})$. -/
theorem rho3_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho3 p u v) :
    u.1 ∈ content p ∧ v.1 ∈ content p := by
  rcases h with ⟨_, _, w, hw, hadj⟩
  exact ⟨mem_content_iff_exists_wordSupport.mpr ⟨w, hw, hadj.mem_toList_left⟩,
    mem_content_iff_exists_wordSupport.mpr ⟨w, hw, hadj.mem_toList_right⟩⟩

/-- Every pair in $\rho_3(\mathbf{p})^{-1}$ has both variables in $c(\mathbf{p})$. -/
theorem rho3Inv_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (h : rho3Inv p u v) : u.1 ∈ content p ∧ v.1 ∈ content p := (rho3_mem_content h).symm

/-- Every pair in `rhoGen p` has both variables in `content p`. -/
theorem rhoGen_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rhoGen p u v) :
    u.1 ∈ content p ∧ v.1 ∈ content p := by
  rcases h with h1 | h2 | h3
  · exact rho1_mem_content h1
  · exact rho2_mem_content h2
  · exact rho3_mem_content h3

/-- Every pair in `rhoStep p` has both variables in `content p`. -/
theorem rhoStep_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (h : rhoStep p u v) : u.1 ∈ content p ∧ v.1 ∈ content p := by
  rcases (rhoStep_iff_rhoGen_or_symm p u v).mp h with hg | hg
  · exact rhoGen_mem_content hg
  · exact (rhoGen_mem_content hg).symm

/-- Equivalence relation $\rho(\mathbf{p})$ on $c(\mathbf{p}) \times \{1, 2\}$ generated by
$\rho_1(\mathbf{p}) \cup \rho_2(\mathbf{p}) \cup \rho_3(\mathbf{p})$, represented on
$\alpha \times \mathrm{EndTag}$ with explicit domain guards $u.1, v.1 \in c(\mathbf{p})$. -/
@[expose] def rho (p : addIdempSemiring.Term α) (u v : α × EndTag) : Prop :=
  u.1 ∈ content p ∧ v.1 ∈ content p ∧ Relation.EqvGen (rhoGen p) u v

theorem rho_def (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho p u v = (u.1 ∈ content p ∧ v.1 ∈ content p ∧ Relation.EqvGen (rhoGen p) u v) := rfl
@[simp, grind =] theorem rho_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho p u v ↔ u.1 ∈ content p ∧ v.1 ∈ content p ∧ Relation.EqvGen (rhoGen p) u v := Iff.rfl

theorem rho_mem_content_left {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho p u v) :
    u.1 ∈ content p := h.1
theorem rho_mem_content_right {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho p u v) :
    v.1 ∈ content p := h.2.1

/-- Reflexivity of `rho p` on pairs whose variable belongs to `content p`. -/
theorem rho_refl_of_mem_content {p : addIdempSemiring.Term α} {u : α × EndTag}
    (hu : u.1 ∈ content p) : rho p u u := ⟨hu, hu, Relation.EqvGen.refl u⟩

theorem rho_self_iff {p : addIdempSemiring.Term α} {u : α × EndTag} :
    rho p u u ↔ u.1 ∈ content p := ⟨fun h ↦ h.1, rho_refl_of_mem_content⟩

/-- Symmetry of `rho p`. -/
theorem rho_symm {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho p u v) :
    rho p v u := ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

theorem rho_comm {p : addIdempSemiring.Term α} {u v : α × EndTag} :
    rho p u v ↔ rho p v u := ⟨rho_symm, rho_symm⟩

/-- Transitivity of `rho p`. -/
theorem rho_trans {p : addIdempSemiring.Term α} {u v w : α × EndTag}
    (huv : rho p u v) (hvw : rho p v w) : rho p u w :=
  ⟨huv.1, hvw.2.1, Relation.EqvGen.trans _ _ _ huv.2.2 hvw.2.2⟩

/-- Inclusion $\rho_1(\mathbf{p}) \subseteq \rho(\mathbf{p})$. -/
theorem rho_of_rho1 {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho1 p u v) :
    rho p u v :=
  ⟨(rho1_mem_content h).1, (rho1_mem_content h).2, Relation.EqvGen.rel u v (Or.inl h)⟩

/-- Inclusion $\rho_2(\mathbf{p}) \subseteq \rho(\mathbf{p})$. -/
theorem rho_of_rho2 {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho2 p u v) :
    rho p u v :=
  ⟨(rho2_mem_content h).1, (rho2_mem_content h).2, Relation.EqvGen.rel u v (Or.inr (Or.inl h))⟩

/-- Inclusion $\rho_3(\mathbf{p}) \subseteq \rho(\mathbf{p})$. -/
theorem rho_of_rho3 {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho3 p u v) :
    rho p u v :=
  ⟨(rho3_mem_content h).1, (rho3_mem_content h).2, Relation.EqvGen.rel u v (Or.inr (Or.inr h))⟩

/-- Inclusion $\rho_3(\mathbf{p})^{-1} \subseteq \rho(\mathbf{p})$. -/
theorem rho_of_rho3Inv {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rho3Inv p u v) :
    rho p u v := rho_symm (rho_of_rho3 h)

/-- Inclusion `rhoGen p ⊆ rho p`. -/
theorem rho_of_rhoGen {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rhoGen p u v) :
    rho p u v := ⟨(rhoGen_mem_content h).1, (rhoGen_mem_content h).2, Relation.EqvGen.rel u v h⟩

/-- Inclusion `rhoStep p ⊆ rho p`. -/
theorem rho_of_rhoStep {p : addIdempSemiring.Term α} {u v : α × EndTag} (h : rhoStep p u v) :
    rho p u v := by
  rcases (rhoStep_iff_rhoGen_or_symm p u v).mp h with hg | hg
  · exact rho_of_rhoGen hg
  · exact rho_symm (rho_of_rhoGen hg)

private lemma eqvGen_rhoGen_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (h : Relation.EqvGen (rhoGen p) u v) (hne : u ≠ v) :
    u.1 ∈ content p ∧ v.1 ∈ content p := by
  induction h with
  | rel _ _ hxy => exact rhoGen_mem_content hxy
  | refl _ => exact (hne rfl).elim
  | symm x y _ ih =>
    rcases eq_or_ne x y with rfl | hxy_ne
    · exact (hne rfl).elim
    · exact (ih hxy_ne).symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases eq_or_ne x y with rfl | hxy_ne
    · exact ih₂ hne
    · rcases eq_or_ne y z with rfl | hyz_ne
      · exact ih₁ hne
      · exact ⟨(ih₁ hxy_ne).1, (ih₂ hyz_ne).2⟩

/-- When `u.1 ∈ content p`, `rho p u v` is equivalent to `Relation.EqvGen (rhoGen p) u v`. -/
theorem rho_iff_eqvGen_of_mem_content {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (hu : u.1 ∈ content p) : rho p u v ↔ Relation.EqvGen (rhoGen p) u v := by
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, ?_, h⟩⟩
  rcases eq_or_ne u v with rfl | hne
  · exact hu
  · exact (eqvGen_rhoGen_mem_content h hne).2

/-- Setoid on `{x : α // x ∈ content p} × EndTag` representing $\rho(\mathbf{p})$ on
$c(\mathbf{p}) \times \{1, 2\}$. -/
@[expose] def rhoSetoid (p : addIdempSemiring.Term α) :
    Setoid ({x : α // x ∈ content p} × EndTag) where
  r a b := rho p (a.1.1, a.2) (b.1.1, b.2)
  iseqv := by
    exact ⟨fun a ↦ rho_refl_of_mem_content a.1.2, fun h ↦ rho_symm h, fun h₁ h₂ ↦ rho_trans h₁ h₂⟩

theorem rhoSetoid_def (p : addIdempSemiring.Term α) (a b : {x : α // x ∈ content p} × EndTag) :
    (rhoSetoid p).r a b = rho p (a.1.1, a.2) (b.1.1, b.2) := rfl
@[simp, grind =] theorem rhoSetoid_rel (p : addIdempSemiring.Term α)
    (a b : {x : α // x ∈ content p} × EndTag) :
    rhoSetoid p a b ↔ rho p (a.1.1, a.2) (b.1.1, b.2) := Iff.rfl

/-- `rhoSetoid p` coincides with `Relation.EqvGen` of the restriction of `rhoGen p` to
`{x : α // x ∈ content p} × EndTag`. -/
theorem rhoSetoid_iff_eqvGen_subtype (p : addIdempSemiring.Term α)
    (a b : {x : α // x ∈ content p} × EndTag) :
    rhoSetoid p a b ↔
      Relation.EqvGen (fun x y : {x : α // x ∈ content p} × EndTag ↦
        rhoGen p (x.1.1, x.2) (y.1.1, y.2)) a b := by
  rw [rhoSetoid_rel, rho_iff_eqvGen_of_mem_content a.1.2]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlift : ∀ {u v : α × EndTag} (_ : Relation.EqvGen (rhoGen p) u v)
        (hu : u.1 ∈ content p) (hv : v.1 ∈ content p),
        Relation.EqvGen (fun x y : {x : α // x ∈ content p} × EndTag ↦
          rhoGen p (x.1.1, x.2) (y.1.1, y.2)) (⟨u.1, hu⟩, u.2) (⟨v.1, hv⟩, v.2) := by
      intro u v huv; induction huv with
      | rel _ _ hxy => intro _ _; exact Relation.EqvGen.rel _ _ hxy
      | refl _ => intro _ _; exact Relation.EqvGen.refl _
      | symm _ _ _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
      | trans x y _ hxy _ ih₁ ih₂ =>
        intro hx hz
        have hy : y.1 ∈ content p := by
          rcases eq_or_ne x y with rfl | hne
          · exact hx
          · exact (eqvGen_rhoGen_mem_content hxy hne).2
        exact Relation.EqvGen.trans _ _ _ (ih₁ hx hy) (ih₂ hy hz)
    exact hlift h a.1.2 b.1.2
  · induction h with
    | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Quotient carrier $(c(\mathbf{p}) \times \{1, 2\}) / \rho(\mathbf{p})$. -/
abbrev RhoQuotient (p : addIdempSemiring.Term α) : Type _ := Quotient (rhoSetoid p)

/-- Canonical quotient map `{x : α // x ∈ content p} × EndTag → RhoQuotient p`. -/
@[expose] def rhoQuotMk (p : addIdempSemiring.Term α)
    (a : {x : α // x ∈ content p} × EndTag) : RhoQuotient p := Quotient.mk (rhoSetoid p) a

theorem rhoQuotMk_def (p : addIdempSemiring.Term α) (a : {x : α // x ∈ content p} × EndTag) :
    rhoQuotMk p a = Quotient.mk (rhoSetoid p) a := rfl
@[simp, grind =] theorem rhoQuotMk_eq_iff {p : addIdempSemiring.Term α}
    {a b : {x : α // x ∈ content p} × EndTag} :
    rhoQuotMk p a = rhoQuotMk p b ↔ rho p (a.1.1, a.2) (b.1.1, b.2) := Quotient.eq
theorem rhoQuotMk_surjective (p : addIdempSemiring.Term α) :
    Function.Surjective (rhoQuotMk p) := Quotient.mk_surjective

/-- Equivalence class $(x, i)\rho(\mathbf{p}) = \{v \mid \rho(\mathbf{p})\,u\,v\}$ as a subset of
$\alpha \times \mathrm{EndTag}$. -/
@[expose] def rhoClass (p : addIdempSemiring.Term α) (u : α × EndTag) : Set (α × EndTag) :=
  {v | rho p u v}

theorem rhoClass_def (p : addIdempSemiring.Term α) (u : α × EndTag) :
    rhoClass p u = {v | rho p u v} := rfl
@[simp, grind =] theorem mem_rhoClass_iff {p : addIdempSemiring.Term α} {u v : α × EndTag} :
    v ∈ rhoClass p u ↔ rho p u v := Iff.rfl
theorem self_mem_rhoClass_of_mem_content {p : addIdempSemiring.Term α} {u : α × EndTag}
    (hu : u.1 ∈ content p) : u ∈ rhoClass p u := rho_refl_of_mem_content hu

/-- Two elements in $c(\mathbf{p}) \times \{1, 2\}$ have equal $\rho(\mathbf{p})$-classes iff they
are $\rho(\mathbf{p})$-related. -/
theorem rhoClass_eq_iff {p : addIdempSemiring.Term α} {u v : α × EndTag} (hu : u.1 ∈ content p) :
    rhoClass p u = rhoClass p v ↔ rho p u v := by
  refine ⟨fun h ↦ ?_, fun huv ↦ Set.ext fun _ ↦
    ⟨fun huz ↦ rho_trans (rho_symm huv) huz, fun hvz ↦ rho_trans huv hvz⟩⟩
  have hmem : u ∈ rhoClass p v := h ▸ self_mem_rhoClass_of_mem_content hu
  exact rho_symm hmem

end EdgeRelations

/-! ### Initial and Terminal $\rho(\mathbf{p})$-Classes and Invariant Equivalence -/

section InitTerm
variable {α : Type*} [DecidableEq α]

/-- Initial $\rho(\mathbf{p})$-class $\mathrm{Init}(\mathbf{p})$: pairs $\rho(\mathbf{p})$-related
to $(w.\mathrm{head}, 1)$ for some word $w \in \mathrm{wordSupport}(\mathbf{p})$. -/
@[expose] def initClass (p : addIdempSemiring.Term α) : Set (α × EndTag) :=
  {u | ∃ w ∈ p.wordSupport, rho p (w.head, .one) u}

theorem initClass_def (p : addIdempSemiring.Term α) :
    initClass p = {u | ∃ w ∈ p.wordSupport, rho p (w.head, .one) u} := rfl
@[simp, grind =] theorem mem_initClass_iff {p : addIdempSemiring.Term α} {u : α × EndTag} :
    u ∈ initClass p ↔ ∃ w ∈ p.wordSupport, rho p (w.head, .one) u := Iff.rfl

/-- Terminal $\rho(\mathbf{p})$-class $\mathrm{Term}(\mathbf{p})$: pairs $\rho(\mathbf{p})$-related
to $(w.\mathrm{last}, 2)$ for some word $w \in \mathrm{wordSupport}(\mathbf{p})$. -/
@[expose] def termClass (p : addIdempSemiring.Term α) : Set (α × EndTag) :=
  {u | ∃ w ∈ p.wordSupport, rho p (w.last, .two) u}

theorem termClass_def (p : addIdempSemiring.Term α) :
    termClass p = {u | ∃ w ∈ p.wordSupport, rho p (w.last, .two) u} := rfl
@[simp, grind =] theorem mem_termClass_iff {p : addIdempSemiring.Term α} {u : α × EndTag} :
    u ∈ termClass p ↔ ∃ w ∈ p.wordSupport, rho p (w.last, .two) u := Iff.rfl

/-- Any two words in `p.wordSupport` have $\rho(\mathbf{p})$-related initial pairs. -/
theorem rho_head_one_of_mem_wordSupport {p : addIdempSemiring.Term α} {w₁ w₂ : FreeSemigroup α}
    (h₁ : w₁ ∈ p.wordSupport) (h₂ : w₂ ∈ p.wordSupport) :
    rho p (w₁.head, .one) (w₂.head, .one) :=
  rho_of_rho1 ⟨rfl, rfl, ⟨w₁, h₁, rfl⟩, ⟨w₂, h₂, rfl⟩⟩

/-- Any two words in `p.wordSupport` have $\rho(\mathbf{p})$-related terminal pairs. -/
theorem rho_last_two_of_mem_wordSupport {p : addIdempSemiring.Term α} {w₁ w₂ : FreeSemigroup α}
    (h₁ : w₁ ∈ p.wordSupport) (h₂ : w₂ ∈ p.wordSupport) :
    rho p (w₁.last, .two) (w₂.last, .two) :=
  rho_of_rho2 ⟨rfl, rfl, ⟨w₁, h₁, rfl⟩, ⟨w₂, h₂, rfl⟩⟩

/-- Independence of word choice for $\mathrm{Init}(\mathbf{p})$: for every word
$w \in \mathrm{wordSupport}(\mathbf{p})$, $\mathrm{Init}(\mathbf{p}) = (w.\mathrm{head}, 1)
\rho(\mathbf{p})$. -/
theorem initClass_eq_rhoClass_of_mem_wordSupport {p : addIdempSemiring.Term α}
    {w : FreeSemigroup α} (hw : w ∈ p.wordSupport) :
    initClass p = rhoClass p (w.head, .one) :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hw', hr⟩ ↦ rho_trans (rho_head_one_of_mem_wordSupport hw hw') hr,
    fun hr ↦ ⟨w, hw, hr⟩⟩

/-- Independence of word choice for $\mathrm{Term}(\mathbf{p})$: for every word
$w \in \mathrm{wordSupport}(\mathbf{p})$, $\mathrm{Term}(\mathbf{p}) = (w.\mathrm{last}, 2)
\rho(\mathbf{p})$. -/
theorem termClass_eq_rhoClass_of_mem_wordSupport {p : addIdempSemiring.Term α}
    {w : FreeSemigroup α} (hw : w ∈ p.wordSupport) :
    termClass p = rhoClass p (w.last, .two) :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hw', hr⟩ ↦ rho_trans (rho_last_two_of_mem_wordSupport hw hw') hr,
    fun hr ↦ ⟨w, hw, hr⟩⟩

theorem mem_initClass_iff_of_mem_wordSupport {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) {u : α × EndTag} : u ∈ initClass p ↔ rho p (w.head, .one) u := by
  rw [initClass_eq_rhoClass_of_mem_wordSupport hw, mem_rhoClass_iff]

theorem mem_termClass_iff_of_mem_wordSupport {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) {u : α × EndTag} : u ∈ termClass p ↔ rho p (w.last, .two) u := by
  rw [termClass_eq_rhoClass_of_mem_wordSupport hw, mem_rhoClass_iff]

theorem head_one_mem_initClass_of_mem_wordSupport {p : addIdempSemiring.Term α}
    {w : FreeSemigroup α} (hw : w ∈ p.wordSupport) : (w.head, .one) ∈ initClass p :=
  ⟨w, hw, rho_refl_of_mem_content (head_mem_content_of_mem_wordSupport hw)⟩

theorem last_two_mem_termClass_of_mem_wordSupport {p : addIdempSemiring.Term α}
    {w : FreeSemigroup α} (hw : w ∈ p.wordSupport) : (w.last, .two) ∈ termClass p :=
  ⟨w, hw, rho_refl_of_mem_content (last_mem_content_of_mem_wordSupport hw)⟩

theorem mem_content_of_mem_initClass {p : addIdempSemiring.Term α} {u : α × EndTag}
    (hu : u ∈ initClass p) : u.1 ∈ content p := let ⟨_, _, hr⟩ := hu; hr.2.1

theorem mem_content_of_mem_termClass {p : addIdempSemiring.Term α} {u : α × EndTag}
    (hu : u ∈ termClass p) : u.1 ∈ content p := let ⟨_, _, hr⟩ := hu; hr.2.1

theorem initClass_nonempty (p : addIdempSemiring.Term α) : (initClass p).Nonempty :=
  let ⟨w, hw⟩ := p.wordSupport_nonempty
  ⟨(w.head, .one), head_one_mem_initClass_of_mem_wordSupport hw⟩

theorem termClass_nonempty (p : addIdempSemiring.Term α) : (termClass p).Nonempty :=
  let ⟨w, hw⟩ := p.wordSupport_nonempty
  ⟨(w.last, .two), last_two_mem_termClass_of_mem_wordSupport hw⟩

private def firstHead : addIdempSemiring.Term α → α
  | .var a => a | .func .add ts => firstHead (ts 0) | .func .mul ts => firstHead (ts 0)

private lemma exists_wordSupport_head_eq_firstHead (p : addIdempSemiring.Term α) :
    ∃ w ∈ p.wordSupport, w.head = firstHead p := by
  induction p using AddIdempSemiring.term_ind with
  | var a => exact ⟨FreeSemigroup.of a, by simp, rfl⟩
  | add _ _ ih₁ _ =>
    rcases ih₁ with ⟨w, hw, hhead⟩; exact ⟨w, Finset.mem_union_left _ hw, hhead⟩
  | mul _ t₂ ih₁ _ =>
    rcases ih₁ with ⟨u, hu, hhead⟩; rcases t₂.wordSupport_nonempty with ⟨v, hv⟩
    exact ⟨u * v, AddIdempSemiring.mem_mulFinset.mpr ⟨u, hu, v, hv, rfl⟩, hhead⟩

private lemma firstHead_mem_content (p : addIdempSemiring.Term α) : firstHead p ∈ content p :=
  let ⟨_, hw, hhead⟩ := exists_wordSupport_head_eq_firstHead p
  hhead ▸ head_mem_content_of_mem_wordSupport hw

private def lastTail : addIdempSemiring.Term α → α
  | .var a => a | .func .add ts => lastTail (ts 0) | .func .mul ts => lastTail (ts 1)

private lemma exists_wordSupport_last_eq_lastTail (p : addIdempSemiring.Term α) :
    ∃ w ∈ p.wordSupport, w.last = lastTail p := by
  induction p using AddIdempSemiring.term_ind with
  | var a => exact ⟨FreeSemigroup.of a, by simp, rfl⟩
  | add _ _ ih₁ _ =>
    rcases ih₁ with ⟨w, hw, hlast⟩; exact ⟨w, Finset.mem_union_left _ hw, hlast⟩
  | mul t₁ _ _ ih₂ =>
    rcases t₁.wordSupport_nonempty with ⟨u, hu⟩; rcases ih₂ with ⟨v, hv, hlast⟩
    refine ⟨u * v, AddIdempSemiring.mem_mulFinset.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [FreeSemigroup.last_mul, hlast]; rfl

private lemma lastTail_mem_content (p : addIdempSemiring.Term α) : lastTail p ∈ content p :=
  let ⟨_, hw, hlast⟩ := exists_wordSupport_last_eq_lastTail p
  hlast ▸ last_mem_content_of_mem_wordSupport hw

/-- Canonical initial class element $\mathrm{Init}(\mathbf{p}) \in (c(\mathbf{p}) \times \{1, 2\})
/ \rho(\mathbf{p})$. -/
def initQuot (p : addIdempSemiring.Term α) : RhoQuotient p :=
  rhoQuotMk p (⟨firstHead p, firstHead_mem_content p⟩, .one)

/-- Canonical terminal class element $\mathrm{Term}(\mathbf{p}) \in (c(\mathbf{p}) \times \{1, 2\})
/ \rho(\mathbf{p})$. -/
def termQuot (p : addIdempSemiring.Term α) : RhoQuotient p :=
  rhoQuotMk p (⟨lastTail p, lastTail_mem_content p⟩, .two)

/-- Every word `w ∈ p.wordSupport` projects `(w.head, 1)` to `initQuot p` in `RhoQuotient p`. -/
@[simp, grind =] theorem rhoQuotMk_head_one {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) (hc : w.head ∈ content p := head_mem_content_of_mem_wordSupport hw) :
    rhoQuotMk p (⟨w.head, hc⟩, .one) = initQuot p := by
  rcases exists_wordSupport_head_eq_firstHead p with ⟨w₀, hw₀, hhead⟩
  rw [initQuot, rhoQuotMk_eq_iff]
  change rho p (w.head, .one) (firstHead p, .one)
  rw [← hhead]
  exact rho_head_one_of_mem_wordSupport hw hw₀

/-- Every word `w ∈ p.wordSupport` projects `(w.last, 2)` to `termQuot p` in `RhoQuotient p`. -/
@[simp, grind =] theorem rhoQuotMk_last_two {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) (hc : w.last ∈ content p := last_mem_content_of_mem_wordSupport hw) :
    rhoQuotMk p (⟨w.last, hc⟩, .two) = termQuot p := by
  rcases exists_wordSupport_last_eq_lastTail p with ⟨w₀, hw₀, hlast⟩
  rw [termQuot, rhoQuotMk_eq_iff]
  change rho p (w.last, .two) (lastTail p, .two)
  rw [← hlast]
  exact rho_last_two_of_mem_wordSupport hw hw₀

@[simp] theorem quotientMk_head_one {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) (hc : w.head ∈ content p := head_mem_content_of_mem_wordSupport hw) :
    (Quotient.mk (rhoSetoid p) (⟨w.head, hc⟩, .one) : RhoQuotient p) = initQuot p :=
  rhoQuotMk_head_one hw hc

@[simp] theorem quotientMk_last_two {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) (hc : w.last ∈ content p := last_mem_content_of_mem_wordSupport hw) :
    (Quotient.mk (rhoSetoid p) (⟨w.last, hc⟩, .two) : RhoQuotient p) = termQuot p :=
  rhoQuotMk_last_two hw hc

theorem quotMk_head_one {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) (hc : w.head ∈ content p := head_mem_content_of_mem_wordSupport hw) :
    (Quot.mk (rhoSetoid p).r (⟨w.head, hc⟩, .one) : RhoQuotient p) = initQuot p :=
  rhoQuotMk_head_one hw hc

theorem quotMk_last_two {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) (hc : w.last ∈ content p := last_mem_content_of_mem_wordSupport hw) :
    (Quot.mk (rhoSetoid p).r (⟨w.last, hc⟩, .two) : RhoQuotient p) = termQuot p :=
  rhoQuotMk_last_two hw hc

theorem rhoQuotMk_eq_initQuot_iff {p : addIdempSemiring.Term α}
    (a : {x : α // x ∈ content p} × EndTag) :
    rhoQuotMk p a = initQuot p ↔ (a.1.1, a.2) ∈ initClass p := by
  rcases p.wordSupport_nonempty with ⟨w, hw⟩
  rw [← rhoQuotMk_head_one hw, rhoQuotMk_eq_iff, mem_initClass_iff_of_mem_wordSupport hw, rho_comm]

theorem rhoQuotMk_eq_termQuot_iff {p : addIdempSemiring.Term α}
    (a : {x : α // x ∈ content p} × EndTag) :
    rhoQuotMk p a = termQuot p ↔ (a.1.1, a.2) ∈ termClass p := by
  rcases p.wordSupport_nonempty with ⟨w, hw⟩
  rw [← rhoQuotMk_last_two hw, rhoQuotMk_eq_iff, mem_termClass_iff_of_mem_wordSupport hw, rho_comm]

/-- Four-condition $B_2$-invariant relation on polynomials $\mathbf{p}, \mathbf{q}$:
$c(\mathbf{p}) = c(\mathbf{q})$, $\rho(\mathbf{p}) = \rho(\mathbf{q})$,
$\mathrm{Init}(\mathbf{p}) = \mathrm{Init}(\mathbf{q})$, and
$\mathrm{Term}(\mathbf{p}) = \mathrm{Term}(\mathbf{q})$. -/
@[expose] def SameB2Invariants (p q : addIdempSemiring.Term α) : Prop :=
  content p = content q ∧ rho p = rho q ∧ initClass p = initClass q ∧ termClass p = termClass q

theorem sameB2Invariants_def (p q : addIdempSemiring.Term α) :
    SameB2Invariants p q = (content p = content q ∧ rho p = rho q ∧
      initClass p = initClass q ∧ termClass p = termClass q) := rfl
@[simp, grind =] theorem sameB2Invariants_iff (p q : addIdempSemiring.Term α) :
    SameB2Invariants p q ↔ content p = content q ∧ rho p = rho q ∧
      initClass p = initClass q ∧ termClass p = termClass q := Iff.rfl
@[refl] theorem sameB2Invariants_refl (p : addIdempSemiring.Term α) : SameB2Invariants p p :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem sameB2Invariants_symm {p q : addIdempSemiring.Term α} (h : SameB2Invariants p q) :
    SameB2Invariants q p := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem sameB2Invariants_trans {p q r : addIdempSemiring.Term α}
    (hpq : SameB2Invariants p q) (hqr : SameB2Invariants q r) : SameB2Invariants p r :=
  ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1, hpq.2.2.1.trans hqr.2.2.1, hpq.2.2.2.trans hqr.2.2.2⟩

end InitTerm

/-! ### Syntactic Reversal Duality on Invariants -/

section ReversalDuality
variable {α : Type*} [DecidableEq α]

/-- Syntactic reversal maps $\rho_1(\mathbf{p}^{\mathrm{rev}})$ to $\rho_2(\mathbf{p})$ under
endpoint tag swapping. -/
@[grind =] theorem rho1_reverse_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho1 p.reverse u v ↔ rho2 p (u.1, u.2.swap) (v.1, v.2.swap) := by
  simp only [rho1_iff_mem_headVars, rho2_iff_mem_lastVars, Term.headVars_reverse,
    EndTag.swap_eq_two_iff]

/-- Syntactic reversal maps $\rho_2(\mathbf{p}^{\mathrm{rev}})$ to $\rho_1(\mathbf{p})$ under
endpoint tag swapping. -/
@[grind =] theorem rho2_reverse_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho2 p.reverse u v ↔ rho1 p (u.1, u.2.swap) (v.1, v.2.swap) := by
  simp only [rho2_iff_mem_lastVars, rho1_iff_mem_headVars, Term.lastVars_reverse,
    EndTag.swap_eq_one_iff]

/-- Syntactic reversal maps $\rho_3(\mathbf{p}^{\mathrm{rev}})$ to $\rho_3(\mathbf{p})^{-1}$ under
endpoint tag swapping. -/
@[grind =] theorem rho3_reverse_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho3 p.reverse u v ↔ rho3Inv p (u.1, u.2.swap) (v.1, v.2.swap) := by
  simp only [rho3_iff, rho3Inv_iff, Term.wordSupport_reverse, Finset.mem_image,
    EndTag.swap_eq_two_iff, EndTag.swap_eq_one_iff]
  exact ⟨fun ⟨hu, hv, _, ⟨w, hw, rfl⟩, hadj⟩ ↦
      ⟨hv, hu, w, hw, (hasAdjPair_reverse_iff w u.1 v.1).mp hadj⟩,
    fun ⟨hv, hu, w, hw, hadj⟩ ↦
      ⟨hu, hv, w.reverse, ⟨w, hw, rfl⟩, (hasAdjPair_reverse_iff w u.1 v.1).mpr hadj⟩⟩

/-- Syntactic reversal maps $\rho_3(\mathbf{p}^{\mathrm{rev}})^{-1}$ to $\rho_3(\mathbf{p})$ under
endpoint tag swapping. -/
@[grind =] theorem rho3Inv_reverse_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho3Inv p.reverse u v ↔ rho3 p (u.1, u.2.swap) (v.1, v.2.swap) := by
  rw [rho3Inv_iff, rho3_reverse_iff, rho3Inv_iff]

/-- Syntactic reversal commutes with `rhoStep` under endpoint tag swapping. -/
@[grind =] theorem rhoStep_reverse_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rhoStep p.reverse u v ↔ rhoStep p (u.1, u.2.swap) (v.1, v.2.swap) := by
  rw [rhoStep_iff, rho1_reverse_iff, rho2_reverse_iff, rho3_reverse_iff, rho3Inv_reverse_iff,
    rhoStep_iff]; tauto

private lemma eqvGen_rhoGen_reverse_imp {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (h : Relation.EqvGen (rhoGen p.reverse) u v) :
    Relation.EqvGen (rhoGen p) (u.1, u.2.swap) (v.1, v.2.swap) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h2 | h3
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ((rho1_reverse_iff p x y).mp h1)))
    · exact Relation.EqvGen.rel _ _ (Or.inl ((rho2_reverse_iff p x y).mp h2))
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ((rho3_reverse_iff p x y).mp h3))))
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Syntactic reversal transforms $\rho(\mathbf{p}^{\mathrm{rev}})$ into $\rho(\mathbf{p})$ by
swapping endpoint tags. -/
@[grind =] theorem rho_reverse_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho p.reverse u v ↔ rho p (u.1, u.2.swap) (v.1, v.2.swap) := by
  simp only [rho_iff, content_reverse]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨eqvGen_rhoGen_reverse_imp, fun h ↦ ?_⟩
  simpa only [EndTag.swap_swap] using eqvGen_rhoGen_reverse_imp (p := p.reverse)
    (u := (u.1, u.2.swap)) (v := (v.1, v.2.swap)) (by simpa only [Term.reverse_reverse] using h)

/-- Membership in $\mathrm{Init}(\mathbf{p}^{\mathrm{rev}})$ corresponds to membership of the
tag-swapped pair in $\mathrm{Term}(\mathbf{p})$. -/
@[grind =] theorem mem_initClass_reverse_iff (p : addIdempSemiring.Term α) (u : α × EndTag) :
    u ∈ initClass p.reverse ↔ (u.1, u.2.swap) ∈ termClass p := by
  simp only [mem_initClass_iff, mem_termClass_iff, Term.wordSupport_reverse, Finset.mem_image,
    rho_reverse_iff, EndTag.swap_one]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hr⟩ ↦ ⟨w, hw, by rwa [FreeSemigroup.head_reverse] at hr⟩,
    fun ⟨w, hw, hr⟩ ↦ ⟨w.reverse, ⟨w, hw, rfl⟩, by rwa [FreeSemigroup.head_reverse]⟩⟩

/-- Membership in $\mathrm{Term}(\mathbf{p}^{\mathrm{rev}})$ corresponds to membership of the
tag-swapped pair in $\mathrm{Init}(\mathbf{p})$. -/
@[grind =] theorem mem_termClass_reverse_iff (p : addIdempSemiring.Term α) (u : α × EndTag) :
    u ∈ termClass p.reverse ↔ (u.1, u.2.swap) ∈ initClass p := by
  simpa only [Term.reverse_reverse, EndTag.swap_swap] using
    (mem_initClass_reverse_iff p.reverse (u.1, u.2.swap)).symm

/-- Specialized duality $(x, 1) \in \mathrm{Init}(\mathbf{p}^{\mathrm{rev}}) \iff
(x, 2) \in \mathrm{Term}(\mathbf{p})$. -/
theorem one_mem_initClass_reverse_iff (p : addIdempSemiring.Term α) (x : α) :
    (x, .one) ∈ initClass p.reverse ↔ (x, .two) ∈ termClass p :=
  mem_initClass_reverse_iff p (x, .one)

/-- Specialized duality $(x, 2) \in \mathrm{Term}(\mathbf{p}^{\mathrm{rev}}) \iff
(x, 1) \in \mathrm{Init}(\mathbf{p})$. -/
theorem two_mem_termClass_reverse_iff (p : addIdempSemiring.Term α) (x : α) :
    (x, .two) ∈ termClass p.reverse ↔ (x, .one) ∈ initClass p :=
  mem_termClass_reverse_iff p (x, .two)

/-- `SameB2Invariants` is invariant under simultaneous syntactic reversal of $\mathbf{p}$ and
$\mathbf{q}$. -/
@[grind =] theorem sameB2Invariants_reverse_iff (p q : addIdempSemiring.Term α) :
    SameB2Invariants p.reverse q.reverse ↔ SameB2Invariants p q := by
  have himp : ∀ a b : addIdempSemiring.Term α,
      SameB2Invariants a b → SameB2Invariants a.reverse b.reverse := by
    rintro a b ⟨hc, hrho, hinit, hterm⟩
    refine ⟨by simp [hc], funext fun u ↦ funext fun v ↦ propext
      ((rho_reverse_iff a u v).trans (hrho ▸ (rho_reverse_iff b u v).symm)),
      Set.ext fun u ↦ ?_, Set.ext fun u ↦ ?_⟩
    · rw [mem_initClass_reverse_iff, mem_initClass_reverse_iff, hterm]
    · rw [mem_termClass_reverse_iff, mem_termClass_reverse_iff, hinit]
  exact ⟨fun h ↦ by simpa only [Term.reverse_reverse] using himp p.reverse q.reverse h, himp p q⟩

end ReversalDuality

/-! ### Deduction Sequences for $\rho(\mathbf{p})$ and Endpoint-Tag Classification -/

section DeductionSequences
variable {α : Type*} [DecidableEq α]

/-- A list $s$ of pairs in $\alpha \times \mathrm{EndTag}$ is a $\rho(\mathbf{p})$-deduction
sequence if it is nonempty and every consecutive pair satisfies `rhoStep p`. -/
@[expose] def IsRhoSeq (p : addIdempSemiring.Term α) (s : List (α × EndTag)) : Prop :=
  s ≠ [] ∧ ∀ (l : ℕ) (hl : l + 1 < s.length), rhoStep p s[l] s[l + 1]

theorem isRhoSeq_def (p : addIdempSemiring.Term α) (s : List (α × EndTag)) :
    IsRhoSeq p s = (s ≠ [] ∧ ∀ (l : ℕ) (hl : l + 1 < s.length), rhoStep p s[l] s[l + 1]) := rfl
@[simp, grind =] theorem isRhoSeq_iff (p : addIdempSemiring.Term α) (s : List (α × EndTag)) :
    IsRhoSeq p s ↔ s ≠ [] ∧ ∀ (l : ℕ) (hl : l + 1 < s.length), rhoStep p s[l] s[l + 1] := Iff.rfl
theorem isRhoSeq_singleton (p : addIdempSemiring.Term α) (u : α × EndTag) :
    IsRhoSeq p [u] := ⟨List.cons_ne_nil u [], fun _ hl ↦ by simp at hl⟩

theorem isRhoSeq_pair_iff (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    IsRhoSeq p [u, v] ↔ rhoStep p u v := by
  rw [isRhoSeq_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h 0 (by simp), fun huv ↦ ⟨List.cons_ne_nil _ _, fun l hl ↦ ?_⟩⟩
  have hl0 : l = 0 := by simp at hl; omega
  subst hl0; exact huv

/-- Taking a nonempty prefix of a $\rho(\mathbf{p})$-deduction sequence yields a
$\rho(\mathbf{p})$-deduction sequence. -/
theorem IsRhoSeq.take {p : addIdempSemiring.Term α} {s : List (α × EndTag)} (hs : IsRhoSeq p s)
    {m : ℕ} (hm : 0 < m) : IsRhoSeq p (s.take m) := by
  refine ⟨fun hnil ↦ ?_, fun l hl ↦ ?_⟩
  · have h0 := congrArg List.length hnil
    have hpos := List.length_pos_of_ne_nil hs.1
    simp only [List.length_take, List.length_nil] at h0; omega
  · rw [List.length_take] at hl
    have hlt2 : l + 1 < s.length := Nat.lt_of_lt_of_le hl (Nat.min_le_right _ _)
    rw [List.getElem_take, List.getElem_take]; exact hs.2 l hlt2

private lemma transGen_rhoStep_symm {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (h : Relation.TransGen (rhoStep p) u v) : Relation.TransGen (rhoStep p) v u := by
  induction h with
  | single hxy => exact Relation.TransGen.single (rhoStep_symm hxy)
  | tail _ hyz ih => exact (Relation.TransGen.single (rhoStep_symm hyz)).trans ih

/-- Equivalence closure `Relation.EqvGen (rhoGen p)` coincides with equality or transitive closure
of `rhoStep p`. -/
theorem eqvGen_rhoGen_iff_eq_or_transGen_rhoStep (p : addIdempSemiring.Term α)
    (u v : α × EndTag) :
    Relation.EqvGen (rhoGen p) u v ↔ u = v ∨ Relation.TransGen (rhoStep p) u v := by
  constructor
  · intro h; induction h with
    | rel x y hxy =>
      exact Or.inr (Relation.TransGen.single ((rhoStep_iff_rhoGen_or_symm p x y).mpr (Or.inl hxy)))
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm transGen_rhoStep_symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ht₁
      · exact ih₂
      · rcases ih₂ with rfl | ht₂
        · exact Or.inr ht₁
        · exact Or.inr (ht₁.trans ht₂)
  · rintro (rfl | ht)
    · exact Relation.EqvGen.refl u
    · induction ht with
      | single hxy => exact (rho_of_rhoStep hxy).2.2
      | tail _ hyz ih => exact Relation.EqvGen.trans _ _ _ ih (rho_of_rhoStep hyz).2.2

private lemma exists_list_of_transGen_rhoStep {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (h : Relation.TransGen (rhoStep p) u v) :
    ∃ (s : List (α × EndTag)) (hs : s ≠ []),
      2 ≤ s.length ∧ s.head hs = u ∧ s.getLast hs = v ∧
        ∀ (l : ℕ) (hl : l + 1 < s.length), rhoStep p s[l] s[l + 1] := by
  induction h with
  | @single b huv =>
    refine ⟨[u, b], List.cons_ne_nil _ _, by simp, rfl, rfl, fun l hl ↦ ?_⟩
    have hl0 : l = 0 := by simp at hl; omega
    subst hl0; exact huv
  | @tail b c _ hbc ih =>
    rcases ih with ⟨s, hs, hlen, hhead, hlast, hstep⟩
    have hs' : s ++ [c] ≠ [] := List.append_ne_nil_of_left_ne_nil hs [c]
    refine ⟨s ++ [c], hs', by simp; omega, ?_, by simp, fun l hl ↦ ?_⟩
    · rw [List.head_append_of_ne_nil hs]; exact hhead
    · have hl_len : l + 1 < s.length + 1 := by simpa using hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl_len) with hlt | heq
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
        exact hstep l hlt
      · have hl0 : l < s.length := by omega
        have hl_eq : l = s.length - 1 := by omega
        rw [List.getElem_append_left hl0]
        have hget1 : (s ++ [c])[l + 1]'hl = c := by simp [heq]
        have hget0 : s[l]'hl0 = b := by
          simpa [hl_eq, hlast] using (List.getLast_eq_getElem hs).symm
        rw [hget0, hget1]; exact hbc

private lemma rho_head_getElem_of_steps {p : addIdempSemiring.Term α} {s : List (α × EndTag)}
    (hs : s ≠ []) (hu : (s.head hs).1 ∈ content p)
    (hstep : ∀ (l : ℕ) (hl : l + 1 < s.length), rhoStep p s[l] s[l + 1]) :
    ∀ (i : ℕ) (hi : i < s.length), rho p (s.head hs) s[i] := by
  intro i; induction i with
  | zero =>
    intro hi; rw [← List.head_eq_getElem hs]; exact rho_refl_of_mem_content hu
  | succ i ih =>
    intro hi; exact rho_trans (ih (Nat.lt_of_succ_lt hi)) (rho_of_rhoStep (hstep i hi))

/-- Every element in a $\rho(\mathbf{p})$-deduction sequence whose head lies in $c(\mathbf{p})$ is
$\rho(\mathbf{p})$-related to the head. -/
theorem IsRhoSeq.rho_head_getElem {p : addIdempSemiring.Term α} {s : List (α × EndTag)}
    (hs : IsRhoSeq p s) (hu : (s.head hs.1).1 ∈ content p) {i : ℕ} (hi : i < s.length) :
    rho p (s.head hs.1) s[i] := rho_head_getElem_of_steps hs.1 hu hs.2 i hi

/-- If $u \neq v$ and $\rho(\mathbf{p})\,u\,v$, then there exists a $\rho(\mathbf{p})$-deduction
sequence $s$ of length $k \ge 2$ from $u$ to $v$. -/
theorem exists_isRhoSeq_of_rho_of_ne {p : addIdempSemiring.Term α} {u v : α × EndTag}
    (hr : rho p u v) (hne : u ≠ v) :
    ∃ (s : List (α × EndTag)) (hs : s ≠ []),
      2 ≤ s.length ∧ s.head hs = u ∧ s.getLast hs = v ∧
        ∀ (l : ℕ) (hl : l + 1 < s.length), rhoStep p s[l] s[l + 1] := by
  rcases (eqvGen_rhoGen_iff_eq_or_transGen_rhoStep p u v).mp hr.2.2 with heq | htr
  · exact (hne heq).elim
  · exact exists_list_of_transGen_rhoStep htr

/-- Characterization of $\rho(\mathbf{p})\,u\,v$ via nonempty $\rho(\mathbf{p})$-deduction
sequences ($k \ge 1$). -/
theorem rho_iff_exists_isRhoSeq (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho p u v ↔
      u.1 ∈ content p ∧ v.1 ∈ content p ∧
        ∃ (s : List (α × EndTag)) (hs : s ≠ []),
          s.head hs = u ∧ s.getLast hs = v ∧
            ∀ (l : ℕ) (hl : l + 1 < s.length), rhoStep p s[l] s[l + 1] := by
  constructor
  · intro hr; refine ⟨hr.1, hr.2.1, ?_⟩
    rcases eq_or_ne u v with rfl | hne
    · exact ⟨[u], List.cons_ne_nil u [], rfl, rfl, fun _ hl ↦ by simp at hl⟩
    · rcases exists_isRhoSeq_of_rho_of_ne hr hne with ⟨s, hs, _, hhead, hlast, hstep⟩
      exact ⟨s, hs, hhead, hlast, hstep⟩
  · rintro ⟨hu, _, s, hs, rfl, rfl, hstep⟩
    have hpos : 0 < s.length := List.length_pos_of_ne_nil hs
    rw [List.getLast_eq_getElem hs]
    exact rho_head_getElem_of_steps hs hu hstep (s.length - 1) (Nat.sub_lt hpos Nat.one_pos)

/-- Endpoint-tag classification for $\rho_1(\mathbf{p})$ along any `rhoStep p` transition:
given `rhoStep p a b`, `rho1 p a b` holds iff both endpoint tags equal `.one`. -/
theorem rho1_iff_of_rhoStep {p : addIdempSemiring.Term α} {a b : α × EndTag}
    (h : rhoStep p a b) : rho1 p a b ↔ a.2 = .one ∧ b.2 = .one := by
  refine ⟨fun h1 ↦ ⟨h1.1, h1.2.1⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  rcases h with h1 | h2 | h3 | h3i
  · exact h1
  · exact absurd (ha.symm.trans h2.1) (by decide)
  · exact absurd (ha.symm.trans h3.1) (by decide)
  · exact absurd (hb.symm.trans h3i.1) (by decide)

/-- Endpoint-tag classification for $\rho_2(\mathbf{p})$ along any `rhoStep p` transition:
given `rhoStep p a b`, `rho2 p a b` holds iff both endpoint tags equal `.two`. -/
theorem rho2_iff_of_rhoStep {p : addIdempSemiring.Term α} {a b : α × EndTag}
    (h : rhoStep p a b) : rho2 p a b ↔ a.2 = .two ∧ b.2 = .two := by
  refine ⟨fun h2 ↦ ⟨h2.1, h2.2.1⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  rcases h with h1 | h2 | h3 | h3i
  · exact absurd (h1.1.symm.trans ha) (by decide)
  · exact h2
  · exact absurd (h3.2.1.symm.trans hb) (by decide)
  · exact absurd (h3i.2.1.symm.trans ha) (by decide)

/-- Endpoint-tag classification for $\rho_3(\mathbf{p})$ along any `rhoStep p` transition:
given `rhoStep p a b`, `rho3 p a b` holds iff `a.2 = .two` and `b.2 = .one`. -/
theorem rho3_iff_of_rhoStep {p : addIdempSemiring.Term α} {a b : α × EndTag}
    (h : rhoStep p a b) : rho3 p a b ↔ a.2 = .two ∧ b.2 = .one := by
  refine ⟨fun h3 ↦ ⟨h3.1, h3.2.1⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  rcases h with h1 | h2 | h3 | h3i
  · exact absurd (h1.1.symm.trans ha) (by decide)
  · exact absurd (hb.symm.trans h2.2.1) (by decide)
  · exact h3
  · exact absurd (h3i.2.1.symm.trans ha) (by decide)

/-- Endpoint-tag classification for $\rho_3(\mathbf{p})^{-1}$ along any `rhoStep p` transition:
given `rhoStep p a b`, `rho3Inv p a b` holds iff `a.2 = .one` and `b.2 = .two`. -/
theorem rho3Inv_iff_of_rhoStep {p : addIdempSemiring.Term α} {a b : α × EndTag}
    (h : rhoStep p a b) : rho3Inv p a b ↔ a.2 = .one ∧ b.2 = .two := by
  refine ⟨fun h3i ↦ ⟨h3i.2.1, h3i.1⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  rcases h with h1 | h2 | h3 | h3i
  · exact absurd (h1.2.1.symm.trans hb) (by decide)
  · exact absurd (ha.symm.trans h2.1) (by decide)
  · exact absurd (ha.symm.trans h3.1) (by decide)
  · exact h3i

/-- Consecutive letters of any word `w ∈ p.wordSupport` satisfy `rho3 p`. -/
theorem rho3_of_mem_wordSupport_getElem {p : addIdempSemiring.Term α} {w : FreeSemigroup α}
    (hw : w ∈ p.wordSupport) {i : ℕ} (hi : i + 1 < w.toList.length) :
    rho3 p (w.toList[i]'(Nat.lt_of_succ_lt hi), .two) (w.toList[i + 1]'hi, .one) :=
  ⟨rfl, rfl, w, hw, (hasAdjPair_iff_exists_index w _ _).mpr ⟨i, hi, rfl, rfl⟩⟩

theorem IsRhoSeq.rho1_iff {p : addIdempSemiring.Term α} {s : List (α × EndTag)}
    (hs : IsRhoSeq p s) {l : ℕ} (hl : l + 1 < s.length) :
    rho1 p s[l] s[l + 1] ↔ s[l].2 = .one ∧ s[l + 1].2 = .one :=
  rho1_iff_of_rhoStep (hs.2 l hl)

theorem IsRhoSeq.rho2_iff {p : addIdempSemiring.Term α} {s : List (α × EndTag)}
    (hs : IsRhoSeq p s) {l : ℕ} (hl : l + 1 < s.length) :
    rho2 p s[l] s[l + 1] ↔ s[l].2 = .two ∧ s[l + 1].2 = .two :=
  rho2_iff_of_rhoStep (hs.2 l hl)

theorem IsRhoSeq.rho3_iff {p : addIdempSemiring.Term α} {s : List (α × EndTag)}
    (hs : IsRhoSeq p s) {l : ℕ} (hl : l + 1 < s.length) :
    rho3 p s[l] s[l + 1] ↔ s[l].2 = .two ∧ s[l + 1].2 = .one :=
  rho3_iff_of_rhoStep (hs.2 l hl)

theorem IsRhoSeq.rho3Inv_iff {p : addIdempSemiring.Term α} {s : List (α × EndTag)}
    (hs : IsRhoSeq p s) {l : ℕ} (hl : l + 1 < s.length) :
    rho3Inv p s[l] s[l + 1] ↔ s[l].2 = .one ∧ s[l + 1].2 = .two :=
  rho3Inv_iff_of_rhoStep (hs.2 l hl)

end DeductionSequences

/-! ### Finite Decidability of Edge-Closure Relations and `SameB2Invariants` -/

section Decidability
variable {α : Type*} [DecidableEq α]

/-- Decidability of $\rho_1(\mathbf{p})\,u\,v$. -/
instance instDecidableRho1 (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    Decidable (rho1 p u v) := decidable_of_iff' _ (rho1_iff_mem_headVars p u v)

/-- Decidability of $\rho_2(\mathbf{p})\,u\,v$. -/
instance instDecidableRho2 (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    Decidable (rho2 p u v) := decidable_of_iff' _ (rho2_iff_mem_lastVars p u v)

/-- Decidability of $\rho_3(\mathbf{p})\,u\,v$. -/
instance instDecidableRho3 (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    Decidable (rho3 p u v) := decidable_of_iff' _ (rho3_iff p u v)

/-- Decidability of $\rho_3(\mathbf{p})^{-1}\,u\,v$. -/
instance instDecidableRho3Inv (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    Decidable (rho3Inv p u v) := decidable_of_iff' _ (rho3Inv_iff p u v)

/-- Decidability of `rhoGen p u v`. -/
instance instDecidableRhoGen (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    Decidable (rhoGen p u v) := decidable_of_iff' _ (rhoGen_iff p u v)

/-- Decidability of `rhoStep p u v`. -/
instance instDecidableRhoStep (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    Decidable (rhoStep p u v) := decidable_of_iff' _ (rhoStep_iff p u v)

private def rhoVerts (p : addIdempSemiring.Term α) : Finset (α × EndTag) :=
  content p ×ˢ Finset.univ

private lemma mem_rhoVerts_iff {p : addIdempSemiring.Term α} {u : α × EndTag} :
    u ∈ rhoVerts p ↔ u.1 ∈ content p := by simp [rhoVerts]

private def rhoStepExpand (p : addIdempSemiring.Term α) (S : Finset (α × EndTag)) :
    Finset (α × EndTag) := S ∪ (rhoVerts p).filter (fun b ↦ ∃ a ∈ S, rhoStep p a b)

private def rhoReachIter (p : addIdempSemiring.Term α) :
    ℕ → Finset (α × EndTag) → Finset (α × EndTag)
  | 0, S => S | n + 1, S => rhoStepExpand p (rhoReachIter p n S)

private lemma subset_rhoStepExpand (p : addIdempSemiring.Term α) (S : Finset (α × EndTag)) :
    S ⊆ rhoStepExpand p S := Finset.subset_union_left

private lemma rhoStepExpand_subset_rhoVerts {p : addIdempSemiring.Term α}
    {S : Finset (α × EndTag)} (hS : S ⊆ rhoVerts p) : rhoStepExpand p S ⊆ rhoVerts p :=
  Finset.union_subset hS (Finset.filter_subset _ _)

private lemma subset_rhoReachIter (p : addIdempSemiring.Term α) (n : ℕ)
    (S : Finset (α × EndTag)) : S ⊆ rhoReachIter p n S := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ _ ih => exact ih.trans (subset_rhoStepExpand p _)

private lemma rhoReachIter_subset_rhoVerts {p : addIdempSemiring.Term α} (n : ℕ)
    {S : Finset (α × EndTag)} (hS : S ⊆ rhoVerts p) : rhoReachIter p n S ⊆ rhoVerts p := by
  induction n with
  | zero => exact hS
  | succ _ ih => exact rhoStepExpand_subset_rhoVerts ih

private lemma rhoReachIter_eq_of_fix {p : addIdempSemiring.Term α} {S : Finset (α × EndTag)}
    {i j : ℕ} (hij : i ≤ j) (hfix : rhoStepExpand p (rhoReachIter p i S) = rhoReachIter p i S) :
    rhoReachIter p j S = rhoReachIter p i S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => rfl
  | succ d ih =>
    change rhoStepExpand p (rhoReachIter p (i + d) S) = rhoReachIter p i S
    rw [ih (Nat.le_add_right i d), hfix]

private lemma rhoStepExpand_rhoReachIter_card {p : addIdempSemiring.Term α}
    {S : Finset (α × EndTag)} (hS : S ⊆ rhoVerts p) :
    rhoStepExpand p (rhoReachIter p (rhoVerts p).card S) =
      rhoReachIter p (rhoVerts p).card S := by
  by_contra hne
  have hstrict : ∀ i ≤ (rhoVerts p).card,
      (rhoReachIter p i S).card < (rhoReachIter p (i + 1) S).card := by
    intro i hi; apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_rhoStepExpand p _, fun heq ↦ hne ?_⟩
    have hfix : rhoStepExpand p (rhoReachIter p i S) = rhoReachIter p i S := heq.symm
    rw [rhoReachIter_eq_of_fix hi hfix, hfix]
  have hcard_lb : ∀ k ≤ (rhoVerts p).card + 1, k ≤ (rhoReachIter p k S).card := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have hk' : k ≤ (rhoVerts p).card := Nat.le_of_succ_le_succ hk
      have := hstrict k hk'; have := ih (Nat.le_succ_of_le hk'); omega
  have hub := Finset.card_le_card (rhoReachIter_subset_rhoVerts ((rhoVerts p).card + 1) hS)
  have hlb := hcard_lb ((rhoVerts p).card + 1) (Nat.le_refl _)
  omega

private lemma rho_of_mem_rhoReachIter {p : addIdempSemiring.Term α} {u : α × EndTag}
    (hu : u.1 ∈ content p) :
    ∀ (n : ℕ) {b : α × EndTag}, b ∈ rhoReachIter p n {u} → rho p u b := by
  intro n; induction n with
  | zero => intro b hb; rw [Finset.mem_singleton.mp hb]; exact rho_refl_of_mem_content hu
  | succ _ ih =>
    intro b hb; rcases Finset.mem_union.mp hb with hb0 | hbf
    · exact ih hb0
    · rcases (Finset.mem_filter.mp hbf).2 with ⟨a, ha, hab⟩
      exact rho_trans (ih ha) (rho_of_rhoStep hab)

private lemma rho_iff_mem_rhoReachIter (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    rho p u v ↔ u.1 ∈ content p ∧ v ∈ rhoReachIter p (rhoVerts p).card {u} := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hu, hv⟩ ↦ rho_of_mem_rhoReachIter hu _ hv⟩
  let S := rhoReachIter p (rhoVerts p).card {u}
  have huV : ({u} : Finset (α × EndTag)) ⊆ rhoVerts p := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx, mem_rhoVerts_iff]; exact h.1
  have hfix : rhoStepExpand p S = S := rhoStepExpand_rhoReachIter_card huV
  have hclosed : ∀ {a b : α × EndTag}, a ∈ S → rhoStep p a b → b ∈ S := by
    intro a b ha hab
    have hbV : b ∈ rhoVerts p := mem_rhoVerts_iff.mpr (rhoStep_mem_content hab).2
    have hbE : b ∈ rhoStepExpand p S :=
      Finset.mem_union_right S (Finset.mem_filter.mpr ⟨hbV, a, ha, hab⟩)
    rwa [hfix] at hbE
  have hiff : ∀ {a b : α × EndTag}, Relation.EqvGen (rhoGen p) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b heqv; induction heqv with
    | rel x y hxy =>
      have hstep : rhoStep p x y := (rhoStep_iff_rhoGen_or_symm p x y).mpr (Or.inl hxy)
      exact ⟨fun hx ↦ hclosed hx hstep, fun hy ↦ hclosed hy (rhoStep_symm hstep)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hiff h.2.2).mp (subset_rhoReachIter p (rhoVerts p).card {u} (Finset.mem_singleton_self u))

/-- Computable `Finset` representation of the $\rho(\mathbf{p})$-equivalence class of $u$,
obtained by bounded finite reachability on $c(\mathbf{p}) \times \{1, 2\}$. -/
def rhoClassFinset (p : addIdempSemiring.Term α) (u : α × EndTag) : Finset (α × EndTag) :=
  if u.1 ∈ content p then rhoReachIter p (rhoVerts p).card {u} else ∅

/-- Membership in `rhoClassFinset p u` coincides with `rho p u v`. -/
@[simp, grind =] theorem mem_rhoClassFinset_iff (p : addIdempSemiring.Term α)
    (u v : α × EndTag) : v ∈ rhoClassFinset p u ↔ rho p u v := by
  rw [rhoClassFinset, rho_iff_mem_rhoReachIter]
  by_cases hu : u.1 ∈ content p <;> simp [hu]

@[simp] theorem coe_rhoClassFinset (p : addIdempSemiring.Term α) (u : α × EndTag) :
    (rhoClassFinset p u : Set (α × EndTag)) = rhoClass p u := by
  ext v; simp

/-- Decidability of $\rho(\mathbf{p})\,u\,v$ via `rhoClassFinset`. -/
instance instDecidableRho (p : addIdempSemiring.Term α) (u v : α × EndTag) :
    Decidable (rho p u v) :=
  decidable_of_iff (v ∈ rhoClassFinset p u) (mem_rhoClassFinset_iff p u v)

/-- Decidable equality on the quotient carrier `RhoQuotient p`. -/
instance instDecidableEqRhoQuotient (p : addIdempSemiring.Term α) :
    DecidableEq (RhoQuotient p) :=
  @Quotient.decidableEq _ (rhoSetoid p) (fun a b ↦ instDecidableRho p (a.1.1, a.2) (b.1.1, b.2))

/-- `Fintype` instance on `RhoQuotient p`. -/
instance instFintypeRhoQuotient (p : addIdempSemiring.Term α) : Fintype (RhoQuotient p) :=
  @Quotient.fintype _ _ (rhoSetoid p) (fun a b ↦ instDecidableRho p (a.1.1, a.2) (b.1.1, b.2))

/-- Decidability of membership in $\mathrm{Init}(\mathbf{p})$. -/
instance instDecidableMemInitClass (p : addIdempSemiring.Term α) (u : α × EndTag) :
    Decidable (u ∈ initClass p) := decidable_of_iff' _ (mem_initClass_iff (p := p) (u := u))

/-- Decidability of membership in $\mathrm{Term}(\mathbf{p})$. -/
instance instDecidableMemTermClass (p : addIdempSemiring.Term α) (u : α × EndTag) :
    Decidable (u ∈ termClass p) := decidable_of_iff' _ (mem_termClass_iff (p := p) (u := u))

private lemma rho_eq_iff_on_union (p q : addIdempSemiring.Term α) :
    rho p = rho q ↔
      ∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
        ∀ v ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
          rho p u v ↔ rho q u v := by
  refine ⟨fun h _ _ _ _ ↦ by rw [h], fun h ↦ funext fun u ↦ funext fun v ↦ propext ⟨?_, ?_⟩⟩
  · intro hp
    exact (h u (Finset.mem_product.mpr ⟨Finset.mem_union_left _ hp.1, Finset.mem_univ _⟩)
      v (Finset.mem_product.mpr ⟨Finset.mem_union_left _ hp.2.1, Finset.mem_univ _⟩)).mp hp
  · intro hq
    exact (h u (Finset.mem_product.mpr ⟨Finset.mem_union_right _ hq.1, Finset.mem_univ _⟩)
      v (Finset.mem_product.mpr ⟨Finset.mem_union_right _ hq.2.1, Finset.mem_univ _⟩)).mpr hq

private lemma initClass_eq_iff_on_union (p q : addIdempSemiring.Term α) :
    initClass p = initClass q ↔
      ∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
        u ∈ initClass p ↔ u ∈ initClass q := by
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ Set.ext fun u ↦ ?_⟩
  exact ⟨fun hp ↦ (h u (Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (mem_content_of_mem_initClass hp), Finset.mem_univ _⟩)).mp hp,
    fun hq ↦ (h u (Finset.mem_product.mpr
      ⟨Finset.mem_union_right _ (mem_content_of_mem_initClass hq), Finset.mem_univ _⟩)).mpr hq⟩

private lemma termClass_eq_iff_on_union (p q : addIdempSemiring.Term α) :
    termClass p = termClass q ↔
      ∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
        u ∈ termClass p ↔ u ∈ termClass q := by
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ Set.ext fun u ↦ ?_⟩
  exact ⟨fun hp ↦ (h u (Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (mem_content_of_mem_termClass hp), Finset.mem_univ _⟩)).mp hp,
    fun hq ↦ (h u (Finset.mem_product.mpr
      ⟨Finset.mem_union_right _ (mem_content_of_mem_termClass hq), Finset.mem_univ _⟩)).mpr hq⟩

private lemma sameB2Invariants_iff_fin (p q : addIdempSemiring.Term α) :
    SameB2Invariants p q ↔
      content p = content q ∧
        (∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
          ∀ v ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
            rho p u v ↔ rho q u v) ∧
        (∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
          u ∈ initClass p ↔ u ∈ initClass q) ∧
        (∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
          u ∈ termClass p ↔ u ∈ termClass q) := by
  rw [sameB2Invariants_iff, rho_eq_iff_on_union, initClass_eq_iff_on_union,
    termClass_eq_iff_on_union]

/-- Decidability of `SameB2Invariants p q` when `α` has decidable equality. -/
instance instDecidableSameB2Invariants (p q : addIdempSemiring.Term α) :
    Decidable (SameB2Invariants p q) :=
  decidable_of_iff'
    (content p = content q ∧
      (∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
        ∀ v ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
          rho p u v ↔ rho q u v) ∧
      (∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
        u ∈ initClass p ↔ u ∈ initClass q) ∧
      (∀ u ∈ (content p ∪ content q) ×ˢ (Finset.univ : Finset EndTag),
        u ∈ termClass p ↔ u ∈ termClass q))
    (by exact sameB2Invariants_iff_fin p q)

end Decidability

end Papers.arxiv_2604_01706
