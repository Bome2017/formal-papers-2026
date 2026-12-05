module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Nat.Basic
public import Papers.arxiv_2606_19761.Form

/-!
# Gödel-Style Encoding and Countability of Formulas for Hybrid Logic $L(\forall)$

Defines a Gödel-style injection `Form.encode` from hybrid logic formulas `Form N` into
`List (ℕ × ℕ × ℕ × ℕ)`, using prime-power tagging (`pow2list`, `pow3list`, `squash`) to delimit
left and right subformulas of implications unambiguously, establishes injectivity (`Inject_Form`),
and derives the `Countable (Form N)` instance.

## Main declarations

- `Papers.arxiv_2606_19761.pow2list`, `pow3list`, `squash`: prime-power list tags and separator.
- `Papers.arxiv_2606_19761.Form.encode`: injective encoding `Form N → List (ℕ × ℕ × ℕ × ℕ)`.
- `Papers.arxiv_2606_19761.prime_2_3`, `guns`, `of_brixton`, `squash_inj`: key injectivity
  lemmas for prime-power list separation.
- `Papers.arxiv_2606_19761.Inject_Form`, `instCountableForm`: injectivity of `Form.encode` and
  `Countable (Form N)`.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step C; §6; §9; Appendix A).
- `lean-listings/Hybrid-FormCountable.lean`: complete module
  translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

/-- Lift each 4-tuple `(a, b, c, d)` in a list to `(2^(a+1), 2^(b+1), 2^(c+1), 2^(d+1))`. -/
def pow2list (l : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  List.map (fun (a, b, c, d) ↦ (2 ^ (a + 1), 2 ^ (b + 1), 2 ^ (c + 1), 2 ^ (d + 1))) l

/-- Definitional expansion of `pow2list`. -/
lemma pow2list_def (l : List (ℕ × ℕ × ℕ × ℕ)) :
    pow2list l =
      List.map (fun (a, b, c, d) ↦ (2 ^ (a + 1), 2 ^ (b + 1), 2 ^ (c + 1), 2 ^ (d + 1))) l :=
  rfl

/-- Lift each 4-tuple `(a, b, c, d)` in a list to `(3^(a+1), 3^(b+1), 3^(c+1), 3^(d+1))`. -/
def pow3list (l : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  List.map (fun (a, b, c, d) ↦ (3 ^ (a + 1), 3 ^ (b + 1), 3 ^ (c + 1), 3 ^ (d + 1))) l

/-- Definitional expansion of `pow3list`. -/
lemma pow3list_def (l : List (ℕ × ℕ × ℕ × ℕ)) :
    pow3list l =
      List.map (fun (a, b, c, d) ↦ (3 ^ (a + 1), 3 ^ (b + 1), 3 ^ (c + 1), 3 ^ (d + 1))) l :=
  rfl

/-- Concatenate two lists of 4-tuples tagged disjointly by powers of `2` and powers of `3`. -/
def squash (n m : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  pow2list n ++ pow3list m

/-- Definitional expansion of `squash`. -/
lemma squash_def (n m : List (ℕ × ℕ × ℕ × ℕ)) :
    squash n m = pow2list n ++ pow3list m :=
  rfl

/-- Gödel-style encoding of hybrid logic formulas `Form N` as lists of 4-tuples in `ℕ`. -/
def Form.encode (N : Set ℕ) : Form N → List (ℕ × ℕ × ℕ × ℕ)
  | Form.bttm => [(0, 0, 0, 1)]
  | Form.prop p => [(0, 0, p.letter + 1, 0)]
  | Form.svar x => [(0, x.letter + 1, 0, 0)]
  | Form.nom i => [(i.letter + 1, 0, 0, 0)]
  | Form.impl φ ψ => [(0, 0, 0, 2)] ++ squash φ.encode ψ.encode
  | Form.box φ => [(0, 0, 0, 3)] ++ φ.encode
  | Form.bind x φ => [(0, 0, 0, 4), (0, x.letter + 1, 0, 0)] ++ φ.encode

/-- Encoding of falsum `⊥`. -/
@[simp] theorem Form.encode_bttm {N : Set ℕ} :
    (Form.bttm : Form N).encode = [(0, 0, 0, 1)] := rfl

/-- Encoding of a propositional symbol `p`. -/
@[simp] theorem Form.encode_prop {N : Set ℕ} (p : PROP) :
    (Form.prop p : Form N).encode = [(0, 0, p.letter + 1, 0)] := rfl

/-- Encoding of a state variable `x`. -/
@[simp] theorem Form.encode_svar {N : Set ℕ} (x : SVAR) :
    (Form.svar x : Form N).encode = [(0, x.letter + 1, 0, 0)] := rfl

/-- Encoding of a nominal `i`. -/
@[simp] theorem Form.encode_nom {N : Set ℕ} (i : NOM N) :
    (Form.nom i : Form N).encode = [((i.letter : ℕ) + 1, 0, 0, 0)] := rfl

/-- Encoding of an implication `Form.impl φ ψ`. -/
@[simp] theorem Form.encode_impl {N : Set ℕ} (φ ψ : Form N) :
    (Form.impl φ ψ).encode = (0, 0, 0, 2) :: squash φ.encode ψ.encode := rfl

/-- Encoding of a necessity formula `Form.box φ`. -/
@[simp] theorem Form.encode_box {N : Set ℕ} (φ : Form N) :
    (Form.box φ).encode = (0, 0, 0, 3) :: φ.encode := rfl

/-- Encoding of a universal binder formula `Form.bind x φ`. -/
@[simp] theorem Form.encode_bind {N : Set ℕ} (x : SVAR) (φ : Form N) :
    (Form.bind x φ).encode = (0, 0, 0, 4) :: (0, x.letter + 1, 0, 0) :: φ.encode := rfl

/-- Every list of 4-tuples is a Boolean prefix of itself. -/
lemma is_prefix_self {a : List (ℕ × ℕ × ℕ × ℕ)} : a.isPrefixOf a := by
  induction a with
  | nil => simp
  | cons h t ih => simp [List.isPrefixOf, ih]

/-- Appending an element to the right preserves `isPrefixOf`. -/
lemma is_prefix_append {a l : List (ℕ × ℕ × ℕ × ℕ)} (t : ℕ × ℕ × ℕ × ℕ)
    (hyp : l.isPrefixOf a) : l.isPrefixOf (a ++ [t]) := by
  induction l generalizing a with
  | nil => simp
  | cons head tail ih =>
      cases a with
      | nil => simp at hyp
      | cons head2 tail2 =>
          simp only [List.cons_append, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hyp ⊢
          exact ⟨hyp.left, ih hyp.right⟩

/-- Prepending an element on the left preserves `isSuffixOf`. -/
lemma is_suffix_cons {a l : List (ℕ × ℕ × ℕ × ℕ)} (h : ℕ × ℕ × ℕ × ℕ)
    (hyp : l.isSuffixOf a) : l.isSuffixOf (h :: a) := by
  simp only [List.isSuffixOf, List.reverse_cons] at hyp ⊢
  exact is_prefix_append h hyp

/-- If `a ++ b = n ++ m` and `a.length ≤ n.length`, then `a` is a prefix of `n`. -/
lemma sum_is_prefix {a b n m : List (ℕ × ℕ × ℕ × ℕ)} (h1 : a ++ b = n ++ m)
    (h2 : a.length ≤ n.length) : a.isPrefixOf n := by
  induction a generalizing n with
  | nil => simp [List.isPrefixOf]
  | cons ha ta iha =>
      cases n with
      | nil => simp at h2
      | cons hn tn =>
          simp only [List.cons_append, List.cons.injEq] at h1
          simp only [List.length_cons, Nat.add_le_add_iff_right] at h2
          simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq]
          exact ⟨h1.left, iha h1.right h2⟩

/-- Splitting a list at a prefix yields a complementary suffix. -/
lemma split_prefix_suffix {a b : List (ℕ × ℕ × ℕ × ℕ)} (hyp : a.isPrefixOf b) :
    ∃ c, c.isSuffixOf b ∧ b = a ++ c := by
  induction a generalizing b with
  | nil =>
      refine ⟨b, ?_, rfl⟩
      simp only [List.isSuffixOf, is_prefix_self]
  | cons ha ta ih =>
      cases b with
      | nil => simp at hyp
      | cons hb tb =>
          simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hyp
          obtain ⟨c, hsuf, hsum⟩ := ih hyp.right
          refine ⟨c, is_suffix_cons hb hsuf, ?_⟩
          simp [hyp.left, hsum]

/-- No positive power of `3` equals a positive power of `2` (parity separation). -/
theorem prime_2_3 (n m : Nat) : 3 ^ (n + 1) ≠ 2 ^ (m + 1) := by
  intro h
  have h2 : 2 ^ (m + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  have h3 : 3 ^ (n + 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [h] at h3
  omega

/-- Injectivity of `pow2list`. -/
lemma pow2listinj : pow2list.Injective := by
  intro l1 l2 hyp
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons => simp [pow2list] at hyp
  | cons h t ih =>
      cases l2 with
      | nil => simp [pow2list] at hyp
      | cons head tail =>
          rcases h with ⟨a1, b1, c1, d1⟩
          rcases head with ⟨a2, b2, c2, d2⟩
          simp only [pow2list, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hyp
          obtain ⟨⟨eq1, eq2, eq3, eq4⟩, htail⟩ := hyp
          have ha : a1 = a2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_refl 2) eq1)
          have hb : b1 = b2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_refl 2) eq2)
          have hc : c1 = c2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_refl 2) eq3)
          have hd : d1 = d2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_refl 2) eq4)
          simp only [ha, hb, hc, hd, ih htail]

/-- Injectivity of `pow3list`. -/
theorem pow3listinj : pow3list.Injective := by
  intro l1 l2 hyp
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons => simp [pow3list] at hyp
  | cons h t ih =>
      cases l2 with
      | nil => simp [pow3list] at hyp
      | cons head tail =>
          rcases h with ⟨a1, b1, c1, d1⟩
          rcases head with ⟨a2, b2, c2, d2⟩
          simp only [pow3list, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hyp
          obtain ⟨⟨eq1, eq2, eq3, eq4⟩, htail⟩ := hyp
          have ha : a1 = a2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_succ 2) eq1)
          have hb : b1 = b2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_succ 2) eq2)
          have hc : c1 = c2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_succ 2) eq3)
          have hd : d1 = d2 := Nat.succ.inj (Nat.pow_right_injective (Nat.le_succ 2) eq4)
          simp only [ha, hb, hc, hd, ih htail]

/-- Every element of `pow2list a` has a positive power of `2` as its first component. -/
lemma guns {x : ℕ × ℕ × ℕ × ℕ} {a : List (ℕ × ℕ × ℕ × ℕ)} :
    x ∈ pow2list a → ∃ n, x.fst = 2 ^ (n + 1) := by
  intro h
  rw [pow2list_def, List.mem_map] at h
  obtain ⟨⟨a1, _, _, _⟩, _, hy⟩ := h
  exact ⟨a1, by rw [← hy]⟩

/-- The head of any non-empty suffix of a list belongs to that list. -/
lemma of_brixton {a : List (ℕ × ℕ × ℕ × ℕ)} {h : ℕ × ℕ × ℕ × ℕ} {t : List (ℕ × ℕ × ℕ × ℕ)} :
    (h :: t).isSuffixOf a → h ∈ a := by
  intro hyp
  rw [List.isSuffixOf_iff_suffix] at hyp
  exact hyp.subset (by simp)

/-- The head of a non-empty suffix of `pow2list a` has first component `2 ^ (n + 1)`. -/
lemma suffix_pow2 {a : List (ℕ × ℕ × ℕ × ℕ)} {h : ℕ × ℕ × ℕ × ℕ} {t : List (ℕ × ℕ × ℕ × ℕ)} :
    (h :: t).isSuffixOf (pow2list a) → ∃ n, h.fst = 2 ^ (n + 1) := by
  intro hyp
  exact guns (of_brixton hyp)

/-- Length-ordered case of `squash_lemma`: matching `squash` splits into matching halves. -/
lemma squash_lemma_wlog {a b n m : List (ℕ × ℕ × ℕ × ℕ)}
    (h : (pow2list a).length ≤ (pow2list n).length) :
    squash a b = squash n m → (pow2list a = pow2list n ∧ pow3list b = pow3list m) := by
  intro hyp
  rw [squash_def, squash_def] at hyp
  have by_l1 := sum_is_prefix hyp h
  obtain ⟨suf, hsuf_is, hsuf_eq⟩ := split_prefix_suffix by_l1
  rw [hsuf_eq, List.append_assoc, List.append_cancel_left_eq] at hyp
  cases suf with
  | nil =>
      simp only [List.append_nil] at hsuf_eq
      simp only [List.nil_append] at hyp
      exact ⟨hsuf_eq.symm, hyp⟩
  | cons hd tl =>
      exfalso
      obtain ⟨k, hpow2⟩ := suffix_pow2 hsuf_is
      cases b with
      | nil => simp [pow3list] at hyp
      | cons hb tb =>
          rcases hb with ⟨hb1, hb2, hb3, hb4⟩
          simp only [pow3list, List.map_cons, List.cons_append, List.cons.injEq] at hyp
          have abs_1 : 3 ^ (hb1 + 1) = hd.1 := congrArg Prod.fst hyp.left
          rw [hpow2] at abs_1
          exact prime_2_3 hb1 k abs_1

/-- Equality of `squash a b` and `squash n m` forces equality of their `pow2list` and `pow3list`
components. -/
lemma squash_lemma {a b n m : List (ℕ × ℕ × ℕ × ℕ)} :
    squash a b = squash n m → (pow2list a = pow2list n ∧ pow3list b = pow3list m) := by
  by_cases h : (pow2list a).length ≤ (pow2list n).length
  · exact squash_lemma_wlog h
  · intro hyp
    have h' : (pow2list n).length ≤ (pow2list a).length := Nat.le_of_not_le h
    obtain ⟨h1, h2⟩ := squash_lemma_wlog h' hyp.symm
    exact ⟨h1.symm, h2.symm⟩

/-- `squash` is injective in both list arguments. -/
theorem squash_inj {a b n m : List (ℕ × ℕ × ℕ × ℕ)} :
    squash a b = squash n m → (a = n ∧ b = m) := by
  intro hyp
  obtain ⟨a_n, b_m⟩ := squash_lemma hyp
  exact ⟨pow2listinj a_n, pow3listinj b_m⟩

/-- The Gödel-style encoding `Form.encode N` is injective on `Form N`. -/
theorem Inject_Form (N : Set ℕ) : (Form.encode N).Injective := by
  intro φ ψ h
  induction φ generalizing ψ with
  | bttm =>
      cases ψ with
      | bttm => rfl
      | _ => simp at h
  | prop p =>
      cases ψ with
      | prop q =>
          simp only [Form.encode_prop, List.cons.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff,
            true_and, and_true] at h
          exact congrArg (fun k ↦ Form.prop ⟨k⟩) h
      | _ => simp at h
  | svar x =>
      cases ψ with
      | svar y =>
          simp only [Form.encode_svar, List.cons.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff,
            true_and, and_true] at h
          exact congrArg (fun k ↦ Form.svar ⟨k⟩) h
      | _ => simp at h
  | nom i =>
      cases ψ with
      | nom j =>
          simp only [Form.encode_nom, List.cons.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff,
            and_true] at h
          rw [Form.nom.injEq, NOM_eq]
          exact Subtype.ext h
      | _ => simp at h
  | impl a b ih1 ih2 =>
      cases ψ with
      | impl c d =>
          simp only [Form.encode_impl, List.cons.injEq, true_and] at h
          obtain ⟨hac, hbd⟩ := squash_inj h
          exact congrArg₂ Form.impl (ih1 hac) (ih2 hbd)
      | _ => simp at h
  | box φ ih =>
      cases ψ with
      | box ψ' =>
          simp only [Form.encode_box, List.cons.injEq, true_and] at h
          exact congrArg Form.box (ih h)
      | _ => simp at h
  | bind x φ ih =>
      cases ψ with
      | bind y ψ' =>
          simp only [Form.encode_bind, List.cons.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff,
            true_and, and_true] at h
          exact congrArg₂ Form.bind (congrArg SVAR.mk h.left) (ih h.right)
      | _ => simp at h

/-- Every formula type `Form N` is countable via the injection `Form.encode N`. -/
instance instCountableForm {N : Set ℕ} : Countable (Form N) :=
  (Inject_Form N).countable

end Papers.arxiv_2606_19761
