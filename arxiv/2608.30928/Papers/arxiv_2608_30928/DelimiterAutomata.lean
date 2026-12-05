module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, "Further Remarks on Separating
   Words", arXiv:2608.30928, https://arxiv.org/abs/2608.30928. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30928.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# The Delimiter Language and Its Reversed Automaton

Formalization of Section 5.1 (`lem:delimiter-automata`, `fig:reversed-delimiter-dfa`,
`main.tex:529-614`) of John W. Nicol, "Further Remarks on Separating Words" (`arXiv:2608.30928`).

## Main definitions

* `DelimSym`: the four-letter delimiter alphabet `Σ = {1, 2, #, @}`.
* `gammaLang`, `goodBlock`, `goodLang` (`G_k`), `goodLangCompl` (`\overline{G_k}`),
  `delimLang` (`C_k`): the delimiter languages over `Σ`.
* `RevDelimState`, `revDelimDFA`: the complete `(k + 4)`-state DFA recognizing `C_k^R`.

## Main results

* `lem_delimiter_automata` (`lem:delimiter-automata`, `main.tex:559-562`): `C_k^R` is recognized
  by a complete `(k + 4)`-state DFA.
-/

public section

namespace Papers.arxiv_2608_30928

/-- The four-letter alphabet `Σ = {1, 2, #, @}` (`main.tex:531-539`). -/
inductive DelimSym : Type
  | one
  | two
  | hash
  | atSym
  deriving DecidableEq, Repr

/-- Equivalence between `DelimSym` and `Fin 4`. -/
def delimSymEquivFin4 : DelimSym ≃ Fin 4 where
  toFun
    | .one => 0
    | .two => 1
    | .hash => 2
    | .atSym => 3
  invFun
    | ⟨0, _⟩ => .one
    | ⟨1, _⟩ => .two
    | ⟨2, _⟩ => .hash
    | ⟨3, _⟩ => .atSym
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintypeDelimSym : Fintype DelimSym :=
  Fintype.ofEquiv (Fin 4) delimSymEquivFin4.symm

theorem card_delimSym : Fintype.card DelimSym = 4 := by
  rw [Fintype.card_congr delimSymEquivFin4, Fintype.card_fin]

/-- Predicate picking out the binary digits `{1, 2} ⊆ Σ`. -/
def isDigit (a : DelimSym) : Prop :=
  a = .one ∨ a = .two

theorem isDigit_iff {a : DelimSym} : isDigit a ↔ a = .one ∨ a = .two := by rfl

theorem isDigit_one : isDigit .one := Or.inl rfl

theorem isDigit_two : isDigit .two := Or.inr rfl

theorem isDigit_ne_at {a : DelimSym} (h : isDigit a) : a ≠ .atSym := by
  rcases h with rfl | rfl <;> decide

theorem isDigit_ne_hash {a : DelimSym} (h : isDigit a) : a ≠ .hash := by
  rcases h with rfl | rfl <;> decide

/-- Words over `Γ = {1, 2, #}`, i.e. words in `Σ*` containing no `@`. -/
def gammaLang : Language DelimSym :=
  {w | DelimSym.atSym ∉ w}

theorem mem_gammaLang_iff {w : List DelimSym} : w ∈ gammaLang ↔ DelimSym.atSym ∉ w := by rfl

/-- A single good `#`-block `{1, 2}^* 1 {1, 2}^{k-1} #` (`main.tex:533`). -/
def goodBlock (k : ℕ) : Language DelimSym :=
  {w | ∃ u v : List DelimSym,
    (∀ a ∈ u, isDigit a) ∧ (∀ a ∈ v, isDigit a) ∧ v.length = k - 1 ∧
    w = u ++ [.one] ++ v ++ [.hash]}

theorem mem_goodBlock_iff {k : ℕ} {w : List DelimSym} :
    w ∈ goodBlock k ↔ ∃ u v : List DelimSym,
      (∀ a ∈ u, isDigit a) ∧ (∀ a ∈ v, isDigit a) ∧ v.length = k - 1 ∧
      w = u ++ [.one] ++ v ++ [.hash] := by
  rfl

/-- The language `G_k = ({1, 2}^* 1 {1, 2}^{k-1} #)^+` (`main.tex:533`). -/
def goodLang (k : ℕ) : Language DelimSym :=
  {w | ∃ blocks : List (List DelimSym),
    blocks ≠ [] ∧ (∀ b ∈ blocks, b ∈ goodBlock k) ∧ w = blocks.flatten}

theorem mem_goodLang_iff {k : ℕ} {w : List DelimSym} :
    w ∈ goodLang k ↔ ∃ blocks : List (List DelimSym),
      blocks ≠ [] ∧ (∀ b ∈ blocks, b ∈ goodBlock k) ∧ w = blocks.flatten := by
  rfl

/-- The complement `\overline{G_k} = Γ^* \ G_k` (`main.tex:535`). -/
def goodLangCompl (k : ℕ) : Language DelimSym :=
  {w | w ∈ gammaLang ∧ w ∉ goodLang k}

theorem mem_goodLangCompl_iff {k : ℕ} {w : List DelimSym} :
    w ∈ goodLangCompl k ↔ w ∈ gammaLang ∧ w ∉ goodLang k := by
  rfl

/-- The delimiter language `C_k = (@ \overline{G_k})^*` (`main.tex:541`). -/
def delimLang (k : ℕ) : Language DelimSym :=
  {w | ∃ blocks : List (List DelimSym),
    (∀ h ∈ blocks, h ∈ goodLangCompl k) ∧ w = (blocks.map (DelimSym.atSym :: ·)).flatten}

theorem mem_delimLang_iff {k : ℕ} {w : List DelimSym} :
    w ∈ delimLang k ↔ ∃ blocks : List (List DelimSym),
      (∀ h ∈ blocks, h ∈ goodLangCompl k) ∧ w = (blocks.map (DelimSym.atSym :: ·)).flatten := by
  rfl

theorem goodBlock_mem_gammaLang {k : ℕ} {b : List DelimSym} (hb : b ∈ goodBlock k) :
    b ∈ gammaLang := by
  rcases hb with ⟨u, v, hu, hv, _, rfl⟩
  intro hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with ((h | h) | h) | h
  · exact isDigit_ne_at (hu _ h) rfl
  · exact absurd h (by decide)
  · exact isDigit_ne_at (hv _ h) rfl
  · exact absurd h (by decide)

theorem goodLang_mem_gammaLang {k : ℕ} {w : List DelimSym} (hw : w ∈ goodLang k) :
    w ∈ gammaLang := by
  rcases hw with ⟨blocks, _, hblocks, rfl⟩
  intro hmem
  rw [List.mem_flatten] at hmem
  rcases hmem with ⟨b, hb, hat⟩
  exact goodBlock_mem_gammaLang (hblocks b hb) hat

private theorem goodLang_hash_mem {k : ℕ} {w : List DelimSym} (hw : w ∈ goodLang k) :
    DelimSym.hash ∈ w := by
  rcases hw with ⟨blocks, hne, hblocks, rfl⟩
  cases blocks with
  | nil => exact False.elim (hne rfl)
  | cons b bs =>
    rcases hblocks b List.mem_cons_self with ⟨u, v, _, _, _, rfl⟩
    simp

theorem replicate_one_mem_goodLangCompl (k m : ℕ) :
    List.replicate m DelimSym.one ∈ goodLangCompl k := by
  refine ⟨?_, ?_⟩
  · intro hmem
    have := List.eq_of_mem_replicate hmem
    exact absurd this (by decide)
  · intro hgood
    have hhash := goodLang_hash_mem hgood
    have := List.eq_of_mem_replicate hhash
    exact absurd this (by decide)

/-- Unique decomposition of a concatenation of `#`-terminated blocks whose interiors have no `#`.
-/
private theorem hash_blocks_unique :
    ∀ {as bs : List (List DelimSym)},
      (∀ a ∈ as, ∃ u : List DelimSym, DelimSym.hash ∉ u ∧ a = u ++ [.hash]) →
      (∀ b ∈ bs, ∃ v : List DelimSym, DelimSym.hash ∉ v ∧ b = v ++ [.hash]) →
      as.flatten = bs.flatten → as = bs := by
  intro as
  induction as with
  | nil =>
    intro bs _ hbs hflat
    cases bs with
    | nil => rfl
    | cons b bs' =>
      rcases hbs b List.mem_cons_self with ⟨v, _, rfl⟩
      simp at hflat
  | cons a as' ih =>
    intro bs has hbs hflat
    cases bs with
    | nil =>
      rcases has a List.mem_cons_self with ⟨u, _, rfl⟩
      simp at hflat
    | cons b bs' =>
      rcases has a List.mem_cons_self with ⟨u, hu, rfl⟩
      rcases hbs b List.mem_cons_self with ⟨v, hv, rfl⟩
      simp only [List.flatten_cons, List.append_assoc, List.singleton_append] at hflat
      have hlen_eq : u.length = v.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hget := congrArg (fun l ↦ l[u.length]?) hflat
          rw [List.getElem?_append_right (le_refl u.length), Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_append_left hlt,
            List.getElem?_eq_getElem hlt] at hget
          have hmem : DelimSym.hash ∈ v := by
            have heq : v[u.length]'hlt = DelimSym.hash := (Option.some.inj hget).symm
            rw [← heq]
            exact List.getElem_mem hlt
          exact hv hmem
        · have hget := congrArg (fun l ↦ l[v.length]?) hflat
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
            List.getElem?_append_right (le_refl v.length), Nat.sub_self,
            List.getElem?_cons_zero] at hget
          have hmem : DelimSym.hash ∈ u := by
            have heq : u[v.length]'hlt = DelimSym.hash := Option.some.inj hget
            rw [← heq]
            exact List.getElem_mem hlt
          exact hu hmem
      have huv : u = v := by
        have htake := congrArg (List.take u.length) hflat
        rw [List.take_left, hlen_eq, List.take_left] at htake
        exact htake
      subst huv
      have htail : as'.flatten = bs'.flatten := by
        have h1 := List.append_cancel_left hflat
        exact List.cons.inj h1 |>.2
      have hrest := ih (fun x hx ↦ has x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)) htail
      rw [hrest]

theorem flatten_mem_goodLang_iff {k : ℕ} {bs : List (List DelimSym)} (hne : bs ≠ [])
    (hform : ∀ b ∈ bs, ∃ u : List DelimSym, (∀ a ∈ u, isDigit a) ∧ b = u ++ [.hash]) :
    bs.flatten ∈ goodLang k ↔ ∀ b ∈ bs, b ∈ goodBlock k := by
  constructor
  · rintro ⟨as, _, has, hflat⟩
    have heq : as = bs := by
      apply hash_blocks_unique
      · intro a ha
        rcases has a ha with ⟨u, v, hu, hv, _, rfl⟩
        refine ⟨u ++ [.one] ++ v, ?_, rfl⟩
        intro hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (h | h) | h
        · exact isDigit_ne_hash (hu _ h) rfl
        · exact absurd h (by decide)
        · exact isDigit_ne_hash (hv _ h) rfl
      · intro b hb
        rcases hform b hb with ⟨u, hu, rfl⟩
        exact ⟨u, fun hmem ↦ isDigit_ne_hash (hu _ hmem) rfl, rfl⟩
      · exact hflat.symm
    subst heq
    exact has
  · intro hgood
    exact ⟨bs, hne, hgood, rfl⟩

/-- Any `@`-free substring framed by `@` inside a word of `C_k` belongs to `\overline{G_k}`. -/
theorem at_subword_mem_goodLangCompl_of_mem_delimLang {k : ℕ}
    {p z s : List DelimSym} (hz : DelimSym.atSym ∉ z)
    (hmem : p ++ [.atSym] ++ z ++ [.atSym] ++ s ∈ delimLang k) :
    z ∈ goodLangCompl k := by
  rcases hmem with ⟨blocks, hblocks, heq⟩
  induction blocks generalizing p with
  | nil =>
    simp at heq
  | cons h bs ih =>
    simp only [List.map_cons, List.flatten_cons] at heq
    have hnoat_h : DelimSym.atSym ∉ h := (hblocks h List.mem_cons_self).1
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      have htail : z ++ (.atSym :: s) = h ++ (bs.map (DelimSym.atSym :: ·)).flatten := by
        simpa [List.append_assoc] using (List.cons.inj heq).2
      have hlen_eq : z.length = h.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hget := congrArg (fun l ↦ l[z.length]?) htail
          rw [List.getElem?_append_right (le_refl z.length), Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_append_left hlt,
            List.getElem?_eq_getElem hlt] at hget
          have : h[z.length]'hlt = DelimSym.atSym := (Option.some.inj hget).symm
          exact hnoat_h (this ▸ List.getElem_mem hlt)
        · cases bs with
          | nil =>
            simp only [List.map_nil, List.flatten_nil, List.append_nil] at htail
            have hmem_at : DelimSym.atSym ∈ z ++ (.atSym :: s) := by simp
            rw [htail] at hmem_at
            exact hnoat_h hmem_at
          | cons h' bs' =>
            simp only [List.map_cons, List.flatten_cons, List.cons_append] at htail
            have hget := congrArg (fun l ↦ l[h.length]?) htail
            rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
              List.getElem?_append_right (le_refl h.length), Nat.sub_self,
              List.getElem?_cons_zero] at hget
            have : z[h.length]'hlt = DelimSym.atSym := Option.some.inj hget
            exact hz (this ▸ List.getElem_mem hlt)
      have hzh : z = h := by
        have htake := congrArg (List.take z.length) htail
        rw [List.take_left, hlen_eq, List.take_left] at htake
        exact htake
      rw [hzh]
      exact hblocks h List.mem_cons_self
    | cons a p' =>
      simp only [List.cons_append] at heq
      have htail :
          p' ++ [.atSym] ++ z ++ [.atSym] ++ s = h ++ (bs.map (DelimSym.atSym :: ·)).flatten := by
        simpa [List.append_assoc] using (List.cons.inj heq).2
      have hle : h.length ≤ p'.length := by
        by_contra hlt
        push Not at hlt
        have hget := congrArg (fun l ↦ l[p'.length]?) htail
        have hlhs : (p' ++ [.atSym] ++ z ++ [.atSym] ++ s)[p'.length]? = some DelimSym.atSym := by
          rw [List.append_assoc, List.append_assoc, List.append_assoc,
            List.getElem?_append_right (le_refl p'.length), Nat.sub_self]
          simp
        rw [hlhs, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
        have : h[p'.length]'hlt = DelimSym.atSym := (Option.some.inj hget).symm
        exact hnoat_h (this ▸ List.getElem_mem hlt)
      have hpref : h = p'.take h.length := by
        have htake := congrArg (List.take h.length) htail
        rw [List.take_left] at htake
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length hle] at htake
        exact htake.symm
      have hdrop : p'.drop h.length ++ [.atSym] ++ z ++ [.atSym] ++ s =
          (bs.map (DelimSym.atSym :: ·)).flatten := by
        have hsplit : p' = h ++ p'.drop h.length := by
          conv_lhs => rw [← List.take_append_drop h.length p']
          rw [← hpref]
        rw [hsplit] at htail
        simp only [List.append_assoc] at htail ⊢
        exact List.append_cancel_left htail
      exact ih (fun x hx ↦ hblocks x (List.mem_cons_of_mem _ hx)) hdrop

theorem delimLang_nil (k : ℕ) : [] ∈ delimLang k :=
  ⟨[], by simp, rfl⟩

theorem delimLang_cons_at {k : ℕ} {h : List DelimSym} (hh : h ∈ goodLangCompl k) :
    .atSym :: h ∈ delimLang k :=
  ⟨[h], by simpa using hh, by simp⟩

theorem delimLang_append {k : ℕ} {u v : List DelimSym}
    (hu : u ∈ delimLang k) (hv : v ∈ delimLang k) : u ++ v ∈ delimLang k := by
  rcases hu with ⟨bs₁, hbs₁, rfl⟩
  rcases hv with ⟨bs₂, hbs₂, rfl⟩
  refine ⟨bs₁ ++ bs₂, ?_, ?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with h1 | h2
    · exact hbs₁ h h1
    · exact hbs₂ h h2
  · simp [List.map_append, List.flatten_append]

private theorem goodLang_cons_digit {k : ℕ} {a : DelimSym} {w : List DelimSym}
    (ha : isDigit a) (hw : w ∈ goodLang k) : a :: w ∈ goodLang k := by
  rcases hw with ⟨blocks, hne, hblocks, rfl⟩
  cases blocks with
  | nil => exact False.elim (hne rfl)
  | cons b bs =>
    refine ⟨(a :: b) :: bs, List.cons_ne_nil _ _, ?_, by simp⟩
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hmem
    · rcases hblocks b List.mem_cons_self with ⟨u, v, hu, hv, hlen, rfl⟩
      refine ⟨a :: u, v, ?_, hv, hlen, by simp⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hu x hx'
    · exact hblocks b' (List.mem_cons_of_mem _ hmem)

/-! ### Lemma (`lem:delimiter-automata`, `main.tex:559-614`): A `(k + 4)`-state DFA for `C_k^R` -/

/-- State space of the complete `(k + 4)`-state DFA recognizing `C_k^R`. -/
inductive RevDelimState (k : ℕ) : Type
  | init
  | afterHash (j : Fin k)
  | inGood
  | badGamma
  | dead
  deriving DecidableEq

/-- Equivalence between `RevDelimState k` and `Fin k ⊕ Fin 4`. -/
def revDelimStateEquiv (k : ℕ) : RevDelimState k ≃ Fin k ⊕ Fin 4 where
  toFun
    | .afterHash j => Sum.inl j
    | .init => Sum.inr 0
    | .inGood => Sum.inr 1
    | .badGamma => Sum.inr 2
    | .dead => Sum.inr 3
  invFun
    | Sum.inl j => .afterHash j
    | Sum.inr ⟨0, _⟩ => .init
    | Sum.inr ⟨1, _⟩ => .inGood
    | Sum.inr ⟨2, _⟩ => .badGamma
    | Sum.inr ⟨3, _⟩ => .dead
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with j | r
    · rfl
    · fin_cases r <;> rfl

instance instFintypeRevDelimState (k : ℕ) : Fintype (RevDelimState k) :=
  Fintype.ofEquiv (Fin k ⊕ Fin 4) (revDelimStateEquiv k).symm

theorem card_revDelimState (k : ℕ) : Fintype.card (RevDelimState k) = k + 4 := by
  rw [Fintype.card_congr (revDelimStateEquiv k), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

/-- Complete `(k + 4)`-state DFA recognizing `C_k^R` (`lem:delimiter-automata`,
`fig:reversed-delimiter-dfa`, `main.tex:559-613`). -/
def revDelimDFA (k : ℕ) (hk : 1 ≤ k) : DFA DelimSym (RevDelimState k) where
  step s a :=
    match s, a with
    | .dead, _ => .dead
    | .init, .hash => .afterHash ⟨0, hk⟩
    | .init, .one => .badGamma
    | .init, .two => .badGamma
    | .init, .atSym => .init
    | .afterHash j, .one =>
      if h : j.val + 1 < k then .afterHash ⟨j.val + 1, h⟩ else .inGood
    | .afterHash j, .two =>
      if h : j.val + 1 < k then .afterHash ⟨j.val + 1, h⟩ else .badGamma
    | .afterHash _, .hash => .badGamma
    | .afterHash _, .atSym => .init
    | .inGood, .one => .inGood
    | .inGood, .two => .inGood
    | .inGood, .hash => .afterHash ⟨0, hk⟩
    | .inGood, .atSym => .dead
    | .badGamma, .one => .badGamma
    | .badGamma, .two => .badGamma
    | .badGamma, .hash => .badGamma
    | .badGamma, .atSym => .init
  start := .init
  accept := {.init}

private theorem revDelimDFA_evalFrom_dead (k : ℕ) (hk : 1 ≤ k) (u : List DelimSym) :
    (revDelimDFA k hk).evalFrom .dead u = .dead := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [DFA.evalFrom_cons]
    exact ih

private theorem revDelimDFA_evalFrom_afterHash_digits (k : ℕ) (hk : 1 ≤ k)
    (v : List DelimSym) (hv : ∀ a ∈ v, isDigit a) (j : Fin k)
    (hj : j.val + v.length < k) :
    (revDelimDFA k hk).evalFrom (.afterHash j) v =
      .afterHash ⟨j.val + v.length, hj⟩ := by
  induction v generalizing j with
  | nil =>
    simp
  | cons a v ih =>
    rw [DFA.evalFrom_cons]
    have hlt : j.val + 1 < k := by simp at hj; omega
    have ha := hv a List.mem_cons_self
    have hstep : (revDelimDFA k hk).step (.afterHash j) a = .afterHash ⟨j.val + 1, hlt⟩ := by
      rcases ha with rfl | rfl <;> simp [revDelimDFA, hlt]
    rw [hstep, ih (fun x hx ↦ hv x (List.mem_cons_of_mem _ hx)) ⟨j.val + 1, hlt⟩
      (by dsimp; simp at hj; omega)]
    congr 1
    apply Fin.ext
    simp
    omega

private theorem revDelimDFA_evalFrom_inGood_digits (k : ℕ) (hk : 1 ≤ k)
    (u : List DelimSym) (hu : ∀ a ∈ u, isDigit a) :
    (revDelimDFA k hk).evalFrom .inGood u = .inGood := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [DFA.evalFrom_cons]
    have hstep : (revDelimDFA k hk).step .inGood a = .inGood := by
      rcases hu a List.mem_cons_self with rfl | rfl <;> rfl
    rw [hstep]
    exact ih (fun x hx ↦ hu x (List.mem_cons_of_mem _ hx))

private theorem revDelimDFA_evalFrom_goodBlock_rev (k : ℕ) (hk : 1 ≤ k)
    {b : List DelimSym} (hb : b ∈ goodBlock k) {s : RevDelimState k}
    (hs : s = .init ∨ s = .inGood) :
    (revDelimDFA k hk).evalFrom s b.reverse = .inGood := by
  rcases hb with ⟨u, v, hu, hv, hlen, rfl⟩
  have hrev : (u ++ [DelimSym.one] ++ v ++ [DelimSym.hash]).reverse =
      DelimSym.hash :: (v.reverse ++ [DelimSym.one] ++ u.reverse) := by
    simp [List.reverse_append, List.append_assoc]
  rw [hrev, DFA.evalFrom_cons]
  have hhash : (revDelimDFA k hk).step s .hash = .afterHash ⟨0, hk⟩ := by
    rcases hs with rfl | rfl <;> rfl
  rw [hhash, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  have hv_rev : ∀ a ∈ v.reverse, isDigit a := fun a ha ↦ hv a (List.mem_reverse.mp ha)
  have hu_rev : ∀ a ∈ u.reverse, isDigit a := fun a ha ↦ hu a (List.mem_reverse.mp ha)
  have hv_len : 0 + v.reverse.length < k := by rw [List.length_reverse, hlen]; omega
  rw [revDelimDFA_evalFrom_afterHash_digits k hk v.reverse hv_rev ⟨0, hk⟩ hv_len]
  rw [DFA.evalFrom_singleton]
  have hone :
      (revDelimDFA k hk).step (.afterHash ⟨0 + v.reverse.length, hv_len⟩) .one = .inGood := by
    simp only [revDelimDFA, List.length_reverse, zero_add]
    split_ifs with hlt
    · omega
    · rfl
  rw [hone]
  exact revDelimDFA_evalFrom_inGood_digits k hk u.reverse hu_rev

private theorem revDelimDFA_evalFrom_goodLang_rev (k : ℕ) (hk : 1 ≤ k)
    {w : List DelimSym} (hw : w ∈ goodLang k) :
    (revDelimDFA k hk).evalFrom .init w.reverse = .inGood := by
  rcases hw with ⟨blocks, hne, hblocks, rfl⟩
  have haux : ∀ bs : List (List DelimSym), bs ≠ [] → (∀ b ∈ bs, b ∈ goodBlock k) →
      ∀ s : RevDelimState k, (s = .init ∨ s = .inGood) →
      (revDelimDFA k hk).evalFrom s bs.flatten.reverse = .inGood := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => intro h; exact False.elim (h rfl)
    | append_singleton bs b ih =>
      intro _ hbs s hs
      rw [List.flatten_append, List.flatten_singleton, List.reverse_append, DFA.evalFrom_of_append]
      have hb : b ∈ goodBlock k := hbs b (by simp)
      rw [revDelimDFA_evalFrom_goodBlock_rev k hk hb hs]
      cases bs with
      | nil => simp
      | cons b' bs' =>
        exact ih (List.cons_ne_nil _ _) (fun x hx ↦ hbs x (List.mem_append_left [b] hx))
          .inGood (Or.inr rfl)
  exact haux blocks hne hblocks .init (Or.inl rfl)

private theorem revDelimDFA_gamma_invariant (k : ℕ) (hk : 1 ≤ k) (u : List DelimSym)
    (hu : u ∈ gammaLang) :
    (revDelimDFA k hk).evalFrom .init u ≠ .dead ∧
    ((revDelimDFA k hk).evalFrom .init u = .init → u = []) ∧
    ((revDelimDFA k hk).evalFrom .init u = .inGood → u.reverse ∈ goodLang k) ∧
    (∀ j : Fin k, (revDelimDFA k hk).evalFrom .init u = .afterHash j →
      ∃ p v : List DelimSym, (p = [] ∨ p.reverse ∈ goodLang k) ∧
        (∀ a ∈ v, isDigit a) ∧ v.length = j.val ∧ u = p ++ [.hash] ++ v) := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun _ ↦ rfl, by simp, fun j hj ↦ by simp at hj⟩
  | append_singleton u a ih =>
    have hu_gamma : u ∈ gammaLang := fun h ↦ hu (by simp [h])
    have ha_ne_at : a ≠ .atSym := fun h ↦ hu (by simp [h])
    obtain ⟨hndead, hinit, hgood, hafter⟩ := ih hu_gamma
    rw [DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    cases hs : (revDelimDFA k hk).evalFrom .init u with
    | dead => exact False.elim (hndead hs)
    | badGamma =>
      cases a with
      | atSym => exact False.elim (ha_ne_at rfl)
      | one => exact ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA],
          fun j h ↦ by simp [revDelimDFA] at h⟩
      | two => exact ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA],
          fun j h ↦ by simp [revDelimDFA] at h⟩
      | hash => exact ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA],
          fun j h ↦ by simp [revDelimDFA] at h⟩
    | init =>
      have hu_nil : u = [] := hinit hs
      subst hu_nil
      cases a with
      | atSym => exact False.elim (ha_ne_at rfl)
      | one => exact ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA],
          fun j h ↦ by simp [revDelimDFA] at h⟩
      | two => exact ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA],
          fun j h ↦ by simp [revDelimDFA] at h⟩
      | hash =>
        refine ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA], ?_⟩
        intro j hj
        have hj0 : j = ⟨0, hk⟩ := by
          dsimp only [revDelimDFA] at hj
          exact RevDelimState.afterHash.inj hj.symm
        subst hj0
        exact ⟨[], [], Or.inl rfl, by simp, rfl, rfl⟩
    | inGood =>
      have hug : u.reverse ∈ goodLang k := hgood hs
      cases a with
      | atSym => exact False.elim (ha_ne_at rfl)
      | one =>
        refine ⟨by simp [revDelimDFA], by simp [revDelimDFA], ?_,
          fun j h ↦ by simp [revDelimDFA] at h⟩
        intro _
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact goodLang_cons_digit (Or.inl rfl) hug
      | two =>
        refine ⟨by simp [revDelimDFA], by simp [revDelimDFA], ?_,
          fun j h ↦ by simp [revDelimDFA] at h⟩
        intro _
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact goodLang_cons_digit (Or.inr rfl) hug
      | hash =>
        refine ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA], ?_⟩
        intro j hj
        have hj0 : j = ⟨0, hk⟩ := by
          dsimp only [revDelimDFA] at hj
          exact RevDelimState.afterHash.inj hj.symm
        subst hj0
        exact ⟨u, [], Or.inr hug, by simp, rfl, by simp⟩
    | afterHash j =>
      obtain ⟨p, v, hp, hv, hvlen, rfl⟩ := hafter j hs
      cases a with
      | atSym => exact False.elim (ha_ne_at rfl)
      | hash => exact ⟨by simp [revDelimDFA], by simp [revDelimDFA], by simp [revDelimDFA],
          fun j' h ↦ by simp [revDelimDFA] at h⟩
      | one =>
        by_cases hlt : j.val + 1 < k
        · refine ⟨by simp [revDelimDFA, hlt], by simp [revDelimDFA, hlt],
            by simp [revDelimDFA, hlt], ?_⟩
          intro j' hj'
          dsimp only [revDelimDFA] at hj'
          simp only [hlt, ↓reduceDIte] at hj'
          have heq := RevDelimState.afterHash.inj hj'
          refine ⟨p, v ++ [.one], hp, ?_, by simp [hvlen, ← heq], by simp [List.append_assoc]⟩
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hv x h1
          · rw [List.mem_singleton.mp h2]; exact Or.inl rfl
        · refine ⟨by simp [revDelimDFA, hlt], by simp [revDelimDFA, hlt], ?_,
            fun j' h ↦ by simp [revDelimDFA, hlt] at h⟩
          intro _
          have hj_eq : j.val = k - 1 := by omega
          have hblk : ([DelimSym.one] ++ v.reverse ++ [DelimSym.hash]) ∈ goodBlock k := by
            refine ⟨[], v.reverse, by simp, fun x hx ↦ hv x (List.mem_reverse.mp hx), ?_, by simp⟩
            rw [List.length_reverse, hvlen, hj_eq]
          have hrev_eq : (p ++ [DelimSym.hash] ++ v ++ [DelimSym.one]).reverse =
              ([DelimSym.one] ++ v.reverse ++ [DelimSym.hash]) ++ p.reverse := by
            simp [List.reverse_append, List.append_assoc]
          rw [hrev_eq]
          rcases hp with rfl | hpg
          · refine ⟨[[DelimSym.one] ++ v.reverse ++ [DelimSym.hash]], List.cons_ne_nil _ _, ?_,
              by simp⟩
            intro b hb
            rw [List.mem_singleton.mp hb]
            exact hblk
          · rcases hpg with ⟨bs, _, hbs, hflat⟩
            refine ⟨([DelimSym.one] ++ v.reverse ++ [DelimSym.hash]) :: bs, List.cons_ne_nil _ _,
              ?_, by simp [hflat]⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hmem
            · exact hblk
            · exact hbs b hmem
      | two =>
        by_cases hlt : j.val + 1 < k
        · refine ⟨by simp [revDelimDFA, hlt], by simp [revDelimDFA, hlt],
            by simp [revDelimDFA, hlt], ?_⟩
          intro j' hj'
          dsimp only [revDelimDFA] at hj'
          simp only [hlt, ↓reduceDIte] at hj'
          have heq := RevDelimState.afterHash.inj hj'
          refine ⟨p, v ++ [.two], hp, ?_, by simp [hvlen, ← heq], by simp [List.append_assoc]⟩
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hv x h1
          · rw [List.mem_singleton.mp h2]; exact Or.inr rfl
        · exact ⟨by simp [revDelimDFA, hlt], by simp [revDelimDFA, hlt],
            by simp [revDelimDFA, hlt], fun j' h ↦ by simp [revDelimDFA, hlt] at h⟩

private theorem revDelimDFA_gamma_inGood_iff (k : ℕ) (hk : 1 ≤ k) {u : List DelimSym}
    (hu : u ∈ gammaLang) :
    (revDelimDFA k hk).evalFrom .init u = .inGood ↔ u.reverse ∈ goodLang k :=
  ⟨(revDelimDFA_gamma_invariant k hk u hu).2.2.1,
    fun h ↦ by simpa using revDelimDFA_evalFrom_goodLang_rev k hk h⟩

private theorem revDelimDFA_accepts_eq (k : ℕ) (hk : 1 ≤ k) :
    (revDelimDFA k hk).accepts = (delimLang k).reverse := by
  ext w
  change (revDelimDFA k hk).evalFrom .init w = .init ↔ w.reverse ∈ delimLang k
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hat : DelimSym.atSym ∈ w
    · have hsplit : ∃ u r : List DelimSym, DelimSym.atSym ∉ u ∧ w = u ++ [.atSym] ++ r := by
        clear ih hn
        induction w with
        | nil => simp at hat
        | cons a ws ihw =>
          by_cases ha : a = .atSym
          · subst ha
            exact ⟨[], ws, by simp, rfl⟩
          · have hws : DelimSym.atSym ∈ ws := by
              rcases List.mem_cons.mp hat with rfl | h
              · exact False.elim (ha rfl)
              · exact h
            obtain ⟨u, r, hu, rfl⟩ := ihw hws
            refine ⟨a :: u, r, ?_, rfl⟩
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | h'
            · exact ha rfl
            · exact hu h'
      rcases hsplit with ⟨u, r, hu_noat, rfl⟩
      have hu_gamma : u ∈ gammaLang := hu_noat
      have hndead := (revDelimDFA_gamma_invariant k hk u hu_gamma).1
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
      by_cases hug : u.reverse ∈ goodLang k
      · have hst : (revDelimDFA k hk).evalFrom .init u = .inGood :=
          (revDelimDFA_gamma_inGood_iff k hk hu_gamma).mpr hug
        rw [hst]
        have hstep_at : (revDelimDFA k hk).step .inGood .atSym = .dead := rfl
        rw [hstep_at, revDelimDFA_evalFrom_dead]
        constructor
        · intro h; exact False.elim (by cases h)
        · intro hmem
          exfalso
          have hmem' : (r.reverse ++ [DelimSym.atSym] ++ u.reverse) ++ [DelimSym.atSym] ++ [] ∈
              delimLang k := by
            have heq : (u ++ [DelimSym.atSym] ++ r).reverse =
                r.reverse ++ [DelimSym.atSym] ++ u.reverse := by
              simp [List.reverse_append, List.append_assoc]
            rw [heq] at hmem
            have hEmptyAt : [DelimSym.atSym] ∈ delimLang k :=
              delimLang_cons_at (replicate_one_mem_goodLangCompl k 0)
            simpa [List.append_assoc] using delimLang_append hmem hEmptyAt
          have hu_rev_noat : DelimSym.atSym ∉ u.reverse := by simpa using hu_noat
          have hcompl := at_subword_mem_goodLangCompl_of_mem_delimLang hu_rev_noat
            (by simpa [List.append_assoc] using hmem')
          exact hcompl.2 hug
      · have hst_ne : (revDelimDFA k hk).evalFrom .init u ≠ .inGood := fun h ↦
          hug ((revDelimDFA_gamma_inGood_iff k hk hu_gamma).mp h)
        have hstep_at :
            (revDelimDFA k hk).step ((revDelimDFA k hk).evalFrom .init u) .atSym = .init := by
          cases h : (revDelimDFA k hk).evalFrom .init u with
          | init => rfl
          | afterHash j => rfl
          | badGamma => rfl
          | inGood => exact False.elim (hst_ne h)
          | dead => exact False.elim (hndead h)
        rw [hstep_at]
        have hr_lt : r.length < n := by
          rw [← hn]
          simp
          omega
        rw [ih r.length hr_lt r rfl]
        have hrev_eq : (u ++ [DelimSym.atSym] ++ r).reverse =
            r.reverse ++ [DelimSym.atSym] ++ u.reverse := by
          simp [List.reverse_append, List.append_assoc]
        rw [hrev_eq]
        constructor
        · intro hr_mem
          have hu_block : [DelimSym.atSym] ++ u.reverse ∈ delimLang k :=
            delimLang_cons_at ⟨show DelimSym.atSym ∉ u.reverse from by simpa using hu_noat, hug⟩
          simpa [List.append_assoc] using delimLang_append hr_mem hu_block
        · intro hmem
          rcases hmem with ⟨blocks, hblocks, heq⟩
          cases blocks using List.reverseRecOn with
          | nil => simp at heq
          | append_singleton bs h =>
            simp only [List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton] at heq
            have hh_noat : DelimSym.atSym ∉ h := (hblocks h (by simp)).1
            have hrev_heq := congrArg List.reverse heq
            simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
              List.append_assoc, List.singleton_append] at hrev_heq
            have hlen_eq : u.length = h.length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have hget := congrArg (fun l ↦ l[u.length]?) hrev_heq
                rw [List.getElem?_append_right (le_refl u.length), Nat.sub_self,
                  List.getElem?_cons_zero, List.getElem?_append_left (by simpa using hlt),
                  List.getElem?_eq_getElem (by simpa using hlt)] at hget
                have : h.reverse[u.length]'(by simpa using hlt) = DelimSym.atSym :=
                  (Option.some.inj hget).symm
                have hmem_at : DelimSym.atSym ∈ h.reverse :=
                  this ▸ List.getElem_mem (by simpa using hlt)
                exact hh_noat (List.mem_reverse.mp hmem_at)
              · have hget := congrArg (fun l ↦ l[h.length]?) hrev_heq
                rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
                  List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self,
                  List.getElem?_cons_zero] at hget
                have : u[h.length]'hlt = DelimSym.atSym := Option.some.inj hget
                exact hu_noat (this ▸ List.getElem_mem hlt)
            have huh : u = h.reverse := by
              have htake := congrArg (List.take u.length) hrev_heq
              have hlen_rev : h.reverse.length = u.length := by
                rw [List.length_reverse, hlen_eq]
              rw [List.take_left, ← hlen_rev, List.take_left] at htake
              exact htake
            have htail : r = (bs.map (DelimSym.atSym :: ·)).flatten.reverse := by
              rw [huh] at hrev_heq
              have h1 := List.append_cancel_left hrev_heq
              exact (List.cons.inj h1).2
            refine ⟨bs, fun x hx ↦ hblocks x (by simp [hx]), ?_⟩
            rw [htail, List.reverse_reverse]
    · have hw_gamma : w ∈ gammaLang := hat
      constructor
      · intro hinit
        have hwnil := (revDelimDFA_gamma_invariant k hk w hw_gamma).2.1 hinit
        subst hwnil
        exact delimLang_nil k
      · intro hmem
        rcases hmem with ⟨blocks, _, heq⟩
        cases blocks with
        | nil =>
          have hwnil : w = [] := List.reverse_eq_nil_iff.mp heq
          subst hwnil
          rfl
        | cons h bs =>
          exfalso
          apply hat
          have hmem_at : DelimSym.atSym ∈ w.reverse := by
            rw [heq]
            simp
          exact List.mem_reverse.mp hmem_at

/-- **Lemma** (`lem:delimiter-automata`, `main.tex:559-562`): for `k ≥ 1`, the language `C_k^R`
is recognized by a complete DFA with `k + 4` (hence `O(k)`) states. -/
theorem lem_delimiter_automata (k : ℕ) (hk : 1 ≤ k) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA DelimSym σ),
      Fintype.card σ = k + 4 ∧ M.accepts = (delimLang k).reverse :=
  ⟨RevDelimState k, inferInstance, revDelimDFA k hk, card_revDelimState k,
    revDelimDFA_accepts_eq k hk⟩

end Papers.arxiv_2608_30928

end
