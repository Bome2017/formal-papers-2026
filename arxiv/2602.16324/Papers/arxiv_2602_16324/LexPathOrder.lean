module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Michael Rawson, Stephan
   Schulz, "Case Study: Saturations as Explicit Models in Equational Theories",
   arXiv:2602.16324, https://arxiv.org/abs/2602.16324. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16324.ExplicitModel

import Cslib.Foundations.Relation.Confluence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lexicographic Path Ordering (LPO) and the Commutative Example

This module formalizes the Lexicographic Path Ordering (LPO) on ground terms over any algebraic
first-order signature with a well-founded total symbol precedence, proves that it forms a
decidable, total, well-founded, context-compatible `GroundTermOrdering`, and verifies the
commutative binary function example from Section 3 (`main.tex:250-261`) of Mikoláš Janota,
Michael Rawson, and Stephan Schulz, *Case Study: Saturations as Explicit Models in Equational
Theories* (`arXiv:2602.16324`).

## Main definitions

- `SymbolPrecedence`: a strict, total, well-founded precedence on function symbols
  `Σ n, L.Functions n`.
- `FinLex`: strict lexicographic extension of a relation to `Fin n → α`.
- `LpoGt`: the Lexicographic Path Ordering `s ≻_LPO t` on ground terms `GroundTerm L`.
- `lpoOrdering`: packaging `LpoGt` as a `GroundTermOrdering L`.
- `commLang`, `commPrec`, `commEqSet`: the signature `{f, a, b}`, precedence `f ≻ b ≻ a`, and
  commutativity equation `f(x, y) ≈ f(y, x)` from Example (`main.tex:250-261`).

## Main results

- `wellFounded_lpoLt`: well-foundedness of LPO (via Buchholz / Baader–Nipkow accessibility
  induction).
- `lpoGt_trans`, `lpoGt_total`, `lpoGt_contextCompat`: strict total reduction-ordering properties.
- `instDecidableRelLpoGt`: decidability of `LpoGt` when function equality and precedence are
  decidable.
- `commRewrite_convergent`: ground convergence of ordered rewriting for `f(x, y) ≈ f(y, x)` under
  LPO with `f ≻ b ≻ a`.
- `comm_example_normalise_chain`: exact step-by-step verification of
  `⟦f(f(b, a), a)⟧ = ⟦f(f(a, b), a)⟧ = ⟦f(a, f(a, b))⟧ = f(a, f(a, b))` (`main.tex:255-260`).
-/

public section

namespace Papers.arxiv_2602_16324

open FirstOrder FirstOrder.Language

universe u v

/-! ### Ground term size and lexicographic extension on `Fin n → α` -/

/-- Size (number of function nodes) of a ground term. -/
@[expose] public def groundTermSize {L : Language.{u, v}} : GroundTerm L → ℕ
  | .var e => Empty.elim e
  | .func _ ts => 1 + ∑ i, groundTermSize (ts i)

/-- Constructor equation lemma for `groundTermSize` on a function application. -/
@[simp]
theorem groundTermSize_func {L : Language.{u, v}} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term Empty) :
    groundTermSize (Term.func f ts) = 1 + ∑ i, groundTermSize (ts i) :=
  rfl

theorem groundTermSize_pos {L : Language.{u, v}} (t : GroundTerm L) :
    0 < groundTermSize t := by
  cases t with
  | var e => exact Empty.elim e
  | func f ts =>
    simp only [groundTermSize]
    omega

theorem groundTermSize_arg_lt {L : Language.{u, v}} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → GroundTerm L) (i : Fin n) :
    groundTermSize (ts i) < groundTermSize (Term.func f ts) := by
  simp only [groundTermSize]
  have hle : groundTermSize (ts i) ≤ ∑ j : Fin n, groundTermSize (ts j) :=
    Finset.single_le_sum (f := fun j ↦ groundTermSize (ts j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Strict lexicographic extension of `r` to `Fin n → α`: `xs <ₗₑₓ ys` iff at some index `k`,
`xs i = ys i` for all `i < k` and `r (xs k) (ys k)`. -/
@[expose] public def FinLex {α : Type*} (r : α → α → Prop) {n : ℕ} (xs ys : Fin n → α) : Prop :=
  ∃ k : Fin n, (∀ i : Fin n, i < k → xs i = ys i) ∧ r (xs k) (ys k)

/-- If `r` is well-founded, then its lexicographic extension `FinLex r` on `Fin n → α` is
well-founded. -/
theorem wellFounded_finLex {α : Type*} {r : α → α → Prop} (hr : WellFounded r) :
    ∀ n : ℕ, WellFounded (FinLex r (n := n))
  | 0 =>
    WellFounded.intro fun xs ↦
      Acc.intro xs fun _ ⟨k, _, _⟩ ↦ Fin.elim0 k
  | n + 1 => by
    have ih := wellFounded_finLex hr n
    refine WellFounded.intro fun xs ↦ ?_
    -- Split `xs : Fin (n + 1) → α` into `(xs 0, xs ∘ Fin.succ)` and induct via `Prod.Lex`.
    have hprod : WellFounded (Prod.Lex r (FinLex r (n := n))) :=
      WellFounded.prod_lex hr ih
    have hacc : ∀ (p : α × (Fin n → α)),
        ∀ (ys : Fin (n + 1) → α), ys 0 = p.1 → (fun i ↦ ys i.succ) = p.2 →
          Acc (FinLex r (n := n + 1)) ys := by
      intro p
      induction p using hprod.induction with
      | h p ihp =>
        rcases p with ⟨p1, p2⟩
        intro ys h0 htail
        simp only at h0 htail
        refine Acc.intro ys fun zs hzs ↦ ?_
        rcases hzs with ⟨k, hpre, hk⟩
        cases k using Fin.cases with
        | zero =>
          refine ihp (zs 0, fun i ↦ zs i.succ) ?_ zs rfl rfl
          rw [← h0]
          exact Prod.Lex.left _ _ hk
        | succ k' =>
          have hz0 : zs 0 = p1 := by
            rw [← h0]
            exact hpre 0 (Fin.succ_pos k')
          have hlex_tail : FinLex r (fun i ↦ zs i.succ) p2 := by
            rw [← htail]
            refine ⟨k', fun i hi ↦ ?_, hk⟩
            exact hpre i.succ (Fin.succ_lt_succ_iff.mpr hi)
          refine ihp (zs 0, fun i ↦ zs i.succ) ?_ zs rfl rfl
          rw [hz0]
          exact Prod.Lex.right _ hlex_tail
    exact hacc (xs 0, fun i ↦ xs i.succ) xs rfl rfl

/-- Updating a single coordinate `i` to a strictly `r`-smaller value strictly decreases `FinLex`. -/
theorem finLex_update_of_rel {α : Type*} {r : α → α → Prop} {n : ℕ}
    (xs : Fin n → α) (i : Fin n) {u : α} (h : r u (xs i)) :
    FinLex r (Function.update xs i u) xs := by
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · exact Function.update_of_ne (ne_of_lt hj) u xs
  · simpa using h

/-- Transitivity of `FinLex r` when `r` is transitive. -/
theorem finLex_trans {α : Type*} {r : α → α → Prop}
    (htrans : ∀ {a b c}, r a b → r b c → r a c) {n : ℕ} {xs ys zs : Fin n → α}
    (h₁ : FinLex r xs ys) (h₂ : FinLex r ys zs) :
    FinLex r xs zs := by
  rcases h₁ with ⟨k₁, heq₁, hr₁⟩
  rcases h₂ with ⟨k₂, heq₂, hr₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i (hi.trans hlt)), ?_⟩
    rw [← heq₂ k₁ hlt]
    exact hr₁
  · refine ⟨k₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i hi), htrans hr₁ hr₂⟩
  · refine ⟨k₂, fun i hi ↦ (heq₁ i (hi.trans hgt)).trans (heq₂ i hi), ?_⟩
    rw [heq₁ k₂ hgt]
    exact hr₂

/-! ### Symbol precedence and Lexicographic Path Ordering (LPO) -/

/-- A strict, total, well-founded precedence `prec` on the function symbols `Σ n, L.Functions n`
of a signature `L`. -/
public structure SymbolPrecedence (L : Language.{u, v}) where
  /-- Strict precedence `g ≺ f` between arity-tagged function symbols. -/
  lt : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop
  /-- Irreflexivity of symbol precedence. -/
  irrefl : ∀ s, ¬ lt s s
  /-- Transitivity of symbol precedence. -/
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- Totality of symbol precedence on distinct symbols. -/
  total : ∀ {a b}, a ≠ b → lt a b ∨ lt b a
  /-- Well-foundedness of symbol precedence. -/
  wf : WellFounded lt

/-- The Lexicographic Path Ordering `s ≻_LPO t` on ground terms (`main.tex:251`), parameterized by
a symbol precedence `prec` (where `prec g f` means `f ≻ g`). -/
public inductive LpoGt {L : Language.{u, v}}
    (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop) :
    GroundTerm L → GroundTerm L → Prop where
  | subterm_eq {m : ℕ} {f : L.Functions m} {ss : Fin m → GroundTerm L} {t : GroundTerm L}
      (i : Fin m) (heq : ss i = t) :
      LpoGt prec (Term.func f ss) t
  | subterm_gt {m : ℕ} {f : L.Functions m} {ss : Fin m → GroundTerm L} {t : GroundTerm L}
      (i : Fin m) (hgt : LpoGt prec (ss i) t) :
      LpoGt prec (Term.func f ss) t
  | prec_gt {m n : ℕ} {f : L.Functions m} {ss : Fin m → GroundTerm L}
      {g : L.Functions n} {ts : Fin n → GroundTerm L}
      (hprec : prec ⟨n, g⟩ ⟨m, f⟩)
      (hargs : ∀ j : Fin n, LpoGt prec (Term.func f ss) (ts j)) :
      LpoGt prec (Term.func f ss) (Term.func g ts)
  | lex_gt {n : ℕ} {f : L.Functions n} {ss ts : Fin n → GroundTerm L}
      (k : Fin n) (hpre : ∀ i : Fin n, i < k → ss i = ts i)
      (hk : LpoGt prec (ss k) (ts k))
      (hargs : ∀ j : Fin n, LpoGt prec (Term.func f ss) (ts j)) :
      LpoGt prec (Term.func f ss) (Term.func f ts)

/-- Strict subterm property of LPO: every immediate argument is strictly smaller than the term. -/
theorem lpoGt_subterm {L : Language.{u, v}}
    {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    {m : ℕ} (f : L.Functions m) (ss : Fin m → GroundTerm L) (i : Fin m) :
    LpoGt prec (Term.func f ss) (ss i) :=
  .subterm_eq i rfl

/-- Context-compatibility (monotonicity) of LPO: replacing one argument by an LPO-smaller term
strictly decreases the whole term in LPO. -/
theorem lpoGt_contextCompat {L : Language.{u, v}}
    (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop) :
    ContextClosed (fun a b ↦ LpoGt prec b a) := by
  intro n f args i u v huv
  refine LpoGt.lex_gt i (fun j hj ↦ ?_) (by simpa using huv) fun j ↦ ?_
  · rw [Function.update_of_ne (ne_of_lt hj), Function.update_of_ne (ne_of_lt hj)]
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact LpoGt.subterm_gt j (by simpa using huv)
    · rw [Function.update_of_ne hj]
      exact LpoGt.subterm_eq j (Function.update_of_ne hj _ _)

/-- Well-foundedness of `LpoLt` (Buchholz / Baader–Nipkow accessibility induction) for any
well-founded symbol precedence `prec`. -/
theorem wellFounded_lpoLt {L : Language.{u, v}}
    {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (hwf : WellFounded prec) :
    WellFounded (fun a b : GroundTerm L ↦ LpoGt prec b a) := by
  let lpoLt : GroundTerm L → GroundTerm L → Prop := fun a b ↦ LpoGt prec b a
  -- Key lemma: if all arguments of `func f ss` are accessible, then `func f ss` is accessible.
  have acc_func : ∀ (sym : Σ n, L.Functions n) (ss : Fin sym.1 → GroundTerm L),
      (∀ i, Acc lpoLt (ss i)) → Acc lpoLt (Term.func sym.2 ss) := by
    intro sym
    induction sym using hwf.induction with
    | h sym ih_sym =>
      rcases sym with ⟨m, f⟩
      -- Restrict arguments to the accessible subtype, on which `FinLex` is well-founded.
      let AccTerm := { t : GroundTerm L // Acc lpoLt t }
      let rAcc : AccTerm → AccTerm → Prop := fun a b ↦ lpoLt a.val b.val
      have hwfAcc : WellFounded rAcc := by
        refine WellFounded.intro fun ⟨t, ht⟩ ↦ ?_
        have hgo : ∀ (x : GroundTerm L) (hx : Acc lpoLt x), Acc rAcc ⟨x, hx⟩ := by
          intro x hx
          induction hx with
          | intro x hacc ih =>
            refine Acc.intro (⟨x, Acc.intro x hacc⟩ : AccTerm) ?_
            rintro ⟨y, _⟩ hxy
            exact ih y hxy
        exact hgo t ht
      have hwfLex : WellFounded (FinLex rAcc (n := m)) := wellFounded_finLex hwfAcc m
      have hmain : ∀ (ssAcc : Fin m → AccTerm),
          Acc lpoLt (Term.func f (fun i ↦ (ssAcc i).val)) := by
        intro ssAcc
        induction ssAcc using hwfLex.induction with
        | h ssAcc ih_lex =>
          refine Acc.intro _ fun s hs ↦ ?_
          -- Structural induction on the smaller term `s`.
          induction s with
          | var e => exact Empty.elim e
          | func g ts ih_s =>
            cases hs with
            | subterm_eq i heq =>
              rw [← heq]
              exact (ssAcc i).property
            | subterm_gt i hgt =>
              exact Acc.inv (ssAcc i).property hgt
            | prec_gt hprec hargs =>
              exact ih_sym ⟨_, g⟩ hprec ts (fun j ↦ ih_s j (hargs j))
            | @lex_gt _ _ _ ts' k hpre hk hargs =>
              let tsAcc : Fin m → AccTerm := fun j ↦ ⟨ts' j, ih_s j (hargs j)⟩
              have hlex' : FinLex rAcc tsAcc ssAcc :=
                ⟨k, fun i hi ↦ Subtype.ext (hpre i hi).symm, hk⟩
              exact ih_lex tsAcc hlex'
      intro ss hss
      exact hmain (fun i ↦ ⟨ss i, hss i⟩)
  refine WellFounded.intro fun t ↦ ?_
  induction t with
  | var e => exact Empty.elim e
  | func f ss ih => exact acc_func ⟨_, f⟩ ss ih

/-- Irreflexivity of LPO (immediate from well-foundedness). -/
theorem lpoGt_irrefl {L : Language.{u, v}}
    {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (hwf : WellFounded prec) (t : GroundTerm L) :
    ¬ LpoGt prec t t :=
  (wellFounded_lpoLt hwf).irrefl.irrefl t

/-- Transitivity of LPO for any transitive symbol precedence `prec`. -/
theorem lpoGt_trans {L : Language.{u, v}}
    {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (htrans : ∀ {a b c}, prec a b → prec b c → prec a c) :
    ∀ {s t u : GroundTerm L}, LpoGt prec s t → LpoGt prec t u → LpoGt prec s u := by
  have aux : ∀ N : ℕ, ∀ s t u : GroundTerm L,
      groundTermSize s + groundTermSize t + groundTermSize u ≤ N →
      LpoGt prec s t → LpoGt prec t u → LpoGt prec s u := by
    intro N
    induction N with
    | zero =>
      intro s _ _ hN _ _
      have := groundTermSize_pos s
      omega
    | succ N ih =>
      intro s t u hN hst htu
      cases hst with
      | @subterm_eq m f ss _ i heq =>
        rw [← heq] at htu
        exact .subterm_gt i htu
      | @subterm_gt m f ss _ i hgt =>
        have hlt : groundTermSize (ss i) < groundTermSize (Term.func f ss) :=
          groundTermSize_arg_lt f ss i
        exact .subterm_gt i (ih (ss i) t u (by omega) hgt htu)
      | @prec_gt m n f ss g ts hprec₁ hargs₁ =>
        cases htu with
        | subterm_eq j heq =>
          rw [← heq]
          exact hargs₁ j
        | subterm_gt j hgt =>
          have hlt : groundTermSize (ts j) < groundTermSize (Term.func g ts) :=
            groundTermSize_arg_lt g ts j
          exact ih (Term.func f ss) (ts j) u (by omega) (hargs₁ j) hgt
        | @prec_gt _ k _ _ h us hprec₂ hargs₂ =>
          refine .prec_gt (htrans hprec₂ hprec₁) fun j ↦ ?_
          have hlt : groundTermSize (us j) < groundTermSize (Term.func h us) :=
            groundTermSize_arg_lt h us j
          exact ih (Term.func f ss) (Term.func g ts) (us j) (by omega)
            (.prec_gt hprec₁ hargs₁) (hargs₂ j)
        | @lex_gt _ _ _ us k₂ hpre₂ hr₂ hargs₂ =>
          refine .prec_gt hprec₁ fun j ↦ ?_
          have hlt : groundTermSize (us j) < groundTermSize (Term.func g us) :=
            groundTermSize_arg_lt g us j
          exact ih (Term.func f ss) (Term.func g ts) (us j) (by omega)
            (.prec_gt hprec₁ hargs₁) (hargs₂ j)
      | @lex_gt n f ss ts k₁ hpre₁ hr₁ hargs₁ =>
        cases htu with
        | subterm_eq j heq =>
          rw [← heq]
          exact hargs₁ j
        | subterm_gt j hgt =>
          have hlt : groundTermSize (ts j) < groundTermSize (Term.func f ts) :=
            groundTermSize_arg_lt f ts j
          exact ih (Term.func f ss) (ts j) u (by omega) (hargs₁ j) hgt
        | @prec_gt _ k _ _ h us hprec₂ hargs₂ =>
          refine .prec_gt hprec₂ fun j ↦ ?_
          have hlt : groundTermSize (us j) < groundTermSize (Term.func h us) :=
            groundTermSize_arg_lt h us j
          exact ih (Term.func f ss) (Term.func f ts) (us j) (by omega)
            (.lex_gt k₁ hpre₁ hr₁ hargs₁) (hargs₂ j)
        | @lex_gt _ _ _ us k₂ hpre₂ hr₂ hargs₂ =>
          have hargs_su : ∀ j : Fin n, LpoGt prec (Term.func f ss) (us j) := by
            intro j
            have hlt : groundTermSize (us j) < groundTermSize (Term.func f us) :=
              groundTermSize_arg_lt f us j
            exact ih (Term.func f ss) (Term.func f ts) (us j) (by omega)
              (.lex_gt k₁ hpre₁ hr₁ hargs₁) (hargs₂ j)
          rcases lt_trichotomy k₂ k₁ with hlt | rfl | hgt
          · refine .lex_gt k₂
              (fun i hi ↦ (hpre₁ i (hi.trans hlt)).trans (hpre₂ i hi)) ?_ hargs_su
            rw [hpre₁ k₂ hlt]
            exact hr₂
          · refine .lex_gt k₂ (fun i hi ↦ (hpre₁ i hi).trans (hpre₂ i hi)) ?_ hargs_su
            have h1 := groundTermSize_arg_lt f ss k₂
            have h2 := groundTermSize_arg_lt f ts k₂
            have h3 := groundTermSize_arg_lt f us k₂
            exact ih (ss k₂) (ts k₂) (us k₂) (by omega) hr₁ hr₂
          · refine .lex_gt k₁
              (fun i hi ↦ (hpre₁ i hi).trans (hpre₂ i (hi.trans hgt))) ?_ hargs_su
            rw [← hpre₂ k₁ hgt]
            exact hr₁
  intro s t u hst htu
  exact aux (groundTermSize s + groundTermSize t + groundTermSize u) s t u le_rfl hst htu

/-- Totality of LPO on ground terms for any total symbol precedence `prec`. -/
theorem lpoGt_total {L : Language.{u, v}} (prec : SymbolPrecedence L) :
    ∀ {s t : GroundTerm L}, s ≠ t → LpoGt prec.lt s t ∨ LpoGt prec.lt t s := by
  classical
  have aux : ∀ N : ℕ, ∀ s t : GroundTerm L,
      groundTermSize s + groundTermSize t ≤ N →
      s ≠ t → LpoGt prec.lt s t ∨ LpoGt prec.lt t s := by
    intro N
    induction N with
    | zero =>
      intro s _ hN _
      have := groundTermSize_pos s
      omega
    | succ N ih =>
      intro s t hN hne
      cases s with
      | var e => exact Empty.elim e
      | @func m f ss =>
        cases t with
        | var e => exact Empty.elim e
        | @func n g ts =>
          by_cases hs : ∃ i, ss i = Term.func g ts ∨ LpoGt prec.lt (ss i) (Term.func g ts)
          · rcases hs with ⟨i, heq | hgt⟩
            · exact Or.inl (.subterm_eq i heq)
            · exact Or.inl (.subterm_gt i hgt)
          · by_cases ht : ∃ j, ts j = Term.func f ss ∨ LpoGt prec.lt (ts j) (Term.func f ss)
            · rcases ht with ⟨j, heq | hgt⟩
              · exact Or.inr (.subterm_eq j heq)
              · exact Or.inr (.subterm_gt j hgt)
            · push Not at hs ht
              have hargs_s : ∀ j, LpoGt prec.lt (Term.func f ss) (ts j) := by
                intro j
                have hlt := groundTermSize_arg_lt g ts j
                rcases ih (Term.func f ss) (ts j) (by omega) (Ne.symm (ht j).1) with h | h
                · exact h
                · exact False.elim ((ht j).2 h)
              have hargs_t : ∀ i, LpoGt prec.lt (Term.func g ts) (ss i) := by
                intro i
                have hlt := groundTermSize_arg_lt f ss i
                rcases ih (ss i) (Term.func g ts) (by omega) (hs i).1 with h | h
                · exact False.elim ((hs i).2 h)
                · exact h
              by_cases hsym : (⟨m, f⟩ : Σ k, L.Functions k) = ⟨n, g⟩
              · rcases hsym with ⟨rfl⟩
                have hdiff : ∃ k : Fin m, ss k ≠ ts k := by
                  by_contra hall
                  push Not at hall
                  exact hne (congrArg (Term.func f) (funext hall))
                have hex : ∃ r : ℕ, ∃ hr : r < m, ss ⟨r, hr⟩ ≠ ts ⟨r, hr⟩ :=
                  let ⟨k₀, hk₀⟩ := hdiff; ⟨k₀.val, k₀.isLt, hk₀⟩
                let k : Fin m := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
                have hk_ne : ss k ≠ ts k := (Nat.find_spec hex).2
                have hk_min : ∀ i : Fin m, i < k → ss i = ts i := by
                  intro i hi
                  by_contra hne_i
                  exact Nat.find_min hex hi ⟨i.isLt, hne_i⟩
                have h1 := groundTermSize_arg_lt f ss k
                have h2 := groundTermSize_arg_lt f ts k
                rcases ih (ss k) (ts k) (by omega) hk_ne with hgt | hlt
                · exact Or.inl (.lex_gt k hk_min hgt hargs_s)
                · exact Or.inr (.lex_gt k (fun i hi ↦ (hk_min i hi).symm) hlt hargs_t)
              · rcases prec.total hsym with hfg | hgf
                · exact Or.inr (.prec_gt hfg hargs_t)
                · exact Or.inl (.prec_gt hgf hargs_s)
  intro s t hne
  exact aux (groundTermSize s + groundTermSize t) s t le_rfl hne

/-- Packaging LPO for any `SymbolPrecedence L` as a `GroundTermOrdering L`. -/
public def lpoOrdering {L : Language.{u, v}} (prec : SymbolPrecedence L) :
    GroundTermOrdering L where
  lt s t := LpoGt prec.lt t s
  irrefl := lpoGt_irrefl prec.wf
  trans h₁ h₂ := lpoGt_trans (prec := prec.lt) prec.trans h₂ h₁
  total hne := (lpoGt_total prec hne).symm
  wf := wellFounded_lpoLt prec.wf
  contextCompat := lpoGt_contextCompat prec.lt

/-- Semantic characterization of `(lpoOrdering prec).lt`: `s ≺ t` iff `LpoGt prec.lt t s`. -/
@[simp]
theorem lpoOrdering_lt {L : Language.{u, v}} (prec : SymbolPrecedence L) (s t : GroundTerm L) :
    (lpoOrdering prec).lt s t ↔ LpoGt prec.lt t s :=
  Iff.rfl

/-- Computable decision procedure for `LpoGt prec s t` (`main.tex:216`) whenever function symbol
equality and symbol precedence are decidable. -/
public def decidableLpoGt {L : Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]
    (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop) [DecidableRel prec] :
    ∀ s t : GroundTerm L, Decidable (LpoGt prec s t) :=
  fun s t ↦ aux (groundTermSize s + groundTermSize t) s t le_rfl
where
  aux : ∀ N : ℕ, ∀ s t : GroundTerm L,
      groundTermSize s + groundTermSize t ≤ N → Decidable (LpoGt prec s t)
    | 0, s, _, hN => False.elim (by have := groundTermSize_pos s; omega)
    | N + 1, .var e, _, _ => Empty.elim e
    | N + 1, _, .var e, _ => Empty.elim e
    | N + 1, .func (l := m) f ss, .func (l := n) g ts, hN =>
      let _ : ∀ i : Fin m, Decidable (ss i = Term.func g ts ∨ LpoGt prec (ss i) (Term.func g ts)) :=
        fun i ↦
          let _ : Decidable (LpoGt prec (ss i) (Term.func g ts)) :=
            aux N (ss i) (Term.func g ts) (by have := groundTermSize_arg_lt f ss i; omega)
          inferInstance
      let _ : ∀ j : Fin n, Decidable (LpoGt prec (Term.func f ss) (ts j)) :=
        fun j ↦
          aux N (Term.func f ss) (ts j) (by have := groundTermSize_arg_lt g ts j; omega)
      if hsub : ∃ i : Fin m, ss i = Term.func g ts ∨ LpoGt prec (ss i) (Term.func g ts) then
        isTrue <| by
          rcases hsub with ⟨i, heq | hgt⟩
          · exact .subterm_eq i heq
          · exact .subterm_gt i hgt
      else if hargs : ∀ j : Fin n, LpoGt prec (Term.func f ss) (ts j) then
        if hprec : prec ⟨n, g⟩ ⟨m, f⟩ then
          isTrue (.prec_gt hprec hargs)
        else if hmn : m = n then
          by
            subst hmn
            exact
              if hfg : f = g then
                by
                  subst hfg
                  let _ : ∀ k : Fin m, Decidable (LpoGt prec (ss k) (ts k)) := fun k ↦
                    aux N (ss k) (ts k) (by
                      have h1 := groundTermSize_arg_lt f ss k
                      have h2 := groundTermSize_arg_lt f ts k
                      omega)
                  exact
                    if hlex : ∃ k : Fin m, (∀ i : Fin m, i < k → ss i = ts i) ∧
                        LpoGt prec (ss k) (ts k) then
                      isTrue <| by
                        rcases hlex with ⟨k, hpre, hk⟩
                        exact .lex_gt k hpre hk hargs
                    else
                      isFalse fun h ↦ by
                        cases h with
                        | subterm_eq i heq => exact hsub ⟨i, Or.inl heq⟩
                        | subterm_gt i hgt => exact hsub ⟨i, Or.inr hgt⟩
                        | prec_gt hp _ => exact hprec hp
                        | lex_gt k hpre hk _ => exact hlex ⟨k, hpre, hk⟩
              else
                isFalse fun h ↦ by
                  cases h with
                  | subterm_eq i heq => exact hsub ⟨i, Or.inl heq⟩
                  | subterm_gt i hgt => exact hsub ⟨i, Or.inr hgt⟩
                  | prec_gt hp _ => exact hprec hp
                  | lex_gt _ _ _ _ => exact hfg rfl
        else
          isFalse fun h ↦ by
            cases h with
            | subterm_eq i heq => exact hsub ⟨i, Or.inl heq⟩
            | subterm_gt i hgt => exact hsub ⟨i, Or.inr hgt⟩
            | prec_gt hp _ => exact hprec hp
            | lex_gt _ _ _ _ => exact hmn rfl
      else
        isFalse fun h ↦ by
          cases h with
          | subterm_eq i heq => exact hsub ⟨i, Or.inl heq⟩
          | subterm_gt i hgt => exact hsub ⟨i, Or.inr hgt⟩
          | prec_gt _ ha => exact hargs ha
          | lex_gt _ _ _ ha => exact hargs ha

/-! ### Section 3 Example: Commutative binary function under LPO (`main.tex:250-261`) -/

/-- Constants `{a, b}` in the Section 3 commutative example (`main.tex:250-261`). -/
public inductive CommConst : Type where
  | a : CommConst
  | b : CommConst
  deriving DecidableEq

/-- Signature of the Section 3 commutative example: constants `a, b` and binary function `f`. -/
@[expose] public def commLang : Language.{0, 0} where
  Functions
    | 0 => CommConst
    | 2 => PUnit
    | _ => PEmpty
  Relations _ := PEmpty

/-- Constant `a` as a ground term in `commLang`. -/
@[expose] public def commA : GroundTerm commLang :=
  Term.func (l := 0) CommConst.a Fin.elim0

/-- Constant `b` as a ground term in `commLang`. -/
@[expose] public def commB : GroundTerm commLang :=
  Term.func (l := 0) CommConst.b Fin.elim0

/-- Binary application `f(s, t)` on terms over `commLang`. -/
@[expose] public def commF {V : Type*} (s t : commLang.Term V) : commLang.Term V :=
  Term.func (l := 2) PUnit.unit ![s, t]

/-- Rank of symbols in `commLang`: `a = 0 < b = 1 < f = 2`, encoding `f ≻ b ≻ a`. -/
@[expose] public def commRank : (Σ n, commLang.Functions n) → ℕ
  | ⟨0, CommConst.a⟩ => 0
  | ⟨0, CommConst.b⟩ => 1
  | ⟨2, PUnit.unit⟩ => 2
  | ⟨1, e⟩ => PEmpty.elim e
  | ⟨_ + 3, e⟩ => PEmpty.elim e

private theorem commRank_injective : Function.Injective commRank := by
  rintro ⟨m, f⟩ ⟨n, g⟩ h
  match m, f, n, g with
  | 0, CommConst.a, 0, CommConst.a => rfl
  | 0, CommConst.b, 0, CommConst.b => rfl
  | 2, PUnit.unit, 2, PUnit.unit => rfl
  | 0, CommConst.a, 0, CommConst.b => simp [commRank] at h
  | 0, CommConst.a, 2, PUnit.unit => simp [commRank] at h
  | 0, CommConst.b, 0, CommConst.a => simp [commRank] at h
  | 0, CommConst.b, 2, PUnit.unit => simp [commRank] at h
  | 2, PUnit.unit, 0, CommConst.a => simp [commRank] at h
  | 2, PUnit.unit, 0, CommConst.b => simp [commRank] at h
  | 1, e, _, _ => exact PEmpty.elim e
  | _ + 3, e, _, _ => exact PEmpty.elim e
  | _, _, 1, e => exact PEmpty.elim e
  | _, _, _ + 3, e => exact PEmpty.elim e

/-- Symbol precedence `f ≻ b ≻ a` (`main.tex:251-252`). -/
public def commPrec : SymbolPrecedence commLang where
  lt x y := commRank x < commRank y
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total hne := by
    have hr : commRank _ ≠ commRank _ := fun h ↦ hne (commRank_injective h)
    exact Nat.lt_or_gt_of_ne hr
  wf := InvImage.wf commRank Nat.lt_wfRel.wf

/-- The LPO ordering on `commLang` with `f ≻ b ≻ a`. -/
public def commOrd : GroundTermOrdering commLang :=
  lpoOrdering commPrec

/-- The single commutativity equation `f(x, y) ≈ f(y, x)` (`main.tex:253`). -/
@[expose] public def commEq : Equation commLang (Fin 2) :=
  ⟨commF (Term.var 0) (Term.var 1), commF (Term.var 1) (Term.var 0)⟩

/-- The saturated singleton set `{f(x, y) ≈ f(y, x)}`. -/
@[expose] public def commEqSet : Set (Equation commLang (Fin 2)) :=
  {commEq}

private theorem commF_eq_iff {s₁ t₁ s₂ t₂ : GroundTerm commLang} :
    commF s₁ t₁ = commF s₂ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    injection h with _ _ hts
    exact ⟨congrFun hts 0, congrFun hts 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem commF_lpoGt_swap_iff {u v : GroundTerm commLang} :
    LpoGt commPrec.lt (commF u v) (commF v u) ↔ LpoGt commPrec.lt u v := by
  constructor
  · intro h
    by_cases huv : u = v
    · subst huv
      exact False.elim (lpoGt_irrefl commPrec.wf _ h)
    · rcases lpoGt_total commPrec huv with hgt | hlt
      · exact hgt
      · have hrev : LpoGt commPrec.lt (commF v u) (commF u v) := by
          refine .lex_gt 0 (fun i hi ↦ False.elim (Nat.not_lt_zero i.val hi)) hlt ?_
          intro j
          fin_cases j
          · exact .subterm_eq 1 rfl
          · exact .subterm_eq 0 rfl
        exact False.elim (lpoGt_irrefl commPrec.wf _
          (lpoGt_trans (prec := commPrec.lt) commPrec.trans h hrev))
  · intro huv
    refine .lex_gt 0 (fun i hi ↦ False.elim (Nat.not_lt_zero i.val hi)) huv ?_
    intro j
    fin_cases j
    · exact .subterm_eq 1 rfl
    · exact .subterm_eq 0 rfl

private theorem comm_ground_cases (t : GroundTerm commLang) :
    t = commA ∨ t = commB ∨ ∃ u v, t = commF u v := by
  cases t with
  | var e => exact Empty.elim e
  | @func n f ts =>
    match n, f with
    | 0, CommConst.a =>
      left
      simp only [commA]
      congr 1
      funext i
      exact Fin.elim0 i
    | 0, CommConst.b =>
      right; left
      simp only [commB]
      congr 1
      funext i
      exact Fin.elim0 i
    | 2, PUnit.unit =>
      right; right
      refine ⟨ts 0, ts 1, ?_⟩
      simp only [commF]
      congr 1
      funext i
      fin_cases i <;> rfl
    | 1, e => exact PEmpty.elim e
    | _ + 3, e => exact PEmpty.elim e

private theorem commRewrite_root_swap {u v : GroundTerm commLang}
    (huv : LpoGt commPrec.lt u v) :
    OrderedRewrite commEqSet commOrd.lt (commF u v) (commF v u) := by
  let σ : Fin 2 → GroundTerm commLang := ![u, v]
  have hl : commEq.lhs.subst σ = commF u v := by
    simp only [commEq, commF, Term.subst]
    congr 1
    funext i; fin_cases i <;> rfl
  have hr : commEq.rhs.subst σ = commF v u := by
    simp only [commEq, commF, Term.subst]
    congr 1
    funext i; fin_cases i <;> rfl
  have hlt : commOrd.lt (commEq.rhs.subst σ) (commEq.lhs.subst σ) := by
    rw [hl, hr]
    exact commF_lpoGt_swap_iff.mpr huv
  have hstep := OrderedRewrite.step_lr (E := commEqSet) (lt := commOrd.lt)
    .hole (Set.mem_singleton commEq) σ hlt
  simpa [hl, hr] using hstep

private theorem commRewrite_left {u u' v : GroundTerm commLang}
    (h : OrderedRewrite commEqSet commOrd.lt u u') :
    OrderedRewrite commEqSet commOrd.lt (commF u v) (commF u' v) := by
  have hctx := orderedRewrite_contextClosed commEqSet commOrd.lt
    (n := 2) PUnit.unit ![u, v] 0 h
  have h1 : Function.update ![u, v] 0 u = ![u, v] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![u, v] 0 u' = ![u', v] := by
    funext i; fin_cases i <;> rfl
  simpa [commF, h1, h2] using hctx

private theorem commRewrite_right {u v v' : GroundTerm commLang}
    (h : OrderedRewrite commEqSet commOrd.lt v v') :
    OrderedRewrite commEqSet commOrd.lt (commF u v) (commF u v') := by
  have hctx := orderedRewrite_contextClosed commEqSet commOrd.lt
    (n := 2) PUnit.unit ![u, v] 1 h
  have h1 : Function.update ![u, v] 1 v = ![u, v] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![u, v] 1 v' = ![u, v'] := by
    funext i; fin_cases i <;> rfl
  simpa [commF, h1, h2] using hctx

private theorem commRewrite_not_const_a (t : GroundTerm commLang) :
    ¬ OrderedRewrite commEqSet commOrd.lt commA t := by
  intro h
  generalize hs : commA = s at h
  cases h with
  | step_lr C heq σ _ =>
    rw [commEqSet, Set.mem_singleton_iff] at heq; subst heq
    cases C with
    | hole => cases hs
    | func f i args ctx =>
      injection hs with hn
      subst hn
      exact Fin.elim0 i
  | step_rl C heq σ _ =>
    rw [commEqSet, Set.mem_singleton_iff] at heq; subst heq
    cases C with
    | hole => cases hs
    | func f i args ctx =>
      injection hs with hn
      subst hn
      exact Fin.elim0 i

private theorem commRewrite_not_const_b (t : GroundTerm commLang) :
    ¬ OrderedRewrite commEqSet commOrd.lt commB t := by
  intro h
  generalize hs : commB = s at h
  cases h with
  | step_lr C heq σ _ =>
    rw [commEqSet, Set.mem_singleton_iff] at heq; subst heq
    cases C with
    | hole => cases hs
    | func f i args ctx =>
      injection hs with hn
      subst hn
      exact Fin.elim0 i
  | step_rl C heq σ _ =>
    rw [commEqSet, Set.mem_singleton_iff] at heq; subst heq
    cases C with
    | hole => cases hs
    | func f i args ctx =>
      injection hs with hn
      subst hn
      exact Fin.elim0 i

private theorem commRewrite_inv_func {u v w : GroundTerm commLang}
    (h : OrderedRewrite commEqSet commOrd.lt (commF u v) w) :
    (w = commF v u ∧ LpoGt commPrec.lt u v) ∨
    (∃ u', w = commF u' v ∧ OrderedRewrite commEqSet commOrd.lt u u') ∨
    (∃ v', w = commF u v' ∧ OrderedRewrite commEqSet commOrd.lt v v') := by
  generalize hs : commF u v = s at h
  cases h with
  | step_lr C heq σ hlt =>
    rw [commEqSet, Set.mem_singleton_iff] at heq; subst heq
    have hl : commEq.lhs.subst σ = commF (σ 0) (σ 1) := by
      simp only [commEq, commF, Term.subst]
      congr 1; funext i; fin_cases i <;> rfl
    have hr : commEq.rhs.subst σ = commF (σ 1) (σ 0) := by
      simp only [commEq, commF, Term.subst]
      congr 1; funext i; fin_cases i <;> rfl
    cases C with
    | hole =>
      left
      simp only [GroundContext.fill_hole, hl] at hs
      rcases commF_eq_iff.mp hs with ⟨h0, h1⟩
      rw [GroundContext.fill_hole, hr, ← h0, ← h1]
      refine ⟨rfl, commF_lpoGt_swap_iff.mp ?_⟩
      simpa [hl, hr, h0, h1, commOrd, lpoOrdering] using hlt
    | @func n f i args ctx =>
      injection hs with hn hf hargs
      subst hn
      cases f
      have hargs' : ![u, v] = Function.update args i (ctx.fill (commEq.lhs.subst σ)) :=
        eq_of_heq hargs
      fin_cases i
      · right; left
        refine ⟨ctx.fill (commEq.rhs.subst σ), ?_, ?_⟩
        · change Term.func (L := commLang) (l := 2) PUnit.unit
            (Function.update args 0 (ctx.fill (commEq.rhs.subst σ))) =
            Term.func (L := commLang) (l := 2) PUnit.unit ![ctx.fill (commEq.rhs.subst σ), v]
          congr 1
          funext j
          fin_cases j
          · simp
          · have h1 := congrFun hargs' 1
            simpa using h1.symm
        · have h0 := congrFun hargs' 0
          simp only [Matrix.cons_val_zero, Fin.isValue] at h0
          change u = ctx.fill (commEq.lhs.subst σ) at h0
          rw [h0]
          exact .step_lr ctx (Set.mem_singleton commEq) σ hlt
      · right; right
        refine ⟨ctx.fill (commEq.rhs.subst σ), ?_, ?_⟩
        · change Term.func (L := commLang) (l := 2) PUnit.unit
            (Function.update args 1 (ctx.fill (commEq.rhs.subst σ))) =
            Term.func (L := commLang) (l := 2) PUnit.unit ![u, ctx.fill (commEq.rhs.subst σ)]
          congr 1
          funext j
          fin_cases j
          · have h0 := congrFun hargs' 0
            simpa using h0.symm
          · simp
        · have h1 := congrFun hargs' 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h1
          change v = ctx.fill (commEq.lhs.subst σ) at h1
          rw [h1]
          exact .step_lr ctx (Set.mem_singleton commEq) σ hlt
  | step_rl C heq σ hlt =>
    rw [commEqSet, Set.mem_singleton_iff] at heq; subst heq
    have hl : commEq.lhs.subst σ = commF (σ 0) (σ 1) := by
      simp only [commEq, commF, Term.subst]
      congr 1; funext i; fin_cases i <;> rfl
    have hr : commEq.rhs.subst σ = commF (σ 1) (σ 0) := by
      simp only [commEq, commF, Term.subst]
      congr 1; funext i; fin_cases i <;> rfl
    cases C with
    | hole =>
      left
      simp only [GroundContext.fill_hole, hr] at hs
      rcases commF_eq_iff.mp hs with ⟨h0, h1⟩
      rw [GroundContext.fill_hole, hl, ← h0, ← h1]
      refine ⟨rfl, commF_lpoGt_swap_iff.mp ?_⟩
      simpa [hl, hr, h0, h1, commOrd, lpoOrdering] using hlt
    | @func n f i args ctx =>
      injection hs with hn hf hargs
      subst hn
      cases f
      have hargs' : ![u, v] = Function.update args i (ctx.fill (commEq.rhs.subst σ)) :=
        eq_of_heq hargs
      fin_cases i
      · right; left
        refine ⟨ctx.fill (commEq.lhs.subst σ), ?_, ?_⟩
        · change Term.func (L := commLang) (l := 2) PUnit.unit
            (Function.update args 0 (ctx.fill (commEq.lhs.subst σ))) =
            Term.func (L := commLang) (l := 2) PUnit.unit ![ctx.fill (commEq.lhs.subst σ), v]
          congr 1
          funext j
          fin_cases j
          · simp
          · have h1 := congrFun hargs' 1
            simpa using h1.symm
        · have h0 := congrFun hargs' 0
          simp only [Matrix.cons_val_zero, Fin.isValue] at h0
          change u = ctx.fill (commEq.rhs.subst σ) at h0
          rw [h0]
          exact .step_rl ctx (Set.mem_singleton commEq) σ hlt
      · right; right
        refine ⟨ctx.fill (commEq.lhs.subst σ), ?_, ?_⟩
        · change Term.func (L := commLang) (l := 2) PUnit.unit
            (Function.update args 1 (ctx.fill (commEq.lhs.subst σ))) =
            Term.func (L := commLang) (l := 2) PUnit.unit ![u, ctx.fill (commEq.lhs.subst σ)]
          congr 1
          funext j
          fin_cases j
          · have h0 := congrFun hargs' 0
            simpa using h0.symm
          · simp
        · have h1 := congrFun hargs' 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h1
          change v = ctx.fill (commEq.rhs.subst σ) at h1
          rw [h1]
          exact .step_rl ctx (Set.mem_singleton commEq) σ hlt

private theorem commRewrite_locallyConfluent :
    Relation.LocallyConfluent (OrderedRewrite commEqSet commOrd.lt) := by
  intro s
  induction s with
  | var e => exact Empty.elim e
  | @func n f ts ih =>
    match n, f with
    | 0, CommConst.a =>
      intro b c hb _
      have ha : Term.func (L := commLang) (l := 0) CommConst.a ts = commA := by
        change Term.func (L := commLang) (l := 0) CommConst.a ts =
          Term.func (L := commLang) (l := 0) CommConst.a Fin.elim0
        congr 1
        funext i; exact Fin.elim0 i
      rw [ha] at hb
      exact False.elim (commRewrite_not_const_a b hb)
    | 0, CommConst.b =>
      intro b c hb _
      have hb' : Term.func (L := commLang) (l := 0) CommConst.b ts = commB := by
        change Term.func (L := commLang) (l := 0) CommConst.b ts =
          Term.func (L := commLang) (l := 0) CommConst.b Fin.elim0
        congr 1
        funext i; exact Fin.elim0 i
      rw [hb'] at hb
      exact False.elim (commRewrite_not_const_b b hb)
    | 1, e =>
      intro _ _ _ _
      exact PEmpty.elim e
    | _ + 3, e =>
      intro _ _ _ _
      exact PEmpty.elim e
    | 2, PUnit.unit =>
      intro b c hb hc
      have hts : Term.func (L := commLang) (l := 2) PUnit.unit ts = commF (ts 0) (ts 1) := by
        change Term.func (L := commLang) (l := 2) PUnit.unit ts =
          Term.func (L := commLang) (l := 2) PUnit.unit ![ts 0, ts 1]
        congr 1
        funext i; fin_cases i <;> rfl
      rw [hts] at hb hc
      set u := ts 0
      set v := ts 1
      have hctx : ContextClosed (OrderedRewrite commEqSet commOrd.lt) :=
        orderedRewrite_contextClosed commEqSet commOrd.lt
      have step_swap_left : ∀ {u' : GroundTerm commLang},
          LpoGt commPrec.lt u v → OrderedRewrite commEqSet commOrd.lt u u' →
          Relation.Join (Relation.ReflTransGen (OrderedRewrite commEqSet commOrd.lt))
            (commF v u) (commF u' v) := by
        intro u' _ hu
        by_cases heq : u' = v
        · rw [heq] at hu ⊢
          exact ⟨commF v v, .single (commRewrite_right hu), .refl⟩
        · rcases lpoGt_total commPrec heq with hgt | hlt
          · exact ⟨commF v u', .single (commRewrite_right hu),
              .single (commRewrite_root_swap hgt)⟩
          · exact ⟨commF u' v,
              Relation.ReflTransGen.head (commRewrite_right hu)
                (.single (commRewrite_root_swap hlt)),
              .refl⟩
      have step_swap_right : ∀ {v' : GroundTerm commLang},
          LpoGt commPrec.lt u v → OrderedRewrite commEqSet commOrd.lt v v' →
          Relation.Join (Relation.ReflTransGen (OrderedRewrite commEqSet commOrd.lt))
            (commF v u) (commF u v') := by
        intro v' huv hv
        have hvlt : LpoGt commPrec.lt v v' := orderedRewrite_lt commEqSet commOrd hv
        have huv' : LpoGt commPrec.lt u v' :=
          lpoGt_trans (prec := commPrec.lt) commPrec.trans huv hvlt
        exact ⟨commF v' u, .single (commRewrite_left hv), .single (commRewrite_root_swap huv')⟩
      rcases commRewrite_inv_func hb with ⟨rfl, huv⟩ | ⟨u₁, rfl, hu₁⟩ | ⟨v₁, rfl, hv₁⟩
      · rcases commRewrite_inv_func hc with ⟨rfl, _⟩ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · exact ⟨commF v u, .refl, .refl⟩
        · exact step_swap_left huv hu₂
        · exact step_swap_right huv hv₂
      · rcases commRewrite_inv_func hc with ⟨rfl, huv⟩ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · obtain ⟨w, hw₁, hw₂⟩ := step_swap_left huv hu₁
          exact ⟨w, hw₂, hw₁⟩
        · obtain ⟨u', hu₁', hu₂'⟩ := ih 0 hu₁ hu₂
          refine ⟨commF u' v, ?_, ?_⟩
          · exact ContextClosed.reflTransGen_func hctx (n := 2) (PUnit.unit : commLang.Functions 2)
              (fun i ↦ match i with | ⟨0, _⟩ => hu₁' | ⟨1, _⟩ => .refl)
          · exact ContextClosed.reflTransGen_func hctx (n := 2) (PUnit.unit : commLang.Functions 2)
              (fun i ↦ match i with | ⟨0, _⟩ => hu₂' | ⟨1, _⟩ => .refl)
        · exact ⟨commF u₁ v₂, .single (commRewrite_right hv₂), .single (commRewrite_left hu₁)⟩
      · rcases commRewrite_inv_func hc with ⟨rfl, huv⟩ | ⟨u₂, rfl, hu₂⟩ | ⟨v₂, rfl, hv₂⟩
        · obtain ⟨w, hw₁, hw₂⟩ := step_swap_right huv hv₁
          exact ⟨w, hw₂, hw₁⟩
        · exact ⟨commF u₂ v₁, .single (commRewrite_left hu₂), .single (commRewrite_right hv₁)⟩
        · obtain ⟨v', hv₁', hv₂'⟩ := ih 1 hv₁ hv₂
          refine ⟨commF u v', ?_, ?_⟩
          · exact ContextClosed.reflTransGen_func hctx (n := 2) (PUnit.unit : commLang.Functions 2)
              (fun i ↦ match i with | ⟨0, _⟩ => .refl | ⟨1, _⟩ => hv₁')
          · exact ContextClosed.reflTransGen_func hctx (n := 2) (PUnit.unit : commLang.Functions 2)
              (fun i ↦ match i with | ⟨0, _⟩ => .refl | ⟨1, _⟩ => hv₂')

/-- Convergence (confluence and termination) of the commutative example (`main.tex:250-261`) via
Newman's lemma (`Relation.LocallyConfluent.terminating_toConfluent` from `Cslib`). -/
theorem commRewrite_convergent :
    Relation.Convergent (OrderedRewrite commEqSet commOrd.lt) :=
  ⟨commRewrite_locallyConfluent.terminating_toConfluent
    (orderedRewrite_terminating commEqSet commOrd),
   orderedRewrite_terminating commEqSet commOrd⟩

/-- First rewrite step of Example (`main.tex:256-257`):
`f(f(b, a), a) → f(f(a, b), a)`. -/
theorem comm_example_step₁ :
    OrderedRewrite commEqSet commOrd.lt
      (commF (commF commB commA) commA) (commF (commF commA commB) commA) := by
  refine commRewrite_left (commRewrite_root_swap ?_)
  exact .prec_gt (by decide : commRank ⟨0, CommConst.a⟩ < commRank ⟨0, CommConst.b⟩)
    (fun j ↦ Fin.elim0 j)

/-- Second rewrite step of Example (`main.tex:257-258`):
`f(f(a, b), a) → f(a, f(a, b))`. -/
theorem comm_example_step₂ :
    OrderedRewrite commEqSet commOrd.lt
      (commF (commF commA commB) commA) (commF commA (commF commA commB)) := by
  exact commRewrite_root_swap (.subterm_eq 0 rfl)

/-- Irreducibility of the final term `f(a, f(a, b))` in Example (`main.tex:259`). -/
theorem comm_example_normal :
    Relation.Normal (OrderedRewrite commEqSet commOrd.lt)
      (commF commA (commF commA commB)) := by
  rintro ⟨w, hw⟩
  have hba : LpoGt commPrec.lt commB commA :=
    .prec_gt (by decide : commRank ⟨0, CommConst.a⟩ < commRank ⟨0, CommConst.b⟩)
      (fun j ↦ Fin.elim0 j)
  have hfab_a : LpoGt commPrec.lt (commF commA commB) commA := .subterm_eq 0 rfl
  rcases commRewrite_inv_func hw with ⟨_, hgt⟩ | ⟨_, _, ha⟩ | ⟨w', _, hfab⟩
  · exact lpoGt_irrefl commPrec.wf _
      (lpoGt_trans (prec := commPrec.lt) commPrec.trans hgt hfab_a)
  · exact commRewrite_not_const_a _ ha
  · rcases commRewrite_inv_func hfab with ⟨_, hgt⟩ | ⟨_, _, ha⟩ | ⟨_, _, hb⟩
    · exact lpoGt_irrefl commPrec.wf _
        (lpoGt_trans (prec := commPrec.lt) commPrec.trans hgt hba)
    · exact commRewrite_not_const_a _ ha
    · exact commRewrite_not_const_b _ hb

/-- Complete normalisation chain of Example (`main.tex:255-260`):
`⟦f(f(b, a), a)⟧ = ⟦f(f(a, b), a)⟧ = ⟦f(a, f(a, b))⟧ = f(a, f(a, b))`. -/
theorem comm_example_normalise_chain :
    normalise commRewrite_convergent (commF (commF commB commA) commA) =
      normalise commRewrite_convergent (commF (commF commA commB) commA) ∧
    normalise commRewrite_convergent (commF (commF commA commB) commA) =
      normalise commRewrite_convergent (commF commA (commF commA commB)) ∧
    normalise commRewrite_convergent (commF commA (commF commA commB)) =
      commF commA (commF commA commB) :=
  ⟨normalise_eq_of_step commRewrite_convergent comm_example_step₁,
   normalise_eq_of_step commRewrite_convergent comm_example_step₂,
   normalise_eq_self_of_normal commRewrite_convergent comm_example_normal⟩

/-- The induced Herbrand model of `{f(x, y) ≈ f(y, x)}` under LPO is a nontrivial model of
commutativity (witnessing `a ≠ b`, demonstrating joint non-vacuity of the Section 3 construction).
-/
theorem comm_example_model_sound_and_nontrivial :
    let _ : commLang.Structure (HerbrandModel commRewrite_convergent) :=
      herbrandModelStructure commRewrite_convergent
        (orderedRewrite_contextClosed commEqSet commOrd.lt)
    commEq.Satisfied (HerbrandModel commRewrite_convergent) ∧
      (⟨commA, commB⟩ : GroundDisequation commLang).Satisfied
        (HerbrandModel commRewrite_convergent) := by
  have ha_norm : Relation.Normal (OrderedRewrite commEqSet commOrd.lt) commA :=
    fun ⟨_, h⟩ ↦ commRewrite_not_const_a _ h
  have hb_norm : Relation.Normal (OrderedRewrite commEqSet commOrd.lt) commB :=
    fun ⟨_, h⟩ ↦ commRewrite_not_const_b _ h
  have hne : normalise commRewrite_convergent commA ≠ normalise commRewrite_convergent commB := by
    rw [normalise_eq_self_of_normal commRewrite_convergent ha_norm,
      normalise_eq_self_of_normal commRewrite_convergent hb_norm]
    intro h
    cases h
  have hmain := explicit_countermodel_of_ordered_saturation
    (Γ := commEqSet) (E := commEqSet) (ord := commOrd) (d := ⟨commA, commB⟩)
    commRewrite_convergent.to_confluent (fun _ heq ↦ EqDerivable.ax heq) hne
  exact ⟨hmain.1 commEq (Set.mem_singleton commEq), hmain.2.2⟩

end Papers.arxiv_2602_16324
