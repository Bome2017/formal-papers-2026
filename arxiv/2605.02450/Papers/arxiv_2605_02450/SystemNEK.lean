module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Carlos Pereira, Victor
   Barroso-Nascimento, Elaine Pimentel, "Glivenko's theorems from an ecumenical perspective",
   arXiv:2605.02450 (v1), https://arxiv.org/abs/2605.02450v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02450.EcumenicalSyntax
public import Papers.arxiv_2605_02450.PrawitzNE

/-!
# Krauss-Style Ecumenical Natural Deduction System NEK

Formalization of the first-order ecumenical natural deduction system $\mathsf{NE}_{\mathsf{K}}$
extending Prawitz's $\mathsf{NE}$ with mode-indexed classical conjunction ($\land_c$) and classical
universal quantification ($\forall_c$), proof-tree representations (`NEKProof`) with harmonic
$\beta$-reduction (`nek_all_class_beta_reduce`), structural metatheory, the embedding from
$\mathsf{NE}$, internal Glivenko theorems for $\land_c$, and the asymmetric Glivenko and
equivalence theorems for $\forall_c$.

## Main declarations

- `Papers.arxiv_2605_02450.NEKDerives`: natural deduction derivability
  $\Gamma \vdash_{\mathsf{NE}_{\mathsf{K}}} \varphi$ over `NEKFormula` (Fig. 1 + Fig. 2).
- `Papers.arxiv_2605_02450.NEKProof`, `Papers.arxiv_2605_02450.nek_all_class_beta_reduce`,
  `Papers.arxiv_2605_02450.NEKProof.betaReduceStep`: inductive derivation trees in
  $\mathsf{NE}_{\mathsf{K}}$ with weakening, substitution, grafting, and harmonic $\beta$-reduction.
- `Papers.arxiv_2605_02450.NEKDerives.mono`, `cut`, `substBoundDerives`, `weakenDerives`,
  `substLastDerives`, `neg_int`, `neg_elim`, `double_neg_intro`, `triple_neg_elim`: structural
  and derived negation rules for $\mathsf{NE}_{\mathsf{K}}$.
- `Papers.arxiv_2605_02450.neDerives_imp_nekDerives`: embedding of $\mathsf{NE}$ into
  $\mathsf{NE}_{\mathsf{K}}$ via `NEFormula.toNEK`.
- `Papers.arxiv_2605_02450.nek_and_class_double_neg_and_int`,
  `Papers.arxiv_2605_02450.nek_and_int_imp_and_class`,
  `Papers.arxiv_2605_02450.nek_neg_and_class_imp_neg_and_int`,
  `Papers.arxiv_2605_02450.nek_and_class_self_double_neg`: internal Glivenko theorems and
  non-idempotence for $\land_c$ (Section 4, Lemma 1, Lemma 2, Corollary 1, Footnote 10).
- `Papers.arxiv_2605_02450.nek_neg_all_class_imp_ex_class_neg`,
  `Papers.arxiv_2605_02450.nek_neg_all_class_imp_neg_all_int`,
  `Papers.arxiv_2605_02450.nek_neg_all_int_bot_imp_all_class`,
  `Papers.arxiv_2605_02450.nek_all_class_iff_neg_ex_int_neg`: classical universal quantifier
  derivations, Glivenko's second theorem for $\forall_c$, Theorem 8 item 1, and equivalence with
  $\neg\exists_i x \neg A$ (Section 6).

## Source correspondence

- `arXiv:2605.02450v1` Section 4, Figure 2: rules of $\mathsf{NE}_{\mathsf{K}}$
  (`NEKDerives`), Footnote 10 (`nek_and_class_self_double_neg`), Lemma 1
  (`nek_and_class_double_neg_and_int`), Lemma 2 (`nek_and_int_imp_and_class`), and Corollary 1
  (`nek_neg_and_class_imp_neg_and_int`).
- `arXiv:2605.02450v1` Section 6: harmonic $\beta$-reduction (`NEKProof`,
  `nek_all_class_beta_reduce`, `NEKProof.betaReduceStep`),
  $\neg\forall_c x A \vdash \exists_c x \neg A$ (`nek_neg_all_class_imp_ex_class_neg`), Glivenko's
  second theorem for $\forall_c$ (`nek_neg_all_class_imp_neg_all_int`), Theorem 8 item 1
  (`nek_neg_all_int_bot_imp_all_class`), and $\forall_c x A \dashv\vdash \neg\exists_i x \neg A$
  (`nek_all_class_iff_neg_ex_int_neg`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w

/-- Natural deduction derivability `Γ ⊢_NEK φ` in the Krauss-style ecumenical system `NEK`,
extending Prawitz's `NE` with classical conjunction (`∧_c`) and classical universal quantification
(`∀_c`). -/
inductive NEKDerives {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, Set (NEKFormula L α n) → NEKFormula L α n → Prop
  | hyp {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n} (h : φ ∈ Γ) : NEKDerives Γ φ
  | imp_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives (insert φ Γ) ψ → NEKDerives Γ (φ.imp .int ψ)
  | imp_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ (φ.imp .int ψ) → NEKDerives Γ φ → NEKDerives Γ ψ
  | or_int_left_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ ψ : NEKFormula L α n) :
      NEKDerives Γ φ → NEKDerives Γ (φ.or .int ψ)
  | or_int_right_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ ψ : NEKFormula L α n) :
      NEKDerives Γ ψ → NEKDerives Γ (φ.or .int ψ)
  | or_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ χ : NEKFormula L α n} :
      NEKDerives Γ (φ.or .int ψ) → NEKDerives (insert φ Γ) χ → NEKDerives (insert ψ Γ) χ →
        NEKDerives Γ χ
  | ex_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) : NEKDerives Γ (φ.substLast t) → NEKDerives Γ (.ex .int φ)
  | ex_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)}
      {ψ : NEKFormula L α n} :
      NEKDerives Γ (.ex .int φ) →
        NEKDerives (insert φ (NEKFormula.weakenLast '' Γ)) ψ.weakenLast → NEKDerives Γ ψ
  | imp_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives (insert φ (insert ψ.neg Γ)) .bot → NEKDerives Γ (φ.imp .class ψ)
  | imp_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ (φ.imp .class ψ) → NEKDerives Γ φ → NEKDerives Γ ψ.neg → NEKDerives Γ .bot
  | or_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives (insert φ.neg (insert ψ.neg Γ)) .bot → NEKDerives Γ (φ.or .class ψ)
  | or_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ (φ.or .class ψ) → NEKDerives Γ φ.neg → NEKDerives Γ ψ.neg → NEKDerives Γ .bot
  | ex_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKDerives (insert (.all .int φ.neg) Γ) .bot → NEKDerives Γ (.ex .class φ)
  | ex_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKDerives Γ (.ex .class φ) → NEKDerives Γ (.all .int φ.neg) → NEKDerives Γ .bot
  | atom_int_class {n l : ℕ} {Γ : Set (NEKFormula L α n)} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEKDerives (insert (NEKFormula.atom .int R ts).neg Γ) .bot → NEKDerives Γ (.atom .class R ts)
  | atom_elim_class {n l : ℕ} {Γ : Set (NEKFormula L α n)} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEKDerives Γ (.atom .class R ts) → NEKDerives Γ (NEKFormula.atom .int R ts).neg →
        NEKDerives Γ .bot
  | and_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ φ → NEKDerives Γ ψ → NEKDerives Γ (φ.and .int ψ)
  | and_elim_left_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ (φ.and .int ψ) → NEKDerives Γ φ
  | and_elim_right_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ (φ.and .int ψ) → NEKDerives Γ ψ
  | bot_elim {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α n) :
      NEKDerives Γ .bot → NEKDerives Γ φ
  | all_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKDerives (NEKFormula.weakenLast '' Γ) φ → NEKDerives Γ (.all .int φ)
  | all_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) : NEKDerives Γ (.all .int φ) → NEKDerives Γ (φ.substLast t)
  | and_elim_class_left {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ (φ.and .class ψ) → NEKDerives Γ φ.neg → NEKDerives Γ .bot
  | and_elim_class_right {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives Γ (φ.and .class ψ) → NEKDerives Γ ψ.neg → NEKDerives Γ .bot
  | and_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKDerives (insert φ.neg Γ) .bot → NEKDerives (insert ψ.neg Γ) .bot →
        NEKDerives Γ (φ.and .class ψ)
  | all_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) :
      NEKDerives Γ (.all .class φ) → NEKDerives Γ (φ.substLast t).neg.neg
  | all_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKDerives (insert (NEKFormula.ex .int φ.neg) Γ) .bot → NEKDerives Γ (.all .class φ)

/-- Inductive natural deduction derivation trees for `NEK`, supporting proof-tree weakening,
substitution, assumption grafting, and harmonic `β`-reduction for `∀_c`. -/
inductive NEKProof {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, Set (NEKFormula L α n) → NEKFormula L α n → Type (max u v w)
  | hyp {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n} (h : φ ∈ Γ) : NEKProof Γ φ
  | imp_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof (insert φ Γ) ψ → NEKProof Γ (φ.imp .int ψ)
  | imp_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ (φ.imp .int ψ) → NEKProof Γ φ → NEKProof Γ ψ
  | or_int_left_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ ψ : NEKFormula L α n) :
      NEKProof Γ φ → NEKProof Γ (φ.or .int ψ)
  | or_int_right_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ ψ : NEKFormula L α n) :
      NEKProof Γ ψ → NEKProof Γ (φ.or .int ψ)
  | or_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ χ : NEKFormula L α n} :
      NEKProof Γ (φ.or .int ψ) → NEKProof (insert φ Γ) χ → NEKProof (insert ψ Γ) χ →
        NEKProof Γ χ
  | ex_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) : NEKProof Γ (φ.substLast t) → NEKProof Γ (.ex .int φ)
  | ex_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)}
      {ψ : NEKFormula L α n} :
      NEKProof Γ (.ex .int φ) →
        NEKProof (insert φ (NEKFormula.weakenLast '' Γ)) ψ.weakenLast → NEKProof Γ ψ
  | imp_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof (insert φ (insert ψ.neg Γ)) .bot → NEKProof Γ (φ.imp .class ψ)
  | imp_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ (φ.imp .class ψ) → NEKProof Γ φ → NEKProof Γ ψ.neg → NEKProof Γ .bot
  | or_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof (insert φ.neg (insert ψ.neg Γ)) .bot → NEKProof Γ (φ.or .class ψ)
  | or_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ (φ.or .class ψ) → NEKProof Γ φ.neg → NEKProof Γ ψ.neg → NEKProof Γ .bot
  | ex_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKProof (insert (.all .int φ.neg) Γ) .bot → NEKProof Γ (.ex .class φ)
  | ex_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKProof Γ (.ex .class φ) → NEKProof Γ (.all .int φ.neg) → NEKProof Γ .bot
  | atom_int_class {n l : ℕ} {Γ : Set (NEKFormula L α n)} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEKProof (insert (NEKFormula.atom .int R ts).neg Γ) .bot → NEKProof Γ (.atom .class R ts)
  | atom_elim_class {n l : ℕ} {Γ : Set (NEKFormula L α n)} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NEKProof Γ (.atom .class R ts) → NEKProof Γ (NEKFormula.atom .int R ts).neg →
        NEKProof Γ .bot
  | and_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ φ → NEKProof Γ ψ → NEKProof Γ (φ.and .int ψ)
  | and_elim_left_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ (φ.and .int ψ) → NEKProof Γ φ
  | and_elim_right_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ (φ.and .int ψ) → NEKProof Γ ψ
  | bot_elim {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α n) :
      NEKProof Γ .bot → NEKProof Γ φ
  | all_int_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKProof (NEKFormula.weakenLast '' Γ) φ → NEKProof Γ (.all .int φ)
  | all_elim_int {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) : NEKProof Γ (.all .int φ) → NEKProof Γ (φ.substLast t)
  | and_elim_class_left {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ (φ.and .class ψ) → NEKProof Γ φ.neg → NEKProof Γ .bot
  | and_elim_class_right {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof Γ (φ.and .class ψ) → NEKProof Γ ψ.neg → NEKProof Γ .bot
  | and_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} :
      NEKProof (insert φ.neg Γ) .bot → NEKProof (insert ψ.neg Γ) .bot →
        NEKProof Γ (φ.and .class ψ)
  | all_elim_class {n : ℕ} {Γ : Set (NEKFormula L α n)} (φ : NEKFormula L α (n + 1))
      (t : L.Term (α ⊕ Fin n)) :
      NEKProof Γ (.all .class φ) → NEKProof Γ (φ.substLast t).neg.neg
  | all_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} :
      NEKProof (insert (NEKFormula.ex .int φ.neg) Γ) .bot → NEKProof Γ (.all .class φ)

namespace NEKProof

variable {L : Language.{u, v}} {α : Type w}

/-- Soundness erasure of a concrete derivation tree `NEKProof Γ φ` to `NEKDerives Γ φ`. -/
theorem toDerives {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (d : NEKProof Γ φ) : NEKDerives Γ φ := by
  induction d with
  | hyp h => exact .hyp h
  | imp_int_int _ ih => exact .imp_int_int ih
  | imp_elim_int _ _ ih₁ ih₂ => exact .imp_elim_int ih₁ ih₂
  | or_int_left_int φ ψ _ ih => exact .or_int_left_int φ ψ ih
  | or_int_right_int φ ψ _ ih => exact .or_int_right_int φ ψ ih
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ => exact .or_elim_int ih₁ ih₂ ih₃
  | ex_int_int φ t _ ih => exact .ex_int_int φ t ih
  | ex_elim_int _ _ ih₁ ih₂ => exact .ex_elim_int ih₁ ih₂
  | imp_int_class _ ih => exact .imp_int_class ih
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ => exact .imp_elim_class ih₁ ih₂ ih₃
  | or_int_class _ ih => exact .or_int_class ih
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ => exact .or_elim_class ih₁ ih₂ ih₃
  | ex_int_class _ ih => exact .ex_int_class ih
  | ex_elim_class _ _ ih₁ ih₂ => exact .ex_elim_class ih₁ ih₂
  | atom_int_class R ts _ ih => exact .atom_int_class R ts ih
  | atom_elim_class R ts _ _ ih₁ ih₂ => exact .atom_elim_class R ts ih₁ ih₂
  | and_int_int _ _ ih₁ ih₂ => exact .and_int_int ih₁ ih₂
  | and_elim_left_int _ ih => exact .and_elim_left_int ih
  | and_elim_right_int _ ih => exact .and_elim_right_int ih
  | bot_elim φ _ ih => exact .bot_elim φ ih
  | all_int_int _ ih => exact .all_int_int ih
  | all_elim_int φ t _ ih => exact .all_elim_int φ t ih
  | and_elim_class_left _ _ ih₁ ih₂ => exact .and_elim_class_left ih₁ ih₂
  | and_elim_class_right _ _ ih₁ ih₂ => exact .and_elim_class_right ih₁ ih₂
  | and_int_class _ _ ih₁ ih₂ => exact .and_int_class ih₁ ih₂
  | all_elim_class φ t _ ih => exact .all_elim_class φ t ih
  | all_int_class _ ih => exact .all_int_class ih

/-- Every derivable sequent `NEKDerives Γ φ` is witnessed by a derivation tree `NEKProof Γ φ`. -/
theorem nonempty_of_derives {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives Γ φ) : Nonempty (NEKProof Γ φ) := by
  induction h with
  | hyp h => exact ⟨.hyp h⟩
  | imp_int_int _ ih => obtain ⟨d⟩ := ih; exact ⟨.imp_int_int d⟩
  | imp_elim_int _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.imp_elim_int d₁ d₂⟩
  | or_int_left_int φ ψ _ ih => obtain ⟨d⟩ := ih; exact ⟨.or_int_left_int φ ψ d⟩
  | or_int_right_int φ ψ _ ih => obtain ⟨d⟩ := ih; exact ⟨.or_int_right_int φ ψ d⟩
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; obtain ⟨d₃⟩ := ih₃; exact ⟨.or_elim_int d₁ d₂ d₃⟩
  | ex_int_int φ t _ ih => obtain ⟨d⟩ := ih; exact ⟨.ex_int_int φ t d⟩
  | ex_elim_int _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.ex_elim_int d₁ d₂⟩
  | imp_int_class _ ih => obtain ⟨d⟩ := ih; exact ⟨.imp_int_class d⟩
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; obtain ⟨d₃⟩ := ih₃; exact ⟨.imp_elim_class d₁ d₂ d₃⟩
  | or_int_class _ ih => obtain ⟨d⟩ := ih; exact ⟨.or_int_class d⟩
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; obtain ⟨d₃⟩ := ih₃; exact ⟨.or_elim_class d₁ d₂ d₃⟩
  | ex_int_class _ ih => obtain ⟨d⟩ := ih; exact ⟨.ex_int_class d⟩
  | ex_elim_class _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.ex_elim_class d₁ d₂⟩
  | atom_int_class R ts _ ih => obtain ⟨d⟩ := ih; exact ⟨.atom_int_class R ts d⟩
  | atom_elim_class R ts _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.atom_elim_class R ts d₁ d₂⟩
  | and_int_int _ _ ih₁ ih₂ => obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.and_int_int d₁ d₂⟩
  | and_elim_left_int _ ih => obtain ⟨d⟩ := ih; exact ⟨.and_elim_left_int d⟩
  | and_elim_right_int _ ih => obtain ⟨d⟩ := ih; exact ⟨.and_elim_right_int d⟩
  | bot_elim φ _ ih => obtain ⟨d⟩ := ih; exact ⟨.bot_elim φ d⟩
  | all_int_int _ ih => obtain ⟨d⟩ := ih; exact ⟨.all_int_int d⟩
  | all_elim_int φ t _ ih => obtain ⟨d⟩ := ih; exact ⟨.all_elim_int φ t d⟩
  | and_elim_class_left _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.and_elim_class_left d₁ d₂⟩
  | and_elim_class_right _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.and_elim_class_right d₁ d₂⟩
  | and_int_class _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂; exact ⟨.and_int_class d₁ d₂⟩
  | all_elim_class φ t _ ih => obtain ⟨d⟩ := ih; exact ⟨.all_elim_class φ t d⟩
  | all_int_class _ ih => obtain ⟨d⟩ := ih; exact ⟨.all_int_class d⟩

/-- Context weakening on derivation trees `NEKProof`. -/
def mono {n : ℕ} {Γ Δ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (d : NEKProof Γ φ) (hsub : Γ ⊆ Δ) : NEKProof Δ φ :=
  match d with
  | .hyp hmem => .hyp (hsub hmem)
  | .imp_int_int d => .imp_int_int (d.mono (Set.insert_subset_insert hsub))
  | .imp_elim_int d₁ d₂ => .imp_elim_int (d₁.mono hsub) (d₂.mono hsub)
  | .or_int_left_int φ ψ d => .or_int_left_int φ ψ (d.mono hsub)
  | .or_int_right_int φ ψ d => .or_int_right_int φ ψ (d.mono hsub)
  | .or_elim_int d₁ d₂ d₃ =>
    .or_elim_int (d₁.mono hsub) (d₂.mono (Set.insert_subset_insert hsub))
      (d₃.mono (Set.insert_subset_insert hsub))
  | .ex_int_int φ t d => .ex_int_int φ t (d.mono hsub)
  | .ex_elim_int d₁ d₂ =>
    .ex_elim_int (d₁.mono hsub) (d₂.mono (Set.insert_subset_insert (Set.image_mono hsub)))
  | .imp_int_class d =>
    .imp_int_class (d.mono (Set.insert_subset_insert (Set.insert_subset_insert hsub)))
  | .imp_elim_class d₁ d₂ d₃ => .imp_elim_class (d₁.mono hsub) (d₂.mono hsub) (d₃.mono hsub)
  | .or_int_class d =>
    .or_int_class (d.mono (Set.insert_subset_insert (Set.insert_subset_insert hsub)))
  | .or_elim_class d₁ d₂ d₃ => .or_elim_class (d₁.mono hsub) (d₂.mono hsub) (d₃.mono hsub)
  | .ex_int_class d => .ex_int_class (d.mono (Set.insert_subset_insert hsub))
  | .ex_elim_class d₁ d₂ => .ex_elim_class (d₁.mono hsub) (d₂.mono hsub)
  | .atom_int_class R ts d => .atom_int_class R ts (d.mono (Set.insert_subset_insert hsub))
  | .atom_elim_class R ts d₁ d₂ => .atom_elim_class R ts (d₁.mono hsub) (d₂.mono hsub)
  | .and_int_int d₁ d₂ => .and_int_int (d₁.mono hsub) (d₂.mono hsub)
  | .and_elim_left_int d => .and_elim_left_int (d.mono hsub)
  | .and_elim_right_int d => .and_elim_right_int (d.mono hsub)
  | .bot_elim φ d => .bot_elim φ (d.mono hsub)
  | .all_int_int d => .all_int_int (d.mono (Set.image_mono hsub))
  | .all_elim_int φ t d => .all_elim_int φ t (d.mono hsub)
  | .and_elim_class_left d₁ d₂ => .and_elim_class_left (d₁.mono hsub) (d₂.mono hsub)
  | .and_elim_class_right d₁ d₂ => .and_elim_class_right (d₁.mono hsub) (d₂.mono hsub)
  | .and_int_class d₁ d₂ =>
    .and_int_class (d₁.mono (Set.insert_subset_insert hsub))
      (d₂.mono (Set.insert_subset_insert hsub))
  | .all_elim_class φ t d => .all_elim_class φ t (d.mono hsub)
  | .all_int_class d => .all_int_class (d.mono (Set.insert_subset_insert hsub))

private theorem image_substBound_weakenLast_proof {n m : ℕ} (Γ : Set (NEKFormula L α n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    (fun χ : NEKFormula L α (n + 1) ↦ χ.substBound (liftSubst σ)) ''
        (NEKFormula.weakenLast '' Γ) =
      NEKFormula.weakenLast '' ((fun ψ : NEKFormula L α n ↦ ψ.substBound σ) '' Γ) := by
  ext χ; simp [NEKFormula.weakenLast_substBound]

/-- Simultaneous bound-variable substitution on derivation trees `NEKProof`. -/
def substBound {n m : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (d : NEKProof Γ φ) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    NEKProof ((fun ψ ↦ ψ.substBound σ) '' Γ) (φ.substBound σ) :=
  match d with
  | .hyp hmem => .hyp (Set.mem_image_of_mem _ hmem)
  | .imp_int_int d => .imp_int_int (by simpa only [Set.image_insert_eq] using d.substBound σ)
  | .imp_elim_int d₁ d₂ => .imp_elim_int (d₁.substBound σ) (d₂.substBound σ)
  | .or_int_left_int φ ψ d => .or_int_left_int (φ.substBound σ) (ψ.substBound σ) (d.substBound σ)
  | .or_int_right_int φ ψ d => .or_int_right_int (φ.substBound σ) (ψ.substBound σ) (d.substBound σ)
  | .or_elim_int d₁ d₂ d₃ =>
    .or_elim_int (d₁.substBound σ) (by simpa only [Set.image_insert_eq] using d₂.substBound σ)
      (by simpa only [Set.image_insert_eq] using d₃.substBound σ)
  | .ex_int_int φ t d =>
    .ex_int_int (φ.substBound (liftSubst σ)) (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (NEKFormula.substLast_substBound φ σ t ▸ d.substBound σ)
  | .ex_elim_int (Γ := Γ') (φ := φ) d₁ d₂ =>
    have hctx : (fun χ : NEKFormula L α (n + 1) ↦ χ.substBound (liftSubst σ)) ''
        (insert φ (NEKFormula.weakenLast '' Γ')) =
        insert (φ.substBound (liftSubst σ))
          (NEKFormula.weakenLast '' ((fun ψ ↦ ψ.substBound σ) '' Γ')) := by
      rw [Set.image_insert_eq, image_substBound_weakenLast_proof]
    .ex_elim_int (d₁.substBound σ)
      (NEKFormula.weakenLast_substBound _ σ ▸ (hctx ▸ d₂.substBound (liftSubst σ)))
  | .imp_int_class d => .imp_int_class (by simpa only [Set.image_insert_eq,
      NEKFormula.substBound_neg, NEKFormula.substBound_bot] using d.substBound σ)
  | .imp_elim_class d₁ d₂ d₃ =>
    .imp_elim_class (d₁.substBound σ) (d₂.substBound σ) (d₃.substBound σ)
  | .or_int_class d => .or_int_class (by simpa only [Set.image_insert_eq,
      NEKFormula.substBound_neg, NEKFormula.substBound_bot] using d.substBound σ)
  | .or_elim_class d₁ d₂ d₃ => .or_elim_class (d₁.substBound σ) (d₂.substBound σ) (d₃.substBound σ)
  | .ex_int_class d => .ex_int_class (by simpa only [Set.image_insert_eq, NEKFormula.substBound_all,
      NEKFormula.substBound_neg, NEKFormula.substBound_bot] using d.substBound σ)
  | .ex_elim_class d₁ d₂ => .ex_elim_class (d₁.substBound σ) (d₂.substBound σ)
  | .atom_int_class R ts d => .atom_int_class R _ (by
      simpa only [Set.image_insert_eq, NEKFormula.substBound_atom, NEKFormula.substBound_neg,
        NEKFormula.substBound_bot] using d.substBound σ)
  | .atom_elim_class R ts d₁ d₂ =>
    .atom_elim_class R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (d₁.substBound σ) (d₂.substBound σ)
  | .and_int_int d₁ d₂ => .and_int_int (d₁.substBound σ) (d₂.substBound σ)
  | .and_elim_left_int d => .and_elim_left_int (d.substBound σ)
  | .and_elim_right_int d => .and_elim_right_int (d.substBound σ)
  | .bot_elim φ d => .bot_elim (φ.substBound σ) (d.substBound σ)
  | .all_int_int (Γ := Γ') d =>
    .all_int_int (image_substBound_weakenLast_proof Γ' σ ▸ d.substBound (liftSubst σ))
  | .all_elim_int φ t d =>
    NEKFormula.substLast_substBound φ σ t ▸
      .all_elim_int (φ.substBound (liftSubst σ))
        (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) (d.substBound σ)
  | .and_elim_class_left d₁ d₂ => .and_elim_class_left (d₁.substBound σ) (d₂.substBound σ)
  | .and_elim_class_right d₁ d₂ => .and_elim_class_right (d₁.substBound σ) (d₂.substBound σ)
  | .and_int_class d₁ d₂ => .and_int_class
      (by simpa only [Set.image_insert_eq, NEKFormula.substBound_neg, NEKFormula.substBound_bot]
        using d₁.substBound σ)
      (by simpa only [Set.image_insert_eq, NEKFormula.substBound_neg, NEKFormula.substBound_bot]
        using d₂.substBound σ)
  | .all_elim_class φ t d =>
    have hconcl : (φ.substLast t).neg.neg.substBound σ =
        ((φ.substBound (liftSubst σ)).substLast
          (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))).neg.neg := by
      rw [NEKFormula.substBound_neg, NEKFormula.substBound_neg, NEKFormula.substLast_substBound]
    hconcl ▸ .all_elim_class (φ.substBound (liftSubst σ))
      (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) (d.substBound σ)
  | .all_int_class d => .all_int_class (by
      simpa only [Set.image_insert_eq, NEKFormula.substBound_ex, NEKFormula.substBound_neg,
        NEKFormula.substBound_bot] using d.substBound σ)

private def weakenLast {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (d : NEKProof Γ φ) : NEKProof (NEKFormula.weakenLast '' Γ) φ.weakenLast :=
  d.substBound (fun i ↦ &(Fin.castSucc i))

private theorem graft_insert {n : ℕ} {Γ Δ : Set (NEKFormula L α n)} {ψ : NEKFormula L α n}
    (h : ∀ ξ ∈ Γ, ξ = ψ ∨ ξ ∈ Δ) (θ : NEKFormula L α n) :
    ∀ ξ ∈ insert θ Γ, ξ = ψ ∨ ξ ∈ insert θ Δ := fun ξ hξ ↦
  (Set.mem_insert_iff.mp hξ).elim (fun h1 ↦ Or.inr (h1 ▸ Set.mem_insert _ _))
    (fun hΓ ↦ (h ξ hΓ).imp_right (Set.mem_insert_of_mem _))

private theorem graft_image_weaken {n : ℕ} {Γ Δ : Set (NEKFormula L α n)} {ψ : NEKFormula L α n}
    (h : ∀ ξ ∈ Γ, ξ = ψ ∨ ξ ∈ Δ) :
    ∀ ξ ∈ NEKFormula.weakenLast '' Γ, ξ = ψ.weakenLast ∨ ξ ∈ NEKFormula.weakenLast '' Δ := by
  rintro _ ⟨η, hη, rfl⟩
  exact (h η hη).elim (fun h1 ↦ Or.inl (congrArg NEKFormula.weakenLast h1))
    (fun hΔ ↦ Or.inr (Set.mem_image_of_mem _ hΔ))

/-- Prawitz proof-tree grafting: replaces every open hypothesis leaf `ψ` in `d₀` by the derivation
tree `d : NEKProof Δ ψ` and maps all remaining hypotheses into `Δ`. -/
noncomputable def graft {n : ℕ} {Γ Δ : Set (NEKFormula L α n)} {ψ χ : NEKFormula L α n}
    (d : NEKProof Δ ψ) (h : ∀ ξ ∈ Γ, ξ = ψ ∨ ξ ∈ Δ) : NEKProof Γ χ → NEKProof Δ χ
  | .hyp hmem => by
    classical
    exact if h1 : χ = ψ then h1 ▸ d else .hyp ((h χ hmem).resolve_left h1)
  | .imp_int_int (φ := φ) d₁ =>
    .imp_int_int (graft (d.mono (Set.subset_insert φ Δ)) (graft_insert h φ) d₁)
  | .imp_elim_int d₁ d₂ => .imp_elim_int (graft d h d₁) (graft d h d₂)
  | .or_int_left_int φ ψ' d₁ => .or_int_left_int φ ψ' (graft d h d₁)
  | .or_int_right_int φ ψ' d₁ => .or_int_right_int φ ψ' (graft d h d₁)
  | .or_elim_int (φ := φ) (ψ := ψ') d₁ d₂ d₃ =>
    .or_elim_int (graft d h d₁) (graft (d.mono (Set.subset_insert φ Δ)) (graft_insert h φ) d₂)
      (graft (d.mono (Set.subset_insert ψ' Δ)) (graft_insert h ψ') d₃)
  | .ex_int_int φ t d₁ => .ex_int_int φ t (graft d h d₁)
  | .ex_elim_int (φ := φ) d₁ d₂ => .ex_elim_int (graft d h d₁)
      (graft (d.weakenLast.mono (Set.subset_insert φ _)) (graft_insert (graft_image_weaken h) φ) d₂)
  | .imp_int_class (φ := φ) (ψ := ψ') d₁ => .imp_int_class
      (graft (d.mono (Set.Subset.trans (Set.subset_insert ψ'.neg Δ) (Set.subset_insert φ _)))
        (graft_insert (graft_insert h ψ'.neg) φ) d₁)
  | .imp_elim_class d₁ d₂ d₃ => .imp_elim_class (graft d h d₁) (graft d h d₂) (graft d h d₃)
  | .or_int_class (φ := φ) (ψ := ψ') d₁ => .or_int_class
      (graft (d.mono (Set.Subset.trans (Set.subset_insert ψ'.neg Δ) (Set.subset_insert φ.neg _)))
        (graft_insert (graft_insert h ψ'.neg) φ.neg) d₁)
  | .or_elim_class d₁ d₂ d₃ => .or_elim_class (graft d h d₁) (graft d h d₂) (graft d h d₃)
  | .ex_int_class (φ := φ) d₁ => .ex_int_class
      (graft (d.mono (Set.subset_insert (.all .int φ.neg) Δ)) (graft_insert h (.all .int φ.neg)) d₁)
  | .ex_elim_class d₁ d₂ => .ex_elim_class (graft d h d₁) (graft d h d₂)
  | .atom_int_class R ts d₁ => .atom_int_class R ts
      (graft (d.mono (Set.subset_insert (NEKFormula.atom .int R ts).neg Δ))
        (graft_insert h (NEKFormula.atom .int R ts).neg) d₁)
  | .atom_elim_class R ts d₁ d₂ => .atom_elim_class R ts (graft d h d₁) (graft d h d₂)
  | .and_int_int d₁ d₂ => .and_int_int (graft d h d₁) (graft d h d₂)
  | .and_elim_left_int d₁ => .and_elim_left_int (graft d h d₁)
  | .and_elim_right_int d₁ => .and_elim_right_int (graft d h d₁)
  | .bot_elim φ d₁ => .bot_elim φ (graft d h d₁)
  | .all_int_int d₁ => .all_int_int (graft d.weakenLast (graft_image_weaken h) d₁)
  | .all_elim_int φ t d₁ => .all_elim_int φ t (graft d h d₁)
  | .and_elim_class_left d₁ d₂ => .and_elim_class_left (graft d h d₁) (graft d h d₂)
  | .and_elim_class_right d₁ d₂ => .and_elim_class_right (graft d h d₁) (graft d h d₂)
  | .and_int_class (φ := φ) (ψ := ψ') d₁ d₂ =>
    .and_int_class (graft (d.mono (Set.subset_insert φ.neg Δ)) (graft_insert h φ.neg) d₁)
      (graft (d.mono (Set.subset_insert ψ'.neg Δ)) (graft_insert h ψ'.neg) d₂)
  | .all_elim_class φ t d₁ => .all_elim_class φ t (graft d h d₁)
  | .all_int_class (φ := φ) d₁ => .all_int_class
      (graft (d.mono (Set.subset_insert (NEKFormula.ex .int φ.neg) Δ))
        (graft_insert h (NEKFormula.ex .int φ.neg)) d₁)

/-- Harmonic `β`-reduction contractum for `∀_c` (Section 6): given
`d : NEKProof (insert (∃_i x ¬A(x)) Γ) ⊥`, constructs `NEKProof Γ ¬¬A(t/x)` by introducing
`∃_i x ¬A(x)` from `[¬A(t/x)]`, grafting `d`, and discharging `[¬A(t/x)]`. -/
@[expose] noncomputable def nek_all_class_beta_reduce {n : ℕ} {Γ : Set (NEKFormula L α n)}
    (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n))
    (d : NEKProof (insert (NEKFormula.ex .int φ.neg) Γ) .bot) :
    NEKProof Γ (φ.substLast t).neg.neg :=
  .imp_int_int
    (graft (.ex_int_int φ.neg t (.hyp (Set.mem_insert _ _)))
      (fun _ hξ ↦ (Set.mem_insert_iff.mp hξ).imp_right (Set.mem_insert_of_mem _)) d)

/-- Definitional unfolding lemma for `NEKProof.nek_all_class_beta_reduce`. -/
theorem nek_all_class_beta_reduce_def {n : ℕ} {Γ : Set (NEKFormula L α n)}
    (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n))
    (d : NEKProof (insert (NEKFormula.ex .int φ.neg) Γ) .bot) :
    nek_all_class_beta_reduce φ t d =
      .imp_int_int
        (graft (.ex_int_int φ.neg t (.hyp (Set.mem_insert _ _)))
          (fun _ hξ ↦ (Set.mem_insert_iff.mp hξ).imp_right (Set.mem_insert_of_mem _)) d) := rfl

/-- One-step harmonic `β`-reduction on `NEKProof` trees, contracting maximal `∀_c`-int / `∀_c`-elim
redexes while preserving hypotheses `Γ` and conclusion `φ`. -/
@[expose] noncomputable def betaReduceStep {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α n} : NEKProof Γ φ → NEKProof Γ φ
  | .hyp h => .hyp h
  | .imp_int_int d => .imp_int_int d.betaReduceStep
  | .imp_elim_int d₁ d₂ => .imp_elim_int d₁.betaReduceStep d₂.betaReduceStep
  | .or_int_left_int φ ψ d => .or_int_left_int φ ψ d.betaReduceStep
  | .or_int_right_int φ ψ d => .or_int_right_int φ ψ d.betaReduceStep
  | .or_elim_int d₁ d₂ d₃ => .or_elim_int d₁.betaReduceStep d₂.betaReduceStep d₃.betaReduceStep
  | .ex_int_int φ t d => .ex_int_int φ t d.betaReduceStep
  | .ex_elim_int d₁ d₂ => .ex_elim_int d₁.betaReduceStep d₂.betaReduceStep
  | .imp_int_class d => .imp_int_class d.betaReduceStep
  | .imp_elim_class d₁ d₂ d₃ =>
    .imp_elim_class d₁.betaReduceStep d₂.betaReduceStep d₃.betaReduceStep
  | .or_int_class d => .or_int_class d.betaReduceStep
  | .or_elim_class d₁ d₂ d₃ => .or_elim_class d₁.betaReduceStep d₂.betaReduceStep d₃.betaReduceStep
  | .ex_int_class d => .ex_int_class d.betaReduceStep
  | .ex_elim_class d₁ d₂ => .ex_elim_class d₁.betaReduceStep d₂.betaReduceStep
  | .atom_int_class R ts d => .atom_int_class R ts d.betaReduceStep
  | .atom_elim_class R ts d₁ d₂ => .atom_elim_class R ts d₁.betaReduceStep d₂.betaReduceStep
  | .and_int_int d₁ d₂ => .and_int_int d₁.betaReduceStep d₂.betaReduceStep
  | .and_elim_left_int d => .and_elim_left_int d.betaReduceStep
  | .and_elim_right_int d => .and_elim_right_int d.betaReduceStep
  | .bot_elim φ d => .bot_elim φ d.betaReduceStep
  | .all_int_int d => .all_int_int d.betaReduceStep
  | .all_elim_int φ t d => .all_elim_int φ t d.betaReduceStep
  | .and_elim_class_left d₁ d₂ => .and_elim_class_left d₁.betaReduceStep d₂.betaReduceStep
  | .and_elim_class_right d₁ d₂ => .and_elim_class_right d₁.betaReduceStep d₂.betaReduceStep
  | .and_int_class d₁ d₂ => .and_int_class d₁.betaReduceStep d₂.betaReduceStep
  | .all_elim_class φ t (.all_int_class d) => nek_all_class_beta_reduce φ t d
  | .all_elim_class φ t d => .all_elim_class φ t d.betaReduceStep
  | .all_int_class d => .all_int_class d.betaReduceStep

/-- Harmonic `β`-reduction contracts a maximal `∀_c`-int / `∀_c`-elim detour directly to
`nek_all_class_beta_reduce`. -/
@[simp] theorem betaReduceStep_all_elim_int_class {n : ℕ} {Γ : Set (NEKFormula L α n)}
    (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n))
    (d : NEKProof (insert (NEKFormula.ex .int φ.neg) Γ) .bot) :
    (NEKProof.all_elim_class φ t (.all_int_class d)).betaReduceStep =
      nek_all_class_beta_reduce φ t d := rfl

end NEKProof

namespace NEKDerives

section Structural

variable {L : Language.{u, v}} {α : Type w}

/-- Context monotonicity (weakening) for `NEKDerives`. -/
theorem mono {n : ℕ} {Γ Δ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives Γ φ) (hsub : Γ ⊆ Δ) : NEKDerives Δ φ :=
  let ⟨d⟩ := NEKProof.nonempty_of_derives h; (d.mono hsub).toDerives

/-- Admissibility of cut in `NEKDerives`. -/
theorem cut {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n}
    (hφ : NEKDerives Γ φ) (hψ : NEKDerives (insert φ Γ) ψ) : NEKDerives Γ ψ :=
  imp_elim_int (imp_int_int hψ) hφ

/-- Simultaneous bound-variable substitution preserves `NEKDerives`. -/
theorem substBoundDerives {n m : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives Γ φ) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    NEKDerives ((fun ψ ↦ ψ.substBound σ) '' Γ) (φ.substBound σ) :=
  let ⟨d⟩ := NEKProof.nonempty_of_derives h; (d.substBound σ).toDerives

/-- Adding a fresh outermost bound variable preserves `NEKDerives`. -/
theorem weakenDerives {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives Γ φ) : NEKDerives (NEKFormula.weakenLast '' Γ) φ.weakenLast := by
  simpa only [← NEKFormula.weakenLast_def] using h.substBoundDerives (fun i ↦ &(Fin.castSucc i))

/-- Instantiating the outermost bound variable with a term preserves `NEKDerives`. -/
theorem substLastDerives {n : ℕ} {Γ : Set (NEKFormula L α (n + 1))} {φ : NEKFormula L α (n + 1)}
    (h : NEKDerives Γ φ) (t : L.Term (α ⊕ Fin n)) :
    NEKDerives ((fun ψ ↦ ψ.substLast t) '' Γ) (φ.substLast t) := by
  simpa only [← NEKFormula.substLast_def] using h.substBoundDerives (Fin.snoc (fun i ↦ &i) t)

/-- Derived negation introduction rule in `NEK`. -/
theorem neg_int {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives (insert φ Γ) .bot) : NEKDerives Γ φ.neg := by
  rw [NEKFormula.neg_def]; exact imp_int_int h

/-- Derived negation elimination rule in `NEK`. -/
theorem neg_elim {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h₁ : NEKDerives Γ φ.neg) (h₂ : NEKDerives Γ φ) : NEKDerives Γ .bot := by
  rw [NEKFormula.neg_def] at h₁; exact imp_elim_int h₁ h₂

/-- Derived double-negation introduction rule `Γ ⊢_NEK φ → Γ ⊢_NEK ¬¬φ`. -/
theorem double_neg_intro {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives Γ φ) : NEKDerives Γ φ.neg.neg :=
  neg_int (neg_elim (hyp (Set.mem_insert _ _)) (h.mono (Set.subset_insert _ _)))

/-- Derived triple-negation elimination rule `Γ ⊢_NEK ¬¬¬φ → Γ ⊢_NEK ¬φ`. -/
theorem triple_neg_elim {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives Γ φ.neg.neg.neg) : NEKDerives Γ φ.neg :=
  neg_int (neg_elim (h.mono (Set.subset_insert _ _)) (double_neg_intro (hyp (Set.mem_insert _ _))))

end Structural

end NEKDerives

section EmbeddingAndConjunction

open NEKDerives

variable {L : Language.{u, v}} {α : Type w}

private theorem insert_empty_eq_singleton {n : ℕ} (φ : NEKFormula L α n) :
    insert φ (∅ : Set (NEKFormula L α n)) = {φ} := by ext; simp

/-- Every derivation in Prawitz's `NE` embeds faithfully into `NEK` via `NEFormula.toNEK`. -/
theorem neDerives_imp_nekDerives {n : ℕ} {Γ : Set (NEFormula L α n)} {φ : NEFormula L α n}
    (h : NEDerives Γ φ) : NEKDerives (NEFormula.toNEK '' Γ) φ.toNEK := by
  induction h with
  | hyp hmem => exact hyp (Set.mem_image_of_mem _ hmem)
  | imp_int_int _ ih =>
    simpa only [NEFormula.toNEK_imp] using
      imp_int_int (by simpa only [Set.image_insert_eq] using ih)
  | imp_elim_int _ _ ih₁ ih₂ =>
    exact imp_elim_int (by simpa only [NEFormula.toNEK_imp] using ih₁) ih₂
  | or_int_left_int φ ψ _ ih =>
    simpa only [NEFormula.toNEK_or] using or_int_left_int φ.toNEK ψ.toNEK ih
  | or_int_right_int φ ψ _ ih =>
    simpa only [NEFormula.toNEK_or] using or_int_right_int φ.toNEK ψ.toNEK ih
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ =>
    exact or_elim_int (by simpa only [NEFormula.toNEK_or] using ih₁)
      (by simpa only [Set.image_insert_eq] using ih₂)
      (by simpa only [Set.image_insert_eq] using ih₃)
  | ex_int_int φ t _ ih =>
    simpa only [NEFormula.toNEK_ex] using
      ex_int_int φ.toNEK t (by simpa only [NEFormula.toNEK_substLast] using ih)
  | ex_elim_int _ _ ih₁ ih₂ =>
    refine ex_elim_int (by simpa only [NEFormula.toNEK_ex] using ih₁) ?_
    simpa only [Set.image_insert_eq, Set.image_image, NEFormula.toNEK_weakenLast] using ih₂
  | imp_int_class _ ih =>
    simpa only [NEFormula.toNEK_imp] using imp_int_class
      (by simpa only [NEFormula.toNEK_neg, NEFormula.toNEK_bot, Set.image_insert_eq] using ih)
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    exact imp_elim_class (by simpa only [NEFormula.toNEK_imp] using ih₁) ih₂
      (by simpa only [NEFormula.toNEK_neg] using ih₃)
  | or_int_class _ ih =>
    simpa only [NEFormula.toNEK_or] using or_int_class
      (by simpa only [NEFormula.toNEK_neg, NEFormula.toNEK_bot, Set.image_insert_eq] using ih)
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    exact or_elim_class (by simpa only [NEFormula.toNEK_or] using ih₁)
      (by simpa only [NEFormula.toNEK_neg] using ih₂)
      (by simpa only [NEFormula.toNEK_neg] using ih₃)
  | ex_int_class _ ih =>
    simpa only [NEFormula.toNEK_ex] using ex_int_class
      (by simpa only [NEFormula.toNEK_all, NEFormula.toNEK_neg, NEFormula.toNEK_bot,
        Set.image_insert_eq] using ih)
  | ex_elim_class _ _ ih₁ ih₂ =>
    exact ex_elim_class (by simpa only [NEFormula.toNEK_ex] using ih₁)
      (by simpa only [NEFormula.toNEK_all, NEFormula.toNEK_neg] using ih₂)
  | atom_int_class R ts _ ih =>
    simpa only [NEFormula.toNEK_atom] using atom_int_class R ts
      (by simpa only [NEFormula.toNEK_atom, NEFormula.toNEK_neg, NEFormula.toNEK_bot,
        Set.image_insert_eq] using ih)
  | atom_elim_class R ts _ _ ih₁ ih₂ =>
    exact atom_elim_class R ts (by simpa only [NEFormula.toNEK_atom] using ih₁)
      (by simpa only [NEFormula.toNEK_atom, NEFormula.toNEK_neg] using ih₂)
  | and_int _ _ ih₁ ih₂ => simpa only [NEFormula.toNEK_and] using and_int_int ih₁ ih₂
  | and_elim_left _ ih => exact and_elim_left_int (by simpa only [NEFormula.toNEK_and] using ih)
  | and_elim_right _ ih => exact and_elim_right_int (by simpa only [NEFormula.toNEK_and] using ih)
  | bot_elim φ _ ih => exact bot_elim φ.toNEK (by simpa only [NEFormula.toNEK_bot] using ih)
  | all_int _ ih =>
    simpa only [NEFormula.toNEK_all] using
      all_int_int (by simpa only [Set.image_image, NEFormula.toNEK_weakenLast] using ih)
  | all_elim φ t _ ih =>
    simpa only [NEFormula.toNEK_substLast] using
      all_elim_int φ.toNEK t (by simpa only [NEFormula.toNEK_all] using ih)

/-- Lemma 1 (Section 4): `Γ, B ∧_c C ⊢_NEK ¬¬(B ∧_i C)`. -/
theorem nek_and_class_double_neg_and_int {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ ψ : NEKFormula L α n} :
    NEKDerives (insert (φ.and .class ψ) Γ) (φ.and .int ψ).neg.neg := by
  apply neg_int
  refine and_elim_class_right (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (neg_int ?_)
  refine and_elim_class_left
    (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) (neg_int ?_)
  exact neg_elim
    (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (and_int_int (hyp (Set.mem_insert _ _)) (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

/-- Singleton form of Lemma 1: `{B ∧_c C} ⊢_NEK ¬¬(B ∧_i C)`. -/
theorem nek_and_class_double_neg_and_int_singleton {n : ℕ} {φ ψ : NEKFormula L α n} :
    NEKDerives ({φ.and .class ψ} : Set (NEKFormula L α n)) (φ.and .int ψ).neg.neg :=
  insert_empty_eq_singleton _ ▸ nek_and_class_double_neg_and_int

/-- Lemma 2 (Section 4): `Γ, B ∧_i C ⊢_NEK B ∧_c C`. -/
theorem nek_and_int_imp_and_class {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ ψ : NEKFormula L α n} :
    NEKDerives (insert (φ.and .int ψ) Γ) (φ.and .class ψ) := by
  apply and_int_class
  · exact neg_elim (hyp (Set.mem_insert _ _))
      (and_elim_left_int (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · exact neg_elim (hyp (Set.mem_insert _ _))
      (and_elim_right_int (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

/-- Singleton form of Lemma 2: `{B ∧_i C} ⊢_NEK B ∧_c C`. -/
theorem nek_and_int_imp_and_class_singleton {n : ℕ} {φ ψ : NEKFormula L α n} :
    NEKDerives ({φ.and .int ψ} : Set (NEKFormula L α n)) (φ.and .class ψ) :=
  insert_empty_eq_singleton _ ▸ nek_and_int_imp_and_class

/-- Corollary 1 (Section 4): `Γ, ¬(B ∧_c C) ⊢_NEK ¬(B ∧_i C)`. -/
theorem nek_neg_and_class_imp_neg_and_int {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ ψ : NEKFormula L α n} :
    NEKDerives (insert (φ.and .class ψ).neg Γ) (φ.and .int ψ).neg :=
  neg_int (neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) nek_and_int_imp_and_class)

/-- Singleton form of Corollary 1: `{¬(B ∧_c C)} ⊢_NEK ¬(B ∧_i C)`. -/
theorem nek_neg_and_class_imp_neg_and_int_singleton {n : ℕ} {φ ψ : NEKFormula L α n} :
    NEKDerives ({(φ.and .class ψ).neg} : Set (NEKFormula L α n)) (φ.and .int ψ).neg :=
  insert_empty_eq_singleton _ ▸ nek_neg_and_class_imp_neg_and_int

/-- Non-idempotence of classical conjunction (Section 4, Footnote 10):
`Γ, A ∧_c A ⊢_NEK ¬¬A`. -/
theorem nek_and_class_self_double_neg {n : ℕ} {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n} :
    NEKDerives (insert (φ.and .class φ) Γ) φ.neg.neg :=
  neg_int (and_elim_class_left (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (hyp (Set.mem_insert _ _)))

/-- Singleton form of Footnote 10: `{A ∧_c A} ⊢_NEK ¬¬A`. -/
theorem nek_and_class_self_double_neg_singleton {n : ℕ} {φ : NEKFormula L α n} :
    NEKDerives ({φ.and .class φ} : Set (NEKFormula L α n)) φ.neg.neg :=
  insert_empty_eq_singleton _ ▸ nek_and_class_self_double_neg

end EmbeddingAndConjunction

section UniversalQuantifier

open NEKDerives

variable {L : Language.{u, v}} {α : Type w}

private theorem liftLast_neg_nek {n : ℕ} (φ : NEKFormula L α (n + 1)) :
    φ.neg.liftLast = φ.liftLast.neg := by
  rw [NEKFormula.liftLast_def, NEKFormula.substBound_neg, ← NEKFormula.liftLast_def]

private theorem ex_int_neg_all_int_bot {n : ℕ} {Δ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α (n + 1)} (hex : .ex .int φ.neg ∈ Δ) (hall : .all .int φ ∈ Δ) :
    NEKDerives Δ .bot := by
  refine ex_elim_int (hyp hex) ?_
  rw [NEKFormula.weakenLast_bot]
  have hmem : NEKFormula.all .int φ.liftLast ∈ insert φ.neg (NEKFormula.weakenLast '' Δ) :=
    Set.mem_insert_of_mem _ (Set.mem_image_of_mem NEKFormula.weakenLast hall)
  have hφ : NEKDerives (insert φ.neg (NEKFormula.weakenLast '' Δ)) φ := by
    simpa only [NEKFormula.substLast_liftLast_last] using
      all_elim_int φ.liftLast (&(Fin.last n)) (hyp hmem)
  exact neg_elim (hyp (Set.mem_insert _ _)) hφ

/-- Section 6: `Γ, ¬∀_c x A(x) ⊢_NEK ∃_c x ¬A(x)`. -/
theorem nek_neg_all_class_imp_ex_class_neg {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α (n + 1)} :
    NEKDerives (insert (NEKFormula.all .class φ).neg Γ) (.ex .class φ.neg) := by
  apply ex_int_class
  refine neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (all_int_class ?_)
  refine ex_elim_int (hyp (Set.mem_insert _ _)) ?_
  rw [NEKFormula.weakenLast_bot]
  have hmem : NEKFormula.all .int φ.neg.neg.liftLast ∈
      insert φ.neg (NEKFormula.weakenLast '' insert (.ex .int φ.neg)
        (insert (.all .int φ.neg.neg) (insert (NEKFormula.all .class φ).neg Γ))) :=
    Set.mem_insert_of_mem _
      (Set.mem_image_of_mem NEKFormula.weakenLast (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hdneg : NEKDerives
      (insert φ.neg (NEKFormula.weakenLast '' insert (.ex .int φ.neg)
        (insert (.all .int φ.neg.neg) (insert (NEKFormula.all .class φ).neg Γ))))
      φ.neg.neg := by
    simpa only [liftLast_neg_nek, NEKFormula.substLast_neg,
      NEKFormula.substLast_liftLast_last] using
      all_elim_int φ.neg.neg.liftLast (&(Fin.last n)) (hyp hmem)
  exact neg_elim hdneg (hyp (Set.mem_insert _ _))

/-- Singleton form of `nek_neg_all_class_imp_ex_class_neg`:
`{¬∀_c x A(x)} ⊢_NEK ∃_c x ¬A(x)`. -/
theorem nek_neg_all_class_imp_ex_class_neg_singleton {n : ℕ} {φ : NEKFormula L α (n + 1)} :
    NEKDerives ({(NEKFormula.all .class φ).neg} : Set (NEKFormula L α n)) (.ex .class φ.neg) :=
  insert_empty_eq_singleton _ ▸ nek_neg_all_class_imp_ex_class_neg

/-- Glivenko's second theorem for the classical universal quantifier (Section 6):
`Γ, ¬∀_c x A(x) ⊢_NEK ¬∀_i x A(x)`. -/
theorem nek_neg_all_class_imp_neg_all_int {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α (n + 1)} :
    NEKDerives (insert (NEKFormula.all .class φ).neg Γ) (NEKFormula.all .int φ).neg :=
  neg_int <| neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) <| all_int_class <|
    ex_int_neg_all_int_bot (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- Singleton form of Glivenko's second theorem for `∀_c`:
`{¬∀_c x A(x)} ⊢_NEK ¬∀_i x A(x)`. -/
theorem nek_neg_all_class_imp_neg_all_int_singleton {n : ℕ} {φ : NEKFormula L α (n + 1)} :
    NEKDerives ({(NEKFormula.all .class φ).neg} : Set (NEKFormula L α n))
      (NEKFormula.all .int φ).neg :=
  insert_empty_eq_singleton _ ▸ nek_neg_all_class_imp_neg_all_int

/-- Theorem 8, item 1 (Section 6): if `Γ, ¬∀_i x A(x) ⊢_NEK ⊥`, then `Γ ⊢_NEK ∀_c x A(x)`. -/
theorem nek_neg_all_int_bot_imp_all_class {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α (n + 1)}
    (h : NEKDerives (insert (NEKFormula.all .int φ).neg Γ) .bot) :
    NEKDerives Γ (.all .class φ) :=
  all_int_class <|
    cut (neg_int (ex_int_neg_all_int_bot (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert _ _)))
      (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)))

/-- Section 6: `Γ, ∀_c x A(x) ⊢_NEK ¬∃_i x ¬A(x)`. -/
theorem nek_all_class_imp_neg_ex_int_neg {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α (n + 1)} :
    NEKDerives (insert (NEKFormula.all .class φ) Γ) (NEKFormula.ex .int φ.neg).neg := by
  apply neg_int
  refine ex_elim_int (hyp (Set.mem_insert _ _)) ?_
  rw [NEKFormula.weakenLast_bot]
  have hmem : NEKFormula.all .class φ.liftLast ∈
      insert φ.neg (NEKFormula.weakenLast '' insert (.ex .int φ.neg) (insert (.all .class φ) Γ)) :=
    Set.mem_insert_of_mem _
      (Set.mem_image_of_mem NEKFormula.weakenLast (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hdneg : NEKDerives
      (insert φ.neg (NEKFormula.weakenLast '' insert (.ex .int φ.neg) (insert (.all .class φ) Γ)))
      φ.neg.neg := by
    simpa only [NEKFormula.substLast_liftLast_last] using
      all_elim_class φ.liftLast (&(Fin.last n)) (hyp hmem)
  exact neg_elim hdneg (hyp (Set.mem_insert _ _))

/-- Section 6: `Γ, ¬∃_i x ¬A(x) ⊢_NEK ∀_c x A(x)`. -/
theorem nek_neg_ex_int_neg_imp_all_class {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α (n + 1)} :
    NEKDerives (insert (NEKFormula.ex .int φ.neg).neg Γ) (.all .class φ) :=
  all_int_class
    (neg_elim (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (hyp (Set.mem_insert _ _)))

/-- Deductive equivalence of `∀_c x A(x)` and `¬∃_i x ¬A(x)` in `NEK` (Section 6):
`Γ ⊢_NEK ∀_c x A(x) ↔ Γ ⊢_NEK ¬∃_i x ¬A(x)`. -/
theorem nek_all_class_iff_neg_ex_int_neg {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ : NEKFormula L α (n + 1)} :
    NEKDerives Γ (.all .class φ) ↔ NEKDerives Γ (NEKFormula.ex .int φ.neg).neg :=
  ⟨fun h ↦ cut h nek_all_class_imp_neg_ex_int_neg,
   fun h ↦ cut h nek_neg_ex_int_neg_imp_all_class⟩

end UniversalQuantifier

end Papers.arxiv_2605_02450
