module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, Karolina Rożko, Tomasz Skura,
   "A Non-Binary Method for Finding Interpolants: Theory and Practice", arXiv:2603.15876,
   https://arxiv.org/abs/2603.15876. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15876.Defs

/-!
# Clausal and Normal-Form Refutation Systems

This module formalizes the refutation systems of Sections 4 and 5 of Adam Trybus, Karolina Rożko,
and Tomasz Skura, *A Non-Binary Method for Finding Interpolants: Theory and Practice*
(`arXiv:2603.15876`), originating from Skura (2013), pp. 110–115.

## Main definitions

* `Papers.arxiv_2603_15876.ClausalRefutable`: derivability ($\dashv \mathcal{Z} \longrightarrow
  \bot$) in the clausal refutation system (`main.tex:142-166`).
* `Papers.arxiv_2603_15876.NormalFormRefutable`: derivability ($\dashv \mathcal{X}
  \longrightarrow \mathcal{Y}$) in the normal-form refutation system (`main.tex:176-205`).

## Main results

* `clausalRefutable_iff_not_clausalValid`: soundness and completeness of Skura's clausal
  refutation system ($\dashv F \iff F \notin \mathcal{CL}$, `main.tex:138, 166`).
* `normalFormRefutable_iff_not_valid`: soundness and completeness of the normal-form refutation
  system ($\dashv G \iff G \notin \mathcal{CL}$, `main.tex:176-211`).
* `normalFormRefutable_iff_clausalRefutable`: equivalence between normal-form refutation and
  clausal refutation (`main.tex:211`).
-/

public section

namespace Papers.arxiv_2603_15876

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-- Derivability (`⊣ Z ⟶ ⊥`) in the clausal refutation system of Section 4
(`main.tex:142-166`). -/
inductive ClausalRefutable : ClauseSet V → Prop
  /-- Refutation axiom (`main.tex:142`): every clausal normal form of rank `0` not containing the
  empty clause `⊥` is refutable. -/
  | axiom_zero {Z : ClauseSet V} (hrank : rank Z = 0) (hne : ∅ ∉ Z) : ClausalRefutable Z
  /-- Left refutation rule (`main.tex:150`): if `F₁` is refutable, so is `F`. -/
  | rule_left {Z : ClauseSet V} (l : Literal V) (hl : l.1 ∈ splitVars Z)
      (h : ClausalRefutable (clausalSplitLeft Z l)) : ClausalRefutable Z
  /-- Right refutation rule (`main.tex:154`): if `F₂` is refutable, so is `F`. -/
  | rule_right {Z : ClauseSet V} (l : Literal V) (hl : l.1 ∈ splitVars Z)
      (h : ClausalRefutable (clausalSplitRight Z l)) : ClausalRefutable Z

/-- **Soundness of the clausal refutation system**: every refutable clausal normal form is
non-valid (`main.tex:138, 166`). -/
theorem ClausalRefutable.not_clausalValid {Z : ClauseSet V} (h : ClausalRefutable Z) :
    ¬ ClausalValid Z := by
  induction h with
  | axiom_zero hrank hne =>
    intro hval
    obtain ⟨v, hv⟩ := exists_sat_of_rank_zero hrank hne
    exact (clausalValid_iff _).1 hval v hv
  | rule_left l _ _ ih =>
    intro hval
    exact ih ((clausalValid_iff_split _ l).1 hval).1
  | rule_right l _ _ ih =>
    intro hval
    exact ih ((clausalValid_iff_split _ l).1 hval).2

private theorem clausalRefutable_of_not_clausalValid_aux :
    ∀ n : ℕ, ∀ Z : ClauseSet V, rank Z = n → ¬ ClausalValid Z → ClausalRefutable Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Z hrank hnot
    by_cases hzero : n = 0
    · subst hzero
      have hne : ∅ ∉ Z := fun hmem => hnot (clausalValid_of_empty_mem hmem)
      exact ClausalRefutable.axiom_zero hrank hne
    · have hpos : 0 < rank Z := by omega
      have hne_sv : (splitVars Z).Nonempty :=
        Finset.card_pos.1 (rank_eq_card_splitVars Z ▸ hpos)
      obtain ⟨v, hv⟩ := hne_sv
      let l : Literal V := (v, true)
      have hl : l.1 ∈ splitVars Z := hv
      have hsplit := (clausalValid_iff_split Z l).not.1 hnot
      rw [not_and_or] at hsplit
      rcases hsplit with h₁ | h₂
      · exact ClausalRefutable.rule_left l hl
          (ih (rank (clausalSplitLeft Z l)) (hrank ▸ rank_splitLeft_lt hl)
            (clausalSplitLeft Z l) rfl h₁)
      · exact ClausalRefutable.rule_right l hl
          (ih (rank (clausalSplitRight Z l)) (hrank ▸ rank_splitRight_lt hl)
            (clausalSplitRight Z l) rfl h₂)

/-- **Completeness of the clausal refutation system**: every non-valid clausal normal form is
refutable (`main.tex:138, 166`). -/
theorem clausalRefutable_of_not_clausalValid {Z : ClauseSet V} (h : ¬ ClausalValid Z) :
    ClausalRefutable Z :=
  clausalRefutable_of_not_clausalValid_aux (rank Z) Z rfl h

/-- **Soundness and completeness of Skura's clausal refutation system** (`main.tex:138, 166`,
Skura 2013 p. 112): `⊣ (Z ⟶ ⊥)` iff `(Z ⟶ ⊥) ∉ CL`. -/
theorem clausalRefutable_iff_not_clausalValid (Z : ClauseSet V) :
    ClausalRefutable Z ↔ ¬ ClausalValid Z :=
  ⟨ClausalRefutable.not_clausalValid, clausalRefutable_of_not_clausalValid⟩

/-- Derivability (`⊣ X ⟶ Y`) in the normal-form refutation system of Section 5
(`main.tex:176-205`). -/
inductive NormalFormRefutable : NormalForm V → Prop
  /-- Normal-form refutation axiom (`main.tex:176`): every normal form `X ⟶ Y` of rank `0`
  such that `⊥ ∉ X` and `⊤ ∉ Y` is refutable. -/
  | axiom_zero {G : NormalForm V} (hrank : rank G.toClausal = 0)
      (hl : ∅ ∉ G.lhs) (hr : ∅ ∉ G.rhs) : NormalFormRefutable G
  /-- Left normal-form refutation rule (`main.tex:186`): if `G₁` is refutable, so is `G`. -/
  | rule_left {G : NormalForm V} (l : Literal V) (hl : l.1 ∈ splitVars G.toClausal)
      (h : NormalFormRefutable (G.splitLeft l)) : NormalFormRefutable G
  /-- Right normal-form refutation rule (`main.tex:191`): if `G₂` is refutable, so is `G`. -/
  | rule_right {G : NormalForm V} (l : Literal V) (hl : l.1 ∈ splitVars G.toClausal)
      (h : NormalFormRefutable (G.splitRight l)) : NormalFormRefutable G

/-- **Soundness of the normal-form refutation system**: every refutable normal form is non-valid. -/
theorem NormalFormRefutable.not_valid {G : NormalForm V} (h : NormalFormRefutable G) :
    ¬ G.Valid := by
  induction h with
  | axiom_zero hrank hl hr =>
    intro hval
    rcases empty_mem_lhs_or_rhs_of_rank_zero hrank hval with hmem | hmem
    · exact hl hmem
    · exact hr hmem
  | rule_left l _ _ ih =>
    intro hval
    exact ih ((normalFormValid_iff_split _ l).1 hval).1
  | rule_right l _ _ ih =>
    intro hval
    exact ih ((normalFormValid_iff_split _ l).1 hval).2

private theorem normalFormRefutable_of_not_valid_aux :
    ∀ n : ℕ, ∀ G : NormalForm V, rank G.toClausal = n → ¬ G.Valid → NormalFormRefutable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hrank hnot
    by_cases hzero : n = 0
    · subst hzero
      have hneL : ∅ ∉ G.lhs := fun hmem => hnot (NormalForm.valid_of_empty_mem_lhs hmem)
      have hneR : ∅ ∉ G.rhs := fun hmem => hnot (NormalForm.valid_of_empty_mem_rhs hmem)
      exact NormalFormRefutable.axiom_zero hrank hneL hneR
    · have hpos : 0 < rank G.toClausal := by omega
      have hne_sv : (splitVars G.toClausal).Nonempty :=
        Finset.card_pos.1 (rank_eq_card_splitVars G.toClausal ▸ hpos)
      obtain ⟨v, hv⟩ := hne_sv
      let l : Literal V := (v, true)
      have hl : l.1 ∈ splitVars G.toClausal := hv
      have hsplit := (normalFormValid_iff_split G l).not.1 hnot
      rw [not_and_or] at hsplit
      rcases hsplit with h₁ | h₂
      · refine NormalFormRefutable.rule_left l hl
          (ih (rank (G.splitLeft l).toClausal) ?_ (G.splitLeft l) rfl h₁)
        rw [NormalForm.toClausal_splitLeft, ← hrank]
        exact rank_splitLeft_lt hl
      · refine NormalFormRefutable.rule_right l hl
          (ih (rank (G.splitRight l).toClausal) ?_ (G.splitRight l) rfl h₂)
        rw [NormalForm.toClausal_splitRight, ← hrank]
        exact rank_splitRight_lt hl

/-- **Completeness of the normal-form refutation system**: every non-valid normal form is
refutable. -/
theorem normalFormRefutable_of_not_valid {G : NormalForm V} (h : ¬ G.Valid) :
    NormalFormRefutable G :=
  normalFormRefutable_of_not_valid_aux (rank G.toClausal) G rfl h

/-- **Soundness and completeness of the normal-form refutation system** (`main.tex:176-211`):
`⊣ G` iff `G ∉ CL`. -/
theorem normalFormRefutable_iff_not_valid (G : NormalForm V) :
    NormalFormRefutable G ↔ ¬ G.Valid :=
  ⟨NormalFormRefutable.not_valid, normalFormRefutable_of_not_valid⟩

/-- Equivalence between normal-form refutation and clausal refutation (`main.tex:211`). -/
theorem normalFormRefutable_iff_clausalRefutable (G : NormalForm V) :
    NormalFormRefutable G ↔ ClausalRefutable G.toClausal := by
  rw [normalFormRefutable_iff_not_valid, clausalRefutable_iff_not_clausalValid,
    NormalForm.valid_iff_clausalValid]

end Papers.arxiv_2603_15876
