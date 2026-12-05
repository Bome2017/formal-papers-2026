module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Lawrence
   S. Moss, "Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem",
   arXiv:2606.31862, https://arxiv.org/abs/2606.31862, DOI: https://doi.org/10.4204/EPTCS.447.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

/-!
# Modal Measurable Language $\mathcal{L}_\sigma$ and Proof Systems $\mathsf{K}_\sigma$ and
$\mathsf{MLS}$

This module formalizes the syntax, uniform substitution, Hilbert-style proof systems
$\mathsf{K}_\sigma \oplus \mathrm{Ax}$ and $\mathsf{MLS} \oplus \mathrm{Ax}$ (including the
countable join rule and the Infinite Descending Chain rule `(IDC)`), and the derived Boolean,
infinitary, and modal calculus for modal measurable logics.

## Main declarations

- `Formula`: inductive syntax of the modal measurable language $\mathcal{L}_\sigma$ with atomic
  propositions indexed by $\mathbb{N}$, negation, countable disjunction, and possibility $\Diamond$.
- `Formula.or`, `Formula.top`, `Formula.bot`, `Formula.and`, `Formula.imp`, `Formula.iff`,
  `Formula.bigAnd`, `Formula.box`: derived propositional, infinitary, and necessity connectives.
- `Formula.subst`: uniform substitution of formulas for propositional variables.
- `Provable`, `KSigmaProvable`, `MLSProvable`: derivability in
  $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ and $\mathsf{MLS} \oplus \mathrm{Ax}$.
- `ProvEquiv`, `provEquiv_equivalence`: provable bi-implication equivalence relation on formulas.
- `prov_bigAnd_elim`, `prov_rule_bigAnd`, `prov_necessitation`, `prov_box_bigAnd_iff`,
  `prov_diamond_bot_iff`: derived infinitary conjunction and modal rules.

## Source correspondence

- `aiml.tex` (Section 3):
  - Definition 3.1 (`aiml.tex:342-355`): `Formula`, `Formula.or`, `Formula.top`, `Formula.bot`,
    `Formula.and`, `Formula.imp`, `Formula.iff`, `Formula.bigAnd`, `Formula.box`.
  - Definition 3.2 (`def:logic`, `aiml.tex:357-391`): `Provable`, `KSigmaProvable`, `MLSProvable`.
  - Derived rules (`aiml.tex:393-404`): `prov_bigAnd_elim`, `prov_rule_bigAnd`,
    `prov_necessitation`, `prov_box_bigAnd_iff`.

## Formalization Notes

- Definition 3.1 (`aiml.tex:353`) writes $\bot := p \vee \neg p$ (which defines $\top$ rather than
  $\bot$). Here `Formula.top` is defined as `Formula.or (.var 0) (.neg (.var 0))` and
  `Formula.bot` as `Formula.neg Formula.top`; see `Papers.arxiv_2606_31862.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2606_31862

/-! ### Formulas and derived connectives of $\mathcal{L}_\sigma$ -/

/-- Formulas of the modal measurable language $\mathcal{L}_\sigma$, built from countably many
propositional variables `var p` (`p : ℕ`), negation `neg`, countable disjunction `bigOr`, and
possibility `diamond`. -/
inductive Formula : Type where
  /-- Propositional variable $p_n$. -/
  | var : ℕ → Formula
  /-- Classical negation $\neg \varphi$. -/
  | neg : Formula → Formula
  /-- Countable disjunction $\bigvee_{n \in \mathbb{N}} \varphi_n$. -/
  | bigOr : (ℕ → Formula) → Formula
  /-- Possibility modality $\Diamond \varphi$. -/
  | diamond : Formula → Formula

namespace Formula

/-- Binary disjunction $\varphi \vee \psi := \bigvee(\varphi, \psi, \psi, \dots)$. -/
def or (φ ψ : Formula) : Formula :=
  bigOr fun n ↦ if n = 0 then φ else ψ

lemma or_def (φ ψ : Formula) : or φ ψ = bigOr fun n ↦ if n = 0 then φ else ψ := rfl

/-- Verum $\top := p_0 \vee \neg p_0$. -/
def top : Formula :=
  or (var 0) (neg (var 0))

lemma top_def : top = or (var 0) (neg (var 0)) := rfl

/-- Falsum $\bot := \neg \top$. -/
def bot : Formula :=
  neg top

lemma bot_def : bot = neg top := rfl

/-- Binary conjunction $\varphi \wedge \psi := \neg(\neg \varphi \vee \neg \psi)$. -/
def and (φ ψ : Formula) : Formula :=
  neg (or (neg φ) (neg ψ))

lemma and_def (φ ψ : Formula) : and φ ψ = neg (or (neg φ) (neg ψ)) := rfl

/-- Material implication $\varphi \to \psi := \neg \varphi \vee \psi$. -/
def imp (φ ψ : Formula) : Formula :=
  or (neg φ) ψ

lemma imp_def (φ ψ : Formula) : imp φ ψ = or (neg φ) ψ := rfl

/-- Bi-implication
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \wedge (\psi \to \varphi)$. -/
def iff (φ ψ : Formula) : Formula :=
  and (imp φ ψ) (imp ψ φ)

lemma iff_def (φ ψ : Formula) : iff φ ψ = and (imp φ ψ) (imp ψ φ) := rfl

/-- Countable conjunction $\bigwedge_{n \in \mathbb{N}} \varphi_n :=
\neg \bigvee_{n \in \mathbb{N}} \neg \varphi_n$. -/
def bigAnd (φ : ℕ → Formula) : Formula :=
  neg (bigOr fun n ↦ neg (φ n))

lemma bigAnd_def (φ : ℕ → Formula) : bigAnd φ = neg (bigOr fun n ↦ neg (φ n)) := rfl

/-- Necessity modality $\Box \varphi := \neg \Diamond \neg \varphi$. -/
def box (φ : Formula) : Formula :=
  neg (diamond (neg φ))

lemma box_def (φ : Formula) : box φ = neg (diamond (neg φ)) := rfl

/-- Uniform substitution $\varphi[\sigma]$ replacing each propositional variable $p$ by
$\sigma(p)$. -/
def subst (σ : ℕ → Formula) : Formula → Formula
  | var p => σ p
  | neg φ => neg (φ.subst σ)
  | bigOr φ => bigOr fun n ↦ (φ n).subst σ
  | diamond φ => diamond (φ.subst σ)

@[simp]
lemma subst_var (σ : ℕ → Formula) (p : ℕ) : (var p).subst σ = σ p := rfl

@[simp]
lemma subst_neg (σ : ℕ → Formula) (φ : Formula) : (neg φ).subst σ = neg (φ.subst σ) := rfl

@[simp]
lemma subst_bigOr (σ : ℕ → Formula) (φ : ℕ → Formula) :
    (bigOr φ).subst σ = bigOr fun n ↦ (φ n).subst σ := rfl

@[simp]
lemma subst_diamond (σ : ℕ → Formula) (φ : Formula) :
    (diamond φ).subst σ = diamond (φ.subst σ) := rfl

@[simp]
lemma subst_or (σ : ℕ → Formula) (φ ψ : Formula) :
    (or φ ψ).subst σ = or (φ.subst σ) (ψ.subst σ) := by
  simp only [or, subst_bigOr]
  congr 1
  ext n
  split_ifs <;> rfl

@[simp]
lemma subst_and (σ : ℕ → Formula) (φ ψ : Formula) :
    (and φ ψ).subst σ = and (φ.subst σ) (ψ.subst σ) := by
  simp only [and, subst_neg, subst_or]

@[simp]
lemma subst_imp (σ : ℕ → Formula) (φ ψ : Formula) :
    (imp φ ψ).subst σ = imp (φ.subst σ) (ψ.subst σ) := by
  simp only [imp, subst_or, subst_neg]

@[simp]
lemma subst_iff (σ : ℕ → Formula) (φ ψ : Formula) :
    (iff φ ψ).subst σ = iff (φ.subst σ) (ψ.subst σ) := by
  simp only [iff, subst_and, subst_imp]

@[simp]
lemma subst_bigAnd (σ : ℕ → Formula) (φ : ℕ → Formula) :
    (bigAnd φ).subst σ = bigAnd fun n ↦ (φ n).subst σ := by
  simp only [bigAnd, subst_neg, subst_bigOr]

@[simp]
lemma subst_box (σ : ℕ → Formula) (φ : Formula) :
    (box φ).subst σ = box (φ.subst σ) := by
  simp only [box, subst_neg, subst_diamond]

@[simp]
lemma subst_id (φ : Formula) : φ.subst var = φ := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | bigOr _ ih => simp [ih]
  | diamond _ ih => simp [ih]

end Formula

/-! ### Proof systems $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ and
$\mathsf{MLS} \oplus \mathrm{Ax}$ -/

/-- Derivability in $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ (`hasIDC = false`) and
$\mathsf{MLS} \oplus \mathrm{Ax}$ (`hasIDC = true`). -/
inductive Provable (hasIDC : Bool) (Ax : Set Formula) : Formula → Prop where
  /-- Substitution instances of axioms in $\mathrm{Ax}$. -/
  | ax_mem {φ : Formula} : φ ∈ Ax → ∀ σ : ℕ → Formula, Provable hasIDC Ax (φ.subst σ)
  /-- Propositional axiom K: $\varphi \to (\psi \to \varphi)$. -/
  | ax_k (φ ψ : Formula) : Provable hasIDC Ax (φ.imp (ψ.imp φ))
  /-- Propositional axiom S:
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | ax_s (φ ψ χ : Formula) :
      Provable hasIDC Ax ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Contraposition axiom: $(\neg \varphi \to \neg \psi) \to (\psi \to \varphi)$. -/
  | ax_contra (φ ψ : Formula) :
      Provable hasIDC Ax (((Formula.neg φ).imp (Formula.neg ψ)).imp (ψ.imp φ))
  /-- Left disjunction introduction: $\varphi \to (\varphi \vee \psi)$. -/
  | ax_or_left (φ ψ : Formula) : Provable hasIDC Ax (φ.imp (φ.or ψ))
  /-- Right disjunction introduction: $\psi \to (\varphi \vee \psi)$. -/
  | ax_or_right (φ ψ : Formula) : Provable hasIDC Ax (ψ.imp (φ.or ψ))
  /-- Disjunction elimination:
  $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \vee \psi) \to \chi))$. -/
  | ax_or_elim (φ ψ χ : Formula) :
      Provable hasIDC Ax ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Countable disjunction introduction: $\varphi_k \to \bigvee_{n \in \mathbb{N}} \varphi_n$. -/
  | ax_bigOr_intro (φ : ℕ → Formula) (k : ℕ) :
      Provable hasIDC Ax ((φ k).imp (Formula.bigOr φ))
  /-- Countable additivity of $\Diamond$:
  $\Diamond(\bigvee_{n \in \mathbb{N}} \varphi_n) \leftrightarrow
  \bigvee_{n \in \mathbb{N}} \Diamond \varphi_n$. -/
  | ax_diamond_bigOr (φ : ℕ → Formula) :
      Provable hasIDC Ax
        ((Formula.diamond (Formula.bigOr φ)).iff (Formula.bigOr fun n ↦ Formula.diamond (φ n)))
  /-- Modus ponens: from $\varphi \to \psi$ and $\varphi$, deduce $\psi$. -/
  | mp {φ ψ : Formula} :
      Provable hasIDC Ax (φ.imp ψ) → Provable hasIDC Ax φ → Provable hasIDC Ax ψ
  /-- Countable join rule: from $\varphi_n \to \psi$ for all $n$, deduce
  $(\bigvee_{n \in \mathbb{N}} \varphi_n) \to \psi$. -/
  | rule_bigOr {φ : ℕ → Formula} {ψ : Formula} :
      (∀ n : ℕ, Provable hasIDC Ax ((φ n).imp ψ)) →
      Provable hasIDC Ax ((Formula.bigOr φ).imp ψ)
  /-- Modal normality rule: from $\neg \varphi$, deduce $\neg \Diamond \varphi$. -/
  | rule_diamond_neg {φ : Formula} :
      Provable hasIDC Ax (Formula.neg φ) → Provable hasIDC Ax (Formula.neg φ.diamond)
  /-- Modal monotonicity rule: from $\varphi \to \psi$, deduce
  $\Diamond \varphi \to \Diamond \psi$. -/
  | rule_diamond_mono {φ ψ : Formula} :
      Provable hasIDC Ax (φ.imp ψ) → Provable hasIDC Ax (φ.diamond.imp ψ.diamond)
  /-- Infinite Descending Chain rule `(IDC)` in $\mathsf{MLS} \oplus \mathrm{Ax}$:
  from $\neg \bigwedge_{n \in \mathbb{N}} \varphi_n$ and $\varphi_{n+1} \to \varphi_n$ for all $n$,
  deduce $\neg \bigwedge_{n \in \mathbb{N}} \Diamond \varphi_n$. -/
  | rule_idc (h : hasIDC = true) {φ : ℕ → Formula} :
      Provable hasIDC Ax (Formula.neg (Formula.bigAnd φ)) →
      (∀ n : ℕ, Provable hasIDC Ax ((φ (n + 1)).imp (φ n))) →
      Provable hasIDC Ax (Formula.neg (Formula.bigAnd fun n ↦ Formula.diamond (φ n)))

/-- Derivability in $\sigma$-modal logic $\mathsf{K}_\sigma \oplus \mathrm{Ax}$. -/
abbrev KSigmaProvable (Ax : Set Formula) (φ : Formula) : Prop :=
  Provable false Ax φ

/-- Derivability in Modal Loomis–Sikorski logic $\mathsf{MLS} \oplus \mathrm{Ax}$. -/
abbrev MLSProvable (Ax : Set Formula) (φ : Formula) : Prop :=
  Provable true Ax φ

/-- Every theorem of $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ is also a theorem of
$\mathsf{MLS} \oplus \mathrm{Ax}$. -/
theorem KSigmaProvable.toMLSProvable {Ax : Set Formula} {φ : Formula}
    (h : KSigmaProvable Ax φ) : MLSProvable Ax φ := by
  induction h with
  | ax_mem hAx σ => exact .ax_mem hAx σ
  | ax_k ψ χ => exact .ax_k ψ χ
  | ax_s ψ χ θ => exact .ax_s ψ χ θ
  | ax_contra ψ χ => exact .ax_contra ψ χ
  | ax_or_left ψ χ => exact .ax_or_left ψ χ
  | ax_or_right ψ χ => exact .ax_or_right ψ χ
  | ax_or_elim ψ χ θ => exact .ax_or_elim ψ χ θ
  | ax_bigOr_intro ψ k => exact .ax_bigOr_intro ψ k
  | ax_diamond_bigOr ψ => exact .ax_diamond_bigOr ψ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | rule_bigOr _ ih => exact .rule_bigOr ih
  | rule_diamond_neg _ ih => exact .rule_diamond_neg ih
  | rule_diamond_mono _ ih => exact .rule_diamond_mono ih
  | rule_idc h => cases h

/-! ### Classical propositional, infinitary, and modal derived calculus -/

section DerivedCalculus

variable {hasIDC : Bool} {Ax : Set Formula}

lemma prov_imp_refl (φ : Formula) : Provable hasIDC Ax (φ.imp φ) := by
  have h1 : Provable hasIDC Ax (φ.imp ((φ.imp φ).imp φ)) := .ax_k φ (φ.imp φ)
  have h2 : Provable hasIDC Ax ((φ.imp ((φ.imp φ).imp φ)).imp
      ((φ.imp (φ.imp φ)).imp (φ.imp φ))) := .ax_s φ (φ.imp φ) φ
  exact .mp (.mp h2 h1) (.ax_k φ φ)

lemma prov_imp_trans {φ ψ χ : Formula}
    (h1 : Provable hasIDC Ax (φ.imp ψ)) (h2 : Provable hasIDC Ax (ψ.imp χ)) :
    Provable hasIDC Ax (φ.imp χ) := by
  have h3 : Provable hasIDC Ax (φ.imp (ψ.imp χ)) := .mp (.ax_k (ψ.imp χ) φ) h2
  exact .mp (.mp (.ax_s φ ψ χ) h3) h1

lemma prov_imp_swap {φ ψ χ : Formula}
    (h : Provable hasIDC Ax (φ.imp (ψ.imp χ))) :
    Provable hasIDC Ax (ψ.imp (φ.imp χ)) := by
  have h1 : Provable hasIDC Ax ((φ.imp ψ).imp (φ.imp χ)) := .mp (.ax_s φ ψ χ) h
  have h2 : Provable hasIDC Ax (ψ.imp ((φ.imp ψ).imp (φ.imp χ))) :=
    .mp (.ax_k ((φ.imp ψ).imp (φ.imp χ)) ψ) h1
  exact .mp (.mp (.ax_s ψ (φ.imp ψ) (φ.imp χ)) h2) (.ax_k ψ φ)

lemma prov_ex_falso (φ ψ : Formula) : Provable hasIDC Ax ((Formula.neg φ).imp (φ.imp ψ)) :=
  prov_imp_trans (.ax_k (Formula.neg φ) (Formula.neg ψ)) (.ax_contra ψ φ)

lemma prov_clavius (φ : Formula) : Provable hasIDC Ax (((Formula.neg φ).imp φ).imp φ) := by
  let α := (Formula.neg φ).imp φ
  have h1 : Provable hasIDC Ax ((Formula.neg φ).imp (φ.imp (Formula.neg α))) :=
    prov_ex_falso φ (Formula.neg α)
  have h2 : Provable hasIDC Ax (α.imp ((Formula.neg φ).imp (Formula.neg α))) :=
    .mp (.ax_s (Formula.neg φ) φ (Formula.neg α)) h1
  have h3 : Provable hasIDC Ax (α.imp (α.imp φ)) :=
    prov_imp_trans h2 (.ax_contra φ α)
  exact .mp (.mp (.ax_s α α φ) h3) (prov_imp_refl α)

lemma prov_dne (φ : Formula) : Provable hasIDC Ax ((Formula.neg (Formula.neg φ)).imp φ) := by
  have h1 : Provable hasIDC Ax ((Formula.neg (Formula.neg φ)).imp ((Formula.neg φ).imp φ)) :=
    prov_ex_falso (Formula.neg φ) φ
  exact prov_imp_trans h1 (prov_clavius φ)

lemma prov_dni (φ : Formula) : Provable hasIDC Ax (φ.imp (Formula.neg (Formula.neg φ))) :=
  .mp (.ax_contra (Formula.neg (Formula.neg φ)) φ) (prov_dne (Formula.neg φ))

lemma prov_contrapos {φ ψ : Formula}
    (h : Provable hasIDC Ax (φ.imp ψ)) :
    Provable hasIDC Ax ((Formula.neg ψ).imp (Formula.neg φ)) := by
  have h1 : Provable hasIDC Ax ((Formula.neg (Formula.neg φ)).imp (Formula.neg (Formula.neg ψ))) :=
    prov_imp_trans (prov_dne φ) (prov_imp_trans h (prov_dni ψ))
  exact .mp (.ax_contra (Formula.neg φ) (Formula.neg ψ)) h1

lemma prov_or_elim {φ ψ χ : Formula}
    (h1 : Provable hasIDC Ax (φ.imp χ)) (h2 : Provable hasIDC Ax (ψ.imp χ)) :
    Provable hasIDC Ax ((φ.or ψ).imp χ) :=
  .mp (.mp (.ax_or_elim φ ψ χ) h1) h2

lemma prov_or_comm (φ ψ : Formula) : Provable hasIDC Ax ((φ.or ψ).imp (ψ.or φ)) :=
  prov_or_elim (.ax_or_right ψ φ) (.ax_or_left ψ φ)

lemma prov_lem (φ : Formula) : Provable hasIDC Ax (φ.or (Formula.neg φ)) := by
  have h1 : Provable hasIDC Ax ((Formula.neg (φ.or (Formula.neg φ))).imp (Formula.neg φ)) :=
    prov_contrapos (.ax_or_left φ (Formula.neg φ))
  have h2 : Provable hasIDC Ax ((Formula.neg (φ.or (Formula.neg φ))).imp (φ.or (Formula.neg φ))) :=
    prov_imp_trans h1 (.ax_or_right φ (Formula.neg φ))
  exact .mp (prov_clavius (φ.or (Formula.neg φ))) h2

lemma prov_top : Provable hasIDC Ax Formula.top :=
  prov_lem (Formula.var 0)

lemma prov_imp_top (φ : Formula) : Provable hasIDC Ax (φ.imp Formula.top) :=
  .mp (.ax_k Formula.top φ) prov_top

lemma prov_bot_imp (φ : Formula) : Provable hasIDC Ax (Formula.bot.imp φ) :=
  .mp (prov_imp_swap (prov_ex_falso Formula.top φ)) prov_top

lemma prov_and_intro {φ ψ χ : Formula}
    (h1 : Provable hasIDC Ax (χ.imp φ)) (h2 : Provable hasIDC Ax (χ.imp ψ)) :
    Provable hasIDC Ax (χ.imp (φ.and ψ)) := by
  have hn1 : Provable hasIDC Ax ((Formula.neg φ).imp (Formula.neg χ)) := prov_contrapos h1
  have hn2 : Provable hasIDC Ax ((Formula.neg ψ).imp (Formula.neg χ)) := prov_contrapos h2
  have hor : Provable hasIDC Ax (((Formula.neg φ).or (Formula.neg ψ)).imp (Formula.neg χ)) :=
    prov_or_elim hn1 hn2
  exact prov_imp_trans (prov_dni χ) (prov_contrapos hor)

lemma prov_and_elim_left (φ ψ : Formula) : Provable hasIDC Ax ((φ.and ψ).imp φ) :=
  prov_imp_trans (prov_contrapos (.ax_or_left (Formula.neg φ) (Formula.neg ψ))) (prov_dne φ)

lemma prov_and_elim_right (φ ψ : Formula) : Provable hasIDC Ax ((φ.and ψ).imp ψ) :=
  prov_imp_trans (prov_contrapos (.ax_or_right (Formula.neg φ) (Formula.neg ψ))) (prov_dne ψ)

lemma prov_iff_intro {φ ψ : Formula}
    (h1 : Provable hasIDC Ax (φ.imp ψ)) (h2 : Provable hasIDC Ax (ψ.imp φ)) :
    Provable hasIDC Ax (φ.iff ψ) := by
  have hall : Provable hasIDC Ax (Formula.top.imp (φ.iff ψ)) :=
    prov_and_intro (.mp (.ax_k (φ.imp ψ) Formula.top) h1)
      (.mp (.ax_k (ψ.imp φ) Formula.top) h2)
  exact .mp hall prov_top

lemma prov_iff_mp {φ ψ : Formula}
    (h : Provable hasIDC Ax (φ.iff ψ)) : Provable hasIDC Ax (φ.imp ψ) :=
  .mp (prov_and_elim_left (φ.imp ψ) (ψ.imp φ)) h

lemma prov_iff_mpr {φ ψ : Formula}
    (h : Provable hasIDC Ax (φ.iff ψ)) : Provable hasIDC Ax (ψ.imp φ) :=
  .mp (prov_and_elim_right (φ.imp ψ) (ψ.imp φ)) h

lemma prov_iff_refl (φ : Formula) : Provable hasIDC Ax (φ.iff φ) :=
  prov_iff_intro (prov_imp_refl φ) (prov_imp_refl φ)

lemma prov_iff_symm {φ ψ : Formula}
    (h : Provable hasIDC Ax (φ.iff ψ)) : Provable hasIDC Ax (ψ.iff φ) :=
  prov_iff_intro (prov_iff_mpr h) (prov_iff_mp h)

lemma prov_iff_trans {φ ψ χ : Formula}
    (h1 : Provable hasIDC Ax (φ.iff ψ)) (h2 : Provable hasIDC Ax (ψ.iff χ)) :
    Provable hasIDC Ax (φ.iff χ) :=
  prov_iff_intro (prov_imp_trans (prov_iff_mp h1) (prov_iff_mp h2))
    (prov_imp_trans (prov_iff_mpr h2) (prov_iff_mpr h1))

lemma prov_imp_of_or {φ ψ : Formula}
    (h : Provable hasIDC Ax ((Formula.neg φ).or ψ)) : Provable hasIDC Ax (φ.imp ψ) :=
  .mp (prov_or_elim (prov_ex_falso φ ψ) (.ax_k ψ φ)) h

lemma prov_or_of_imp {φ ψ : Formula}
    (h : Provable hasIDC Ax (φ.imp ψ)) : Provable hasIDC Ax ((Formula.neg φ).or ψ) := by
  have h1 : Provable hasIDC Ax (φ.imp ((Formula.neg φ).or ψ)) :=
    prov_imp_trans h (.ax_or_right (Formula.neg φ) ψ)
  have h2 : Provable hasIDC Ax (((Formula.neg φ).or φ).imp ((Formula.neg φ).or ψ)) :=
    prov_or_elim (.ax_or_left (Formula.neg φ) ψ) h1
  exact .mp h2 (.mp (prov_or_comm φ (Formula.neg φ)) (prov_lem φ))

lemma prov_or_assoc_left (φ ψ χ : Formula) :
    Provable hasIDC Ax (((φ.or ψ).or χ).imp (φ.or (ψ.or χ))) :=
  prov_or_elim
    (prov_or_elim (.ax_or_left φ (ψ.or χ))
      (prov_imp_trans (.ax_or_left ψ χ) (.ax_or_right φ (ψ.or χ))))
    (prov_imp_trans (.ax_or_right ψ χ) (.ax_or_right φ (ψ.or χ)))

lemma prov_or_assoc_right (φ ψ χ : Formula) :
    Provable hasIDC Ax ((φ.or (ψ.or χ)).imp ((φ.or ψ).or χ)) :=
  prov_or_elim
    (prov_imp_trans (.ax_or_left φ ψ) (.ax_or_left (φ.or ψ) χ))
    (prov_or_elim
      (prov_imp_trans (.ax_or_right φ ψ) (.ax_or_left (φ.or ψ) χ))
      (.ax_or_right (φ.or ψ) χ))

lemma prov_distrib_and_or (φ ψ χ : Formula) :
    Provable hasIDC Ax ((φ.and (ψ.or χ)).imp ((φ.and ψ).or (φ.and χ))) := by
  let goal := (φ.and ψ).or (φ.and χ)
  have hψ1 : Provable hasIDC Ax ((φ.and ψ).imp goal) := .ax_or_left (φ.and ψ) (φ.and χ)
  have hψ2 : Provable hasIDC Ax (ψ.imp (φ.imp goal)) := by
    have hstep : Provable hasIDC Ax (φ.imp ((Formula.neg (φ.and ψ)).imp (Formula.neg ψ))) := by
      have hd : Provable hasIDC Ax
          ((Formula.neg (φ.and ψ)).imp ((Formula.neg φ).or (Formula.neg ψ))) :=
        prov_dne ((Formula.neg φ).or (Formula.neg ψ))
      have hor1 : Provable hasIDC Ax ((Formula.neg φ).imp (φ.imp (Formula.neg ψ))) :=
        prov_ex_falso φ (Formula.neg ψ)
      have hor2 : Provable hasIDC Ax ((Formula.neg ψ).imp (φ.imp (Formula.neg ψ))) :=
        .ax_k (Formula.neg ψ) φ
      exact prov_imp_swap (prov_imp_trans hd (prov_or_elim hor1 hor2))
    have hc : Provable hasIDC Ax (φ.imp (ψ.imp (φ.and ψ))) :=
      prov_imp_trans hstep (.ax_contra (φ.and ψ) ψ)
    have hlift : Provable hasIDC Ax ((φ.imp (φ.and ψ)).imp (φ.imp goal)) :=
      .mp (.ax_s φ (φ.and ψ) goal) (.mp (.ax_k ((φ.and ψ).imp goal) φ) hψ1)
    exact prov_imp_trans (prov_imp_swap hc) hlift
  have hχ1 : Provable hasIDC Ax ((φ.and χ).imp goal) := .ax_or_right (φ.and ψ) (φ.and χ)
  have hχ2 : Provable hasIDC Ax (χ.imp (φ.imp goal)) := by
    have hstep : Provable hasIDC Ax (φ.imp ((Formula.neg (φ.and χ)).imp (Formula.neg χ))) := by
      have hd : Provable hasIDC Ax
          ((Formula.neg (φ.and χ)).imp ((Formula.neg φ).or (Formula.neg χ))) :=
        prov_dne ((Formula.neg φ).or (Formula.neg χ))
      have hor1 : Provable hasIDC Ax ((Formula.neg φ).imp (φ.imp (Formula.neg χ))) :=
        prov_ex_falso φ (Formula.neg χ)
      have hor2 : Provable hasIDC Ax ((Formula.neg χ).imp (φ.imp (Formula.neg χ))) :=
        .ax_k (Formula.neg χ) φ
      exact prov_imp_swap (prov_imp_trans hd (prov_or_elim hor1 hor2))
    have hc : Provable hasIDC Ax (φ.imp (χ.imp (φ.and χ))) :=
      prov_imp_trans hstep (.ax_contra (φ.and χ) χ)
    have hlift : Provable hasIDC Ax ((φ.imp (φ.and χ)).imp (φ.imp goal)) :=
      .mp (.ax_s φ (φ.and χ) goal) (.mp (.ax_k ((φ.and χ).imp goal) φ) hχ1)
    exact prov_imp_trans (prov_imp_swap hc) hlift
  have hor : Provable hasIDC Ax ((ψ.or χ).imp (φ.imp goal)) := prov_or_elim hψ2 hχ2
  have hsw : Provable hasIDC Ax (φ.imp ((ψ.or χ).imp goal)) := prov_imp_swap hor
  have hand : Provable hasIDC Ax ((φ.and (ψ.or χ)).imp ((ψ.or χ).imp goal)) :=
    prov_imp_trans (prov_and_elim_left φ (ψ.or χ)) hsw
  exact .mp (.mp (.ax_s (φ.and (ψ.or χ)) (ψ.or χ) goal) hand)
    (prov_and_elim_right φ (ψ.or χ))

lemma prov_distrib_or_and (φ ψ χ : Formula) :
    Provable hasIDC Ax ((φ.or (ψ.and χ)).imp ((φ.or ψ).and (φ.or χ))) :=
  prov_or_elim
    (prov_and_intro (.ax_or_left φ ψ) (.ax_or_left φ χ))
    (prov_and_intro
      (prov_imp_trans (prov_and_elim_left ψ χ) (.ax_or_right φ ψ))
      (prov_imp_trans (prov_and_elim_right ψ χ) (.ax_or_right φ χ)))

lemma prov_not_and_self (φ : Formula) :
    Provable hasIDC Ax ((φ.and (Formula.neg φ)).imp Formula.bot) := by
  have h : Provable hasIDC Ax
      (Formula.top.imp ((Formula.neg φ).or (Formula.neg (Formula.neg φ)))) :=
    .mp (.ax_k ((Formula.neg φ).or (Formula.neg (Formula.neg φ))) Formula.top)
      (prov_lem (Formula.neg φ))
  exact prov_contrapos h

/-- Derived countable conjunction elimination (`aiml.tex:396`):
$(\bigwedge_{n \in \mathbb{N}} \varphi_n) \to \varphi_k$. -/
theorem prov_bigAnd_elim (φ : ℕ → Formula) (k : ℕ) :
    Provable hasIDC Ax ((Formula.bigAnd φ).imp (φ k)) :=
  prov_imp_trans (prov_contrapos (.ax_bigOr_intro (fun n ↦ Formula.neg (φ n)) k)) (prov_dne (φ k))

/-- Derived countable conjunction introduction rule (`aiml.tex:400`):
if $\psi \to \varphi_n$ is provable for every $n \in \mathbb{N}$, then
$\psi \to \bigwedge_{n \in \mathbb{N}} \varphi_n$ is provable. -/
theorem prov_rule_bigAnd {ψ : Formula} {φ : ℕ → Formula}
    (h : ∀ n : ℕ, Provable hasIDC Ax (ψ.imp (φ n))) :
    Provable hasIDC Ax (ψ.imp (Formula.bigAnd φ)) := by
  have hor : Provable hasIDC Ax ((Formula.bigOr fun n ↦ Formula.neg (φ n)).imp (Formula.neg ψ)) :=
    .rule_bigOr fun n ↦ prov_contrapos (h n)
  exact prov_imp_trans (prov_dni ψ) (prov_contrapos hor)

/-- Modal monotonicity for $\Box$: from $\varphi \to \psi$, deduce $\Box \varphi \to \Box \psi$. -/
theorem prov_box_mono {φ ψ : Formula}
    (h : Provable hasIDC Ax (φ.imp ψ)) :
    Provable hasIDC Ax (φ.box.imp ψ.box) :=
  prov_contrapos (.rule_diamond_mono (prov_contrapos h))

/-- Derived modal necessitation rule (`aiml.tex:403`): from $\varphi$, deduce $\Box \varphi$. -/
theorem prov_necessitation {φ : Formula}
    (h : Provable hasIDC Ax φ) : Provable hasIDC Ax φ.box :=
  .rule_diamond_neg (.mp (prov_dni φ) h)

/-- Derived normality of $\Diamond$ at $\bot$: $\Diamond \bot \leftrightarrow \bot$. -/
theorem prov_diamond_bot_iff :
    Provable hasIDC Ax (Formula.bot.diamond.iff Formula.bot) := by
  refine prov_iff_intro ?_ (prov_bot_imp Formula.bot.diamond)
  have hneg : Provable hasIDC Ax (Formula.neg Formula.bot.diamond) :=
    .rule_diamond_neg (.mp (prov_dni Formula.top) prov_top)
  exact .mp (prov_ex_falso Formula.bot.diamond Formula.bot) hneg

/-- Derived countable box distributivity (`aiml.tex:398`):
$\Box(\bigwedge_{n \in \mathbb{N}} \varphi_n) \leftrightarrow
\bigwedge_{n \in \mathbb{N}} \Box \varphi_n$. -/
theorem prov_box_bigAnd_iff (φ : ℕ → Formula) :
    Provable hasIDC Ax
      ((Formula.box (Formula.bigAnd φ)).iff (Formula.bigAnd fun n ↦ Formula.box (φ n))) := by
  refine prov_iff_intro ?_ ?_
  · refine prov_rule_bigAnd fun n ↦ ?_
    exact prov_box_mono (prov_bigAnd_elim φ n)
  · have hdn : Provable hasIDC Ax
        ((Formula.diamond (Formula.neg (Formula.bigAnd φ))).imp
          (Formula.diamond (Formula.bigOr fun n ↦ Formula.neg (φ n)))) :=
      .rule_diamond_mono (prov_dne (Formula.bigOr fun n ↦ Formula.neg (φ n)))
    have hdist : Provable hasIDC Ax
        ((Formula.diamond (Formula.neg (Formula.bigAnd φ))).imp
          (Formula.bigOr fun n ↦ Formula.diamond (Formula.neg (φ n)))) :=
      prov_imp_trans hdn (prov_iff_mp (.ax_diamond_bigOr fun n ↦ Formula.neg (φ n)))
    have hneg_box : Provable hasIDC Ax
        ((Formula.neg (Formula.box (Formula.bigAnd φ))).imp
          (Formula.bigOr fun n ↦ Formula.neg (Formula.box (φ n)))) := by
      refine prov_imp_trans (prov_dne (Formula.diamond (Formula.neg (Formula.bigAnd φ))))
        (prov_imp_trans hdist (.rule_bigOr fun n ↦ ?_))
      exact prov_imp_trans (prov_dni (Formula.diamond (Formula.neg (φ n))))
        (.ax_bigOr_intro (fun k ↦ Formula.neg (Formula.box (φ k))) n)
    exact .mp (.ax_contra (Formula.box (Formula.bigAnd φ))
      (Formula.bigAnd fun n ↦ Formula.box (φ n)))
      (prov_imp_trans hneg_box (prov_dni (Formula.bigOr fun n ↦ Formula.neg (Formula.box (φ n)))))

/-! ### Provable equivalence relation -/

/-- Two formulas are provably equivalent modulo `Provable hasIDC Ax` when
$\varphi \leftrightarrow \psi$ is derivable. -/
def ProvEquiv (hasIDC : Bool) (Ax : Set Formula) (φ ψ : Formula) : Prop :=
  Provable hasIDC Ax (φ.iff ψ)

theorem provEquiv_equivalence (hasIDC : Bool) (Ax : Set Formula) :
    Equivalence (ProvEquiv hasIDC Ax) where
  refl := prov_iff_refl
  symm := prov_iff_symm
  trans := prov_iff_trans

theorem provEquiv_neg {φ ψ : Formula} (h : ProvEquiv hasIDC Ax φ ψ) :
    ProvEquiv hasIDC Ax (Formula.neg φ) (Formula.neg ψ) :=
  prov_iff_intro (prov_contrapos (prov_iff_mpr h)) (prov_contrapos (prov_iff_mp h))

theorem provEquiv_or {φ₁ φ₂ ψ₁ ψ₂ : Formula}
    (h1 : ProvEquiv hasIDC Ax φ₁ φ₂) (h2 : ProvEquiv hasIDC Ax ψ₁ ψ₂) :
    ProvEquiv hasIDC Ax (φ₁.or ψ₁) (φ₂.or ψ₂) :=
  prov_iff_intro
    (prov_or_elim (prov_imp_trans (prov_iff_mp h1) (.ax_or_left φ₂ ψ₂))
      (prov_imp_trans (prov_iff_mp h2) (.ax_or_right φ₂ ψ₂)))
    (prov_or_elim (prov_imp_trans (prov_iff_mpr h1) (.ax_or_left φ₁ ψ₁))
      (prov_imp_trans (prov_iff_mpr h2) (.ax_or_right φ₁ ψ₁)))

theorem provEquiv_bigOr {φ ψ : ℕ → Formula}
    (h : ∀ n : ℕ, ProvEquiv hasIDC Ax (φ n) (ψ n)) :
    ProvEquiv hasIDC Ax (Formula.bigOr φ) (Formula.bigOr ψ) :=
  prov_iff_intro
    (.rule_bigOr fun n ↦ prov_imp_trans (prov_iff_mp (h n)) (.ax_bigOr_intro ψ n))
    (.rule_bigOr fun n ↦ prov_imp_trans (prov_iff_mpr (h n)) (.ax_bigOr_intro φ n))

theorem provEquiv_diamond {φ ψ : Formula} (h : ProvEquiv hasIDC Ax φ ψ) :
    ProvEquiv hasIDC Ax φ.diamond ψ.diamond :=
  prov_iff_intro (.rule_diamond_mono (prov_iff_mp h)) (.rule_diamond_mono (prov_iff_mpr h))

theorem provEquiv_box {φ ψ : Formula} (h : ProvEquiv hasIDC Ax φ ψ) :
    ProvEquiv hasIDC Ax φ.box ψ.box :=
  prov_iff_intro (prov_box_mono (prov_iff_mp h)) (prov_box_mono (prov_iff_mpr h))

end DerivedCalculus

end Papers.arxiv_2606_31862
