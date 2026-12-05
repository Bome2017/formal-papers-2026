module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "Essence and accident
   modalities meet Belnapian truth values", arXiv:2610.08323 (v1),
   https://arxiv.org/abs/2610.08323v1, DOI: https://doi.org/10.1007/s11225-026-10250-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08323.Semantics

/-!
# Hypersequent Calculus for Belnapian Modal Logic $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$

This module formalizes Definitions 3.1–3.3 and Remarks 1–2 of Yaroslav Petrukhin's paper
"Essence and accident modalities meet Belnapian truth values" (`arXiv:2610.08323v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Hypersequent calculus $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ (`FdeBoxDiaDeriv`,
  `FdeBoxDiaProves`)**: all 33 rules over `RestallS5.Hypersequent (FdeModalFormula P)`, combining
  Restall's 18 $\mathbf{S5}$ rules, the negated atomic axiom `(Ax_¬)` (`axNeg`), and all 14
  falsification rules (`negAndL/R`, `negOrL/R`, `negImpL/R`, `negNegL/R`, `negNonL/R`,
  `negBoxL/R`, `negDiaL/R`), parametrized by `withCut : Bool`.
- **Derived structural rules and additive variants**: `FdeBoxDiaDeriv.cast`, `ewL`, `ewR`, `iwL`,
  `iwR`, `ec`, `axGen`, `weakenCut`, and `FdeBoxDiaProves` lemmas (`weakenCut`, `ec_mem`,
  `icL_mem`, `icR_mem`, `iwLMultiset`, `iwRMultiset`, `icL_add`, `icR_add`, `ecAdd`,
  `of_subHyper`, `andR_add`, `orL_add`, `impL_add`, `negAndL_add`, `negOrR_add`, `negImpR_add`).
- **Direct soundness and non-invertibility of `(Merge)`**: `FdeBoxDiaDeriv.sound_in`,
  `FdeBoxDiaDeriv.sound`, `FdeBoxDiaProves.sound`, `FdeBoxDiaProves.not_proves_empty`,
  `restallMergeNotInvertible`, and `fdeMergeNotInvertible`.

## Source correspondence

- `Essense.tex` (Def 3.1–3.2, L360–406):
  `RestallS5.Sequent`, `RestallS5.Hypersequent`, `RestallS5.Deriv`.
- `Essense.tex` (Remark 1 `\label{RestallRemark}`, L407–429):
  `FdeBoxDiaDeriv.ewL`, `FdeBoxDiaDeriv.ewR`, `FdeBoxDiaDeriv.iwL`, `FdeBoxDiaDeriv.iwR`,
  `FdeBoxDiaDeriv.ec`, `FdeBoxDiaDeriv.axGen`, `restallMergeNotInvertible`,
  `fdeMergeNotInvertible`.
- `Essense.tex` (Def 3.3 & Remark 2, L432–470): `FdeBoxDiaDeriv`,
  `FdeBoxDiaProves`, `fdeBoxDiaProves_def`, `fdeBoxDiaProves_iff`, `FdeBoxDiaDeriv.sound_in`,
  `FdeBoxDiaDeriv.sound`, `FdeBoxDiaProves.sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08323

universe u w

/-! ### Hypersequent Calculus $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ -/

/-- Derivation trees in Petrukhin's hypersequent calculus
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$, obtained from Restall's $\mathbf{S5}$ calculus by
adding `(Ax_¬)` and the 14 negated connective and modal rules, parametrized by
`withCut : Bool`. -/
inductive FdeBoxDiaDeriv {P : Type u} (withCut : Bool) :
    RestallS5.Hypersequent (FdeModalFormula P) → Type u
  /-- Atomic identity axiom `(Ax)`: `p ⇒ p`. -/
  | ax (p : P) : FdeBoxDiaDeriv withCut {⟨{.var p}, {.var p}⟩}
  /-- Negated atomic identity axiom `(Ax_¬)`: `¬p ⇒ ¬p`. -/
  | axNeg (p : P) : FdeBoxDiaDeriv withCut {⟨{.neg (.var p)}, {.neg (.var p)}⟩}
  /-- External weakening `(EW)`: `H₁ ⊢ H₁ | H₂`. -/
  | ew {H₁ : RestallS5.Hypersequent (FdeModalFormula P)}
      (H₂ : RestallS5.Hypersequent (FdeModalFormula P)) :
      FdeBoxDiaDeriv withCut H₁ → FdeBoxDiaDeriv withCut (H₁ + H₂)
  /-- Internal left contraction `(IC⇒)`. -/
  | icL (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Internal right contraction `(⇒IC)`. -/
  | icR (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H)
  /-- Multiplicative cut `(Cut)` (enabled when `withCut = true`). -/
  | cut (hcut : withCut = true) (A : FdeModalFormula P)
      {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H G : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨A ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeBoxDiaDeriv withCut (⟨Γ + Θ, Δ + Λ⟩ ::ₘ (H + G))
  /-- Sequent merging `(Merge)`: `⟨Γ, Δ⟩ | ⟨Θ, Λ⟩ | H ⊢ ⟨Γ + Θ, Δ + Λ⟩ | H`. -/
  | merge {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ + Θ, Δ + Λ⟩ ::ₘ H)
  /-- Left Boolean negation `(~⇒)`. -/
  | nonL (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨.non A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Right Boolean negation `(⇒~)`. -/
  | nonR (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ, .non A ::ₘ Δ⟩ ::ₘ H)
  /-- Left conjunction `(∧⇒)`. -/
  | andL (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ B ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨.and A B ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative right conjunction `(⇒∧)`. -/
  | andR (A B : FdeModalFormula P) {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H G : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Θ, B ::ₘ Λ⟩ ::ₘ G) →
      FdeBoxDiaDeriv withCut (⟨Γ + Θ, .and A B ::ₘ (Δ + Λ)⟩ ::ₘ (H + G))
  /-- Multiplicative left disjunction `(∨⇒)`. -/
  | orL (A B : FdeModalFormula P) {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H G : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨B ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeBoxDiaDeriv withCut (⟨.or A B ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Right disjunction `(⇒∨)`. -/
  | orR (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ B ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ, .or A B ::ₘ Δ⟩ ::ₘ H)
  /-- Multiplicative left implication `(→⇒)`. -/
  | impL (A B : FdeModalFormula P) {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H G : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨B ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeBoxDiaDeriv withCut (⟨.imp A B ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Right implication `(⇒→)`. -/
  | impR (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ Γ, B ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ, .imp A B ::ₘ Δ⟩ ::ₘ H)
  /-- Left necessity `(□⇒)` splitting out `□A ⇒`. -/
  | boxL (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨{.box A}, 0⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H)
  /-- Right necessity `(⇒□)` on an isolated succedent singleton. -/
  | boxR (A : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨0, {A}⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨0, {.box A}⟩ ::ₘ H)
  /-- Left possibility `(◇⇒)` on an isolated antecedent singleton. -/
  | diaL (A : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨{A}, 0⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨{.dia A}, 0⟩ ::ₘ H)
  /-- Right possibility `(⇒◇)` splitting out `⇒ ◇A`. -/
  | diaR (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨0, {.dia A}⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative negated left conjunction `(¬∧⇒)`. -/
  | negAndL (A B : FdeModalFormula P) {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H G : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨.neg B ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeBoxDiaDeriv withCut (⟨.neg (.and A B) ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Negated right conjunction `(⇒¬∧)`. -/
  | negAndR (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, .neg A ::ₘ .neg B ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ, .neg (.and A B) ::ₘ Δ⟩ ::ₘ H)
  /-- Negated left disjunction `(¬∨⇒)`. -/
  | negOrL (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨.neg A ::ₘ .neg B ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨.neg (.or A B) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative negated right disjunction `(⇒¬∨)`. -/
  | negOrR (A B : FdeModalFormula P) {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H G : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, .neg A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Θ, .neg B ::ₘ Λ⟩ ::ₘ G) →
      FdeBoxDiaDeriv withCut (⟨Γ + Θ, .neg (.or A B) ::ₘ (Δ + Λ)⟩ ::ₘ (H + G))
  /-- Negated left implication `(¬→⇒)`. -/
  | negImpL (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ .neg B ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨.neg (.imp A B) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative negated right implication `(⇒¬→)`. -/
  | negImpR (A B : FdeModalFormula P) {Γ Δ Θ Λ : Multiset (FdeModalFormula P)}
      {H G : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Θ, .neg B ::ₘ Λ⟩ ::ₘ G) →
      FdeBoxDiaDeriv withCut (⟨Γ + Θ, .neg (.imp A B) ::ₘ (Δ + Λ)⟩ ::ₘ (H + G))
  /-- Double negation left `(¬¬⇒)`. -/
  | negNegL (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨.neg (.neg A) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Double negation right `(⇒¬¬)`. -/
  | negNegR (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ, .neg (.neg A) ::ₘ Δ⟩ ::ₘ H)
  /-- Negated Boolean negation left `(¬~⇒)`. -/
  | negNonL (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, .neg A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨.neg (.non A) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Negated Boolean negation right `(⇒¬~)`. -/
  | negNonR (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨Γ, .neg (.non A) ::ₘ Δ⟩ ::ₘ H)
  /-- Negated necessity left `(¬□⇒)` on an isolated antecedent singleton. -/
  | negBoxL (A : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨{.neg A}, 0⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨{.neg (.box A)}, 0⟩ ::ₘ H)
  /-- Negated necessity right `(⇒¬□)` splitting out `⇒ ¬□A`. -/
  | negBoxR (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨Γ, .neg A ::ₘ Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨0, {.neg (.box A)}⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H)
  /-- Negated possibility left `(¬◇⇒)` splitting out `¬◇A ⇒`. -/
  | negDiaL (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
      {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨{.neg (.dia A)}, 0⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ H)
  /-- Negated possibility right `(⇒¬◇)` on an isolated succedent singleton. -/
  | negDiaR (A : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)} :
      FdeBoxDiaDeriv withCut (⟨0, {.neg A}⟩ ::ₘ H) →
      FdeBoxDiaDeriv withCut (⟨0, {.neg (.dia A)}⟩ ::ₘ H)

/-- Provability of a hypersequent `H` in $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ with cut
parameter `withCut`. -/
def FdeBoxDiaProves {P : Type u} (withCut : Bool)
    (H : RestallS5.Hypersequent (FdeModalFormula P)) : Prop :=
  Nonempty (FdeBoxDiaDeriv withCut H)

/-- Definitional equation for `FdeBoxDiaProves`. -/
theorem fdeBoxDiaProves_def {P : Type u} (withCut : Bool)
    (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves withCut H = Nonempty (FdeBoxDiaDeriv withCut H) := by rfl

/-- Characterization of `FdeBoxDiaProves` by existence of a derivation tree. -/
@[simp, grind =]
theorem fdeBoxDiaProves_iff {P : Type u} {withCut : Bool}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves withCut H ↔ Nonempty (FdeBoxDiaDeriv withCut H) := by rfl

/-! ### Derived Structural Rules, Generalized Axiom, and Cut Weakening -/

namespace FdeBoxDiaDeriv

variable {P : Type u} {w : Bool}

/-- Transport a derivation along a hypersequent equality. -/
def cast {H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)} (h : H₁ = H₂)
    (d : FdeBoxDiaDeriv w H₁) : FdeBoxDiaDeriv w H₂ := h ▸ d

/-- Derived Restall-style left external weakening `(EW⇒)`: `H ⊢ A ⇒ | H`. -/
def ewL (A : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (d : FdeBoxDiaDeriv w H) : FdeBoxDiaDeriv w (⟨{A}, 0⟩ ::ₘ H) :=
  cast (by rw [Multiset.add_comm, Multiset.singleton_add]) (d.ew {⟨{A}, 0⟩})

/-- Derived Restall-style right external weakening `(⇒EW)`: `H ⊢ ⇒ A | H`. -/
def ewR (A : FdeModalFormula P) {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (d : FdeBoxDiaDeriv w H) : FdeBoxDiaDeriv w (⟨0, {A}⟩ ::ₘ H) :=
  cast (by rw [Multiset.add_comm, Multiset.singleton_add]) (d.ew {⟨0, {A}⟩})

/-- Derived cut-free internal left weakening `(IW⇒)`. -/
def iwL (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (d : FdeBoxDiaDeriv w (⟨Γ, Δ⟩ ::ₘ H)) : FdeBoxDiaDeriv w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) :=
  cast (by rw [Multiset.singleton_add, Multiset.zero_add]) (ewL A d).merge

/-- Derived cut-free internal right weakening `(⇒IW)`. -/
def iwR (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (d : FdeBoxDiaDeriv w (⟨Γ, Δ⟩ ::ₘ H)) : FdeBoxDiaDeriv w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) :=
  cast (by rw [Multiset.zero_add, Multiset.singleton_add]) (ewR A d).merge

private lemma coe_cons_eq (a : FdeModalFormula P) (l : List (FdeModalFormula P)) :
    (↑(a :: l) : Multiset (FdeModalFormula P)) = a ::ₘ ↑l := rfl

private lemma cons_singleton_swap (a b : FdeModalFormula P) :
    (a ::ₘ {b} : Multiset (FdeModalFormula P)) = b ::ₘ {a} := Multiset.cons_swap a b 0

private def icLList : ∀ (l : List (FdeModalFormula P)) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)},
    FdeBoxDiaDeriv w (⟨(l : Multiset _) + (l : Multiset _) + Γ, Δ⟩ ::ₘ H) →
    FdeBoxDiaDeriv w (⟨(l : Multiset _) + Γ, Δ⟩ ::ₘ H)
  | [], _, _, _, d => cast (by simp) d
  | a :: l, Γ, Δ, H, d => by
    have d₁ : FdeBoxDiaDeriv w
        (⟨a ::ₘ a ::ₘ ((l : Multiset _) + (l : Multiset _) + Γ), Δ⟩ ::ₘ H) :=
      cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_add, Multiset.cons_add]) d
    have d₂ : FdeBoxDiaDeriv w
        (⟨(l : Multiset _) + (l : Multiset _) + (a ::ₘ Γ), Δ⟩ ::ₘ H) :=
      cast (by rw [Multiset.add_cons]) (d₁.icL a)
    exact cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons]) (icLList l d₂)

private def icRList : ∀ (l : List (FdeModalFormula P)) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)},
    FdeBoxDiaDeriv w (⟨Γ, (l : Multiset _) + (l : Multiset _) + Δ⟩ ::ₘ H) →
    FdeBoxDiaDeriv w (⟨Γ, (l : Multiset _) + Δ⟩ ::ₘ H)
  | [], _, _, _, d => cast (by simp) d
  | a :: l, Γ, Δ, H, d => by
    have d₁ : FdeBoxDiaDeriv w
        (⟨Γ, a ::ₘ a ::ₘ ((l : Multiset _) + (l : Multiset _) + Δ)⟩ ::ₘ H) :=
      cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_add, Multiset.cons_add]) d
    have d₂ : FdeBoxDiaDeriv w
        (⟨Γ, (l : Multiset _) + (l : Multiset _) + (a ::ₘ Δ)⟩ ::ₘ H) :=
      cast (by rw [Multiset.add_cons]) (d₁.icR a)
    exact cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons]) (icRList l d₂)

/-- Derived cut-free external contraction `(EC)`: `S | S | H ⊢ S | H`. -/
noncomputable def ec {S : RestallS5.Sequent (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (d : FdeBoxDiaDeriv w (S ::ₘ S ::ₘ H)) : FdeBoxDiaDeriv w (S ::ₘ H) := by
  rcases S with ⟨Γ, Δ⟩
  have d₁ : FdeBoxDiaDeriv w (⟨(Γ.toList : Multiset _) + (Γ.toList : Multiset _) + 0,
      (Δ.toList : Multiset _) + (Δ.toList : Multiset _) + 0⟩ ::ₘ H) :=
    cast (by simp [Multiset.coe_toList]) d.merge
  exact cast (by simp [Multiset.coe_toList]) (icRList Δ.toList (icLList Γ.toList d₁))

private def axGenPair : ∀ (A : FdeModalFormula P),
    FdeBoxDiaDeriv w {⟨{A}, {A}⟩} × FdeBoxDiaDeriv w {⟨{.neg A}, {.neg A}⟩}
  | .var p => (.ax p, .axNeg p)
  | .neg A =>
    let (dA, dNegA) := axGenPair A
    (dNegA, (dA.negNegL A).negNegR A)
  | .non A =>
    let (dA, dNegA) := axGenPair A
    let d₁ : FdeBoxDiaDeriv w (⟨A ::ₘ {.non A}, 0⟩ ::ₘ 0) :=
      cast (by rw [cons_singleton_swap]) (dA.nonL A)
    let d₂ : FdeBoxDiaDeriv w (⟨.neg A ::ₘ {.neg (.non A)}, 0⟩ ::ₘ 0) :=
      cast (by rw [cons_singleton_swap]) (dNegA.negNonL A)
    (d₁.nonR A, d₂.negNonR A)
  | .box A =>
    let (dA, dNegA) := axGenPair A
    let d₁ : FdeBoxDiaDeriv w (⟨0, {A}⟩ ::ₘ ⟨{.box A}, 0⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]) (dA.boxL A)
    let d₂ : FdeBoxDiaDeriv w (⟨{.neg A}, 0⟩ ::ₘ ⟨0, {.neg (.box A)}⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]) (dNegA.negBoxR A)
    (cast (by simp) (d₁.boxR A).merge, cast (by simp) (d₂.negBoxL A).merge)
  | .dia A =>
    let (dA, dNegA) := axGenPair A
    let d₁ : FdeBoxDiaDeriv w (⟨{A}, 0⟩ ::ₘ ⟨0, {.dia A}⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]) (dA.diaR A)
    let d₂ : FdeBoxDiaDeriv w (⟨0, {.neg A}⟩ ::ₘ ⟨{.neg (.dia A)}, 0⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]) (dNegA.negDiaL A)
    (cast (by simp) (d₁.diaL A).merge, cast (by simp) (d₂.negDiaR A).merge)
  | .and A B =>
    let (dA, dNegA) := axGenPair A
    let (dB, dNegB) := axGenPair B
    let d₁ : FdeBoxDiaDeriv w (⟨A ::ₘ B ::ₘ 0, {.and A B}⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dA.andR A B dB)
    let d₂ : FdeBoxDiaDeriv w (⟨{.neg (.and A B)}, .neg A ::ₘ .neg B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dNegA.negAndL A B dNegB)
    (d₁.andL A B, d₂.negAndR A B)
  | .or A B =>
    let (dA, dNegA) := axGenPair A
    let (dB, dNegB) := axGenPair B
    let d₁ : FdeBoxDiaDeriv w (⟨{.or A B}, A ::ₘ B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dA.orL A B dB)
    let d₂ : FdeBoxDiaDeriv w (⟨.neg A ::ₘ .neg B ::ₘ 0, {.neg (.or A B)}⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dNegA.negOrR A B dNegB)
    (d₁.orR A B, d₂.negOrL A B)
  | .imp A B =>
    let (dA, dNegA) := axGenPair A
    let (dB, dNegB) := axGenPair B
    let d₁ : FdeBoxDiaDeriv w (⟨A ::ₘ {.imp A B}, B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [cons_singleton_swap]) (dA.impL A B dB)
    let d₂ : FdeBoxDiaDeriv w (⟨A ::ₘ .neg B ::ₘ 0, {.neg (.imp A B)}⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dA.negImpR A B dNegB)
    (d₁.impR A B, d₂.negImpL A B)

/-- Derived generalized identity axiom `{A ⇒ A}` for arbitrary formulas `A`. -/
def axGen (A : FdeModalFormula P) : FdeBoxDiaDeriv w {⟨{A}, {A}⟩} :=
  (axGenPair A).1

/-- Any cut-free derivation embeds into the calculus with cut. -/
def weakenCut {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaDeriv false H → FdeBoxDiaDeriv true H
  | .ax p => .ax p
  | .axNeg p => .axNeg p
  | .ew H₂ d => .ew H₂ d.weakenCut
  | .icL A d => .icL A d.weakenCut
  | .icR A d => .icR A d.weakenCut
  | .cut h _ _ _ => Bool.noConfusion h
  | .merge d => .merge d.weakenCut
  | .nonL A d => .nonL A d.weakenCut
  | .nonR A d => .nonR A d.weakenCut
  | .andL A B d => .andL A B d.weakenCut
  | .andR A B d₁ d₂ => .andR A B d₁.weakenCut d₂.weakenCut
  | .orL A B d₁ d₂ => .orL A B d₁.weakenCut d₂.weakenCut
  | .orR A B d => .orR A B d.weakenCut
  | .impL A B d₁ d₂ => .impL A B d₁.weakenCut d₂.weakenCut
  | .impR A B d => .impR A B d.weakenCut
  | .boxL A d => .boxL A d.weakenCut
  | .boxR A d => .boxR A d.weakenCut
  | .diaL A d => .diaL A d.weakenCut
  | .diaR A d => .diaR A d.weakenCut
  | .negAndL A B d₁ d₂ => .negAndL A B d₁.weakenCut d₂.weakenCut
  | .negAndR A B d => .negAndR A B d.weakenCut
  | .negOrL A B d => .negOrL A B d.weakenCut
  | .negOrR A B d₁ d₂ => .negOrR A B d₁.weakenCut d₂.weakenCut
  | .negImpL A B d => .negImpL A B d.weakenCut
  | .negImpR A B d₁ d₂ => .negImpR A B d₁.weakenCut d₂.weakenCut
  | .negNegL A d => .negNegL A d.weakenCut
  | .negNegR A d => .negNegR A d.weakenCut
  | .negNonL A d => .negNonL A d.weakenCut
  | .negNonR A d => .negNonR A d.weakenCut
  | .negBoxL A d => .negBoxL A d.weakenCut
  | .negBoxR A d => .negBoxR A d.weakenCut
  | .negDiaL A d => .negDiaL A d.weakenCut
  | .negDiaR A d => .negDiaR A d.weakenCut

end FdeBoxDiaDeriv

/-! ### Admissible Structural and Additive Provability Rules -/

namespace FdeBoxDiaProves

variable {P : Type u}

/-- Cut-free provability implies provability with cut. -/
theorem weakenCut {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves false H → FdeBoxDiaProves true H :=
  fun ⟨d⟩ ↦ ⟨d.weakenCut⟩

/-- Transport provability along a hypersequent equality. -/
theorem cast {w : Bool} {H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)} (h : H₁ = H₂)
    (hp : FdeBoxDiaProves w H₁) : FdeBoxDiaProves w H₂ :=
  h ▸ hp

/-- External weakening `(EW)` in `FdeBoxDiaProves`. -/
theorem ew {w : Bool} {H₁ : RestallS5.Hypersequent (FdeModalFormula P)}
    (H₂ : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeBoxDiaProves w H₁ → FdeBoxDiaProves w (H₁ + H₂) :=
  fun ⟨d⟩ ↦ ⟨d.ew H₂⟩

/-- Derived internal left weakening `(IW⇒)` in `FdeBoxDiaProves`. -/
theorem iwL {w : Bool} (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeBoxDiaProves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) :=
  fun ⟨d⟩ ↦ ⟨d.iwL A⟩

/-- Derived internal right weakening `(⇒IW)` in `FdeBoxDiaProves`. -/
theorem iwR {w : Bool} (A : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeBoxDiaProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) :=
  fun ⟨d⟩ ↦ ⟨d.iwR A⟩

/-- Derived external contraction `(EC)` in `FdeBoxDiaProves`. -/
theorem ec {w : Bool} {S : RestallS5.Sequent (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves w (S ::ₘ S ::ₘ H) → FdeBoxDiaProves w (S ::ₘ H) :=
  fun ⟨d⟩ ↦ ⟨d.ec⟩

/-- Derived generalized identity axiom `{A ⇒ A}` in `FdeBoxDiaProves`. -/
theorem axGen (w : Bool) (A : FdeModalFormula P) :
    FdeBoxDiaProves w {⟨{A}, {A}⟩} :=
  ⟨FdeBoxDiaDeriv.axGen A⟩

/-- External contraction when `S` already occurs in `H`. -/
theorem ec_mem {w : Bool} {S : RestallS5.Sequent (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} (hS : S ∈ H)
    (h : FdeBoxDiaProves w (S ::ₘ H)) : FdeBoxDiaProves w H := by
  obtain ⟨H', rfl⟩ := Multiset.exists_cons_of_mem hS
  obtain ⟨d⟩ := h
  exact ⟨d.ec⟩

/-- Internal left contraction when `A` already occurs in `Γ`. -/
theorem icL_mem {w : Bool} {A : FdeModalFormula P} {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} (hA : A ∈ Γ) :
    FdeBoxDiaProves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) → FdeBoxDiaProves w (⟨Γ, Δ⟩ ::ₘ H) := by
  rintro ⟨d⟩
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hA
  exact ⟨d.icL A⟩

/-- Internal right contraction when `A` already occurs in `Δ`. -/
theorem icR_mem {w : Bool} {A : FdeModalFormula P} {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} (hA : A ∈ Δ) :
    FdeBoxDiaProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → FdeBoxDiaProves w (⟨Γ, Δ⟩ ::ₘ H) := by
  rintro ⟨d⟩
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hA
  exact ⟨d.icR A⟩

/-- Multiset internal left weakening. -/
theorem iwLMultiset {w : Bool} (L : Multiset (FdeModalFormula P))
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeBoxDiaProves w (⟨L + Γ, Δ⟩ ::ₘ H) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    intro h
    obtain ⟨d⟩ := ih h
    exact ⟨FdeBoxDiaDeriv.cast (by simp [Multiset.cons_add]) (d.iwL a)⟩

/-- Multiset internal right weakening. -/
theorem iwRMultiset {w : Bool} (L : Multiset (FdeModalFormula P))
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)} :
    FdeBoxDiaProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeBoxDiaProves w (⟨Γ, L + Δ⟩ ::ₘ H) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    intro h
    obtain ⟨d⟩ := ih h
    exact ⟨FdeBoxDiaDeriv.cast (by simp [Multiset.cons_add]) (d.iwR a)⟩

/-- Multiset internal left contraction. -/
theorem icL_add {w : Bool} (L : Multiset (FdeModalFormula P))
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨L + L + Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨L + Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d⟩ := h
  have d₁ : FdeBoxDiaDeriv w
      (⟨(L.toList : Multiset _) + (L.toList : Multiset _) + Γ, Δ⟩ ::ₘ H) :=
    FdeBoxDiaDeriv.cast (by simp [Multiset.coe_toList]) d
  exact ⟨FdeBoxDiaDeriv.cast (by simp [Multiset.coe_toList])
    (FdeBoxDiaDeriv.icLList L.toList d₁)⟩

/-- Multiset internal right contraction. -/
theorem icR_add {w : Bool} (L : Multiset (FdeModalFormula P))
    {Γ Δ : Multiset (FdeModalFormula P)} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ, L + L + Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, L + Δ⟩ ::ₘ H) := by
  obtain ⟨d⟩ := h
  have d₁ : FdeBoxDiaDeriv w
      (⟨Γ, (L.toList : Multiset _) + (L.toList : Multiset _) + Δ⟩ ::ₘ H) :=
    FdeBoxDiaDeriv.cast (by simp [Multiset.coe_toList]) d
  exact ⟨FdeBoxDiaDeriv.cast (by simp [Multiset.coe_toList])
    (FdeBoxDiaDeriv.icRList L.toList d₁)⟩

/-- Multiset external contraction for hypersequent summands contained in `H`. -/
theorem ecAdd {w : Bool} {L H : RestallS5.Hypersequent (FdeModalFormula P)}
    (hsub : ∀ S ∈ L, S ∈ H) : FdeBoxDiaProves w (L + H) → FdeBoxDiaProves w H := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons S L ih =>
    intro h
    exact ih (fun T hT ↦ hsub T (Multiset.mem_cons_of_mem hT))
      (ec_mem (Multiset.mem_add.mpr (Or.inr (hsub S (Multiset.mem_cons_self S L))))
        (by rwa [← Multiset.cons_add]))

/-- Generalized weakening/sub-hypersequent monotonicity: if every component sequent of `H₁` is
included componentwise in some sequent of `H₂`, provability transfers from `H₁` to `H₂`. -/
theorem of_subHyper {w : Bool} {H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)}
    (hsub : ∀ S₁ ∈ H₁, ∃ S₂ ∈ H₂, S₁.ant ≤ S₂.ant ∧ S₁.suc ≤ S₂.suc)
    (hp : FdeBoxDiaProves w H₁) : FdeBoxDiaProves w H₂ := by
  classical
  let f : RestallS5.Sequent (FdeModalFormula P) → RestallS5.Sequent (FdeModalFormula P) :=
    fun S ↦
      if h : ∃ S₂ ∈ H₂, S.ant ≤ S₂.ant ∧ S.suc ≤ S₂.suc then Classical.choose h else S
  have hstep : ∀ (L G : RestallS5.Hypersequent (FdeModalFormula P)),
      (∀ S ∈ L, S.ant ≤ (f S).ant ∧ S.suc ≤ (f S).suc) →
      FdeBoxDiaProves w (L + G) → FdeBoxDiaProves w (L.map f + G) := by
    intro L
    induction L using Multiset.induction_on with
    | empty => intro G _ h; simpa using h
    | cons S L ih =>
      intro G hle h
      obtain ⟨L₁, hL₁⟩ := Multiset.le_iff_exists_add.mp (hle S (Multiset.mem_cons_self S L)).1
      obtain ⟨L₂, hL₂⟩ := Multiset.le_iff_exists_add.mp (hle S (Multiset.mem_cons_self S L)).2
      rw [Multiset.cons_add] at h
      have h₁ := iwRMultiset L₂ (iwLMultiset L₁ h)
      rw [add_comm L₁, ← hL₁, add_comm L₂, ← hL₂, ← Multiset.add_cons] at h₁
      simpa [Multiset.add_cons, Multiset.cons_add] using
        ih (f S ::ₘ G) (fun T hT ↦ hle T (Multiset.mem_cons_of_mem hT)) h₁
  have hf : ∀ S ∈ H₁, f S ∈ H₂ ∧ S.ant ≤ (f S).ant ∧ S.suc ≤ (f S).suc := fun S hS ↦ by
    dsimp [f]
    split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd (hsub S hS) h
  obtain ⟨dmap⟩ := (by
    simpa using hstep H₁ 0 (fun S hS ↦ (hf S hS).2) (by simpa using hp) :
      FdeBoxDiaProves w (H₁.map f))
  refine ecAdd (L := H₁.map f) (fun S hS ↦ ?_) ⟨dmap.ew H₂⟩
  obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.mp hS
  exact (hf T hT).1

private lemma bin_contract {w : Bool} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (FdeModalFormula P)}
    (h : FdeBoxDiaProves w (⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂⟩ ::ₘ (H + H))) :
    FdeBoxDiaProves w (⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩ ::ₘ H) := by
  rw [← Multiset.cons_add, Multiset.add_comm _ H] at h
  exact icR_add Δ₁ (icL_add Γ₁ (ecAdd (L := H) (fun _ ↦ Multiset.mem_cons_of_mem) h))

/-- Additive/contracted right conjunction rule `(⇒∧)` in `FdeBoxDiaProves`. -/
theorem andR_add {w : Bool} (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Γ, B ::ₘ Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, .and A B ::ₘ Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeBoxDiaProves w (⟨Γ + Γ + 0, Δ + Δ + {.and A B}⟩ ::ₘ (H + H)) := by
    have h' : FdeBoxDiaProves w _ := ⟨d₁.andR A B d₂⟩
    rwa [Multiset.add_zero (Γ + Γ), Multiset.add_comm (Δ + Δ), Multiset.singleton_add]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_zero Γ, Multiset.add_comm Δ, Multiset.singleton_add] at h₄

/-- Additive/contracted left disjunction rule `(∨⇒)` in `FdeBoxDiaProves`. -/
theorem orL_add {w : Bool} (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨B ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨.or A B ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeBoxDiaProves w (⟨Γ + Γ + {.or A B}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : FdeBoxDiaProves w _ := ⟨d₁.orL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

/-- Additive/contracted left implication rule `(→⇒)` in `FdeBoxDiaProves`. -/
theorem impL_add {w : Bool} (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨B ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨.imp A B ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeBoxDiaProves w (⟨Γ + Γ + {.imp A B}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : FdeBoxDiaProves w _ := ⟨d₁.impL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

/-- Additive/contracted negated left conjunction rule `(¬∧⇒)` in `FdeBoxDiaProves`. -/
theorem negAndL_add {w : Bool} (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨.neg B ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨.neg (.and A B) ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeBoxDiaProves w (⟨Γ + Γ + {.neg (.and A B)}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : FdeBoxDiaProves w _ := ⟨d₁.negAndL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

/-- Additive/contracted negated right disjunction rule `(⇒¬∨)` in `FdeBoxDiaProves`. -/
theorem negOrR_add {w : Bool} (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨Γ, .neg A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Γ, .neg B ::ₘ Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, .neg (.or A B) ::ₘ Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeBoxDiaProves w (⟨Γ + Γ + 0, Δ + Δ + {.neg (.or A B)}⟩ ::ₘ (H + H)) := by
    have h' : FdeBoxDiaProves w _ := ⟨d₁.negOrR A B d₂⟩
    rwa [Multiset.add_zero (Γ + Γ), Multiset.add_comm (Δ + Δ), Multiset.singleton_add]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_zero Γ, Multiset.add_comm Δ, Multiset.singleton_add] at h₄

/-- Additive/contracted negated right implication rule `(⇒¬→)` in `FdeBoxDiaProves`. -/
theorem negImpR_add {w : Bool} (A B : FdeModalFormula P) {Γ Δ : Multiset (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeBoxDiaProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeBoxDiaProves w (⟨Γ, .neg B ::ₘ Δ⟩ ::ₘ H)) :
    FdeBoxDiaProves w (⟨Γ, .neg (.imp A B) ::ₘ Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeBoxDiaProves w (⟨Γ + Γ + 0, Δ + Δ + {.neg (.imp A B)}⟩ ::ₘ (H + H)) := by
    have h' : FdeBoxDiaProves w _ := ⟨d₁.negImpR A B d₂⟩
    rwa [Multiset.add_zero (Γ + Γ), Multiset.add_comm (Δ + Δ), Multiset.singleton_add]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_zero Γ, Multiset.add_comm Δ, Multiset.singleton_add] at h₄

end FdeBoxDiaProves

/-! ### Direct Soundness and Non-Invertibility of `(Merge)` -/

section Soundness

variable {P : Type u}

private lemma sequent_holdsIn_iff {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (FdeModalFormula P)) :
    FdeModalFormula.Sequent.HoldsIn val S ↔
      ∀ w : W, (∀ A ∈ S.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S.suc, (B.eval val w).IsDesignated := by
  simp [FdeModalFormula.Sequent.holdsIn_iff, FdeModalFormula.Sequent.holdsAt_iff]

private lemma holdsIn_cons {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (FdeModalFormula P))
    (H : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeModalFormula.Hyper.HoldsIn val (S ::ₘ H) ↔
      FdeModalFormula.Sequent.HoldsIn val S ∨ FdeModalFormula.Hyper.HoldsIn val H := by
  simp [FdeModalFormula.Hyper.holdsIn_iff]

private lemma holdsIn_add {W : Type w} (val : P → W → BelnapFour)
    (H₁ H₂ : RestallS5.Hypersequent (FdeModalFormula P)) :
    FdeModalFormula.Hyper.HoldsIn val (H₁ + H₂) ↔
      FdeModalFormula.Hyper.HoldsIn val H₁ ∨ FdeModalFormula.Hyper.HoldsIn val H₂ := by
  simp [FdeModalFormula.Hyper.holdsIn_iff, Multiset.mem_add, or_and_right, exists_or]

private lemma sound_step1 {W : Type w} {val : P → W → BelnapFour}
    {S₁ S₂ : RestallS5.Sequent (FdeModalFormula P)}
    {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (ih : FdeModalFormula.Hyper.HoldsIn val (S₁ ::ₘ H))
    (f : (∀ w : W, (∀ A ∈ S₁.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₁.suc, (B.eval val w).IsDesignated) →
      ∀ w : W, (∀ A ∈ S₂.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₂.suc, (B.eval val w).IsDesignated) :
    FdeModalFormula.Hyper.HoldsIn val (S₂ ::ₘ H) := by
  rw [holdsIn_cons, sequent_holdsIn_iff] at ih ⊢
  exact ih.imp_left f

private lemma sound_split2 {W : Type w} {val : P → W → BelnapFour}
    {S₁ S₂ S : RestallS5.Sequent (FdeModalFormula P)}
    {H G : RestallS5.Hypersequent (FdeModalFormula P)}
    (h₁ : FdeModalFormula.Hyper.HoldsIn val (S₁ ::ₘ H))
    (h₂ : FdeModalFormula.Hyper.HoldsIn val (S₂ ::ₘ G))
    (f : (∀ w : W, (∀ A ∈ S₁.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₁.suc, (B.eval val w).IsDesignated) →
      (∀ w : W, (∀ A ∈ S₂.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₂.suc, (B.eval val w).IsDesignated) →
      ∀ w : W, (∀ A ∈ S.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S.suc, (B.eval val w).IsDesignated) :
    FdeModalFormula.Hyper.HoldsIn val (S ::ₘ (H + G)) := by
  rw [holdsIn_cons, sequent_holdsIn_iff] at h₁ h₂
  rw [holdsIn_cons, holdsIn_add, sequent_holdsIn_iff]
  rcases h₁ with h₁ | hH₁
  · rcases h₂ with h₂ | hH₂
    · exact Or.inl (f h₁ h₂)
    · exact Or.inr (Or.inr hH₂)
  · exact Or.inr (Or.inl hH₁)

/-- Direct soundness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ in an arbitrary model
`(W, val)` across any world universe `Type w`. -/
theorem FdeBoxDiaDeriv.sound_in {W : Type w} (val : P → W → BelnapFour) {withCut : Bool}
    {H : RestallS5.Hypersequent (FdeModalFormula P)} (d : FdeBoxDiaDeriv withCut H) :
    FdeModalFormula.Hyper.HoldsIn val H := by
  induction d with
  | ax p =>
    rw [FdeModalFormula.Hyper.holdsIn_iff]
    refine ⟨_, Multiset.mem_singleton_self _, (sequent_holdsIn_iff val _).mpr fun w h ↦
      ⟨.var p, Multiset.mem_singleton_self _, h _ (Multiset.mem_singleton_self _)⟩⟩
  | axNeg p =>
    rw [FdeModalFormula.Hyper.holdsIn_iff]
    refine ⟨_, Multiset.mem_singleton_self _, (sequent_holdsIn_iff val _).mpr fun w h ↦
      ⟨.neg (.var p), Multiset.mem_singleton_self _, h _ (Multiset.mem_singleton_self _)⟩⟩
  | ew H₂ _ ih => exact (holdsIn_add val _ H₂).mpr (Or.inl ih)
  | icL A _ ih =>
    exact sound_step1 ih fun h w hw ↦ h w fun X hX ↦
      (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hw _ (Multiset.mem_cons_self _ _)) (hw X)
  | icR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h w hw
    exact ⟨B, (Multiset.mem_cons.mp hB).elim (fun e ↦ e ▸ Multiset.mem_cons_self _ _) id, hb⟩
  | cut _ A _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h₁ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inl hX))
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · obtain ⟨C, hC, hc⟩ := h₂ w fun X hX ↦ (Multiset.mem_cons.mp hX).elim
        (fun e ↦ e ▸ hb) (fun h ↦ hw X (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨C, Multiset.mem_add.mpr (Or.inr hC), hc⟩
    · exact ⟨B, Multiset.mem_add.mpr (Or.inl hB), hb⟩
  | merge _ ih =>
    rw [holdsIn_cons, holdsIn_cons, sequent_holdsIn_iff, sequent_holdsIn_iff] at ih
    rw [holdsIn_cons, sequent_holdsIn_iff]
    rcases ih with h₁ | h₂ | hH
    · refine Or.inl fun w hw ↦ ?_
      obtain ⟨B, hB, hb⟩ := h₁ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inl hX))
      exact ⟨B, Multiset.mem_add.mpr (Or.inl hB), hb⟩
    · refine Or.inl fun w hw ↦ ?_
      obtain ⟨B, hB, hb⟩ := h₂ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inr hX))
      exact ⟨B, Multiset.mem_add.mpr (Or.inr hB), hb⟩
    · exact Or.inr hH
  | nonL A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ hw X (Multiset.mem_cons_of_mem hX)
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · have hnon := hw (.non B) (Multiset.mem_cons_self _ _)
      rw [FdeModalFormula.isDesignated_non_iff] at hnon
      exact False.elim (hnon hb)
    · exact ⟨B, hB, hb⟩
  | nonR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    classical by_cases hA : (A.eval val w).IsDesignated
    · obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hA) (hw X)
      exact ⟨B, Multiset.mem_cons_of_mem hB, hb⟩
    · exact ⟨.non A, Multiset.mem_cons_self _ _,
        (FdeModalFormula.isDesignated_non_iff val w A).mpr hA⟩
  | andL A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ h w fun X hX ↦ ?_
    have ha := hw (.and A B) (Multiset.mem_cons_self _ _)
    rw [FdeModalFormula.isDesignated_and_iff] at ha
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact ha.1
    · exact (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ ha.2)
        fun h ↦ hw X (Multiset.mem_cons_of_mem h)
  | andR A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inl hZ))
    obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inr hZ))
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · rcases Multiset.mem_cons.mp hY with rfl | hY
      · exact ⟨.and X Y, Multiset.mem_cons_self _ _,
          (FdeModalFormula.isDesignated_and_iff val w X Y).mpr ⟨hx, hy⟩⟩
      · exact ⟨Y, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hY)), hy⟩
    · exact ⟨X, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hX)), hx⟩
  | orL A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    have ho := hw (.or A B) (Multiset.mem_cons_self _ _)
    rw [FdeModalFormula.isDesignated_or_iff] at ho
    rcases ho with hA | hB
    · obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hA)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
      exact ⟨X, Multiset.mem_add.mpr (Or.inl hX), hx⟩
    · obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hB)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨Y, Multiset.mem_add.mpr (Or.inr hY), hy⟩
  | orR A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨C, hC, hc⟩ := h w hw
    rcases Multiset.mem_cons.mp hC with rfl | hC
    · exact ⟨.or C B, Multiset.mem_cons_self _ _,
        (FdeModalFormula.isDesignated_or_iff val w C B).mpr (Or.inl hc)⟩
    · rcases Multiset.mem_cons.mp hC with rfl | hC
      · exact ⟨.or A C, Multiset.mem_cons_self _ _,
          (FdeModalFormula.isDesignated_or_iff val w A C).mpr (Or.inr hc)⟩
      · exact ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
  | impL A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    have hi := hw (.imp A B) (Multiset.mem_cons_self _ _)
    rw [FdeModalFormula.isDesignated_imp_iff] at hi
    obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦
      hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hZ)))
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim
        (fun e ↦ e ▸ hi hx)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨Y, Multiset.mem_add.mpr (Or.inr hY), hy⟩
    · exact ⟨X, Multiset.mem_add.mpr (Or.inl hX), hx⟩
  | impR A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    classical by_cases hA : (A.eval val w).IsDesignated
    · obtain ⟨C, hC, hc⟩ := h w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hA) (hw Z)
      rcases Multiset.mem_cons.mp hC with rfl | hC
      · exact ⟨.imp A C, Multiset.mem_cons_self _ _,
          (FdeModalFormula.isDesignated_imp_iff val w A C).mpr fun _ ↦ hc⟩
      · exact ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
    · exact ⟨.imp A B, Multiset.mem_cons_self _ _,
        (FdeModalFormula.isDesignated_imp_iff val w A B).mpr fun h' ↦ False.elim (hA h')⟩
  | boxL A _ ih =>
    rw [holdsIn_cons, sequent_holdsIn_iff] at ih
    rw [holdsIn_cons, holdsIn_cons, sequent_holdsIn_iff, sequent_holdsIn_iff]
    rcases ih with h | hH
    · classical by_cases hall : ∀ y : W, (A.eval val y).IsDesignated
      · exact Or.inr (Or.inl fun w hw ↦ h w fun Z hZ ↦
          (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hall w) (hw Z))
      · push Not at hall
        obtain ⟨y₀, hy₀⟩ := hall
        refine Or.inl fun w hw ↦ False.elim (hy₀ ?_)
        exact (FdeModalFormula.isDesignated_box_iff val w A).mp
          (hw (.box A) (Multiset.mem_singleton_self _)) y₀
    · exact Or.inr (Or.inr hH)
  | boxR A _ ih =>
    refine sound_step1 ih fun h _ _ ↦ ?_
    refine ⟨.box A, Multiset.mem_singleton_self _,
      (FdeModalFormula.isDesignated_box_iff val _ A).mpr fun y ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := h y fun Z hZ ↦ False.elim (Multiset.notMem_zero Z hZ)
    rw [Multiset.mem_singleton] at hB
    exact hB ▸ hb
  | diaL A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨y, hy⟩ := (FdeModalFormula.isDesignated_dia_iff val w A).mp
      (hw (.dia A) (Multiset.mem_singleton_self _))
    obtain ⟨B, hB, _⟩ := h y fun Z hZ ↦ (Multiset.mem_singleton.mp hZ) ▸ hy
    exact False.elim (Multiset.notMem_zero B hB)
  | diaR A _ ih =>
    rw [holdsIn_cons, sequent_holdsIn_iff] at ih
    rw [holdsIn_cons, holdsIn_cons, sequent_holdsIn_iff, sequent_holdsIn_iff]
    rcases ih with h | hH
    · classical by_cases hex : ∃ y : W, (A.eval val y).IsDesignated
      · obtain ⟨y₀, hy₀⟩ := hex
        exact Or.inl fun _ _ ↦ ⟨.dia A, Multiset.mem_singleton_self _,
          (FdeModalFormula.isDesignated_dia_iff val _ A).mpr ⟨y₀, hy₀⟩⟩
      · refine Or.inr (Or.inl fun w hw ↦ ?_)
        obtain ⟨B, hB, hb⟩ := h w hw
        rcases Multiset.mem_cons.mp hB with rfl | hB
        · exact False.elim (hex ⟨w, hb⟩)
        · exact ⟨B, hB, hb⟩
    · exact Or.inr (Or.inr hH)
  | negAndL A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    have ha := hw (.neg (.and A B)) (Multiset.mem_cons_self _ _)
    rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_and_iff] at ha
    rcases ha with hA | hB
    · obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim
        (fun e ↦ e ▸ (FdeModalFormula.isDesignated_neg_iff val w A).mpr hA)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
      exact ⟨X, Multiset.mem_add.mpr (Or.inl hX), hx⟩
    · obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim
        (fun e ↦ e ▸ (FdeModalFormula.isDesignated_neg_iff val w B).mpr hB)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨Y, Multiset.mem_add.mpr (Or.inr hY), hy⟩
  | negAndR A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨C, hC, hc⟩ := h w hw
    rcases Multiset.mem_cons.mp hC with rfl | hC
    · exact ⟨.neg (.and A B), Multiset.mem_cons_self _ _,
        (FdeModalFormula.isDesignated_neg_iff val w (.and A B)).mpr
          ((FdeModalFormula.isFalsified_and_iff val w A B).mpr
            (Or.inl ((FdeModalFormula.isDesignated_neg_iff val w A).mp hc)))⟩
    · rcases Multiset.mem_cons.mp hC with rfl | hC
      · exact ⟨.neg (.and A B), Multiset.mem_cons_self _ _,
          (FdeModalFormula.isDesignated_neg_iff val w (.and A B)).mpr
            ((FdeModalFormula.isFalsified_and_iff val w A B).mpr
              (Or.inr ((FdeModalFormula.isDesignated_neg_iff val w B).mp hc)))⟩
      · exact ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
  | negOrL A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ h w fun X hX ↦ ?_
    have ho := hw (.neg (.or A B)) (Multiset.mem_cons_self _ _)
    rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_or_iff] at ho
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact (FdeModalFormula.isDesignated_neg_iff val w A).mpr ho.1
    · exact (Multiset.mem_cons.mp hX).elim
        (fun e ↦ e ▸ (FdeModalFormula.isDesignated_neg_iff val w B).mpr ho.2)
        fun h ↦ hw X (Multiset.mem_cons_of_mem h)
  | negOrR A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inl hZ))
    obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inr hZ))
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · rcases Multiset.mem_cons.mp hY with rfl | hY
      · exact ⟨.neg (.or A B), Multiset.mem_cons_self _ _,
          (FdeModalFormula.isDesignated_neg_iff val w (.or A B)).mpr
            ((FdeModalFormula.isFalsified_or_iff val w A B).mpr
              ⟨(FdeModalFormula.isDesignated_neg_iff val w A).mp hx,
               (FdeModalFormula.isDesignated_neg_iff val w B).mp hy⟩)⟩
      · exact ⟨Y, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hY)), hy⟩
    · exact ⟨X, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hX)), hx⟩
  | negImpL A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ h w fun X hX ↦ ?_
    have hi := hw (.neg (.imp A B)) (Multiset.mem_cons_self _ _)
    rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_imp_iff] at hi
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · exact hi.1
    · exact (Multiset.mem_cons.mp hX).elim
        (fun e ↦ e ▸ (FdeModalFormula.isDesignated_neg_iff val w B).mpr hi.2)
        fun h ↦ hw X (Multiset.mem_cons_of_mem h)
  | negImpR A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inl hZ))
    obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inr hZ))
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · rcases Multiset.mem_cons.mp hY with rfl | hY
      · exact ⟨.neg (.imp X B), Multiset.mem_cons_self _ _,
          (FdeModalFormula.isDesignated_neg_iff val w (.imp X B)).mpr
            ((FdeModalFormula.isFalsified_imp_iff val w X B).mpr
              ⟨hx, (FdeModalFormula.isDesignated_neg_iff val w B).mp hy⟩)⟩
      · exact ⟨Y, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hY)), hy⟩
    · exact ⟨X, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hX)), hx⟩
  | negNegL A _ ih =>
    refine sound_step1 ih fun h w hw ↦ h w fun X hX ↦ ?_
    have hnn := hw (.neg (.neg A)) (Multiset.mem_cons_self _ _)
    rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_neg_iff] at hnn
    exact (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hnn)
      fun h ↦ hw X (Multiset.mem_cons_of_mem h)
  | negNegR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨C, hC, hc⟩ := h w hw
    rcases Multiset.mem_cons.mp hC with rfl | hC
    · exact ⟨.neg (.neg C), Multiset.mem_cons_self _ _,
        (FdeModalFormula.isDesignated_neg_iff val w (.neg C)).mpr
          ((FdeModalFormula.isFalsified_neg_iff val w C).mpr hc)⟩
    · exact ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
  | negNonL A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ hw X (Multiset.mem_cons_of_mem hX)
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · have hnn := hw (.neg (.non A)) (Multiset.mem_cons_self _ _)
      rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_non_iff,
        ← FdeModalFormula.isDesignated_neg_iff val w A] at hnn
      exact False.elim (hnn hb)
    · exact ⟨B, hB, hb⟩
  | negNonR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    classical by_cases hA : ((FdeModalFormula.neg A).eval val w).IsDesignated
    · obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hA) (hw X)
      exact ⟨B, Multiset.mem_cons_of_mem hB, hb⟩
    · rw [FdeModalFormula.isDesignated_neg_iff] at hA
      exact ⟨.neg (.non A), Multiset.mem_cons_self _ _,
        (FdeModalFormula.isDesignated_neg_iff val w (.non A)).mpr
          ((FdeModalFormula.isFalsified_non_iff val w A).mpr hA)⟩
  | negBoxL A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    have hnb := hw (.neg (.box A)) (Multiset.mem_singleton_self _)
    rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_box_iff] at hnb
    obtain ⟨y, hy⟩ := hnb
    obtain ⟨B, hB, _⟩ := h y fun Z hZ ↦
      (Multiset.mem_singleton.mp hZ) ▸ (FdeModalFormula.isDesignated_neg_iff val y A).mpr hy
    exact False.elim (Multiset.notMem_zero B hB)
  | negBoxR A _ ih =>
    rw [holdsIn_cons, sequent_holdsIn_iff] at ih
    rw [holdsIn_cons, holdsIn_cons, sequent_holdsIn_iff, sequent_holdsIn_iff]
    rcases ih with h | hH
    · classical by_cases hex : ∃ y : W, ((FdeModalFormula.neg A).eval val y).IsDesignated
      · obtain ⟨y₀, hy₀⟩ := hex
        rw [FdeModalFormula.isDesignated_neg_iff] at hy₀
        exact Or.inl fun _ _ ↦ ⟨.neg (.box A), Multiset.mem_singleton_self _,
          (FdeModalFormula.isDesignated_neg_iff val _ (.box A)).mpr
            ((FdeModalFormula.isFalsified_box_iff val _ A).mpr ⟨y₀, hy₀⟩)⟩
      · refine Or.inr (Or.inl fun w hw ↦ ?_)
        obtain ⟨B, hB, hb⟩ := h w hw
        rcases Multiset.mem_cons.mp hB with rfl | hB
        · exact False.elim (hex ⟨w, hb⟩)
        · exact ⟨B, hB, hb⟩
    · exact Or.inr (Or.inr hH)
  | negDiaL A _ ih =>
    rw [holdsIn_cons, sequent_holdsIn_iff] at ih
    rw [holdsIn_cons, holdsIn_cons, sequent_holdsIn_iff, sequent_holdsIn_iff]
    rcases ih with h | hH
    · classical by_cases hall : ∀ y : W, ((FdeModalFormula.neg A).eval val y).IsDesignated
      · exact Or.inr (Or.inl fun w hw ↦ h w fun Z hZ ↦
          (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hall w) (hw Z))
      · push Not at hall
        obtain ⟨y₀, hy₀⟩ := hall
        refine Or.inl fun w hw ↦ False.elim (hy₀ ?_)
        have hnd := hw (.neg (.dia A)) (Multiset.mem_singleton_self _)
        rw [FdeModalFormula.isDesignated_neg_iff, FdeModalFormula.isFalsified_dia_iff] at hnd
        exact (FdeModalFormula.isDesignated_neg_iff val y₀ A).mpr (hnd y₀)
    · exact Or.inr (Or.inr hH)
  | negDiaR A _ ih =>
    refine sound_step1 ih fun h _ _ ↦ ?_
    refine ⟨.neg (.dia A), Multiset.mem_singleton_self _,
      (FdeModalFormula.isDesignated_neg_iff val _ (.dia A)).mpr
        ((FdeModalFormula.isFalsified_dia_iff val _ A).mpr fun y ↦ ?_)⟩
    obtain ⟨B, hB, hb⟩ := h y fun Z hZ ↦ False.elim (Multiset.notMem_zero Z hZ)
    rw [Multiset.mem_singleton] at hB
    subst hB
    exact (FdeModalFormula.isDesignated_neg_iff val y A).mp hb

/-- Direct soundness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ derivations with respect to
universal $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-validity. -/
theorem FdeBoxDiaDeriv.sound {withCut : Bool} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (d : FdeBoxDiaDeriv withCut H) : FdeModalFormula.Hyper.Valid H :=
  FdeModalFormula.Hyper.valid_iff.mpr fun _ _ val ↦ d.sound_in val

/-- Direct soundness of $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$-provability (both with and
without cut). -/
theorem FdeBoxDiaProves.sound {withCut : Bool} {H : RestallS5.Hypersequent (FdeModalFormula P)}
    (h : FdeBoxDiaProves withCut H) : FdeModalFormula.Hyper.Valid H :=
  let ⟨d⟩ := h
  d.sound

/-- The empty hypersequent is not derivable in $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$
(with or without cut). -/
theorem FdeBoxDiaProves.not_proves_empty (withCut : Bool) :
    ¬ FdeBoxDiaProves withCut (0 : RestallS5.Hypersequent (FdeModalFormula P)) :=
  fun h ↦ FdeModalFormula.Hyper.ne_zero_of_valid h.sound rfl

/-- Non-invertibility of Restall's `(Merge)` rule in classical $\mathbf{S5}$:
`{p ⇒ p}` is valid, whereas `{p ⇒ | ⇒ p}` is not. -/
theorem restallMergeNotInvertible (p : P) :
    RestallS5.Hypersequent.Valid ({⟨{.var p}, {.var p}⟩} :
        RestallS5.Hypersequent (RestallS5.Formula P)) ∧
      ¬ RestallS5.Hypersequent.Valid ({⟨{.var p}, 0⟩, ⟨0, {.var p}⟩} :
        RestallS5.Hypersequent (RestallS5.Formula P)) :=
  RestallS5.merge_not_invertible p

/-- Non-invertibility of `(Merge)` in $\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$:
`{p ⇒ p}` is valid, whereas `{p ⇒ | ⇒ p}` fails in a two-world model. -/
theorem fdeMergeNotInvertible (p : P) :
    FdeModalFormula.Hyper.Valid ({⟨{.var p}, {.var p}⟩} :
        RestallS5.Hypersequent (FdeModalFormula P)) ∧
      ¬ FdeModalFormula.Hyper.Valid ({⟨{.var p}, 0⟩, ⟨0, {.var p}⟩} :
        RestallS5.Hypersequent (FdeModalFormula P)) := by
  refine ⟨(FdeBoxDiaDeriv.ax (withCut := false) p).sound, ?_⟩
  intro hv
  rw [FdeModalFormula.Hyper.valid_iff] at hv
  obtain ⟨S, hS, hholds⟩ := (FdeModalFormula.Hyper.holdsIn_iff).mp
    (hv (ULift.{u} Bool) (fun _ x ↦ if x.down then .t else .f))
  rw [sequent_holdsIn_iff] at hholds
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hS
  rcases hS with rfl | rfl
  · obtain ⟨B, hB, _⟩ := hholds ⟨true⟩ (fun A hA ↦ by
      rw [Multiset.mem_singleton] at hA; subst hA; rw [FdeModalFormula.eval_var]
      exact BelnapFour.isDesignated_t)
    exact Multiset.notMem_zero B hB
  · obtain ⟨B, hB, hb⟩ := hholds ⟨false⟩ (fun A hA ↦ False.elim (Multiset.notMem_zero A hA))
    rw [Multiset.mem_singleton] at hB
    subst hB
    rw [FdeModalFormula.eval_var, BelnapFour.isDesignated_iff] at hb
    exact absurd hb (by decide)

end Soundness

end Papers.arxiv_2610_08323
