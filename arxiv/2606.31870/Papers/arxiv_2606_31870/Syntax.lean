module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31870.Formula

/-!
# Hilbert Systems and Finitary Consequence for Intuitionistic Monotone Modal Logic

This module formalizes Hilbert-style derivability for intuitionistic propositional logic
($\mathsf{IPL}$) and for constructive ($\mathsf{CM}$), Wijesekera ($\mathsf{WM}$), and
intuitionistic ($\mathsf{IM}$) monotone modal logics together with their extensions
$\mathsf{WM} \oplus \mathrm{Ax}$ and $\mathsf{IM} \oplus \mathrm{Ax}$, the finitary consequence
relation, and derived deduction and finite-conjunction lemmas over lists and multisets.

## Main declarations

- `Papers.arxiv_2606_31870.IPLProves`, `Papers.arxiv_2606_31870.HilbertProv`:
  Hilbert derivability for $\mathsf{IPL}$ and $\mathsf{CM} \oplus E$.
- `Papers.arxiv_2606_31870.cmAxioms`, `Papers.arxiv_2606_31870.CMProves`,
  `Papers.arxiv_2606_31870.wmAxioms`, `Papers.arxiv_2606_31870.WMProves`,
  `Papers.arxiv_2606_31870.imAxioms`, `Papers.arxiv_2606_31870.IMProves`,
  `Papers.arxiv_2606_31870.wmExtAxioms`, `Papers.arxiv_2606_31870.WMExtProves`,
  `Papers.arxiv_2606_31870.imExtAxioms`, `Papers.arxiv_2606_31870.IMExtProves`:
  axiom sets and provability predicates for the logics of Section 2.1.
- `Papers.arxiv_2606_31870.Entails`, `Papers.arxiv_2606_31870.IMExtEntails`,
  `Papers.arxiv_2606_31870.entails_deduction_iff`: finitary consequence and deduction theorem.

## Source correspondence

- `calculus_IM_revision.tex`: `IPLProves`, `HilbertProv`, `cmAxioms`, `CMProves`, `wmAxioms`,
  `WMProves`, `imAxioms`, `IMProves`, `wmExtAxioms`, `WMExtProves`, `imExtAxioms`, `IMExtProves`,
  `Entails`, `IMExtEntails`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u

section HilbertSystem

variable {P : Type u}

/-- Pure intuitionistic propositional logic $\mathsf{IPL}$ over the modal language $\mathcal{L}$,
closed under modus ponens and uniform substitution (without modal axioms or rules). -/
inductive IPLProves {P : Type u} : Formula P → Prop where
  /-- IPL axiom K. -/ | axK_ipl (φ ψ : Formula P) : IPLProves (φ.imp (ψ.imp φ))
  /-- IPL axiom S. -/ | axS_ipl (φ ψ χ : Formula P) :
      IPLProves ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction introduction. -/ | axAndIntro (φ ψ : Formula P) :
      IPLProves (φ.imp (ψ.imp (φ.and ψ)))
  /-- Left conjunction elimination. -/ | axAndElimL (φ ψ : Formula P) :
      IPLProves ((φ.and ψ).imp φ)
  /-- Right conjunction elimination. -/ | axAndElimR (φ ψ : Formula P) :
      IPLProves ((φ.and ψ).imp ψ)
  /-- Left disjunction introduction. -/ | axOrIntroL (φ ψ : Formula P) :
      IPLProves (φ.imp (φ.or ψ))
  /-- Right disjunction introduction. -/ | axOrIntroR (φ ψ : Formula P) :
      IPLProves (ψ.imp (φ.or ψ))
  /-- Disjunction elimination. -/ | axOrElim (φ ψ χ : Formula P) :
      IPLProves ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet. -/ | axEfq (φ : Formula P) : IPLProves (Formula.bot.imp φ)
  /-- Modus ponens. -/ | mp {φ ψ : Formula P} (h₁ : IPLProves (φ.imp ψ))
      (h₂ : IPLProves φ) : IPLProves ψ
  /-- Uniform substitution. -/ | subst {φ : Formula P} (h : IPLProves φ)
      (σ : P → Formula P) : IPLProves (φ.subst σ)

/-- Hilbert-style derivability over intuitionistic propositional logic plus monotonicity rules
$\mathsf{mon}_\Box$ and $\mathsf{mon}_\Diamond$ and an extra axiom set `E`, closed under modus
ponens and uniform substitution. -/
inductive HilbertProv {P : Type u} (E : Set (Formula P)) : Formula P → Prop where
  /-- IPL axiom K. -/ | axK_ipl (φ ψ : Formula P) : HilbertProv E (φ.imp (ψ.imp φ))
  /-- IPL axiom S. -/ | axS_ipl (φ ψ χ : Formula P) :
      HilbertProv E ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction introduction. -/ | axAndIntro (φ ψ : Formula P) :
      HilbertProv E (φ.imp (ψ.imp (φ.and ψ)))
  /-- Left conjunction elimination. -/ | axAndElimL (φ ψ : Formula P) :
      HilbertProv E ((φ.and ψ).imp φ)
  /-- Right conjunction elimination. -/ | axAndElimR (φ ψ : Formula P) :
      HilbertProv E ((φ.and ψ).imp ψ)
  /-- Left disjunction introduction. -/ | axOrIntroL (φ ψ : Formula P) :
      HilbertProv E (φ.imp (φ.or ψ))
  /-- Right disjunction introduction. -/ | axOrIntroR (φ ψ : Formula P) :
      HilbertProv E (ψ.imp (φ.or ψ))
  /-- Disjunction elimination. -/ | axOrElim (φ ψ χ : Formula P) :
      HilbertProv E ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet. -/ | axEfq (φ : Formula P) : HilbertProv E (Formula.bot.imp φ)
  /-- Inclusion of an axiom from `E`. -/ | ax {φ : Formula P} (h : φ ∈ E) : HilbertProv E φ
  /-- Modus ponens. -/ | mp {φ ψ : Formula P} (h₁ : HilbertProv E (φ.imp ψ))
      (h₂ : HilbertProv E φ) : HilbertProv E ψ
  /-- Uniform substitution. -/ | subst {φ : Formula P} (h : HilbertProv E φ)
      (σ : P → Formula P) : HilbertProv E (φ.subst σ)
  /-- Monotonicity rule for $\Box$. -/ | monBox {φ ψ : Formula P}
      (h : HilbertProv E (φ.imp ψ)) : HilbertProv E (φ.box.imp ψ.box)
  /-- Monotonicity rule for $\Diamond$. -/ | monDiam {φ ψ : Formula P}
      (h : HilbertProv E (φ.imp ψ)) : HilbertProv E (φ.diam.imp ψ.diam)

/-- Every theorem of $\mathsf{IPL}$ is derivable in `HilbertProv E` for any axiom set `E`. -/
theorem IPLProves.toHilbertProv {E : Set (Formula P)} {φ : Formula P} (h : IPLProves φ) :
    HilbertProv E φ := by
  induction h with
  | axK_ipl φ ψ => exact .axK_ipl φ ψ
  | axS_ipl φ ψ χ => exact .axS_ipl φ ψ χ
  | axAndIntro φ ψ => exact .axAndIntro φ ψ
  | axAndElimL φ ψ => exact .axAndElimL φ ψ
  | axAndElimR φ ψ => exact .axAndElimR φ ψ
  | axOrIntroL φ ψ => exact .axOrIntroL φ ψ
  | axOrIntroR φ ψ => exact .axOrIntroR φ ψ
  | axOrElim φ ψ χ => exact .axOrElim φ ψ χ
  | axEfq φ => exact .axEfq φ
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | subst _ σ ih => exact ih.subst σ

/-- Axiom set for constructive monotone modal logic $\mathsf{CM}$ (empty extra axioms). -/
def cmAxioms : Set (Formula P) := ∅
/-- Definitional expansion of `cmAxioms`. -/
theorem cmAxioms_def : (cmAxioms : Set (Formula P)) = ∅ := by rfl

/-- Derivability in constructive monotone modal logic $\mathsf{CM}$. -/
def CMProves (φ : Formula P) : Prop := HilbertProv cmAxioms φ
/-- Definitional expansion of `CMProves`. -/
theorem cmProves_def (φ : Formula P) : CMProves φ ↔ HilbertProv cmAxioms φ := by rfl

/-- Axiom set for Wijesekera monotone modal logic $\mathsf{WM}$, consisting of all instances of
$\mathsf{mnc}$. -/
def wmAxioms : Set (Formula P) := {φ | ∃ ψ, φ = axMnc ψ}
/-- Definitional expansion of `wmAxioms`. -/
theorem wmAxioms_def : (wmAxioms : Set (Formula P)) = {φ | ∃ ψ, φ = axMnc ψ} := by rfl
@[simp] theorem axMnc_mem_wmAxioms (φ : Formula P) : axMnc φ ∈ wmAxioms := by
  rw [wmAxioms_def]; exact ⟨φ, rfl⟩

/-- Derivability in Wijesekera monotone modal logic $\mathsf{WM}$. -/
def WMProves (φ : Formula P) : Prop := HilbertProv wmAxioms φ
/-- Definitional expansion of `WMProves`. -/
theorem wmProves_def (φ : Formula P) : WMProves φ ↔ HilbertProv wmAxioms φ := by rfl

/-- Axiom set for intuitionistic monotone modal logic $\mathsf{IM}$, extending `wmAxioms` with
all instances of $\mathsf{I}_\Diamond$. -/
def imAxioms : Set (Formula P) := wmAxioms ∪ {φ | ∃ ψ, φ = axIDiam ψ}
/-- Definitional expansion of `imAxioms`. -/
theorem imAxioms_def :
    (imAxioms : Set (Formula P)) = wmAxioms ∪ {φ | ∃ ψ, φ = axIDiam ψ} := by rfl

/-- `wmAxioms` is a subset of `imAxioms`. -/
theorem wmAxioms_subset_imAxioms : (wmAxioms : Set (Formula P)) ⊆ imAxioms := by
  rw [imAxioms_def]; exact Set.subset_union_left

@[simp] theorem axMnc_mem_imAxioms (φ : Formula P) : axMnc φ ∈ imAxioms := by
  rw [imAxioms_def]; exact Or.inl (axMnc_mem_wmAxioms φ)
@[simp] theorem axIDiam_mem_imAxioms (φ : Formula P) : axIDiam φ ∈ imAxioms := by
  rw [imAxioms_def]; exact Or.inr ⟨φ, rfl⟩

/-- Derivability in intuitionistic monotone modal logic $\mathsf{IM}$. -/
def IMProves (φ : Formula P) : Prop := HilbertProv imAxioms φ
/-- Definitional expansion of `IMProves`. -/
theorem imProves_def (φ : Formula P) : IMProves φ ↔ HilbertProv imAxioms φ := by rfl

/-- Axiom set for $\mathsf{WM} \oplus \mathrm{Ax}$. -/
def wmExtAxioms (Ax : Set ExtAxiom) : Set (Formula P) := wmAxioms ∪ extAxiomSet Ax
/-- Definitional expansion of `wmExtAxioms`. -/
theorem wmExtAxioms_def (Ax : Set ExtAxiom) :
    (wmExtAxioms Ax : Set (Formula P)) = wmAxioms ∪ extAxiomSet Ax := by rfl

/-- `wmAxioms` is a subset of `wmExtAxioms Ax`. -/
theorem wmAxioms_subset_wmExtAxioms (Ax : Set ExtAxiom) :
    (wmAxioms : Set (Formula P)) ⊆ wmExtAxioms Ax := by
  rw [wmExtAxioms_def]; exact Set.subset_union_left

/-- `extAxiomSet Ax` is a subset of `wmExtAxioms Ax`. -/
theorem extAxiomSet_subset_wmExtAxioms (Ax : Set ExtAxiom) :
    (extAxiomSet Ax : Set (Formula P)) ⊆ wmExtAxioms Ax := by
  rw [wmExtAxioms_def]; exact Set.subset_union_right

/-- Derivability in $\mathsf{WM} \oplus \mathrm{Ax}$. -/
def WMExtProves (Ax : Set ExtAxiom) (φ : Formula P) : Prop := HilbertProv (wmExtAxioms Ax) φ
/-- Definitional expansion of `WMExtProves`. -/
theorem wmExtProves_def (Ax : Set ExtAxiom) (φ : Formula P) :
    WMExtProves Ax φ ↔ HilbertProv (wmExtAxioms Ax) φ := by rfl

/-- Axiom set for $\mathsf{IM} \oplus \mathrm{Ax}$. -/
def imExtAxioms (Ax : Set ExtAxiom) : Set (Formula P) := imAxioms ∪ extAxiomSet Ax
/-- Definitional expansion of `imExtAxioms`. -/
theorem imExtAxioms_def (Ax : Set ExtAxiom) :
    (imExtAxioms Ax : Set (Formula P)) = imAxioms ∪ extAxiomSet Ax := by rfl

/-- `imAxioms` is a subset of `imExtAxioms Ax`. -/
theorem imAxioms_subset_imExtAxioms (Ax : Set ExtAxiom) :
    (imAxioms : Set (Formula P)) ⊆ imExtAxioms Ax := by
  rw [imExtAxioms_def]; exact Set.subset_union_left

/-- `wmExtAxioms Ax` is a subset of `imExtAxioms Ax`. -/
theorem wmExtAxioms_subset_imExtAxioms (Ax : Set ExtAxiom) :
    (wmExtAxioms Ax : Set (Formula P)) ⊆ imExtAxioms Ax := by
  rw [wmExtAxioms_def, imExtAxioms_def]
  exact Set.union_subset_union_left _ wmAxioms_subset_imAxioms

/-- `extAxiomSet Ax` is a subset of `imExtAxioms Ax`. -/
theorem extAxiomSet_subset_imExtAxioms (Ax : Set ExtAxiom) :
    (extAxiomSet Ax : Set (Formula P)) ⊆ imExtAxioms Ax := by
  rw [imExtAxioms_def]; exact Set.subset_union_right

@[simp] theorem imExtAxioms_empty :
    (imExtAxioms (∅ : Set ExtAxiom) : Set (Formula P)) = imAxioms := by simp [imExtAxioms_def]

/-- `imExtAxioms` is monotone in `Ax`. -/
theorem imExtAxioms_mono {Ax₁ Ax₂ : Set ExtAxiom} (h : Ax₁ ⊆ Ax₂) :
    (imExtAxioms Ax₁ : Set (Formula P)) ⊆ imExtAxioms Ax₂ := by
  rw [imExtAxioms_def, imExtAxioms_def]
  exact Set.union_subset_union_right _ (extAxiomSet_mono h)

/-- Derivability in $\mathsf{IM} \oplus \mathrm{Ax}$. -/
def IMExtProves (Ax : Set ExtAxiom) (φ : Formula P) : Prop := HilbertProv (imExtAxioms Ax) φ
/-- Definitional expansion of `IMExtProves`. -/
theorem imExtProves_def (Ax : Set ExtAxiom) (φ : Formula P) :
    IMExtProves Ax φ ↔ HilbertProv (imExtAxioms Ax) φ := by rfl

@[simp] theorem imExtProves_empty_iff (φ : Formula P) :
    IMExtProves (∅ : Set ExtAxiom) φ ↔ IMProves φ := by
  simp [imExtProves_def, imProves_def]

/-- Finitary consequence relation $\Phi \vdash_E \varphi$: there is a finite list `l` of formulas
in `Φ` such that $\vdash_E \bigwedge l \to \varphi$. -/
def Entails (E : Set (Formula P)) (Φ : Set (Formula P)) (φ : Formula P) : Prop :=
  ∃ l : List (Formula P), (∀ ψ ∈ l, ψ ∈ Φ) ∧ HilbertProv E ((Formula.bigAnd l).imp φ)
/-- Definitional expansion of `Entails`. -/
theorem entails_def (E : Set (Formula P)) (Φ : Set (Formula P)) (φ : Formula P) :
    Entails E Φ φ ↔
      ∃ l : List (Formula P), (∀ ψ ∈ l, ψ ∈ Φ) ∧ HilbertProv E ((Formula.bigAnd l).imp φ) := by
  rfl

/-- Consequence relation $\Phi \vdash_{\mathrm{Ax}} \varphi$ for the extension
$\mathsf{IM} \oplus \mathrm{Ax}$. -/
def IMExtEntails (Ax : Set ExtAxiom) (Φ : Set (Formula P)) (φ : Formula P) : Prop :=
  Entails (imExtAxioms Ax) Φ φ
/-- Definitional expansion of `IMExtEntails`. -/
theorem imExtEntails_def (Ax : Set ExtAxiom) (Φ : Set (Formula P)) (φ : Formula P) :
    IMExtEntails Ax Φ φ ↔ Entails (imExtAxioms Ax) Φ φ := by rfl

end HilbertSystem

/-! ### Ergonomic IPL and Consequence API -/

namespace HilbertProv

variable {P : Type u} {E E₁ E₂ : Set (Formula P)}

/-- Admissibility of replacing the axiom set `E₁` by `E₂` whenever every axiom of `E₁` is
derivable from `E₂`. -/
theorem of_subset_prov (hE : ∀ χ ∈ E₁, HilbertProv E₂ χ) {φ : Formula P}
    (h : HilbertProv E₁ φ) : HilbertProv E₂ φ := by
  induction h with
  | axK_ipl φ ψ => exact axK_ipl φ ψ
  | axS_ipl φ ψ χ => exact axS_ipl φ ψ χ
  | axAndIntro φ ψ => exact axAndIntro φ ψ
  | axAndElimL φ ψ => exact axAndElimL φ ψ
  | axAndElimR φ ψ => exact axAndElimR φ ψ
  | axOrIntroL φ ψ => exact axOrIntroL φ ψ
  | axOrIntroR φ ψ => exact axOrIntroR φ ψ
  | axOrElim φ ψ χ => exact axOrElim φ ψ χ
  | axEfq φ => exact axEfq φ
  | ax hχ => exact hE _ hχ
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | subst _ σ ih => exact ih.subst σ
  | monBox _ ih => exact ih.monBox
  | monDiam _ ih => exact ih.monDiam

/-- Monotonicity of `HilbertProv` with respect to inclusion of axiom sets. -/
theorem mono (hE : E₁ ⊆ E₂) {φ : Formula P} (h : HilbertProv E₁ φ) : HilbertProv E₂ φ :=
  of_subset_prov (fun _ hχ ↦ ax (hE hχ)) h

/-- Reflexivity of implication: $\vdash_E \varphi \to \varphi$. -/
theorem imp_refl (φ : Formula P) : HilbertProv E (φ.imp φ) :=
  ((axS_ipl φ (φ.imp φ) φ).mp (axK_ipl φ (φ.imp φ))).mp (axK_ipl φ φ)

/-- Transitivity of implication: from $\varphi \to \psi$ and $\psi \to \chi$ derive
$\varphi \to \chi$. -/
theorem imp_trans {φ ψ χ : Formula P} (h₁ : HilbertProv E (φ.imp ψ))
    (h₂ : HilbertProv E (ψ.imp χ)) : HilbertProv E (φ.imp χ) :=
  ((axS_ipl φ ψ χ).mp ((axK_ipl (ψ.imp χ) φ).mp h₂)).mp h₁

/-- Argument swapping for nested implications: from $\varphi \to (\psi \to \chi)$ derive
$\psi \to (\varphi \to \chi)$. -/
theorem imp_swap {φ ψ χ : Formula P} (h : HilbertProv E (φ.imp (ψ.imp χ))) :
    HilbertProv E (ψ.imp (φ.imp χ)) :=
  imp_trans (axK_ipl ψ φ) ((axS_ipl φ ψ χ).mp h)

/-- Post-composition under a shared antecedent: from $\beta \to \gamma$ derive
$(\alpha \to \beta) \to (\alpha \to \gamma)$. -/
theorem imp_post {α β γ : Formula P} (h : HilbertProv E (β.imp γ)) :
    HilbertProv E ((α.imp β).imp (α.imp γ)) :=
  (axS_ipl α β γ).mp ((axK_ipl (β.imp γ) α).mp h)

/-- Pre-composition in an implication: from $\alpha \to \beta$ derive
$(\beta \to \gamma) \to (\alpha \to \gamma)$. -/
theorem imp_pre {α β γ : Formula P} (h : HilbertProv E (α.imp β)) :
    HilbertProv E ((β.imp γ).imp (α.imp γ)) :=
  imp_swap (imp_trans h (imp_swap (imp_refl (β.imp γ))))

/-- Verum is provable: $\vdash_E \top$. -/
theorem top_prov : HilbertProv E (Formula.top : Formula P) := by
  rw [Formula.top_def, Formula.neg_def]
  exact imp_refl Formula.bot

/-- Every formula implies verum: $\vdash_E \varphi \to \top$. -/
theorem imp_top (φ : Formula P) : HilbertProv E (φ.imp .top) :=
  (axK_ipl Formula.top φ).mp top_prov

/-- Eliminating a $\top$-antecedent: from $\top \to \varphi$ derive $\varphi$. -/
theorem of_top_imp {φ : Formula P} (h : HilbertProv E (Formula.top.imp φ)) :
    HilbertProv E φ := h.mp top_prov

/-- Introducing a $\top$-antecedent: from $\varphi$ derive $\top \to \varphi$. -/
theorem top_imp_of {φ : Formula P} (h : HilbertProv E φ) :
    HilbertProv E (Formula.top.imp φ) := (axK_ipl φ Formula.top).mp h

/-- Currying: from $(\varphi \land \psi) \to \chi$ derive $\varphi \to (\psi \to \chi)$. -/
theorem curry {φ ψ χ : Formula P} (h : HilbertProv E ((φ.and ψ).imp χ)) :
    HilbertProv E (φ.imp (ψ.imp χ)) := imp_trans (axAndIntro φ ψ) (imp_post h)

/-- Uncurrying: from $\varphi \to (\psi \to \chi)$ derive $(\varphi \land \psi) \to \chi$. -/
theorem uncurry {φ ψ χ : Formula P} (h : HilbertProv E (φ.imp (ψ.imp χ))) :
    HilbertProv E ((φ.and ψ).imp χ) :=
  ((axS_ipl (φ.and ψ) ψ χ).mp (imp_trans (axAndElimL φ ψ) h)).mp (axAndElimR φ ψ)

/-- Conjunction introduction rule. -/
theorem and_intro {φ ψ : Formula P} (h₁ : HilbertProv E φ) (h₂ : HilbertProv E ψ) :
    HilbertProv E (φ.and ψ) := ((axAndIntro φ ψ).mp h₁).mp h₂

/-- Conjunction introduction under a shared antecedent. -/
theorem and_intro_imp {φ ψ χ : Formula P} (h₁ : HilbertProv E (χ.imp φ))
    (h₂ : HilbertProv E (χ.imp ψ)) : HilbertProv E (χ.imp (φ.and ψ)) :=
  ((axS_ipl χ ψ (φ.and ψ)).mp (imp_trans h₁ (axAndIntro φ ψ))).mp h₂

/-- Left conjunction elimination rule. -/
theorem and_elimL {φ ψ : Formula P} (h : HilbertProv E (φ.and ψ)) : HilbertProv E φ :=
  (axAndElimL φ ψ).mp h

/-- Right conjunction elimination rule. -/
theorem and_elimR {φ ψ : Formula P} (h : HilbertProv E (φ.and ψ)) : HilbertProv E ψ :=
  (axAndElimR φ ψ).mp h

/-- Commutativity of conjunction: $\vdash_E (\varphi \land \psi) \to (\psi \land \varphi)$. -/
theorem and_comm (φ ψ : Formula P) : HilbertProv E ((φ.and ψ).imp (ψ.and φ)) :=
  and_intro_imp (axAndElimR φ ψ) (axAndElimL φ ψ)

/-- Associativity of conjunction (forward direction). -/
theorem and_assoc_mp (φ ψ χ : Formula P) :
    HilbertProv E (((φ.and ψ).and χ).imp (φ.and (ψ.and χ))) :=
  and_intro_imp (imp_trans (axAndElimL (φ.and ψ) χ) (axAndElimL φ ψ))
    (and_intro_imp (imp_trans (axAndElimL (φ.and ψ) χ) (axAndElimR φ ψ)) (axAndElimR (φ.and ψ) χ))

/-- Associativity of conjunction (backward direction). -/
theorem and_assoc_mpr (φ ψ χ : Formula P) :
    HilbertProv E ((φ.and (ψ.and χ)).imp ((φ.and ψ).and χ)) :=
  and_intro_imp
    (and_intro_imp (axAndElimL φ (ψ.and χ)) (imp_trans (axAndElimR φ (ψ.and χ)) (axAndElimL ψ χ)))
    (imp_trans (axAndElimR φ (ψ.and χ)) (axAndElimR ψ χ))

/-- Functoriality of conjunction with respect to implication. -/
theorem and_imp_and {φ₁ φ₂ ψ₁ ψ₂ : Formula P} (h₁ : HilbertProv E (φ₁.imp ψ₁))
    (h₂ : HilbertProv E (φ₂.imp ψ₂)) : HilbertProv E ((φ₁.and φ₂).imp (ψ₁.and ψ₂)) :=
  and_intro_imp (imp_trans (axAndElimL φ₁ φ₂) h₁) (imp_trans (axAndElimR φ₁ φ₂) h₂)

/-- Disjunction elimination rule. -/
theorem or_elim {φ ψ χ : Formula P} (h₁ : HilbertProv E (φ.imp χ))
    (h₂ : HilbertProv E (ψ.imp χ)) : HilbertProv E ((φ.or ψ).imp χ) :=
  ((axOrElim φ ψ χ).mp h₁).mp h₂

/-- Ex falso under an antecedent: from $\varphi \to \bot$ derive $\varphi \to \psi$. -/
theorem efq_imp {φ ψ : Formula P} (h : HilbertProv E (φ.imp .bot)) :
    HilbertProv E (φ.imp ψ) := imp_trans h (axEfq ψ)

/-- Derive $\neg \varphi$ from $\varphi \to \bot$. -/
theorem neg_of_imp_bot {φ : Formula P} (h : HilbertProv E (φ.imp .bot)) :
    HilbertProv E φ.neg := by rw [Formula.neg_def]; exact h

/-- Derive $\varphi \to \bot$ from $\neg \varphi$. -/
theorem imp_bot_of_neg {φ : Formula P} (h : HilbertProv E φ.neg) :
    HilbertProv E (φ.imp .bot) := by rw [Formula.neg_def] at h; exact h

/-- Forward direction of `bigAnd` over list concatenation. -/
theorem bigAnd_append_mp :
    ∀ l₁ l₂ : List (Formula P),
      HilbertProv E ((Formula.bigAnd (l₁ ++ l₂)).imp ((Formula.bigAnd l₁).and (Formula.bigAnd l₂)))
  | [], _ => and_intro_imp (imp_top _) (imp_refl _)
  | φ :: l₁, l₂ =>
      imp_trans (and_imp_and (imp_refl φ) (bigAnd_append_mp l₁ l₂))
        (and_assoc_mpr φ (Formula.bigAnd l₁) (Formula.bigAnd l₂))

/-- Backward direction of `bigAnd` over list concatenation. -/
theorem bigAnd_append_mpr :
    ∀ l₁ l₂ : List (Formula P),
      HilbertProv E (((Formula.bigAnd l₁).and (Formula.bigAnd l₂)).imp (Formula.bigAnd (l₁ ++ l₂)))
  | [], l₂ => axAndElimR Formula.top (Formula.bigAnd l₂)
  | φ :: l₁, l₂ =>
      imp_trans (and_assoc_mp φ (Formula.bigAnd l₁) (Formula.bigAnd l₂))
        (and_imp_and (imp_refl φ) (bigAnd_append_mpr l₁ l₂))

/-- Every member of a list `l` is implied by `bigAnd l`. -/
theorem bigAnd_mem :
    ∀ {l : List (Formula P)} {φ : Formula P}, φ ∈ l → HilbertProv E ((Formula.bigAnd l).imp φ)
  | [], _, h => absurd h List.not_mem_nil
  | ψ :: l, φ, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact axAndElimL φ (Formula.bigAnd l)
      · exact imp_trans (axAndElimR ψ (Formula.bigAnd l)) (bigAnd_mem hmem)

/-- If `φ` implies every element of `l`, then `φ` implies `bigAnd l`. -/
theorem imp_bigAnd :
    ∀ {l : List (Formula P)} {φ : Formula P},
      (∀ ψ ∈ l, HilbertProv E (φ.imp ψ)) → HilbertProv E (φ.imp (Formula.bigAnd l))
  | [], _, _ => imp_top _
  | ψ :: _, _, h =>
      and_intro_imp (h ψ List.mem_cons_self)
        (imp_bigAnd (fun χ hχ ↦ h χ (List.mem_cons_of_mem ψ hχ)))

/-- If every element of `l₂` occurs in `l₁`, then `bigAnd l₁` implies `bigAnd l₂`. -/
theorem bigAnd_subset {l₁ l₂ : List (Formula P)} (h : ∀ ψ ∈ l₂, ψ ∈ l₁) :
    HilbertProv E ((Formula.bigAnd l₁).imp (Formula.bigAnd l₂)) :=
  imp_bigAnd (fun ψ hψ ↦ bigAnd_mem (h ψ hψ))

/-- Invariance of `bigAnd` under list permutations. -/
theorem bigAnd_perm {l₁ l₂ : List (Formula P)} (h : l₁.Perm l₂) :
    HilbertProv E ((Formula.bigAnd l₁).imp (Formula.bigAnd l₂)) :=
  bigAnd_subset (fun _ hψ ↦ h.symm.subset hψ)

/-- Every member of a multiset `m` is implied by `multisetBigAnd m`. -/
theorem multisetBigAnd_mem {m : Multiset (Formula P)} {φ : Formula P} (h : φ ∈ m) :
    HilbertProv E ((Formula.multisetBigAnd m).imp φ) := by
  rw [Formula.multisetBigAnd_def]
  exact bigAnd_mem (Multiset.mem_toList.mpr h)

/-- If `φ` implies every element of a multiset `m`, then `φ` implies `multisetBigAnd m`. -/
theorem imp_multisetBigAnd {m : Multiset (Formula P)} {φ : Formula P}
    (h : ∀ ψ ∈ m, HilbertProv E (φ.imp ψ)) :
    HilbertProv E (φ.imp (Formula.multisetBigAnd m)) := by
  rw [Formula.multisetBigAnd_def]
  exact imp_bigAnd (fun ψ hψ ↦ h ψ (Multiset.mem_toList.mp hψ))

/-- Subset monotonicity for `multisetBigAnd` (ignoring multiplicities). -/
theorem multisetBigAnd_subset {m₁ m₂ : Multiset (Formula P)} (h : ∀ ψ ∈ m₂, ψ ∈ m₁) :
    HilbertProv E ((Formula.multisetBigAnd m₁).imp (Formula.multisetBigAnd m₂)) :=
  imp_multisetBigAnd (fun ψ hψ ↦ multisetBigAnd_mem (h ψ hψ))

/-- Forward decomposition of `multisetBigAnd` on `φ ::ₘ m`. -/
theorem multisetBigAnd_cons_mp (φ : Formula P) (m : Multiset (Formula P)) :
    HilbertProv E ((Formula.multisetBigAnd (φ ::ₘ m)).imp (φ.and (Formula.multisetBigAnd m))) := by
  rw [Formula.multisetBigAnd_def, Formula.multisetBigAnd_def]
  have hperm : (φ ::ₘ m).toList.Perm (φ :: m.toList) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList]
  exact bigAnd_perm hperm

/-- Backward decomposition of `multisetBigAnd` on `φ ::ₘ m`. -/
theorem multisetBigAnd_cons_mpr (φ : Formula P) (m : Multiset (Formula P)) :
    HilbertProv E ((φ.and (Formula.multisetBigAnd m)).imp (Formula.multisetBigAnd (φ ::ₘ m))) := by
  rw [Formula.multisetBigAnd_def, Formula.multisetBigAnd_def]
  have hperm : (φ :: m.toList).Perm (φ ::ₘ m).toList := by
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Multiset.coe_toList, Multiset.coe_toList]
  exact bigAnd_perm hperm

/-- Forward decomposition of `multisetBigAnd` over multiset addition `m₁ + m₂`. -/
theorem multisetBigAnd_add_mp (m₁ m₂ : Multiset (Formula P)) :
    HilbertProv E
      ((Formula.multisetBigAnd (m₁ + m₂)).imp
        ((Formula.multisetBigAnd m₁).and (Formula.multisetBigAnd m₂))) := by
  rw [Formula.multisetBigAnd_def, Formula.multisetBigAnd_def, Formula.multisetBigAnd_def]
  have hperm : (m₁ + m₂).toList.Perm (m₁.toList ++ m₂.toList) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
    simp [Multiset.coe_toList]
  exact imp_trans (bigAnd_perm hperm) (bigAnd_append_mp m₁.toList m₂.toList)

/-- Backward decomposition of `multisetBigAnd` over multiset addition `m₁ + m₂`. -/
theorem multisetBigAnd_add_mpr (m₁ m₂ : Multiset (Formula P)) :
    HilbertProv E
      (((Formula.multisetBigAnd m₁).and (Formula.multisetBigAnd m₂)).imp
        (Formula.multisetBigAnd (m₁ + m₂))) := by
  rw [Formula.multisetBigAnd_def, Formula.multisetBigAnd_def, Formula.multisetBigAnd_def]
  have hperm : (m₁.toList ++ m₂.toList).Perm (m₁ + m₂).toList := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
    simp [Multiset.coe_toList]
  exact imp_trans (bigAnd_append_mpr m₁.toList m₂.toList) (bigAnd_perm hperm)

end HilbertProv

section ConsequenceAPI

variable {P : Type u} {E E₁ E₂ : Set (Formula P)} {Φ Ψ : Set (Formula P)}

/-- Monotonicity of `Entails` with respect to inclusion of axiom sets. -/
theorem entails_mono_logic (hE : E₁ ⊆ E₂) {φ : Formula P} (h : Entails E₁ Φ φ) :
    Entails E₂ Φ φ := by
  rw [entails_def] at h ⊢
  rcases h with ⟨l, hl, hprov⟩
  exact ⟨l, hl, hprov.mono hE⟩

/-- Monotonicity of `Entails` with respect to inclusion of premise sets. -/
theorem entails_mono_ctx (hΦ : Φ ⊆ Ψ) {φ : Formula P} (h : Entails E Φ φ) :
    Entails E Ψ φ := by
  rw [entails_def] at h ⊢
  rcases h with ⟨l, hl, hprov⟩
  exact ⟨l, fun ψ hψ ↦ hΦ (hl ψ hψ), hprov⟩

/-- Every theorem of `E` is entailed by any premise set `Φ`. -/
theorem entails_of_prov {φ : Formula P} (h : HilbertProv E φ) : Entails E Φ φ := by
  rw [entails_def]
  exact ⟨[], fun _ hmem ↦ absurd hmem List.not_mem_nil, (HilbertProv.axK_ipl φ Formula.top).mp h⟩

/-- Every premise in `Φ` is entailed by `Φ`. -/
theorem entails_hyp {φ : Formula P} (h : φ ∈ Φ) : Entails E Φ φ := by
  rw [entails_def]
  exact ⟨[φ], fun ψ hψ ↦ by rw [List.mem_singleton.mp hψ]; exact h,
    HilbertProv.axAndElimL φ Formula.top⟩

/-- Modus ponens for `Entails`. -/
theorem entails_mp {φ ψ : Formula P} (h₁ : Entails E Φ (φ.imp ψ)) (h₂ : Entails E Φ φ) :
    Entails E Φ ψ := by
  rw [entails_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨l₁, hl₁, hp₁⟩
  rcases h₂ with ⟨l₂, hl₂, hp₂⟩
  refine ⟨l₁ ++ l₂, fun χ hχ ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hχ with h | h
    · exact hl₁ χ h
    · exact hl₂ χ h
  · have hA : HilbertProv E ((Formula.bigAnd (l₁ ++ l₂)).imp (φ.imp ψ)) :=
      HilbertProv.imp_trans (HilbertProv.bigAnd_subset (fun _ h ↦ List.mem_append_left l₂ h)) hp₁
    have hB : HilbertProv E ((Formula.bigAnd (l₁ ++ l₂)).imp φ) :=
      HilbertProv.imp_trans (HilbertProv.bigAnd_subset (fun _ h ↦ List.mem_append_right l₁ h)) hp₂
    exact ((HilbertProv.axS_ipl (Formula.bigAnd (l₁ ++ l₂)) φ ψ).mp hA).mp hB

/-- Deduction theorem for `Entails`. -/
theorem entails_deduction_iff {φ ψ : Formula P} :
    Entails E (insert φ Φ) ψ ↔ Entails E Φ (φ.imp ψ) := by
  classical
  rw [entails_def, entails_def]
  constructor
  · rintro ⟨l, hl, hprov⟩
    let l' : List (Formula P) := l.filter (fun χ ↦ decide (χ ≠ φ))
    refine ⟨l', fun χ hχ ↦ ?_, ?_⟩
    · simp only [l', List.mem_filter, decide_eq_true_eq] at hχ
      rcases hl χ hχ.1 with rfl | hΦ
      · exact absurd rfl hχ.2
      · exact hΦ
    · have hsub : ∀ χ ∈ l, χ ∈ φ :: l' := fun χ hχ ↦ by
        by_cases hEq : χ = φ
        · rw [hEq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem φ (by simp [l', hχ, hEq])
      have h1 : HilbertProv E ((φ.and (Formula.bigAnd l')).imp ψ) :=
        HilbertProv.imp_trans (HilbertProv.bigAnd_subset hsub) hprov
      exact HilbertProv.imp_swap (HilbertProv.curry h1)
  · rintro ⟨l, hl, hprov⟩
    refine ⟨φ :: l, fun χ hχ ↦ ?_, HilbertProv.uncurry (HilbertProv.imp_swap hprov)⟩
    rcases List.mem_cons.mp hχ with rfl | hmem
    · exact Set.mem_insert _ Φ
    · exact Set.mem_insert_of_mem φ (hl χ hmem)

/-- Cut rule for `Entails`. -/
theorem entails_cut {φ ψ : Formula P} (h₁ : Entails E Φ φ) (h₂ : Entails E (insert φ Φ) ψ) :
    Entails E Φ ψ := entails_mp (entails_deduction_iff.mp h₂) h₁

/-- Conjunction characterization for `Entails`. -/
theorem entails_and_iff {φ ψ : Formula P} :
    Entails E Φ (φ.and ψ) ↔ Entails E Φ φ ∧ Entails E Φ ψ :=
  ⟨fun h ↦ ⟨entails_mp (entails_of_prov (HilbertProv.axAndElimL φ ψ)) h,
      entails_mp (entails_of_prov (HilbertProv.axAndElimR φ ψ)) h⟩,
   fun ⟨h₁, h₂⟩ ↦ entails_mp (entails_mp (entails_of_prov (HilbertProv.axAndIntro φ ψ)) h₁) h₂⟩

/-- Left disjunction introduction for `Entails`. -/
theorem entails_or_left {φ ψ : Formula P} (h : Entails E Φ φ) : Entails E Φ (φ.or ψ) :=
  entails_mp (entails_of_prov (HilbertProv.axOrIntroL φ ψ)) h

/-- Right disjunction introduction for `Entails`. -/
theorem entails_or_right {φ ψ : Formula P} (h : Entails E Φ ψ) : Entails E Φ (φ.or ψ) :=
  entails_mp (entails_of_prov (HilbertProv.axOrIntroR φ ψ)) h

/-- Disjunction elimination for `Entails`. -/
theorem entails_or_elim {φ ψ χ : Formula P} (h : Entails E Φ (φ.or ψ))
    (h₁ : Entails E (insert φ Φ) χ) (h₂ : Entails E (insert ψ Φ) χ) : Entails E Φ χ :=
  entails_mp (entails_mp (entails_mp (entails_of_prov (HilbertProv.axOrElim φ ψ χ))
    (entails_deduction_iff.mp h₁)) (entails_deduction_iff.mp h₂)) h

/-- Ex falso quodlibet for `Entails`. -/
theorem entails_efq {φ : Formula P} (h : Entails E Φ .bot) : Entails E Φ φ :=
  entails_mp (entails_of_prov (HilbertProv.axEfq φ)) h

/-- Entailment from the empty premise set coincides with Hilbert derivability. -/
theorem entails_empty_iff {φ : Formula P} : Entails E ∅ φ ↔ HilbertProv E φ := by
  constructor
  · intro h
    rw [entails_def] at h
    rcases h with ⟨l, hl, hprov⟩
    cases l with
    | nil => exact HilbertProv.of_top_imp hprov
    | cons ψ _ => exact absurd (hl ψ List.mem_cons_self) (Set.notMem_empty ψ)
  · exact entails_of_prov

/-- Entailment from a singleton premise `{φ}` coincides with derivability of `φ.imp ψ`. -/
theorem entails_singleton_iff {φ ψ : Formula P} :
    Entails E {φ} ψ ↔ HilbertProv E (φ.imp ψ) := by
  have h : ({φ} : Set (Formula P)) = insert φ ∅ := by ext; simp
  rw [h, entails_deduction_iff, entails_empty_iff]

/-- Singleton monotonicity for $\Box$ in `Entails`. -/
theorem entails_monBox_singleton {φ ψ : Formula P} (h : Entails E {φ} ψ) :
    Entails E {φ.box} ψ.box :=
  entails_singleton_iff.mpr (HilbertProv.monBox (entails_singleton_iff.mp h))

/-- Singleton monotonicity for $\Diamond$ in `Entails`. -/
theorem entails_monDiam_singleton {φ ψ : Formula P} (h : Entails E {φ} ψ) :
    Entails E {φ.diam} ψ.diam :=
  entails_singleton_iff.mpr (HilbertProv.monDiam (entails_singleton_iff.mp h))

end ConsequenceAPI

end Papers.arxiv_2606_31870

end
