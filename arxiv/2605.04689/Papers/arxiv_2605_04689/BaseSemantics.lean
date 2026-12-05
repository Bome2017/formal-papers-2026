module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Kripke
public import Papers.arxiv_2605_04689.AtomicBases
public import Papers.arxiv_2605_04689.NaturalDeduction

import PaperLib.Order.Heyting.Term

/-!
# Sandqvist Base-Extension Support, Kripke Forcing on Bases, and Heyting Semantics

This module formalizes the second half of Section 2 (`sec:PtSbasics`) and Section 3
(`sec:KripkeHeyting`) of `main.tex` (`arXiv:2605.04689`) inside
`namespace Papers.«arxiv-2605.04689»`:
1. Sandqvist's base-extension support relation `Base.Support` ($\Vdash_{\base{B}}$), consequence
   relation `Base.SupportInf` ($\Theta \Vdash_{\base{B}} \varphi$), and validity `Base.ValidEntails`
   ($\Gamma \Vdash \varphi$).
2. Monotonicity of support under base extension, equivalence of atomic inference with atomic
   derivability (`lem:support-eq-derives-atoms`), and full soundness of intuitionistic natural
   deduction `NJProves` with respect to `Base.ValidEntails`.
3. Standard Kripke semantics on the poset of bases (`baseKripkeVal`), internal Kripke consequence
   `Base.KripkeInf`, the atomic equivalence `lem:kripke-eq-derives-atoms`, and identification with
   Heyting evaluation in the complete Heyting algebra `OrderDual (UpperSet (Base At))`.

## Main declarations

- `BaseExtension.Base.Support`, `BaseExtension.Base.SupportInf`,
  `BaseExtension.Base.ValidEntails`: Sandqvist support, base-relative inference, and validity.
- `BaseExtension.Base.Support.mono_base`, `BaseExtension.Base.SupportInf.mono_base`,
  `BaseExtension.Base.support_top`, `BaseExtension.Base.supportInf_empty_iff`,
  `BaseExtension.Base.supportInf_var_iff_derives`: monotonicity, verum support, empty-context
  redundancy, and atomic inference equivalence (`lem:support-eq-derives-atoms`).
- `BaseExtension.Base.support_bot_elim`, `BaseExtension.Base.support_or_elim`,
  `njProves_sound_valid`: soundness of NJ with respect to base-extension semantics.
- `BaseExtension.baseKripkeVal`, `BaseExtension.Base.KripkeInf`,
  `BaseExtension.Base.kripkeInf_var_iff_derives`, `BaseExtension.baseHeytingVal`,
  `BaseExtension.mem_ofDual_eval_baseHeytingVal_iff`: Kripke semantics on bases and equivalence
  with Heyting evaluation in `OrderDual (UpperSet (Base At))`.

## Source correspondence

- `main.tex` (`\label{sec:PtSbasics}`):
  - `\label{def:sandqvist-support}`: `BaseExtension.Base.Support`,
    `BaseExtension.Base.SupportInf`.
  - `\label{def:validity}`: `BaseExtension.Base.ValidEntails`.
  - `\label{lem:support-eq-derives-atoms}`: `BaseExtension.Base.supportInf_var_iff_derives`.
  - Monotonicity & empty-hypothesis remark: `BaseExtension.Base.Support.mono_base`,
    `BaseExtension.Base.support_top`, `BaseExtension.Base.supportInf_empty_iff`.
  - Soundness direction of `\label{sec:s-and-c}`: `njProves_sound_valid`.
- `main.tex` (`\label{sec:KripkeHeyting}`):
  - Kripke clauses on bases: `BaseExtension.baseKripkeVal`, `BaseExtension.Base.KripkeInf`,
    `BaseExtension.forces_imp_iff_kripkeInf`.
  - `\label{lem:kripke-eq-derives-atoms}`: `BaseExtension.Base.kripkeInf_var_iff_derives`.
  - Heyting interpretation in $\worlds^\uparrow$: `BaseExtension.baseHeytingVal`,
    `BaseExtension.mem_ofDual_eval_baseHeytingVal_iff`,
    `BaseExtension.eval_baseHeytingVal_var`, `BaseExtension.eval_baseHeytingVal_top`,
    `BaseExtension.eval_baseHeytingVal_bot`, `BaseExtension.eval_baseHeytingVal_and`,
    `BaseExtension.eval_baseHeytingVal_imp`, `BaseExtension.eval_baseHeytingVal_or`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2605_04689

namespace BaseExtension

section SandqvistSupport

variable {At : Type u}

/-- Sandqvist's base-extension support relation `B.Support φ` ($\Vdash_{\base{B}} \varphi$). -/
def Base.Support : Base At → IntFormula At → Prop
  | B, .var a => B.Derives ∅ a
  | B, .bot => ∀ a : At, B.Derives ∅ a
  | B, .and φ ψ => Base.Support B φ ∧ Base.Support B ψ
  | B, .imp φ ψ => ∀ C : Base At, B ⊆ C → Base.Support C φ → Base.Support C ψ
  | B, .or φ ψ =>
      ∀ (a : At) (C : Base At), B ⊆ C →
        (∀ D : Base At, C ⊆ D → Base.Support D φ → D.Derives ∅ a) →
        (∀ D : Base At, C ⊆ D → Base.Support D ψ → D.Derives ∅ a) →
        C.Derives ∅ a

/-- Definitional unfolding of `Base.Support` on atoms. -/
lemma Base.support_var_def (B : Base At) (a : At) :
    B.Support (.var a) = B.Derives ∅ a := rfl

/-- Atomic support clause: `B.Support (.var a) ↔ B.Derives ∅ a`. -/
@[simp, grind =] lemma Base.support_var (B : Base At) (a : At) :
    B.Support (.var a) ↔ B.Derives ∅ a := Iff.rfl

/-- Falsum support clause: `B.Support .bot ↔ ∀ a : At, B.Derives ∅ a`. -/
@[simp, grind =] lemma Base.support_bot (B : Base At) :
    B.Support .bot ↔ ∀ a : At, B.Derives ∅ a := Iff.rfl

/-- Conjunction support clause: `B.Support (φ.and ψ) ↔ B.Support φ ∧ B.Support ψ`. -/
@[simp, grind =] lemma Base.support_and (B : Base At) (φ ψ : IntFormula At) :
    B.Support (φ.and ψ) ↔ B.Support φ ∧ B.Support ψ := Iff.rfl

/-- Implication support clause:
`B.Support (φ.imp ψ) ↔ ∀ C : Base At, B ⊆ C → C.Support φ → C.Support ψ`. -/
@[simp, grind =] lemma Base.support_imp (B : Base At) (φ ψ : IntFormula At) :
    B.Support (φ.imp ψ) ↔ ∀ C : Base At, B ⊆ C → C.Support φ → C.Support ψ := Iff.rfl

/-- Base-relative inference `B.SupportInf Θ φ` ($\Theta \Vdash_{\base{B}} \varphi$):
for every extension `C ⊇ B` supporting all `θ ∈ Θ`, `C.Support φ`. -/
def Base.SupportInf (B : Base At) (Θ : Set (IntFormula At)) (φ : IntFormula At) : Prop :=
  ∀ C : Base At, B ⊆ C → (∀ θ ∈ Θ, C.Support θ) → C.Support φ

/-- Definitional unfolding of `Base.SupportInf`. -/
lemma Base.supportInf_def (B : Base At) (Θ : Set (IntFormula At)) (φ : IntFormula At) :
    B.SupportInf Θ φ = ∀ C : Base At, B ⊆ C → (∀ θ ∈ Θ, C.Support θ) → C.Support φ := rfl

/-- Characterization of `Base.SupportInf B Θ φ`. -/
@[simp, grind =] lemma Base.supportInf_iff {B : Base At} {Θ : Set (IntFormula At)}
    {φ : IntFormula At} :
    B.SupportInf Θ φ ↔ ∀ C : Base At, B ⊆ C → (∀ θ ∈ Θ, C.Support θ) → C.Support φ := Iff.rfl

/-- Disjunction support clause (`def:sandqvist-support` `(\vee)`):
`B.Support (φ.or ψ)` iff for every atom `a` and extension `C ⊇ B`,
`C.SupportInf {φ} (.var a)` and `C.SupportInf {ψ} (.var a)` imply `C.Support (.var a)`. -/
@[simp, grind =] lemma Base.support_or (B : Base At) (φ ψ : IntFormula At) :
    B.Support (φ.or ψ) ↔
      ∀ (a : At) (C : Base At), B ⊆ C →
        C.SupportInf {φ} (.var a) → C.SupportInf {ψ} (.var a) → C.Support (.var a) := by
  simp only [Base.Support, Base.supportInf_iff, Set.mem_singleton_iff, forall_eq]

/-- Implication support is singleton inference: `B.Support (φ.imp ψ) ↔ B.SupportInf {φ} ψ`. -/
theorem Base.support_imp_iff_supportInf (B : Base At) (φ ψ : IntFormula At) :
    B.Support (φ.imp ψ) ↔ B.SupportInf {φ} ψ := by
  simp [Base.support_imp, Base.supportInf_iff]

/-- Verum `IntFormula.top` is supported by every base. -/
@[simp] theorem Base.support_top (B : Base At) : B.Support .top := by
  rw [IntFormula.top_def, Base.support_imp]
  intro _ _ hbot
  exact hbot

/-- Monotonicity of Sandqvist support under base extension:
if `B ⊆ C` and `B.Support φ`, then `C.Support φ`. -/
theorem Base.Support.mono_base {B C : Base At} {φ : IntFormula At}
    (hBC : B ⊆ C) (h : B.Support φ) : C.Support φ := by
  induction φ generalizing B C with
  | var a => exact Base.derives_mono_base hBC (Base.support_var _ _ |>.mp h)
  | bot => exact fun a ↦ Base.derives_mono_base hBC ((Base.support_bot _).mp h a)
  | and φ₁ φ₂ ih₁ ih₂ =>
    rcases (Base.support_and _ _ _).mp h with ⟨h₁, h₂⟩
    exact (Base.support_and _ _ _).mpr ⟨ih₁ hBC h₁, ih₂ hBC h₂⟩
  | imp φ₁ φ₂ _ _ =>
    rw [Base.support_imp] at h ⊢
    intro D hCD hD
    exact h D (hBC.trans hCD) hD
  | or φ₁ φ₂ _ _ =>
    rw [Base.support_or] at h ⊢
    intro a D hCD h₁ h₂
    exact h a D (hBC.trans hCD) h₁ h₂

/-- Monotonicity of `Base.SupportInf` under base extension. -/
theorem Base.SupportInf.mono_base {B C : Base At} {Θ : Set (IntFormula At)} {φ : IntFormula At}
    (hBC : B ⊆ C) (h : B.SupportInf Θ φ) : C.SupportInf Θ φ :=
  fun D hCD hΘ ↦ h D (hBC.trans hCD) hΘ

/-- Empty-premise inference coincides with support (remark on line 383 of `main.tex`). -/
theorem Base.supportInf_empty_iff (B : Base At) (φ : IntFormula At) :
    B.SupportInf ∅ φ ↔ B.Support φ := by
  refine ⟨fun h ↦ h B Set.Subset.rfl fun _ hmem ↦ hmem.elim, fun h C hBC _ ↦ h.mono_base hBC⟩

/-- Support of `φ` is equivalent to support at every extension `C ⊇ B`. -/
theorem Base.support_iff_forall_extension (B : Base At) (φ : IntFormula At) :
    B.Support φ ↔ ∀ C : Base At, B ⊆ C → C.Support φ :=
  ⟨fun h _ hBC ↦ h.mono_base hBC, fun h ↦ h B Set.Subset.rfl⟩

/-- Atomic inference equivalence (`lem:support-eq-derives-atoms`):
for any set `P : Set At` of atoms and atom `a : At`,
`(IntFormula.var '' P) ⊩_B a ↔ P ⊢_B a`. -/
theorem Base.supportInf_var_iff_derives (B : Base At) (P : Set At) (a : At) :
    B.SupportInf (IntFormula.var '' P) (.var a) ↔ B.Derives P a := by
  have hded := Base.derives_union_iff_forall_extension (B := B) (P := P) (Q := ∅) (a := a)
  rw [Set.union_empty] at hded
  rw [hded, Base.supportInf_iff]
  refine ⟨fun h C hBC hP ↦ h C hBC ?_, fun h C hBC hP ↦ h C hBC ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (Base.support_var C p).mpr (hP p hp)
  · intro p hp
    exact (Base.support_var C p).mp (hP (.var p) (Set.mem_image_of_mem IntFormula.var hp))

/-- Global validity (`def:validity`): `Base.ValidEntails Γ φ` holds iff every base `B`
satisfies `B.SupportInf Γ φ`. -/
def Base.ValidEntails (Γ : Set (IntFormula At)) (φ : IntFormula At) : Prop :=
  ∀ B : Base At, B.SupportInf Γ φ

/-- Definitional unfolding of `Base.ValidEntails`. -/
lemma Base.validEntails_def (Γ : Set (IntFormula At)) (φ : IntFormula At) :
    Base.ValidEntails Γ φ = ∀ B : Base At, B.SupportInf Γ φ := rfl

/-- Characterization of `Base.ValidEntails`. -/
@[simp, grind =] lemma Base.validEntails_iff {Γ : Set (IntFormula At)} {φ : IntFormula At} :
    Base.ValidEntails Γ φ ↔ ∀ B : Base At, B.SupportInf Γ φ := Iff.rfl

/-- Ex falso quodlibet for Sandqvist support: `B.Support .bot → B.Support χ` for any `χ`. -/
theorem Base.support_bot_elim {B : Base At} {χ : IntFormula At} (hbot : B.Support .bot) :
    B.Support χ := by
  induction χ generalizing B with
  | var a => exact (Base.support_bot B).mp hbot a
  | bot => exact hbot
  | and χ₁ χ₂ ih₁ ih₂ => exact (Base.support_and _ _ _).mpr ⟨ih₁ hbot, ih₂ hbot⟩
  | imp χ₁ χ₂ _ ih₂ =>
    rw [Base.support_imp]
    intro C hBC _
    exact ih₂ (hbot.mono_base hBC)
  | or χ₁ χ₂ _ _ =>
    rw [Base.support_or]
    intro a C hBC _ _
    exact (Base.support_bot C).mp (hbot.mono_base hBC) a

/-- Disjunction elimination for Sandqvist support:
`B.Support (φ.or ψ) → B.SupportInf {φ} χ → B.SupportInf {ψ} χ → B.Support χ`. -/
theorem Base.support_or_elim {B : Base At} {φ ψ χ : IntFormula At}
    (hor : B.Support (φ.or ψ)) (h₁ : B.SupportInf {φ} χ) (h₂ : B.SupportInf {ψ} χ) :
    B.Support χ := by
  induction χ generalizing B with
  | var a => exact (Base.support_or B φ ψ).mp hor a B Set.Subset.rfl h₁ h₂
  | bot =>
    rw [Base.support_bot]
    intro a
    refine (Base.support_or B φ ψ).mp hor a B Set.Subset.rfl ?_ ?_
    · intro C hBC hφ
      exact (Base.support_bot C).mp (h₁ C hBC (by simpa using hφ)) a
    · intro C hBC hψ
      exact (Base.support_bot C).mp (h₂ C hBC (by simpa using hψ)) a
  | and χ₁ χ₂ ih₁ ih₂ =>
    refine (Base.support_and _ _ _).mpr ⟨ih₁ hor ?_ ?_, ih₂ hor ?_ ?_⟩
    · intro C hBC hφ; exact ((Base.support_and _ _ _).mp (h₁ C hBC hφ)).1
    · intro C hBC hψ; exact ((Base.support_and _ _ _).mp (h₂ C hBC hψ)).1
    · intro C hBC hφ; exact ((Base.support_and _ _ _).mp (h₁ C hBC hφ)).2
    · intro C hBC hψ; exact ((Base.support_and _ _ _).mp (h₂ C hBC hψ)).2
  | imp χ₁ χ₂ _ ih₂ =>
    rw [Base.support_imp]
    intro C hBC hχ₁
    refine ih₂ (hor.mono_base hBC) ?_ ?_
    · intro D hCD hφ
      exact (Base.support_imp D χ₁ χ₂).mp (h₁ D (hBC.trans hCD) hφ) D Set.Subset.rfl
        (hχ₁.mono_base hCD)
    · intro D hCD hψ
      exact (Base.support_imp D χ₁ χ₂).mp (h₂ D (hBC.trans hCD) hψ) D Set.Subset.rfl
        (hχ₁.mono_base hCD)
  | or χ₁ χ₂ _ _ =>
    rw [Base.support_or]
    intro a C hBC ha₁ ha₂
    refine (Base.support_or B φ ψ).mp hor a C hBC ?_ ?_
    · intro D hCD hφ
      have hdisj : D.Support (χ₁.or χ₂) := h₁ D (hBC.trans hCD) hφ
      exact (Base.support_or D χ₁ χ₂).mp hdisj a D Set.Subset.rfl
        (ha₁.mono_base hCD) (ha₂.mono_base hCD)
    · intro D hCD hψ
      have hdisj : D.Support (χ₁.or χ₂) := h₂ D (hBC.trans hCD) hψ
      exact (Base.support_or D χ₁ χ₂).mp hdisj a D Set.Subset.rfl
        (ha₁.mono_base hCD) (ha₂.mono_base hCD)

end SandqvistSupport

end BaseExtension

section Soundness

open BaseExtension

/-- Soundness of intuitionistic natural deduction `NJProves` with respect to Sandqvist
base-extension validity (`sec:s-and-c`, soundness direction). -/
theorem njProves_sound_valid {At : Type u} {Γ : List (IntFormula At)} {φ : IntFormula At}
    (h : NJProves Γ φ) : Base.ValidEntails {θ | θ ∈ Γ} φ := by
  rcases h with ⟨d⟩
  intro B
  induction d generalizing B with
  | hyp hmem =>
    intro C _ hΓ
    exact hΓ _ hmem
  | andI _ _ ih₁ ih₂ =>
    intro C hBC hΓ
    exact (Base.support_and _ _ _).mpr ⟨ih₁ B C hBC hΓ, ih₂ B C hBC hΓ⟩
  | andEL _ ih =>
    intro C hBC hΓ
    exact ((Base.support_and _ _ _).mp (ih B C hBC hΓ)).1
  | andER _ ih =>
    intro C hBC hΓ
    exact ((Base.support_and _ _ _).mp (ih B C hBC hΓ)).2
  | orIL _ ih =>
    intro C hBC hΓ
    rw [Base.support_or]
    intro a D hCD ha₁ _
    exact ha₁ D Set.Subset.rfl (by
      simpa using ih B D (hBC.trans hCD) fun θ hθ ↦ (hΓ θ hθ).mono_base hCD)
  | orIR _ ih =>
    intro C hBC hΓ
    rw [Base.support_or]
    intro a D hCD _ ha₂
    exact ha₂ D Set.Subset.rfl (by
      simpa using ih B D (hBC.trans hCD) fun θ hθ ↦ (hΓ θ hθ).mono_base hCD)
  | @orE Γ' φ' ψ' χ' _ _ _ ih₁ ih₂ ih₃ =>
    intro C hBC hΓ
    refine Base.support_or_elim (ih₁ B C hBC hΓ) ?_ ?_
    · intro D hCD hφ'
      refine ih₂ C D hCD fun θ hθ ↦ ?_
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · simpa using hφ'
      · exact (hΓ θ hθ').mono_base hCD
    · intro D hCD hψ'
      refine ih₃ C D hCD fun θ hθ ↦ ?_
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · simpa using hψ'
      · exact (hΓ θ hθ').mono_base hCD
  | @impI Γ' φ' ψ' _ ih =>
    intro C hBC hΓ
    rw [Base.support_imp]
    intro D hCD hφ'
    refine ih C D hCD fun θ hθ ↦ ?_
    rcases List.mem_cons.mp hθ with rfl | hθ'
    · exact hφ'
    · exact (hΓ θ hθ').mono_base hCD
  | impE _ _ ih₁ ih₂ =>
    intro C hBC hΓ
    exact (Base.support_imp _ _ _).mp (ih₁ B C hBC hΓ) C Set.Subset.rfl (ih₂ B C hBC hΓ)
  | botE _ ih =>
    intro C hBC hΓ
    exact Base.support_bot_elim (ih B C hBC hΓ)

end Soundness

namespace BaseExtension

section KripkeAndHeyting

variable {At : Type u}

/-- Persistent Kripke valuation on the poset `(Base At, ⊆)` sending `a : At` to the upper set
`{B : Base At | B.Derives ∅ a}`. -/
def baseKripkeVal (At : Type u) (a : At) : UpperSet (Base At) :=
  ⟨{B : Base At | B.Derives ∅ a}, fun _ _ hBC hB ↦ Base.derives_mono_base hBC hB⟩

/-- Definitional unfolding of `BaseExtension.baseKripkeVal`. -/
lemma baseKripkeVal_def (At : Type u) (a : At) :
    baseKripkeVal At a =
      ⟨{B : Base At | B.Derives ∅ a}, fun _ _ hBC hB ↦ Base.derives_mono_base hBC hB⟩ := rfl

/-- Membership in `baseKripkeVal At a` is atomic derivability `B.Derives ∅ a`. -/
@[simp, grind =] lemma mem_baseKripkeVal_iff {B : Base At} {a : At} :
    B ∈ baseKripkeVal At a ↔ B.Derives ∅ a := Iff.rfl

/-- Internal Kripke consequence `B.KripkeInf Θ φ` ($\Theta \models_{\base{B}} \varphi$)
at base `B`. -/
def Base.KripkeInf (B : Base At) (Θ : Set (IntFormula At)) (φ : IntFormula At) : Prop :=
  ∀ C : Base At, B ⊆ C → (∀ θ ∈ Θ, IntFormula.Forces (baseKripkeVal At) C θ) →
    IntFormula.Forces (baseKripkeVal At) C φ

/-- Definitional unfolding of `Base.KripkeInf`. -/
lemma Base.kripkeInf_def (B : Base At) (Θ : Set (IntFormula At)) (φ : IntFormula At) :
    B.KripkeInf Θ φ =
      ∀ C : Base At, B ⊆ C → (∀ θ ∈ Θ, IntFormula.Forces (baseKripkeVal At) C θ) →
        IntFormula.Forces (baseKripkeVal At) C φ := rfl

/-- Characterization of `Base.KripkeInf`. -/
@[simp, grind =] lemma Base.kripkeInf_iff {B : Base At} {Θ : Set (IntFormula At)}
    {φ : IntFormula At} :
    B.KripkeInf Θ φ ↔
      ∀ C : Base At, B ⊆ C → (∀ θ ∈ Θ, IntFormula.Forces (baseKripkeVal At) C θ) →
        IntFormula.Forces (baseKripkeVal At) C φ := Iff.rfl

/-- Kripke implication in terms of `Base.KripkeInf`:
`B ⊨ φ ⊃ ψ` iff `φ ⊨_B ψ`. -/
theorem forces_imp_iff_kripkeInf (B : Base At) (φ ψ : IntFormula At) :
    IntFormula.Forces (baseKripkeVal At) B (φ.imp ψ) ↔ B.KripkeInf {φ} ψ := by
  simp [IntFormula.forces_imp, Base.kripkeInf_iff]

/-- Atomic Kripke consequence coincides with atomic derivability (`lem:kripke-eq-derives-atoms`):
for any set `P : Set At` and atom `a : At`, `(IntFormula.var '' P) ⊨_B a ↔ P ⊢_B a`. -/
theorem Base.kripkeInf_var_iff_derives (B : Base At) (P : Set At) (a : At) :
    B.KripkeInf (IntFormula.var '' P) (.var a) ↔ B.Derives P a := by
  have hded := Base.derives_union_iff_forall_extension (B := B) (P := P) (Q := ∅) (a := a)
  rw [Set.union_empty] at hded
  rw [hded, Base.kripkeInf_iff]
  refine ⟨fun h C hBC hP ↦ ?_, fun h C hBC hP ↦ ?_⟩
  · have hf := h C hBC (by
      rintro _ ⟨p, hp, rfl⟩
      exact (IntFormula.forces_var _ _ _).mpr (hP p hp))
    exact (IntFormula.forces_var _ _ _).mp hf
  · exact (IntFormula.forces_var _ _ _).mpr (h C hBC fun p hp ↦
      (IntFormula.forces_var _ _ _).mp (hP (.var p) (Set.mem_image_of_mem IntFormula.var hp)))

/-- Atomic valuation in the complete Heyting algebra `OrderDual (UpperSet (Base At))`. -/
def baseHeytingVal (At : Type u) (a : At) : OrderDual (UpperSet (Base At)) :=
  OrderDual.toDual (baseKripkeVal At a)

/-- Definitional unfolding of `baseHeytingVal`. -/
lemma baseHeytingVal_def (At : Type u) (a : At) :
    baseHeytingVal At a = OrderDual.toDual (baseKripkeVal At a) := rfl

/-- Identification of Heyting evaluation in `OrderDual (UpperSet (Base At))` with Kripke
forcing (`IntFormula.eval_toDual_upperSet` specialization, Section 3 of `main.tex`). -/
theorem mem_ofDual_eval_baseHeytingVal_iff (B : Base At) (φ : IntFormula At) :
    B ∈ (OrderDual.ofDual (φ.eval (baseHeytingVal At)) : UpperSet (Base At)) ↔
      IntFormula.Forces (baseKripkeVal At) B φ :=
  IntFormula.mem_ofDual_eval_iff (baseKripkeVal At) φ B

/-- Membership in the Heyting atom denotation $\db{a}$ is atomic derivability `B.Derives ∅ a`. -/
@[simp] theorem mem_ofDual_baseHeytingVal_iff (B : Base At) (a : At) :
    B ∈ (OrderDual.ofDual (baseHeytingVal At a) : UpperSet (Base At)) ↔ B.Derives ∅ a :=
  Iff.rfl

/-- Atomic clause of Heyting denotation $\db{a} = \{B \mid B \vdash a\}$. -/
theorem eval_baseHeytingVal_var (a : At) :
    (IntFormula.var a).eval (baseHeytingVal At) = baseHeytingVal At a := rfl

/-- Verum clause of Heyting denotation $\db{\top} = \worlds$. -/
theorem eval_baseHeytingVal_top :
    (IntFormula.top : IntFormula At).eval (baseHeytingVal At) = ⊤ :=
  IntFormula.eval_top _

/-- Falsum clause of Heyting denotation $\db{\bot} = \emptyset$. -/
theorem eval_baseHeytingVal_bot :
    (IntFormula.bot : IntFormula At).eval (baseHeytingVal At) = ⊥ := rfl

/-- Conjunction clause of Heyting denotation
$\db{\varphi \wedge \psi} = \db{\varphi} \cap \db{\psi}$. -/
theorem eval_baseHeytingVal_and (φ ψ : IntFormula At) :
    (φ.and ψ).eval (baseHeytingVal At) =
      φ.eval (baseHeytingVal At) ⊓ ψ.eval (baseHeytingVal At) := rfl

/-- Implication clause of Heyting denotation
$\db{\varphi \supset \psi} = \db{\varphi} \Rightarrow \db{\psi}$. -/
theorem eval_baseHeytingVal_imp (φ ψ : IntFormula At) :
    (φ.imp ψ).eval (baseHeytingVal At) =
      φ.eval (baseHeytingVal At) ⇨ ψ.eval (baseHeytingVal At) := rfl

/-- Disjunction clause of Heyting denotation
$\db{\varphi \vee \psi} = \db{\varphi} \cup \db{\psi}$. -/
theorem eval_baseHeytingVal_or (φ ψ : IntFormula At) :
    (φ.or ψ).eval (baseHeytingVal At) =
      φ.eval (baseHeytingVal At) ⊔ ψ.eval (baseHeytingVal At) := rfl

/-- Explicit set characterization of Heyting implication in $\worlds^\uparrow$
(Section 3 of `main.tex`, line 480):
$\db{\varphi \supset \psi} =
  \bigcup \{ U \text{ upwards closed} \mid U \cap \db{\varphi} \subseteq \db{\psi} \}$. -/
theorem mem_ofDual_eval_baseHeytingVal_imp_iff (B : Base At) (φ ψ : IntFormula At) :
    B ∈ (OrderDual.ofDual ((φ.imp ψ).eval (baseHeytingVal At)) : UpperSet (Base At)) ↔
      ∃ U : UpperSet (Base At),
        ((U : Set (Base At)) ∩
          ((OrderDual.ofDual (φ.eval (baseHeytingVal At)) : UpperSet (Base At)) :
            Set (Base At)) ⊆
          ((OrderDual.ofDual (ψ.eval (baseHeytingVal At)) : UpperSet (Base At)) :
            Set (Base At))) ∧
        B ∈ U := by
  refine ⟨fun h ↦ ⟨OrderDual.ofDual ((φ.imp ψ).eval (baseHeytingVal At)), ?_, h⟩, ?_⟩
  · intro C ⟨hCimp, hCφ⟩
    change C ∈
      (OrderDual.ofDual ((φ.imp ψ).eval (baseHeytingVal At)) : UpperSet (Base At)) at hCimp
    change C ∈ (OrderDual.ofDual (φ.eval (baseHeytingVal At)) : UpperSet (Base At)) at hCφ
    change C ∈ (OrderDual.ofDual (ψ.eval (baseHeytingVal At)) : UpperSet (Base At))
    rw [mem_ofDual_eval_baseHeytingVal_iff] at hCimp hCφ ⊢
    exact (IntFormula.forces_imp _ _ _ _).mp hCimp le_rfl hCφ
  · rintro ⟨U, hUsub, hBU⟩
    rw [mem_ofDual_eval_baseHeytingVal_iff, IntFormula.forces_imp]
    intro C hBC hCφ
    rw [← mem_ofDual_eval_baseHeytingVal_iff] at hCφ ⊢
    exact hUsub ⟨U.upper hBC hBU, hCφ⟩

section Witnesses

/-- Non-vacuity and separation witness: for `At = Bool`, the empty base `∅` does not support
`IntFormula.bot` (`∅.Support .bot` is false), while `∅.Support .top` is true. -/
theorem not_support_empty_bot_bool : ¬ (∅ : Base Bool).Support .bot := by
  intro h
  have hder : (∅ : Base Bool).Derives ∅ true := (Base.support_bot ∅).mp h true
  suffices key : ∀ {Q : Set Bool} {a : Bool}, (∅ : Base Bool).Derives Q a → a ∈ Q from
    Set.notMem_empty true (key hder)
  intro Q a ha
  induction ha with
  | ref hmem => exact hmem
  | app hr _ _ => exact (Set.notMem_empty _ hr).elim

end Witnesses

end KripkeAndHeyting

end BaseExtension

end Papers.arxiv_2605_04689
