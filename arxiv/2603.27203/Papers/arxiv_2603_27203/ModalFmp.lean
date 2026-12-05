module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.KripkeSemantics
public import Papers.arxiv_2603_27203.DescriptiveCoding

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Encodable.Basic
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Data.Nat.BitIndices

/-!
# Degrees of the Finite Model Property for Normal Modal Logics

Formalizes **Definition 3.6**, **Lemma 3.7**, and **Theorem 3.8** of Aguilera, Bezhanishvili, and
Takahashi (*The Cardinalities of Intervals of Equational Theories and Logics*,
`arXiv:2603.27203v2`), using standard Lean axioms only:

- Normal modal logics (`modalSubst`, `IsModalPropTaut`, `IsNormalModalLogic`, `NExtModal`,
  Hilbert characterization `isNormalModalLogic_iff_hilbert` via Kalmár completeness).
- **Definition 3.6**: finite nonempty Kripke frames `FinKripkeFrame`
  (`frameValid_iff_exists_finKripkeFrame`), `modalFFr`, `modalFmpSpan`, `modalDegreeFmp`, and
  non-vacuity (`modalKLogic`, `modalKLogic_nonvacuous`).
- Primitive-recursive coding (`encodeModalFormula`, `validModalCode`, `substModalCode`,
  `modalValBool`) and $\Pi^0_1(L_0)$ bound `codedNExtModal_isPi0In_one`.
- **Lemma 3.7 & Theorem 3.8**:
  `modalFmpSpan_isPi0In_two` ($\Pi^0_2(L_0 \oplus L)$) and `modal_degree_fmp_dichotomy`
  (`modalDegreeFmp L₀ L ≤ ℵ₀ ∨ modalDegreeFmp L₀ L = 2 ^ ℵ₀`).

## Source correspondence

`main.tex` (lines 318–325, 401–438): `\label{Def degree fmp}`, `\label{Thm degree fmp}`.
-/

public section

open Set Function Cardinal
open scoped Computability

namespace Papers.arxiv_2603_27203

/-! ### Normal modal logics and Hilbert characterization -/

section NormalModalLogic

/-- Simultaneous uniform substitution on modal formulas `UnimodalFormula ℕ`. -/
def modalSubst (σ : ℕ → UnimodalFormula ℕ) : UnimodalFormula ℕ → UnimodalFormula ℕ
  | .var p => σ p
  | .bot => .bot
  | .imp φ ψ => (modalSubst σ φ).imp (modalSubst σ ψ)
  | .box φ => (modalSubst σ φ).box

@[simp, grind =] lemma modalSubst_var (σ : ℕ → UnimodalFormula ℕ) (p : ℕ) :
    modalSubst σ (.var p) = σ p := by rw [modalSubst]
@[simp, grind =] lemma modalSubst_bot (σ : ℕ → UnimodalFormula ℕ) :
    modalSubst σ .bot = .bot := by rw [modalSubst]
@[simp, grind =] lemma modalSubst_imp (σ : ℕ → UnimodalFormula ℕ) (φ ψ : UnimodalFormula ℕ) :
    modalSubst σ (φ.imp ψ) = (modalSubst σ φ).imp (modalSubst σ ψ) := by rw [modalSubst]
@[simp, grind =] lemma modalSubst_box (σ : ℕ → UnimodalFormula ℕ) (φ : UnimodalFormula ℕ) :
    modalSubst σ φ.box = (modalSubst σ φ).box := by rw [modalSubst]

/-- Boolean valuation on `UnimodalFormula ℕ` respecting `⊥` and `→`. -/
def IsPropValuation (v : UnimodalFormula ℕ → Bool) : Prop :=
  v .bot = false ∧ ∀ φ ψ : UnimodalFormula ℕ, v (φ.imp ψ) = (!v φ || v ψ)

lemma isPropValuation_def (v : UnimodalFormula ℕ → Bool) :
    IsPropValuation v =
      (v .bot = false ∧ ∀ φ ψ : UnimodalFormula ℕ, v (φ.imp ψ) = (!v φ || v ψ)) := by
  rw [IsPropValuation]

@[simp, grind =] lemma isPropValuation_iff (v : UnimodalFormula ℕ → Bool) :
    IsPropValuation v ↔
      v .bot = false ∧ ∀ φ ψ : UnimodalFormula ℕ, v (φ.imp ψ) = (!v φ || v ψ) := Iff.rfl

/-- Classical propositional tautology on `UnimodalFormula ℕ` (treating `var` and `box` as atoms). -/
def IsModalPropTaut (φ : UnimodalFormula ℕ) : Prop :=
  ∀ v : UnimodalFormula ℕ → Bool, IsPropValuation v → v φ = true

lemma isModalPropTaut_def (φ : UnimodalFormula ℕ) :
    IsModalPropTaut φ = ∀ v : UnimodalFormula ℕ → Bool, IsPropValuation v → v φ = true := by
  rw [IsModalPropTaut]

@[simp, grind =] lemma isModalPropTaut_iff (φ : UnimodalFormula ℕ) :
    IsModalPropTaut φ ↔ ∀ v : UnimodalFormula ℕ → Bool, IsPropValuation v → v φ = true := Iff.rfl

/-- Propositional Hilbert axiom K: `p₀ → (p₁ → p₀)`. -/
def modalPropAxK : UnimodalFormula ℕ :=
  (UnimodalFormula.var 0).imp ((UnimodalFormula.var 1).imp (UnimodalFormula.var 0))
/-- Propositional Hilbert axiom S: `(p₀ → (p₁ → p₂)) → ((p₀ → p₁) → (p₀ → p₂))`. -/
def modalPropAxS : UnimodalFormula ℕ :=
  ((UnimodalFormula.var 0).imp ((UnimodalFormula.var 1).imp (UnimodalFormula.var 2))).imp
    (((UnimodalFormula.var 0).imp (UnimodalFormula.var 1)).imp
      ((UnimodalFormula.var 0).imp (UnimodalFormula.var 2)))
/-- Propositional double-negation elimination axiom: `((p₀ → ⊥) → ⊥) → p₀`. -/
def modalPropAxDNE : UnimodalFormula ℕ :=
  (((UnimodalFormula.var 0).imp .bot).imp .bot).imp (UnimodalFormula.var 0)
/-- Modal distribution axiom K: `□(p₀ → p₁) → (□p₀ → □p₁)`. -/
def modalAxiomK : UnimodalFormula ℕ :=
  (UnimodalFormula.box ((UnimodalFormula.var 0).imp (UnimodalFormula.var 1))).imp
    ((UnimodalFormula.box (UnimodalFormula.var 0)).imp
      (UnimodalFormula.box (UnimodalFormula.var 1)))

lemma modalPropAxK_def :
    modalPropAxK =
      (UnimodalFormula.var 0).imp ((UnimodalFormula.var 1).imp (UnimodalFormula.var 0)) := by
  rw [modalPropAxK]
lemma modalPropAxS_def :
    modalPropAxS =
      ((UnimodalFormula.var 0).imp ((UnimodalFormula.var 1).imp (UnimodalFormula.var 2))).imp
        (((UnimodalFormula.var 0).imp (UnimodalFormula.var 1)).imp
          ((UnimodalFormula.var 0).imp (UnimodalFormula.var 2))) := by rw [modalPropAxS]
lemma modalPropAxDNE_def :
    modalPropAxDNE =
      (((UnimodalFormula.var 0).imp .bot).imp .bot).imp (UnimodalFormula.var 0) := by
  rw [modalPropAxDNE]
lemma modalAxiomK_def :
    modalAxiomK =
      (UnimodalFormula.box ((UnimodalFormula.var 0).imp (UnimodalFormula.var 1))).imp
        ((UnimodalFormula.box (UnimodalFormula.var 0)).imp
          (UnimodalFormula.box (UnimodalFormula.var 1))) := by rw [modalAxiomK]

/-- A **normal modal logic** contains all propositional tautologies and `modalAxiomK`, and is
closed under modus ponens, necessitation, and uniform substitution. -/
def IsNormalModalLogic (L : Set (UnimodalFormula ℕ)) : Prop :=
  (∀ φ, IsModalPropTaut φ → φ ∈ L) ∧ modalAxiomK ∈ L ∧
  (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧ (∀ φ, φ ∈ L → φ.box ∈ L) ∧
  (∀ φ σ, φ ∈ L → modalSubst σ φ ∈ L)

lemma isNormalModalLogic_def (L : Set (UnimodalFormula ℕ)) :
    IsNormalModalLogic L =
      ((∀ φ, IsModalPropTaut φ → φ ∈ L) ∧ modalAxiomK ∈ L ∧
      (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧ (∀ φ, φ ∈ L → φ.box ∈ L) ∧
      (∀ φ σ, φ ∈ L → modalSubst σ φ ∈ L)) := by rw [IsNormalModalLogic]

@[simp, grind =] lemma isNormalModalLogic_iff (L : Set (UnimodalFormula ℕ)) :
    IsNormalModalLogic L ↔
      (∀ φ, IsModalPropTaut φ → φ ∈ L) ∧ modalAxiomK ∈ L ∧
      (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧ (∀ φ, φ ∈ L → φ.box ∈ L) ∧
      (∀ φ σ, φ ∈ L → modalSubst σ φ ∈ L) := Iff.rfl

/-- The lattice `NExtModal L₀` of normal modal extensions of `L₀`. -/
def NExtModal (L₀ : Set (UnimodalFormula ℕ)) : Set (Set (UnimodalFormula ℕ)) :=
  {L | IsNormalModalLogic L ∧ L₀ ⊆ L}

lemma nExtModal_def (L₀ : Set (UnimodalFormula ℕ)) :
    NExtModal L₀ = {L | IsNormalModalLogic L ∧ L₀ ⊆ L} := by rw [NExtModal]

@[simp, grind =] lemma mem_nExtModal_iff {L₀ L : Set (UnimodalFormula ℕ)} :
    L ∈ NExtModal L₀ ↔ IsNormalModalLogic L ∧ L₀ ⊆ L := Iff.rfl

private inductive PropDerives (L : Set (UnimodalFormula ℕ)) :
    List (UnimodalFormula ℕ) → UnimodalFormula ℕ → Prop
  | of_mem {Γ φ} : φ ∈ L → PropDerives L Γ φ
  | hyp {Γ φ} : φ ∈ Γ → PropDerives L Γ φ
  | mp {Γ φ ψ} : PropDerives L Γ (φ.imp ψ) → PropDerives L Γ φ → PropDerives L Γ ψ

private lemma propDerives_nil_mem {L : Set (UnimodalFormula ℕ)}
    (hmp : ∀ φ ψ : UnimodalFormula ℕ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) {φ : UnimodalFormula ℕ}
    (h : PropDerives L [] φ) : φ ∈ L := by
  generalize hΓ : ([] : List (UnimodalFormula ℕ)) = Γ at h
  induction h with
  | of_mem hm => exact hm
  | hyp hmem => subst hΓ; cases hmem
  | mp _ _ ih1 ih2 => exact hmp _ _ ih1 ih2

private lemma propDerives_weaken {L : Set (UnimodalFormula ℕ)} {Γ Δ : List (UnimodalFormula ℕ)}
    {φ : UnimodalFormula ℕ} (hsub : ∀ ψ ∈ Γ, ψ ∈ Δ) (h : PropDerives L Γ φ) :
    PropDerives L Δ φ := by
  induction h with
  | of_mem hm => exact .of_mem hm
  | hyp hmem => exact .hyp (hsub _ hmem)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

private lemma propDerives_deduction {L : Set (UnimodalFormula ℕ)}
    (hK : ∀ φ ψ : UnimodalFormula ℕ, φ.imp (ψ.imp φ) ∈ L)
    (hS : ∀ φ ψ χ : UnimodalFormula ℕ, (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ L)
    {Γ : List (UnimodalFormula ℕ)} {α β : UnimodalFormula ℕ}
    (h : PropDerives L (α :: Γ) β) : PropDerives L Γ (α.imp β) := by
  generalize hΔ : α :: Γ = Δ at h
  induction h with
  | of_mem hm => exact .mp (.of_mem (hK _ α)) (.of_mem hm)
  | @hyp γ hmem =>
    subst hΔ
    rcases List.mem_cons.mp hmem with rfl | hΓ
    · exact .mp (.mp (.of_mem (hS γ (γ.imp γ) γ)) (.of_mem (hK γ (γ.imp γ)))) (.of_mem (hK γ γ))
    · exact .mp (.of_mem (hK _ α)) (.hyp hΓ)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.of_mem (hS α _ _)) ih1) ih2

private lemma propDerives_efq {L : Set (UnimodalFormula ℕ)}
    (hK : ∀ φ ψ : UnimodalFormula ℕ, φ.imp (ψ.imp φ) ∈ L)
    (hS : ∀ φ ψ χ : UnimodalFormula ℕ, (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ L)
    (hDNE : ∀ φ : UnimodalFormula ℕ, ((φ.imp .bot).imp .bot).imp φ ∈ L)
    (Γ : List (UnimodalFormula ℕ)) (α : UnimodalFormula ℕ) :
    PropDerives L Γ (UnimodalFormula.bot.imp α) := by
  refine propDerives_deduction hK hS (.mp (.of_mem (hDNE α)) (propDerives_deduction hK hS ?_))
  exact .hyp (by simp)

private lemma propDerives_case_split {L : Set (UnimodalFormula ℕ)}
    (hK : ∀ φ ψ : UnimodalFormula ℕ, φ.imp (ψ.imp φ) ∈ L)
    (hS : ∀ φ ψ χ : UnimodalFormula ℕ, (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ L)
    (hDNE : ∀ φ : UnimodalFormula ℕ, ((φ.imp .bot).imp .bot).imp φ ∈ L)
    {Γ : List (UnimodalFormula ℕ)} {α φ : UnimodalFormula ℕ}
    (hpos : PropDerives L (α :: Γ) φ) (hneg : PropDerives L ((α.imp .bot) :: Γ) φ) :
    PropDerives L Γ φ := by
  refine .mp (.of_mem (hDNE φ)) (propDerives_deduction hK hS ?_)
  have hnotα : PropDerives L ((φ.imp .bot) :: Γ) (α.imp .bot) :=
    propDerives_deduction hK hS (.mp (.hyp (by simp))
      (propDerives_weaken (fun _ h ↦ by rcases List.mem_cons.mp h with rfl | h <;> simp [h])
        hpos))
  have hφ' : PropDerives L ((φ.imp .bot) :: Γ) φ :=
    .mp (propDerives_deduction hK hS
      (propDerives_weaken (Δ := (α.imp .bot) :: (φ.imp .bot) :: Γ)
        (fun _ h ↦ by rcases List.mem_cons.mp h with rfl | h <;> simp [h]) hneg)) hnotα
  exact .mp (.hyp (by simp)) hφ'

private def propLit (v : UnimodalFormula ℕ → Bool) (φ : UnimodalFormula ℕ) : UnimodalFormula ℕ :=
  if v φ then φ else φ.imp .bot

private def propAtoms : UnimodalFormula ℕ → List (UnimodalFormula ℕ)
  | .var p => [.var p] | .bot => [] | .imp φ ψ => propAtoms φ ++ propAtoms ψ | .box φ => [.box φ]

private def isPropAtom : UnimodalFormula ℕ → Prop
  | .var _ => True | .box _ => True | _ => False

private lemma mem_propAtoms_isPropAtom :
    ∀ {φ α : UnimodalFormula ℕ}, α ∈ propAtoms φ → isPropAtom α
  | .var _, _, h => by simp only [propAtoms, List.mem_singleton] at h; subst h; trivial
  | .bot, _, h => by simp [propAtoms] at h
  | .imp _ _, _, h => by
    simp only [propAtoms, List.mem_append] at h
    exact h.elim mem_propAtoms_isPropAtom mem_propAtoms_isPropAtom
  | .box _, _, h => by simp only [propAtoms, List.mem_singleton] at h; subst h; trivial

private def evalPropVal (g : UnimodalFormula ℕ → Bool) : UnimodalFormula ℕ → Bool
  | .var p => g (.var p) | .bot => false
  | .imp φ ψ => !(evalPropVal g φ) || evalPropVal g ψ | .box φ => g (.box φ)

private lemma evalPropVal_of_isPropAtom (g : UnimodalFormula ℕ → Bool) {α : UnimodalFormula ℕ}
    (h : isPropAtom α) : evalPropVal g α = g α := by
  cases α <;> first | rfl | exact h.elim

private lemma kalmar_val_derives {L : Set (UnimodalFormula ℕ)}
    (hK : ∀ φ ψ : UnimodalFormula ℕ, φ.imp (ψ.imp φ) ∈ L)
    (hS : ∀ φ ψ χ : UnimodalFormula ℕ, (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ L)
    (hDNE : ∀ φ : UnimodalFormula ℕ, ((φ.imp .bot).imp .bot).imp φ ∈ L)
    {v : UnimodalFormula ℕ → Bool} (hv : IsPropValuation v) {Δ : List (UnimodalFormula ℕ)} :
    ∀ φ : UnimodalFormula ℕ, (∀ α ∈ propAtoms φ, α ∈ Δ) →
      PropDerives L (Δ.map (propLit v)) (propLit v φ)
  | .var p, hs => .hyp (List.mem_map.mpr ⟨.var p, hs _ (by simp [propAtoms]), rfl⟩)
  | .box φ, hs => .hyp (List.mem_map.mpr ⟨.box φ, hs _ (by simp [propAtoms]), rfl⟩)
  | .bot, _ => by
    simp only [propLit, hv.1, Bool.false_eq_true, ↓reduceIte]
    exact propDerives_deduction hK hS (.hyp (by simp))
  | .imp φ ψ, hs => by
    have ihφ := kalmar_val_derives hK hS hDNE hv φ fun α h ↦ hs α (by simp [propAtoms, h])
    have ihψ := kalmar_val_derives hK hS hDNE hv ψ fun α h ↦ hs α (by simp [propAtoms, h])
    have hi := hv.2 φ ψ
    cases hφ : v φ <;> cases hψ : v ψ
    · simp only [propLit, hi, hφ, hψ] at ihφ ⊢
      exact propDerives_deduction hK hS (.mp (propDerives_efq hK hS hDNE _ ψ)
        (.mp (propDerives_weaken (fun _ h ↦ by simp [h]) ihφ) (.hyp (by simp))))
    · simp only [propLit, hi, hφ, hψ] at ihψ ⊢; exact .mp (.of_mem (hK ψ φ)) ihψ
    · simp only [propLit, hi, hφ, hψ] at ihφ ihψ ⊢
      exact propDerives_deduction hK hS (.mp (propDerives_weaken (fun _ h ↦ by simp [h]) ihψ)
        (.mp (.hyp (by simp)) (propDerives_weaken (fun _ h ↦ by simp [h]) ihφ)))
    · simp only [propLit, hi, hφ, hψ] at ihψ ⊢; exact .mp (.of_mem (hK ψ φ)) ihψ

private lemma kalmar_elim_atoms {L : Set (UnimodalFormula ℕ)}
    (hK : ∀ φ ψ : UnimodalFormula ℕ, φ.imp (ψ.imp φ) ∈ L)
    (hS : ∀ φ ψ χ : UnimodalFormula ℕ, (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ L)
    (hDNE : ∀ φ : UnimodalFormula ℕ, ((φ.imp .bot).imp .bot).imp φ ∈ L)
    {φ : UnimodalFormula ℕ} :
    ∀ (Δ Γ : List (UnimodalFormula ℕ)), Δ.Nodup → (∀ α ∈ Δ, isPropAtom α) →
      (∀ g : UnimodalFormula ℕ → Bool, PropDerives L (Δ.map (propLit (evalPropVal g)) ++ Γ) φ) →
      PropDerives L Γ φ
  | [], Γ, _, _, hall => by simpa using hall (fun _ ↦ false)
  | α :: Δ, Γ, hnd, hatom, hall => by
    obtain ⟨hα_not, hndΔ⟩ := List.nodup_cons.mp hnd
    have hα_at : isPropAtom α := hatom α (by simp)
    have hΔ_at : ∀ β ∈ Δ, isPropAtom β := fun β hβ ↦ hatom β (by simp [hβ])
    have hbranch : ∀ b : Bool, PropDerives L ((if b then α else α.imp .bot) :: Γ) φ := fun b ↦ by
      refine kalmar_elim_atoms hK hS hDNE Δ _ hndΔ hΔ_at fun g ↦ ?_
      let g' := Function.update g α b
      refine propDerives_weaken (fun ψ hψ ↦ ?_) (hall g')
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map] at hψ
      rcases hψ with rfl | ⟨β, hβ, rfl⟩ | hΓ
      · simp [propLit, evalPropVal_of_isPropAtom g' hα_at, g']
      · have hne : β ≠ α := fun h ↦ hα_not (h ▸ hβ)
        have heq : evalPropVal g' β = evalPropVal g β := by
          rw [evalPropVal_of_isPropAtom g' (hΔ_at β hβ), evalPropVal_of_isPropAtom g (hΔ_at β hβ)]
          simp [g', hne]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨β, hβ, by simp [propLit, heq]⟩)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hΓ)
    exact propDerives_case_split hK hS hDNE (by simpa using hbranch true)
      (by simpa using hbranch false)

/-- **Hilbert-style characterization of normal modal logics**: `IsNormalModalLogic L` holds iff
`L` contains `modalPropAxK`, `modalPropAxS`, `modalPropAxDNE`, and `modalAxiomK`, and is closed
under modus ponens, necessitation, and uniform substitution. -/
theorem isNormalModalLogic_iff_hilbert (L : Set (UnimodalFormula ℕ)) :
    IsNormalModalLogic L ↔
      modalPropAxK ∈ L ∧ modalPropAxS ∈ L ∧ modalPropAxDNE ∈ L ∧ modalAxiomK ∈ L ∧
      (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧ (∀ φ, φ ∈ L → φ.box ∈ L) ∧
      (∀ φ σ, φ ∈ L → modalSubst σ φ ∈ L) := by
  constructor
  · rintro ⟨ht, hK, hmp, hnec, hsub⟩
    refine ⟨ht _ fun v ⟨_, hi⟩ ↦ ?_, ht _ fun v ⟨_, hi⟩ ↦ ?_, ht _ fun v ⟨hb, hi⟩ ↦ ?_,
      hK, hmp, hnec, hsub⟩
    · simp only [modalPropAxK_def, hi]; cases v (.var 0) <;> cases v (.var 1) <;> rfl
    · simp only [modalPropAxS_def, hi]
      cases v (.var 0) <;> cases v (.var 1) <;> cases v (.var 2) <;> rfl
    · simp only [modalPropAxDNE_def, hi, hb]; cases v (.var 0) <;> rfl
  · rintro ⟨hAxK, hAxS, hAxDNE, hK, hmp, hnec, hsub⟩
    refine ⟨fun φ hφ ↦ ?_, hK, hmp, hnec, hsub⟩
    have hKi : ∀ ψ χ : UnimodalFormula ℕ, ψ.imp (χ.imp ψ) ∈ L := fun ψ χ ↦ by
      simpa [modalPropAxK_def] using hsub modalPropAxK (fun n ↦ if n = 0 then ψ else χ) hAxK
    have hSi : ∀ ψ χ θ : UnimodalFormula ℕ,
        (ψ.imp (χ.imp θ)).imp ((ψ.imp χ).imp (ψ.imp θ)) ∈ L := fun ψ χ θ ↦ by
      simpa [modalPropAxS_def] using
        hsub modalPropAxS (fun n ↦ if n = 0 then ψ else if n = 1 then χ else θ) hAxS
    have hDi : ∀ ψ : UnimodalFormula ℕ, ((ψ.imp .bot).imp .bot).imp ψ ∈ L := fun ψ ↦ by
      simpa [modalPropAxDNE_def] using hsub modalPropAxDNE (fun _ ↦ ψ) hAxDNE
    refine propDerives_nil_mem hmp (kalmar_elim_atoms hKi hSi hDi (propAtoms φ).dedup []
      (List.nodup_dedup _) (fun α hα ↦ mem_propAtoms_isPropAtom (List.mem_dedup.mp hα)) fun g ↦ ?_)
    have hv : IsPropValuation (evalPropVal g) := ⟨rfl, fun _ _ ↦ rfl⟩
    have hval := kalmar_val_derives hKi hSi hDi hv φ (fun α hα ↦ List.mem_dedup.mpr hα)
    simpa [propLit, hφ _ hv] using hval

end NormalModalLogic

/-! ### Finite Kripke frames and Definition 3.6 -/

section FiniteFrames

/-- Canonical representative of a finite nonempty Kripke frame `(Fin (size + 1), rel)`. -/
structure FinKripkeFrame where
  /-- One less than the number of worlds (`size + 1 ≥ 1`). -/
  size : ℕ
  /-- Decidable accessibility relation on `Fin (size + 1)`. -/
  rel : Fin (size + 1) → Fin (size + 1) → Bool

/-- Accessibility relation of `F : FinKripkeFrame` as a `Prop`-valued binary relation. -/
def FinKripkeFrame.relProp (F : FinKripkeFrame) : Fin (F.size + 1) → Fin (F.size + 1) → Prop :=
  fun x y ↦ F.rel x y = true

@[simp, grind =] lemma FinKripkeFrame.relProp_apply (F : FinKripkeFrame)
    (x y : Fin (F.size + 1)) : F.relProp x y ↔ F.rel x y = true := Iff.rfl

lemma FinKripkeFrame.relProp_def (F : FinKripkeFrame) :
    F.relProp = fun x y ↦ F.rel x y = true := by
  funext x y; exact propext (F.relProp_apply x y)

/-- Frame validity `F ⊨ φ` of a unimodal formula `φ` on `F : FinKripkeFrame`. -/
def FinKripkeFrame.Valid (F : FinKripkeFrame) (φ : UnimodalFormula ℕ) : Prop :=
  UnimodalFormula.FrameValid F.relProp φ

lemma FinKripkeFrame.valid_def (F : FinKripkeFrame) (φ : UnimodalFormula ℕ) :
    F.Valid φ = UnimodalFormula.FrameValid F.relProp φ := by rw [FinKripkeFrame.Valid]

@[simp, grind =] lemma FinKripkeFrame.valid_iff (F : FinKripkeFrame) (φ : UnimodalFormula ℕ) :
    F.Valid φ ↔ UnimodalFormula.FrameValid F.relProp φ := Iff.rfl

private lemma satisfies_equiv {W₁ W₂ : Type*} {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop}
    (e : W₁ ≃ W₂) (hR : ∀ x y, R₁ x y ↔ R₂ (e x) (e y)) (V : ℕ → Set W₁) :
    ∀ (φ : UnimodalFormula ℕ) (w : W₁),
      UnimodalFormula.satisfies R₁ V w φ ↔
        UnimodalFormula.satisfies R₂ (fun p ↦ e.symm ⁻¹' V p) (e w) φ
  | .var _, _ => by simp
  | .bot, _ => by simp
  | .imp φ ψ, w => by
    simp only [UnimodalFormula.satisfies_imp, satisfies_equiv e hR V φ w,
      satisfies_equiv e hR V ψ w]
  | .box φ, w => by
    simp only [UnimodalFormula.satisfies_box]
    refine ⟨fun h u hru ↦ ?_, fun h u hru ↦
      (satisfies_equiv e hR V φ u).mpr (h (e u) ((hR w u).mp hru))⟩
    have hru' : R₁ w (e.symm u) := by rw [hR, e.apply_symm_apply]; exact hru
    simpa [e.apply_symm_apply] using (satisfies_equiv e hR V φ (e.symm u)).mp (h _ hru')

/-- Every finite nonempty Kripke frame `(W, R)` validates the same formulas as some canonical
representative `F : FinKripkeFrame`. -/
theorem frameValid_iff_exists_finKripkeFrame {W : Type*} [Finite W] [Nonempty W]
    (R : W → W → Prop) :
    ∃ F : FinKripkeFrame, ∀ φ : UnimodalFormula ℕ, UnimodalFormula.FrameValid R φ ↔ F.Valid φ := by
  classical
  let _ := Fintype.ofFinite W
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  let n : ℕ := Fintype.card W - 1
  have hn : Fintype.card W = n + 1 := by omega
  let e : W ≃ Fin (n + 1) := (Fintype.equivFin W).trans (finCongr hn)
  let F : FinKripkeFrame := ⟨n, fun x y ↦ decide (R (e.symm x) (e.symm y))⟩
  have hR : ∀ x y : W, R x y ↔ F.relProp (e x) (e y) := fun x y ↦ by simp [F]
  refine ⟨F, fun φ ↦ ?_⟩
  simp only [FinKripkeFrame.valid_iff, UnimodalFormula.frameValid_iff]
  refine ⟨fun h V x ↦ ?_, fun h V w ↦
    (satisfies_equiv e hR V φ w).mpr (h (fun p ↦ e.symm ⁻¹' V p) (e w))⟩
  have hV : (fun p ↦ e.symm ⁻¹' (e ⁻¹' V p)) = V := by funext p; ext y; simp
  simpa [hV, e.apply_symm_apply] using
    (satisfies_equiv e hR (fun p ↦ e ⁻¹' V p) φ (e.symm x)).mp (h _ (e.symm x))

/-- **Definition 3.6**: finite Kripke frames validating `L`. -/
def modalFFr (L : Set (UnimodalFormula ℕ)) : Set FinKripkeFrame :=
  {F : FinKripkeFrame | ∀ φ ∈ L, F.Valid φ}

lemma modalFFr_def (L : Set (UnimodalFormula ℕ)) :
    modalFFr L = {F : FinKripkeFrame | ∀ φ ∈ L, F.Valid φ} := by rw [modalFFr]

@[simp, grind =] lemma mem_modalFFr_iff {L : Set (UnimodalFormula ℕ)} {F : FinKripkeFrame} :
    F ∈ modalFFr L ↔ ∀ φ ∈ L, F.Valid φ := Iff.rfl

/-- **Definition 3.6**: fmp span of `L` in `NExtModal L₀`. -/
def modalFmpSpan (L₀ L : Set (UnimodalFormula ℕ)) : Set (Set (UnimodalFormula ℕ)) :=
  {L' ∈ NExtModal L₀ | modalFFr L' = modalFFr L}

lemma modalFmpSpan_def (L₀ L : Set (UnimodalFormula ℕ)) :
    modalFmpSpan L₀ L = {L' ∈ NExtModal L₀ | modalFFr L' = modalFFr L} := by rw [modalFmpSpan]

@[simp, grind =] lemma mem_modalFmpSpan_iff {L₀ L L' : Set (UnimodalFormula ℕ)} :
    L' ∈ modalFmpSpan L₀ L ↔ L' ∈ NExtModal L₀ ∧ modalFFr L' = modalFFr L := Iff.rfl

/-- **Definition 3.6**: degree of fmp of `L` in `NExtModal L₀`. -/
noncomputable def modalDegreeFmp (L₀ L : Set (UnimodalFormula ℕ)) : Cardinal :=
  #(modalFmpSpan L₀ L)

lemma modalDegreeFmp_def (L₀ L : Set (UnimodalFormula ℕ)) :
    modalDegreeFmp L₀ L = #(modalFmpSpan L₀ L) := by rw [modalDegreeFmp]

/-- Any `L ∈ NExtModal L₀` belongs to its own fmp span `modalFmpSpan L₀ L`. -/
theorem mem_modalFmpSpan_self {L₀ L : Set (UnimodalFormula ℕ)} (hL : L ∈ NExtModal L₀) :
    L ∈ modalFmpSpan L₀ L := ⟨hL, rfl⟩

/-- Any `L ∈ NExtModal L₀` has degree of fmp at least `1`. -/
theorem one_le_modalDegreeFmp {L₀ L : Set (UnimodalFormula ℕ)} (hL : L ∈ NExtModal L₀) :
    1 ≤ modalDegreeFmp L₀ L := by
  rw [modalDegreeFmp_def]
  exact Cardinal.one_le_iff_ne_zero.mpr
    (Cardinal.mk_ne_zero_iff.mpr ⟨⟨L, mem_modalFmpSpan_self hL⟩⟩)

/-- Minimal normal modal logic `modalKLogic` (intersection of all normal modal logics). -/
def modalKLogic : Set (UnimodalFormula ℕ) := ⋂₀ {L : Set (UnimodalFormula ℕ) | IsNormalModalLogic L}

lemma modalKLogic_def :
    modalKLogic = ⋂₀ {L : Set (UnimodalFormula ℕ) | IsNormalModalLogic L} := by rw [modalKLogic]

/-- `modalKLogic` is a normal modal logic. -/
theorem isNormalModalLogic_modalKLogic : IsNormalModalLogic modalKLogic :=
  ⟨fun φ hφ _ hL ↦ hL.1 φ hφ, fun _ hL ↦ hL.2.1,
    fun φ ψ h1 h2 _ hL ↦ hL.2.2.1 φ ψ (h1 _ hL) (h2 _ hL),
    fun φ h1 _ hL ↦ hL.2.2.2.1 φ (h1 _ hL), fun φ σ h1 _ hL ↦ hL.2.2.2.2 φ σ (h1 _ hL)⟩

private lemma satisfies_modalSubst {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)
    (σ : ℕ → UnimodalFormula ℕ) :
    ∀ (φ : UnimodalFormula ℕ) (w : W),
      UnimodalFormula.satisfies R V w (modalSubst σ φ) ↔
        UnimodalFormula.satisfies R (fun p ↦ UnimodalFormula.truthSet R V (σ p)) w φ
  | .var _, _ => by simp
  | .bot, _ => by simp
  | .imp φ ψ, w => by
    simp only [modalSubst_imp, UnimodalFormula.satisfies_imp, satisfies_modalSubst R V σ φ w,
      satisfies_modalSubst R V σ ψ w]
  | .box φ, w => by
    simp only [modalSubst_box, UnimodalFormula.satisfies_box]
    exact forall₂_congr fun u _ ↦ satisfies_modalSubst R V σ φ u

/-- The set of formulas valid on any finite Kripke frame `F` is a normal modal logic. -/
theorem isNormalModalLogic_frameValid (F : FinKripkeFrame) :
    IsNormalModalLogic {φ : UnimodalFormula ℕ | F.Valid φ} := by
  classical
  refine ⟨fun φ hφ ↦ ?_, ?_, fun φ ψ h1 h2 ↦ ?_, fun φ h1 ↦ ?_, fun φ σ h1 ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, FinKripkeFrame.valid_iff, UnimodalFormula.frameValid_iff]
    intro V w
    let v : UnimodalFormula ℕ → Bool := fun χ ↦ decide (UnimodalFormula.satisfies F.relProp V w χ)
    have hv : IsPropValuation v := ⟨by simp [v], fun ψ χ ↦ by
      simp only [v, UnimodalFormula.satisfies_imp]
      by_cases hψ : UnimodalFormula.satisfies F.relProp V w ψ <;>
        by_cases hχ : UnimodalFormula.satisfies F.relProp V w χ <;> simp [hψ, hχ]⟩
    simpa [v] using hφ v hv
  · rw [Set.mem_ofPred_eq, FinKripkeFrame.valid_iff, modalAxiomK_def]
    exact UnimodalFormula.frameValid_axiomK F.relProp (.var 0) (.var 1)
  · simp only [Set.mem_ofPred_eq, FinKripkeFrame.valid_iff,
      UnimodalFormula.frameValid_iff] at h1 h2 ⊢
    exact fun V w ↦ (UnimodalFormula.satisfies_imp ..).mp (h1 V w) (h2 V w)
  · simp only [Set.mem_ofPred_eq, FinKripkeFrame.valid_iff, UnimodalFormula.frameValid_iff] at h1 ⊢
    exact fun V w ↦ (UnimodalFormula.satisfies_box ..).mpr fun u _ ↦ h1 V u
  · simp only [Set.mem_ofPred_eq, FinKripkeFrame.valid_iff, UnimodalFormula.frameValid_iff] at h1 ⊢
    exact fun V w ↦ (satisfies_modalSubst F.relProp V σ φ w).mpr (h1 _ w)

/-- Non-vacuity: `modalKLogic` is consistent (`⊥ ∉ modalKLogic`) and lies in its own fmp span. -/
theorem modalKLogic_nonvacuous :
    .bot ∉ modalKLogic ∧ modalKLogic ∈ modalFmpSpan modalKLogic modalKLogic := by
  refine ⟨fun hbot ↦ ?_, mem_modalFmpSpan_self ⟨isNormalModalLogic_modalKLogic, subset_rfl⟩⟩
  let F₀ : FinKripkeFrame := ⟨0, fun _ _ ↦ false⟩
  exact UnimodalFormula.satisfies_bot F₀.relProp (fun _ ↦ ∅) ⟨0, Nat.zero_lt_one⟩
    ((UnimodalFormula.frameValid_iff.mp (hbot _ (isNormalModalLogic_frameValid F₀)))
      (fun _ ↦ ∅) ⟨0, Nat.zero_lt_one⟩)

end FiniteFrames

/-! ### Effective Gödel coding and $\Pi^0_1(L_0)$ complexity of `NExtModal L₀` -/

section ModalCoding

private lemma lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  rw [Nat.pair]; split_ifs <;> nlinarith

private lemma unpair_r_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2 < c :=
  (lt_pair_of_pos h).trans_eq (Nat.pair_unpair c)

private lemma unpair_rl_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2.unpair.1 < c :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (unpair_r_lt h)

private lemma unpair_rr_lt {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2.unpair.2 < c :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (unpair_r_lt h)

private lemma primrec_decide_of_primrecPred {α : Type*} [Primcodable α] {P : α → Prop}
    (h : PrimrecPred P) (inst : ∀ a, Decidable (P a)) :
    Primrec fun a ↦ @decide (P a) (inst a) := by
  rcases h with ⟨_, h₀⟩; exact h₀.of_eq fun a ↦ by simp [decide_eq_decide]

/-- Decoding a natural number `e` to a list of natural numbers via `Encodable (List ℕ)`. -/
def decodeNatList (e : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) e).getD []

lemma decodeNatList_def (e : ℕ) :
    decodeNatList e = (Encodable.decode (α := List ℕ) e).getD [] := by rw [decodeNatList]

@[simp, grind =] lemma decodeNatList_encode (l : List ℕ) :
    decodeNatList (Encodable.encode l) = l := by simp [decodeNatList_def]

private lemma primrec_decodeNatList : Primrec decodeNatList :=
  Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])

/-- Pairing-based Gödel numbering of `UnimodalFormula ℕ`. -/
def encodeModalFormula : UnimodalFormula ℕ → ℕ
  | .var p => Nat.pair 0 p
  | .bot => Nat.pair 1 0
  | .imp φ ψ => Nat.pair 2 (Nat.pair (encodeModalFormula φ) (encodeModalFormula ψ))
  | .box φ => Nat.pair 3 (encodeModalFormula φ)

@[simp, grind =] lemma encodeModalFormula_var (p : ℕ) :
    encodeModalFormula (.var p) = Nat.pair 0 p := by rw [encodeModalFormula]
@[simp, grind =] lemma encodeModalFormula_bot :
    encodeModalFormula .bot = Nat.pair 1 0 := by rw [encodeModalFormula]
@[simp, grind =] lemma encodeModalFormula_imp (φ ψ : UnimodalFormula ℕ) :
    encodeModalFormula (φ.imp ψ) =
      Nat.pair 2 (Nat.pair (encodeModalFormula φ) (encodeModalFormula ψ)) := by
  rw [encodeModalFormula]
@[simp, grind =] lemma encodeModalFormula_box (φ : UnimodalFormula ℕ) :
    encodeModalFormula φ.box = Nat.pair 3 (encodeModalFormula φ) := by rw [encodeModalFormula]

/-- `encodeModalFormula` is injective. -/
theorem encodeModalFormula_injective : Function.Injective encodeModalFormula := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ with
    | var q => simp only [encodeModalFormula, Nat.pair_eq_pair] at h; exact congrArg _ h.2
    | _ => simp only [encodeModalFormula, Nat.pair_eq_pair] at h; omega
  | bot => cases ψ with
    | bot => rfl
    | _ => simp only [encodeModalFormula, Nat.pair_eq_pair] at h; omega
  | imp φ₁ φ₂ ih₁ ih₂ => cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [encodeModalFormula, Nat.pair_eq_pair] at h
      exact congrArg₂ UnimodalFormula.imp (ih₁ h.2.1) (ih₂ h.2.2)
    | _ => simp only [encodeModalFormula, Nat.pair_eq_pair] at h; omega
  | box φ ih => cases ψ with
    | box ψ => simp only [encodeModalFormula, Nat.pair_eq_pair] at h; exact congrArg _ (ih h.2)
    | _ => simp only [encodeModalFormula, Nat.pair_eq_pair] at h; omega

private def modalCodeRec {α σ : Type*} (fVar : α → ℕ → σ) (fBot : α → σ)
    (fImp : α → σ → σ → σ) (fBox : α → σ → σ) (fBad : α → σ) (a : α) (c : ℕ) : σ :=
  Nat.lt_wfRel.wf.fix (fun c rec ↦
    if c.unpair.1 = 0 then fVar a c.unpair.2
    else if c.unpair.1 = 1 then if c.unpair.2 = 0 then fBot a else fBad a
    else if h2 : c.unpair.1 = 2 then
      fImp a (rec c.unpair.2.unpair.1 (unpair_rl_lt (h2 ▸ Nat.two_pos)))
        (rec c.unpair.2.unpair.2 (unpair_rr_lt (h2 ▸ Nat.two_pos)))
    else if h3 : c.unpair.1 = 3 then
      fBox a (rec c.unpair.2 (unpair_r_lt (h3 ▸ Nat.succ_pos 2)))
    else fBad a) c

private lemma modalCodeRec_eq {α σ : Type*} (fVar : α → ℕ → σ) (fBot : α → σ)
    (fImp : α → σ → σ → σ) (fBox : α → σ → σ) (fBad : α → σ) (a : α) (c : ℕ) :
    modalCodeRec fVar fBot fImp fBox fBad a c =
      (if c.unpair.1 = 0 then fVar a c.unpair.2
      else if c.unpair.1 = 1 then if c.unpair.2 = 0 then fBot a else fBad a
      else if c.unpair.1 = 2 then
        fImp a (modalCodeRec fVar fBot fImp fBox fBad a c.unpair.2.unpair.1)
          (modalCodeRec fVar fBot fImp fBox fBad a c.unpair.2.unpair.2)
      else if c.unpair.1 = 3 then
        fBox a (modalCodeRec fVar fBot fImp fBox fBad a c.unpair.2)
      else fBad a) := by
  rw [modalCodeRec, WellFounded.fix_eq]; split_ifs <;> rfl

private theorem primrec₂_modalCodeRec {α σ : Type*} [Primcodable α] [Primcodable σ] [Inhabited σ]
    {fVar : α → ℕ → σ} {fBot : α → σ} {fImp : α → σ → σ → σ} {fBox : α → σ → σ} {fBad : α → σ}
    (hfVar : Primrec₂ fVar) (hfBot : Primrec fBot)
    (hfImp : Primrec fun p : α × σ × σ ↦ fImp p.1 p.2.1 p.2.2)
    (hfBox : Primrec₂ fBox) (hfBad : Primrec fBad) :
    Primrec₂ (modalCodeRec fVar fBot fImp fBox fBad) := by
  let g : α → List σ → Option σ := fun a l ↦
    let c := l.length
    some (if c.unpair.1 = 0 then fVar a c.unpair.2
      else if c.unpair.1 = 1 then if c.unpair.2 = 0 then fBot a else fBad a
      else if c.unpair.1 = 2 then
        fImp a (l.getD c.unpair.2.unpair.1 default) (l.getD c.unpair.2.unpair.2 default)
      else if c.unpair.1 = 3 then fBox a (l.getD c.unpair.2 default)
      else fBad a)
  have hg : Primrec₂ g := by
    have hc : Primrec fun p : α × List σ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
    have htag : Primrec fun p : α × List σ ↦ p.2.length.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hc)
    have harg : Primrec fun p : α × List σ ↦ p.2.length.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp hc)
    have ha1 := Primrec.fst.comp (Primrec.unpair.comp harg)
    have ha2 := Primrec.snd.comp (Primrec.unpair.comp harg)
    exact Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (hfVar.comp Primrec.fst harg) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
        (Primrec.ite (Primrec.eq.comp harg (Primrec.const 0))
          (hfBot.comp Primrec.fst) (hfBad.comp Primrec.fst)) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
        (hfImp.comp (Primrec.fst.pair (((Primrec.list_getD default).comp Primrec.snd ha1).pair
          ((Primrec.list_getD default).comp Primrec.snd ha2)))) <|
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
        (hfBox.comp Primrec.fst ((Primrec.list_getD default).comp Primrec.snd harg))
        (hfBad.comp Primrec.fst)
  refine Primrec.nat_strong_rec (modalCodeRec fVar fBot fImp fBox fBad) hg fun a c ↦ ?_
  dsimp only [g]; congr 1; rw [modalCodeRec_eq]
  simp only [List.length_map, List.length_range]
  split_ifs with h0 h1 h1z h2 h3
  · rfl
  · rfl
  · rfl
  · have h1 := unpair_rl_lt (c := c) (by omega); have h2 := unpair_rr_lt (c := c) (by omega)
    simp [List.getD, h1, h2]
  · have h1 := unpair_r_lt (c := c) (by omega); simp [List.getD, h1]
  · rfl

/-- Boolean decision procedure checking whether `c : ℕ` codes a valid modal formula. -/
def validModalCode (c : ℕ) : Bool :=
  modalCodeRec (fun _ _ ↦ true) (fun _ ↦ true) (fun _ b₁ b₂ ↦ b₁ && b₂) (fun _ b ↦ b)
    (fun _ ↦ false) () c

/-- `validModalCode c = true` iff `c` is in the range of `encodeModalFormula`. -/
@[simp, grind =]
theorem validModalCode_eq_true_iff (c : ℕ) :
    validModalCode c = true ↔ ∃ φ : UnimodalFormula ℕ, encodeModalFormula φ = c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rw [validModalCode, modalCodeRec_eq]
    split_ifs with h0 h1 h1z h2 h3
    · exact ⟨fun _ ↦ ⟨.var c.unpair.2, by rw [encodeModalFormula_var, ← h0, Nat.pair_unpair]⟩,
        fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ ⟨.bot, by rw [encodeModalFormula_bot, ← h1, ← h1z, Nat.pair_unpair]⟩,
        fun _ ↦ rfl⟩
    · simp only [false_iff]; rintro ⟨φ, hφ⟩
      cases φ <;> simp only [encodeModalFormula] at hφ
      all_goals rw [← hφ, Nat.unpair_pair] at h1 h1z; omega
    · have hlt1 : c.unpair.2.unpair.1 < c := unpair_rl_lt (by omega)
      have hlt2 : c.unpair.2.unpair.2 < c := unpair_rr_lt (by omega)
      change (validModalCode c.unpair.2.unpair.1 && validModalCode c.unpair.2.unpair.2) = true ↔ _
      simp only [Bool.and_eq_true, ih _ hlt1, ih _ hlt2]
      refine ⟨fun ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ ↦ ⟨φ.imp ψ, by
        rw [encodeModalFormula_imp, hφ, hψ, Nat.pair_unpair, ← h2, Nat.pair_unpair]⟩,
        fun ⟨χ, hχ⟩ ↦ ?_⟩
      cases χ with
      | imp φ ψ =>
        simp only [encodeModalFormula_imp] at hχ
        rw [← hχ, Nat.unpair_pair, Nat.unpair_pair]; exact ⟨⟨φ, rfl⟩, ⟨ψ, rfl⟩⟩
      | _ => simp only [encodeModalFormula] at hχ; rw [← hχ, Nat.unpair_pair] at h2; omega
    · have hlt : c.unpair.2 < c := unpair_r_lt (by omega)
      change validModalCode c.unpair.2 = true ↔ _
      rw [ih _ hlt]
      refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.box, by rw [encodeModalFormula_box, hφ, ← h3, Nat.pair_unpair]⟩,
        fun ⟨χ, hχ⟩ ↦ ?_⟩
      cases χ with
      | box φ =>
        simp only [encodeModalFormula_box] at hχ; rw [← hχ, Nat.unpair_pair]; exact ⟨φ, rfl⟩
      | _ => simp only [encodeModalFormula] at hχ; rw [← hχ, Nat.unpair_pair] at h3; omega
    · simp only [false_iff]; rintro ⟨φ, rfl⟩
      cases φ <;> simp [encodeModalFormula] at h0 h1 h2 h3

/-- `validModalCode` is primitive recursive. -/
theorem primrec_validModalCode : Primrec validModalCode := by
  have hconst : Primrec₂ (fun (_ : Unit) (_ : ℕ) ↦ true) := Primrec.const true
  have hsnd : Primrec₂ (fun (_ : Unit) (b : Bool) ↦ b) := Primrec.snd
  exact (primrec₂_modalCodeRec hconst (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    hsnd (Primrec.const false)).comp (Primrec.const ()) Primrec.id

/-- Coded uniform substitution along an encoded list `σEnc` of replacement formula codes. -/
def substModalCode (σEnc c : ℕ) : ℕ :=
  modalCodeRec (fun σEnc p ↦ (decodeNatList σEnc).getD p (Nat.pair 0 p)) (fun _ ↦ Nat.pair 1 0)
    (fun _ c₁ c₂ ↦ Nat.pair 2 (Nat.pair c₁ c₂)) (fun _ c₁ ↦ Nat.pair 3 c₁) (fun _ ↦ 0) σEnc c

/-- `substModalCode` is primitive recursive. -/
theorem primrec₂_substModalCode : Primrec₂ substModalCode :=
  primrec₂_modalCodeRec
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (primrec_decodeNatList.comp Primrec.fst) Primrec.snd)
      (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd))
    (Primrec.const (Nat.pair 1 0))
    (Primrec₂.natPair.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
    (Primrec₂.natPair.comp (Primrec.const 3) Primrec.snd) (Primrec.const 0)

/-- Predicate asserting every entry in `decodeNatList σEnc` is a valid modal formula code. -/
def ValidSubstEnc (σEnc : ℕ) : Prop :=
  ∀ j < (decodeNatList σEnc).length, validModalCode ((decodeNatList σEnc).getD j 0) = true

lemma validSubstEnc_def (σEnc : ℕ) :
    ValidSubstEnc σEnc =
      (∀ j < (decodeNatList σEnc).length, validModalCode ((decodeNatList σEnc).getD j 0) = true) :=
  by rw [ValidSubstEnc]

@[simp, grind =] lemma validSubstEnc_iff (σEnc : ℕ) :
    ValidSubstEnc σEnc ↔
      ∀ j < (decodeNatList σEnc).length, validModalCode ((decodeNatList σEnc).getD j 0) = true :=
  Iff.rfl

/-- `ValidSubstEnc` is a primitive-recursive predicate. -/
theorem primrecPred_validSubstEnc : PrimrecPred ValidSubstEnc :=
  PrimrecRel.forall_lt_bound (Primrec.list_length.comp primrec_decodeNatList)
    (Primrec.eq.comp
      (primrec_validModalCode.comp
        ((Primrec.list_getD 0).comp (primrec_decodeNatList.comp Primrec.fst) Primrec.snd))
      (Primrec.const true))

private lemma substModalCode_eq_encode_of_agree {σEnc : ℕ} {σ : ℕ → UnimodalFormula ℕ} :
    ∀ {φ : UnimodalFormula ℕ} {B : ℕ}, encodeModalFormula φ < B →
      (∀ p < B, (decodeNatList σEnc).getD p (Nat.pair 0 p) = encodeModalFormula (σ p)) →
      substModalCode σEnc (encodeModalFormula φ) = encodeModalFormula (modalSubst σ φ)
  | .var p, B, hlt, hagree => by
    rw [substModalCode, modalCodeRec_eq]
    simp only [encodeModalFormula_var, Nat.unpair_pair, ↓reduceIte, modalSubst_var]
    exact hagree p (lt_of_le_of_lt (Nat.right_le_pair 0 p) hlt)
  | .bot, _, _, _ => by rw [substModalCode, modalCodeRec_eq]; simp
  | .imp φ ψ, B, hlt, hagree => by
    rw [substModalCode, modalCodeRec_eq]
    have h1 := lt_trans (lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos (by omega))) hlt
    have h2 := lt_trans (lt_of_le_of_lt (Nat.right_le_pair _ _) (lt_pair_of_pos (by omega))) hlt
    simp only [encodeModalFormula_imp, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.reduceEqDiff, modalSubst_imp]
    change Nat.pair 2 (Nat.pair (substModalCode σEnc _) (substModalCode σEnc _)) = _
    rw [substModalCode_eq_encode_of_agree h1 hagree, substModalCode_eq_encode_of_agree h2 hagree]
  | .box φ, B, hlt, hagree => by
    rw [substModalCode, modalCodeRec_eq]
    have h1 := lt_trans (lt_pair_of_pos (by omega)) hlt
    simp only [encodeModalFormula_box, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.reduceEqDiff, modalSubst_box]
    change Nat.pair 3 (substModalCode σEnc _) = _
    rw [substModalCode_eq_encode_of_agree h1 hagree]

private lemma exists_subst_of_validSubstEnc {σEnc : ℕ} (hσ : ValidSubstEnc σEnc) :
    ∃ σ : ℕ → UnimodalFormula ℕ, ∀ φ : UnimodalFormula ℕ,
      substModalCode σEnc (encodeModalFormula φ) = encodeModalFormula (modalSubst σ φ) := by
  classical
  let l := decodeNatList σEnc
  let σ : ℕ → UnimodalFormula ℕ := fun p ↦
    if hp : p < l.length then ((validModalCode_eq_true_iff _).mp (hσ p hp)).choose else .var p
  refine ⟨σ, fun φ ↦ substModalCode_eq_encode_of_agree (Nat.lt_succ_self _) fun p _ ↦ ?_⟩
  by_cases hp : p < l.length
  · have hsp := ((validModalCode_eq_true_iff _).mp (hσ p hp)).choose_spec
    simp only [σ, hp, ↓reduceDIte, List.getD, List.getElem?_eq_getElem hp, Option.getD_some,
      l] at hsp ⊢
    exact hsp.symm
  · simp [σ, hp, List.getD, l]

private lemma exists_validSubstEnc_of_subst (σ : ℕ → UnimodalFormula ℕ) (φ : UnimodalFormula ℕ) :
    ∃ σEnc : ℕ, ValidSubstEnc σEnc ∧
      substModalCode σEnc (encodeModalFormula φ) = encodeModalFormula (modalSubst σ φ) := by
  let l : List ℕ := (List.range (encodeModalFormula φ + 1)).map fun p ↦ encodeModalFormula (σ p)
  refine ⟨Encodable.encode l, fun j hj ↦ ?_, ?_⟩
  · rw [decodeNatList_encode] at hj ⊢
    simp only [l, List.length_map, List.length_range] at hj
    exact (validModalCode_eq_true_iff _).mpr ⟨σ j, by simp [l, List.getD, hj]⟩
  · refine substModalCode_eq_encode_of_agree (Nat.lt_succ_self _) fun p hp ↦ ?_
    rw [decodeNatList_encode]; simp [l, List.getD, hp]

/-- Cantor-space coding of a set `L` of unimodal formulas on Gödel codes. -/
noncomputable def encodeModalLogic (L : Set (UnimodalFormula ℕ)) : ℕ → Bool :=
  realOfSet (encodeModalFormula '' L)

lemma encodeModalLogic_def (L : Set (UnimodalFormula ℕ)) :
    encodeModalLogic L = realOfSet (encodeModalFormula '' L) := by rw [encodeModalLogic]

@[grind =] lemma encodeModalLogic_apply_eq_true (L : Set (UnimodalFormula ℕ)) (k : ℕ) :
    encodeModalLogic L k = true ↔ ∃ φ ∈ L, encodeModalFormula φ = k := by simp [encodeModalLogic]

@[simp, grind =] lemma encodeModalLogic_encode (L : Set (UnimodalFormula ℕ))
    (φ : UnimodalFormula ℕ) : encodeModalLogic L (encodeModalFormula φ) = true ↔ φ ∈ L := by
  simp [encodeModalLogic_apply_eq_true, encodeModalFormula_injective.eq_iff]

/-- `encodeModalLogic` is injective on `Set (UnimodalFormula ℕ)`. -/
theorem encodeModalLogic_injective : Function.Injective encodeModalLogic := fun L₁ L₂ h ↦
  encodeModalFormula_injective.image_injective
    (by simpa [encodeModalLogic] using congrArg realSet h)

/-- Coded set of all normal modal extensions of `L₀` in Cantor space `ℕ → Bool`. -/
noncomputable def codedNExtModal (L₀ : Set (UnimodalFormula ℕ)) : Set (ℕ → Bool) :=
  encodeModalLogic '' NExtModal L₀

lemma codedNExtModal_def (L₀ : Set (UnimodalFormula ℕ)) :
    codedNExtModal L₀ = encodeModalLogic '' NExtModal L₀ := by rw [codedNExtModal]

private theorem mem_codedNExtModal_iff (L₀ : Set (UnimodalFormula ℕ)) (x : ℕ → Bool) :
    x ∈ codedNExtModal L₀ ↔
      (∀ k : ℕ, x k = true → validModalCode k = true) ∧
      (x (encodeModalFormula modalPropAxK) = true ∧ x (encodeModalFormula modalPropAxS) = true ∧
        x (encodeModalFormula modalPropAxDNE) = true ∧ x (encodeModalFormula modalAxiomK) = true) ∧
      (∀ p : ℕ, x (Nat.pair 2 p) = true → x p.unpair.1 = true → x p.unpair.2 = true) ∧
      (∀ i : ℕ, x i = true → x (Nat.pair 3 i) = true) ∧
      (∀ p : ℕ, x p.unpair.1 = true → ValidSubstEnc p.unpair.2 →
        x (substModalCode p.unpair.2 p.unpair.1) = true) ∧
      (∀ k : ℕ, encodeModalLogic L₀ k = true → x k = true) := by
  constructor
  · rintro ⟨L, ⟨hnorm, hsub⟩, rfl⟩
    obtain ⟨hAxK, hAxS, hAxDNE, hK, hmp, hnec, hsubst⟩ :=
      (isNormalModalLogic_iff_hilbert L).mp hnorm
    refine ⟨fun k hk ↦ ?_, ⟨(encodeModalLogic_encode L _).mpr hAxK,
      (encodeModalLogic_encode L _).mpr hAxS, (encodeModalLogic_encode L _).mpr hAxDNE,
      (encodeModalLogic_encode L _).mpr hK⟩, fun p h2 h1 ↦ ?_, fun i hi ↦ ?_, fun p hp1 hv ↦ ?_,
      fun k hk ↦ ?_⟩
    · obtain ⟨φ, _, rfl⟩ := (encodeModalLogic_apply_eq_true L k).mp hk
      exact (validModalCode_eq_true_iff _).mpr ⟨φ, rfl⟩
    · obtain ⟨χ, hχL, hχeq⟩ := (encodeModalLogic_apply_eq_true L (Nat.pair 2 p)).mp h2
      cases χ with
      | imp φ ψ =>
        simp only [encodeModalFormula_imp, Nat.pair_eq_pair, true_and] at hχeq
        have hp1 : encodeModalFormula φ = p.unpair.1 := by rw [← hχeq, Nat.unpair_pair]
        have hp2 : encodeModalFormula ψ = p.unpair.2 := by rw [← hχeq, Nat.unpair_pair]
        rw [← hp1, encodeModalLogic_encode] at h1; rw [← hp2, encodeModalLogic_encode]
        exact hmp φ ψ hχL h1
      | _ => simp only [encodeModalFormula, Nat.pair_eq_pair] at hχeq; omega
    · obtain ⟨φ, hφL, rfl⟩ := (encodeModalLogic_apply_eq_true L i).mp hi
      exact (encodeModalLogic_encode L φ.box).mpr (hnec φ hφL)
    · obtain ⟨φ, hφL, hφeq⟩ := (encodeModalLogic_apply_eq_true L p.unpair.1).mp hp1
      obtain ⟨σ, hσ⟩ := exists_subst_of_validSubstEnc hv
      rw [← hφeq, hσ φ, encodeModalLogic_encode]; exact hsubst φ σ hφL
    · obtain ⟨φ, hφ, rfl⟩ := (encodeModalLogic_apply_eq_true L₀ k).mp hk
      exact (encodeModalLogic_encode L φ).mpr (hsub hφ)
  · rintro ⟨hval, ⟨hAxK, hAxS, hAxDNE, hK⟩, hmp, hnec, hsubst, hext⟩
    let L : Set (UnimodalFormula ℕ) := {φ | x (encodeModalFormula φ) = true}
    refine ⟨L, ⟨(isNormalModalLogic_iff_hilbert L).mpr ⟨hAxK, hAxS, hAxDNE, hK,
      fun φ ψ h1 h2 ↦ by
        simpa [L] using hmp (Nat.pair (encodeModalFormula φ) (encodeModalFormula ψ)) h1
          (by simpa [L] using h2),
      fun φ hφ ↦ hnec (encodeModalFormula φ) hφ, fun φ σ hφ ↦ ?_⟩,
      fun φ hφ ↦ hext (encodeModalFormula φ) ((encodeModalLogic_encode L₀ φ).mpr hφ)⟩, ?_⟩
    · obtain ⟨σEnc, hσval, hσeq⟩ := exists_validSubstEnc_of_subst σ φ
      have h := hsubst (Nat.pair (encodeModalFormula φ) σEnc)
      simp only [Nat.unpair_pair] at h
      change x (encodeModalFormula (modalSubst σ φ)) = true
      rw [← hσeq]; exact h hφ hσval
    · funext k
      cases hxk : x k with
      | true =>
        obtain ⟨φ, rfl⟩ := (validModalCode_eq_true_iff k).mp (hval k hxk)
        exact (encodeModalLogic_encode L φ).mpr hxk
      | false =>
        by_contra hne
        have ht : encodeModalLogic L k = true := by cases h : encodeModalLogic L k <;> simp_all
        obtain ⟨φ, hφ, rfl⟩ := (encodeModalLogic_apply_eq_true L k).mp ht
        simp [L, hxk] at hφ

/-- The coded lattice `codedNExtModal L₀` of normal extensions of `L₀` is $\Pi^0_1(L_0)$. -/
theorem codedNExtModal_isPi0In_one (L₀ : Set (UnimodalFormula ℕ)) :
    IsPi0In 1 (encodeModalLogic L₀) (codedNExtModal L₀) := by
  let a₀ := encodeModalLogic L₀
  have h1 : IsPi0In 1 a₀ {x : ℕ → Bool | ∀ k, x k = true → validModalCode k = true} :=
    isPi0In_one_iff.mpr ⟨_, (isRecFam_query_left a₀ Primrec.id).himp
      (isRecFam_of_primrecPred a₀ (Primrec.eq.comp primrec_validModalCode (Primrec.const true))),
      by ext x; simp [imp_iff_not_or]⟩
  have h2 : IsPi0In 1 a₀ {x : ℕ → Bool |
      x (encodeModalFormula modalPropAxK) = true ∧ x (encodeModalFormula modalPropAxS) = true ∧
      x (encodeModalFormula modalPropAxDNE) = true ∧ x (encodeModalFormula modalAxiomK) = true} :=
    isPi0In_one_iff.mpr ⟨_,
      (isRecFam_query_left a₀ (Primrec.const (encodeModalFormula modalPropAxK))).inter
      ((isRecFam_query_left a₀ (Primrec.const (encodeModalFormula modalPropAxS))).inter
        ((isRecFam_query_left a₀ (Primrec.const (encodeModalFormula modalPropAxDNE))).inter
          (isRecFam_query_left a₀ (Primrec.const (encodeModalFormula modalAxiomK))))),
      by ext x; simp⟩
  have h3 : IsPi0In 1 a₀ {x : ℕ → Bool |
      ∀ p : ℕ, x (Nat.pair 2 p) = true → x p.unpair.1 = true → x p.unpair.2 = true} :=
    isPi0In_one_iff.mpr ⟨_, ((isRecFam_query_left a₀
      (Primrec₂.natPair.comp (Primrec.const 2) Primrec.id)).inter
        (isRecFam_query_left a₀ (Primrec.fst.comp Primrec.unpair))).himp
      (isRecFam_query_left a₀ (Primrec.snd.comp Primrec.unpair)),
      by ext x; simp [imp_iff_not_or, or_assoc]⟩
  have h4 : IsPi0In 1 a₀ {x : ℕ → Bool | ∀ i : ℕ, x i = true → x (Nat.pair 3 i) = true} :=
    isPi0In_one_iff.mpr ⟨_, (isRecFam_query_left a₀ Primrec.id).himp
      (isRecFam_query_left a₀ (Primrec₂.natPair.comp (Primrec.const 3) Primrec.id)),
      by ext x; simp [imp_iff_not_or]⟩
  have h5 : IsPi0In 1 a₀ {x : ℕ → Bool | ∀ p : ℕ, x p.unpair.1 = true →
      ValidSubstEnc p.unpair.2 → x (substModalCode p.unpair.2 p.unpair.1) = true} :=
    isPi0In_one_iff.mpr ⟨_, ((isRecFam_query_left a₀ (Primrec.fst.comp Primrec.unpair)).inter
      (isRecFam_of_primrecPred a₀
        (primrecPred_validSubstEnc.comp (Primrec.snd.comp Primrec.unpair)))).himp
      (isRecFam_query_left a₀ (primrec₂_substModalCode.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.fst.comp Primrec.unpair))),
      by ext x; simp [imp_iff_not_or, or_assoc]⟩
  have h6 : IsPi0In 1 a₀ {x : ℕ → Bool | ∀ k : ℕ, a₀ k = true → x k = true} :=
    isPi0In_one_iff.mpr ⟨_, (isRecFam_query_right a₀ Primrec.id).himp
      (isRecFam_query_left a₀ Primrec.id), by ext x; simp [imp_iff_not_or]⟩
  have hall := h1.inter_one (h2.inter_one (h3.inter_one (h4.inter_one (h5.inter_one h6))))
  have heq : codedNExtModal L₀ =
      {x | ∀ k, x k = true → validModalCode k = true} ∩
      ({x | x (encodeModalFormula modalPropAxK) = true ∧
        x (encodeModalFormula modalPropAxS) = true ∧
        x (encodeModalFormula modalPropAxDNE) = true ∧
        x (encodeModalFormula modalAxiomK) = true} ∩
      ({x | ∀ p : ℕ, x (Nat.pair 2 p) = true → x p.unpair.1 = true → x p.unpair.2 = true} ∩
      ({x | ∀ i : ℕ, x i = true → x (Nat.pair 3 i) = true} ∩
      ({x | ∀ p : ℕ, x p.unpair.1 = true → ValidSubstEnc p.unpair.2 →
          x (substModalCode p.unpair.2 p.unpair.1) = true} ∩
      {x | ∀ k : ℕ, a₀ k = true → x k = true})))) := by
    ext x; simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using mem_codedNExtModal_iff L₀ x
  rwa [heq]

end ModalCoding

/-! ### Finite Kripke frame coding and primitive-recursive validity $\mathsf{Val}(f, i)$ -/

section FrameCoding

/-- Surjective decoding of `f : ℕ` into a finite nonempty Kripke frame with `f.unpair.1 + 1` worlds
and adjacency matrix given by the bits of `f.unpair.2`. -/
def decodeFinKripkeFrame (f : ℕ) : FinKripkeFrame where
  size := f.unpair.1
  rel x y := f.unpair.2.testBit (x.val * (f.unpair.1 + 1) + y.val)

lemma decodeFinKripkeFrame_def (f : ℕ) :
    decodeFinKripkeFrame f =
      ⟨f.unpair.1, fun x y ↦ f.unpair.2.testBit (x.val * (f.unpair.1 + 1) + y.val)⟩ := by
  rw [decodeFinKripkeFrame]

@[simp, grind =] lemma decodeFinKripkeFrame_size (f : ℕ) :
    (decodeFinKripkeFrame f).size = f.unpair.1 := by rw [decodeFinKripkeFrame]

@[simp, grind =] lemma decodeFinKripkeFrame_rel (f : ℕ)
    (x y : Fin ((decodeFinKripkeFrame f).size + 1)) :
    (decodeFinKripkeFrame f).rel x y =
      f.unpair.2.testBit (x.val * (f.unpair.1 + 1) + y.val) :=
  Eq.symm rfl

private lemma sum_two_pow_lt_of_subset {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.range N) :
    ∑ j ∈ S, 2 ^ j < 2 ^ N := by
  have hsum : ∀ M : ℕ, (∑ j ∈ Finset.range M, 2 ^ j) + 1 = 2 ^ M := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  have hle : ∑ j ∈ S, 2 ^ j ≤ ∑ j ∈ Finset.range N, 2 ^ j := Finset.sum_le_sum_of_subset hS
  have hN := hsum N
  omega

/-- Every `F : FinKripkeFrame` is represented by some code `f : ℕ`. -/
theorem decodeFinKripkeFrame_surjective : Function.Surjective decodeFinKripkeFrame := by
  rintro ⟨n, r⟩
  let m := n + 1
  let S : Finset ℕ := (Finset.range (m * m)).filter fun idx ↦
    if h : idx / m < m then r ⟨idx / m, h⟩ ⟨idx % m, Nat.mod_lt _ (Nat.succ_pos n)⟩ else false
  refine ⟨Nat.pair n (∑ j ∈ S, 2 ^ j), ?_⟩
  have hp : (Nat.pair n (∑ j ∈ S, 2 ^ j)).unpair = (n, ∑ j ∈ S, 2 ^ j) := Nat.unpair_pair _ _
  rw [decodeFinKripkeFrame_def]
  generalize (Nat.pair n (∑ j ∈ S, 2 ^ j)).unpair = p at hp ⊢
  subst hp
  dsimp only
  congr 1; funext x y
  rw [Nat.testBit_sum_two_pow]
  change decide (x.val * m + y.val ∈ S) = r x y
  have hlt : x.val * m + y.val < m * m := by
    calc x.val * m + y.val < x.val * m + m := Nat.add_lt_add_left y.isLt _
      _ = (x.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m x.isLt
  have hd : (x.val * m + y.val) / m = x.val := by
    rw [mul_comm x.val m, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt y.isLt, add_zero]
  have hm : (x.val * m + y.val) % m = y.val := by
    rw [mul_comm x.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
  have hx' : x.val < m := x.isLt
  simp only [S, Finset.mem_filter, Finset.mem_range, hlt, true_and, hd, hm, hx', ↓reduceDIte,
    Fin.eta, Bool.decide_eq_true]

/-- Truth-value vector on `0, ..., p.1.1` of coded formula `c` under frame `(p.1.1, p.1.2)` and
bit-encoded valuation `p.2`. -/
def evalModalCodeVec (p : (ℕ × ℕ) × ℕ) (c : ℕ) : List Bool :=
  modalCodeRec
    (fun p k ↦ (List.range (p.1.1 + 1)).map fun w ↦ p.2.testBit (k * (p.1.1 + 1) + w))
    (fun p ↦ (List.range (p.1.1 + 1)).map fun _ ↦ false)
    (fun p v1 v2 ↦ (List.range (p.1.1 + 1)).map fun w ↦ !(v1.getD w false) || v2.getD w false)
    (fun p v1 ↦ (List.range (p.1.1 + 1)).map fun w ↦
      decide (∀ u < p.1.1 + 1, p.1.2.testBit (w * (p.1.1 + 1) + u) = true → v1.getD u false = true))
    (fun _ ↦ []) p c

/-- `evalModalCodeVec` is primitive recursive. -/
theorem primrec₂_evalModalCodeVec : Primrec₂ evalModalCodeVec := by
  let P := (ℕ × ℕ) × ℕ
  have hm : Primrec fun p : P ↦ p.1.1 + 1 := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hmat : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hrange : Primrec fun p : P ↦ List.range (p.1.1 + 1) := Primrec.list_range.comp hm
  have hfVar : Primrec₂ fun (p : P) (k : ℕ) ↦
      (List.range (p.1.1 + 1)).map fun w ↦ p.2.testBit (k * (p.1.1 + 1) + w) :=
    Primrec.list_map (hrange.comp Primrec.fst) <|
      Primrec.nat_testBit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
            (hm.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd)
  have hfBot : Primrec fun p : P ↦ (List.range (p.1.1 + 1)).map fun _ ↦ false :=
    Primrec.list_map hrange (Primrec.const false)
  have hfImp : Primrec fun q : P × List Bool × List Bool ↦
      (List.range (q.1.1.1 + 1)).map fun w ↦ !(q.2.1.getD w false) || q.2.2.getD w false :=
    Primrec.list_map (hrange.comp Primrec.fst) <|
      Primrec.or.comp
        (Primrec.not.comp ((Primrec.list_getD false).comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
        ((Primrec.list_getD false).comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hboxRel : PrimrecRel fun (qw : (P × List Bool) × ℕ) (u : ℕ) ↦
      qw.1.1.1.2.testBit (qw.2 * (qw.1.1.1.1 + 1) + u) = true → qw.1.2.getD u false = true :=
    ((Primrec.eq.comp
      (Primrec.nat_testBit.comp (hmat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
            (hm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          Primrec.snd))
      (Primrec.const true)).not.or
      (Primrec.eq.comp
        ((Primrec.list_getD false).comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.const true))).of_eq fun _ ↦ by simp [imp_iff_not_or]
  have hfBox : Primrec₂ fun (p : P) (v1 : List Bool) ↦
      (List.range (p.1.1 + 1)).map fun w ↦
        decide (∀ u < p.1.1 + 1, p.1.2.testBit (w * (p.1.1 + 1) + u) = true →
          v1.getD u false = true) :=
    Primrec.list_map (hrange.comp Primrec.fst)
      (primrec_decide_of_primrecPred
        (PrimrecRel.forall_lt_bound (hm.comp (Primrec.fst.comp Primrec.fst)) hboxRel) _)
  exact primrec₂_modalCodeRec hfVar hfBot hfImp hfBox (Primrec.const [])

private lemma evalModalCodeVec_correct (f v : ℕ) :
    ∀ (φ : UnimodalFormula ℕ) (w : Fin ((decodeFinKripkeFrame f).size + 1)),
      (evalModalCodeVec ((f.unpair.1, f.unpair.2), v) (encodeModalFormula φ)).getD w.val false =
          true ↔
        UnimodalFormula.satisfies (decodeFinKripkeFrame f).relProp
          (fun p ↦ {u | v.testBit (p * (f.unpair.1 + 1) + u.val) = true}) w φ
  | .var p, w => by
    have hw : w.val < f.unpair.1 + 1 := by simpa [decodeFinKripkeFrame_size] using w.isLt
    rw [evalModalCodeVec, modalCodeRec_eq]
    simp [List.getD, hw]
  | .bot, w => by
    have hw : w.val < f.unpair.1 + 1 := by simpa [decodeFinKripkeFrame_size] using w.isLt
    rw [evalModalCodeVec, modalCodeRec_eq]
    simp [List.getD, hw]
  | .imp φ ψ, w => by
    have hw : w.val < f.unpair.1 + 1 := by simpa [decodeFinKripkeFrame_size] using w.isLt
    rw [evalModalCodeVec, modalCodeRec_eq]
    simp only [encodeModalFormula_imp, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.reduceEqDiff, List.getD, List.getElem?_map, List.getElem?_range hw, Option.map_some,
      Option.getD_some, Bool.or_eq_true, Bool.not_eq_true', UnimodalFormula.satisfies_imp]
    change (evalModalCodeVec _ _).getD w.val false = false ∨
      (evalModalCodeVec _ _).getD w.val false = true ↔ _
    rw [← evalModalCodeVec_correct f v φ w, ← evalModalCodeVec_correct f v ψ w]
    cases (evalModalCodeVec ((f.unpair.1, f.unpair.2), v)
      (encodeModalFormula φ)).getD w.val false <;> simp
  | .box φ, w => by
    have hw : w.val < f.unpair.1 + 1 := by simpa [decodeFinKripkeFrame_size] using w.isLt
    rw [evalModalCodeVec, modalCodeRec_eq]
    simp only [encodeModalFormula_box, Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.reduceEqDiff, List.getD, List.getElem?_map, List.getElem?_range hw, Option.map_some,
      Option.getD_some, decide_eq_true_eq, UnimodalFormula.satisfies_box]
    change (∀ u < f.unpair.1 + 1, f.unpair.2.testBit (w.val * (f.unpair.1 + 1) + u) = true →
      (evalModalCodeVec _ _).getD u false = true) ↔ _
    refine ⟨fun h u hru ↦ ?_, fun h u hu hru ↦ ?_⟩
    · have hu : u.val < f.unpair.1 + 1 := by simpa [decodeFinKripkeFrame_size] using u.isLt
      exact (evalModalCodeVec_correct f v φ u).mp (h u.val hu (by simpa using hru))
    · have hu' : u < (decodeFinKripkeFrame f).size + 1 := by
        simpa [decodeFinKripkeFrame_size] using hu
      exact (evalModalCodeVec_correct f v φ ⟨u, hu'⟩).mpr (h ⟨u, hu'⟩ (by simpa using hru))

private lemma satisfies_congr_of_lt {W : Type*} (R : W → W → Prop) {V₁ V₂ : ℕ → Set W} {B : ℕ}
    (hV : ∀ p < B, V₁ p = V₂ p) :
    ∀ {φ : UnimodalFormula ℕ} (w : W), encodeModalFormula φ < B →
      (UnimodalFormula.satisfies R V₁ w φ ↔ UnimodalFormula.satisfies R V₂ w φ)
  | .var p, w, hlt => by simp [hV p (lt_of_le_of_lt (Nat.right_le_pair 0 p) hlt)]
  | .bot, _, _ => Iff.rfl
  | .imp φ ψ, w, hlt => by
    have h1 := lt_trans (lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos (by omega))) hlt
    have h2 := lt_trans (lt_of_le_of_lt (Nat.right_le_pair _ _) (lt_pair_of_pos (by omega))) hlt
    simp only [UnimodalFormula.satisfies_imp, satisfies_congr_of_lt R hV w h1,
      satisfies_congr_of_lt R hV w h2]
  | .box φ, w, hlt => by
    have h1 := lt_trans (lt_pair_of_pos (by omega)) hlt
    simp only [UnimodalFormula.satisfies_box]
    exact forall₂_congr fun u _ ↦ satisfies_congr_of_lt R hV u h1

/-- Decidable finite-frame validity relation $\mathsf{Val}(f, c)$ checking that `c` codes a modal
formula valid on `decodeFinKripkeFrame f`. -/
def modalValBool (f c : ℕ) : Bool :=
  validModalCode c &&
    decide (∀ v < 2 ^ ((c + 1) * (f.unpair.1 + 1)), ∀ w < f.unpair.1 + 1,
      (evalModalCodeVec ((f.unpair.1, f.unpair.2), v) c).getD w false = true)

lemma modalValBool_def (f c : ℕ) :
    modalValBool f c =
      (validModalCode c &&
        decide (∀ v < 2 ^ ((c + 1) * (f.unpair.1 + 1)), ∀ w < f.unpair.1 + 1,
          (evalModalCodeVec ((f.unpair.1, f.unpair.2), v) c).getD w false = true)) := by
  rw [modalValBool]

/-- The finite-frame validity function `modalValBool` is primitive recursive. -/
theorem primrec₂_modalValBool : Primrec₂ modalValBool := by
  have hm : Primrec fun fc : ℕ × ℕ ↦ fc.1.unpair.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hbound : Primrec fun fc : ℕ × ℕ ↦ 2 ^ ((fc.2 + 1) * (fc.1.unpair.1 + 1)) :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) hm)
  have heval : PrimrecRel fun (fcv : (ℕ × ℕ) × ℕ) (w : ℕ) ↦
      (evalModalCodeVec ((fcv.1.1.unpair.1, fcv.1.1.unpair.2), fcv.2) fcv.1.2).getD w false =
        true :=
    Primrec.eq.comp
      ((Primrec.list_getD false).comp
        (primrec₂_evalModalCodeVec.comp
          (((Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)
      (Primrec.const true)
  have hallW : PrimrecRel fun (fc : ℕ × ℕ) (v : ℕ) ↦
      ∀ w < fc.1.unpair.1 + 1,
        (evalModalCodeVec ((fc.1.unpair.1, fc.1.unpair.2), v) fc.2).getD w false = true :=
    PrimrecRel.forall_lt_bound (hm.comp Primrec.fst) heval
  exact Primrec.and.comp (primrec_validModalCode.comp Primrec.snd)
    (primrec_decide_of_primrecPred (PrimrecRel.forall_lt_bound hbound hallW) _)

/-- On any formula code `encodeModalFormula φ`, `modalValBool f (encodeModalFormula φ) = true` iff
`decodeFinKripkeFrame f` validates `φ`. -/
@[simp, grind =]
theorem modalValBool_encode_iff (f : ℕ) (φ : UnimodalFormula ℕ) :
    modalValBool f (encodeModalFormula φ) = true ↔ (decodeFinKripkeFrame f).Valid φ := by
  let n := f.unpair.1; let m := n + 1; let c := encodeModalFormula φ
  have hsz : (decodeFinKripkeFrame f).size + 1 = m := by rw [decodeFinKripkeFrame_size]
  have hval : validModalCode c = true := (validModalCode_eq_true_iff c).mpr ⟨φ, rfl⟩
  rw [modalValBool_def]
  simp only [c, hval, Bool.true_and, decide_eq_true_eq, FinKripkeFrame.valid_iff,
    UnimodalFormula.frameValid_iff]
  refine ⟨fun h V w ↦ ?_, fun h v _ w hw ↦
    (evalModalCodeVec_correct f v φ ⟨w, hsz ▸ hw⟩).mpr (h _ _)⟩
  classical
  let S : Finset ℕ := (Finset.range ((c + 1) * m)).filter fun idx ↦
    (⟨idx % m, hsz ▸ Nat.mod_lt _ (Nat.succ_pos n)⟩ :
      Fin ((decodeFinKripkeFrame f).size + 1)) ∈ V (idx / m)
  let v := ∑ j ∈ S, 2 ^ j
  have hvlt : v < 2 ^ ((c + 1) * m) := sum_two_pow_lt_of_subset (Finset.filter_subset _ _)
  have hagree : ∀ p < c + 1,
      {u : Fin ((decodeFinKripkeFrame f).size + 1) | v.testBit (p * m + u.val) = true} = V p := by
    intro p hp; ext u
    have hu_lt : u.val < m := hsz ▸ u.isLt
    simp only [Set.mem_ofPred_eq, v, Nat.testBit_sum_two_pow, decide_eq_true_eq]
    have hidx : p * m + u.val < (c + 1) * m := by
      calc p * m + u.val < p * m + m := Nat.add_lt_add_left hu_lt _
        _ = (p + 1) * m := by ring
        _ ≤ (c + 1) * m := Nat.mul_le_mul_right m hp
    have hd : (p * m + u.val) / m = p := by
      rw [mul_comm p m, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hu_lt, add_zero]
    have hm' : (p * m + u.val) % m = u.val := by
      rw [mul_comm p m, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
    have hu : (⟨(p * m + u.val) % m, hsz ▸ Nat.mod_lt _ (Nat.succ_pos n)⟩ :
        Fin ((decodeFinKripkeFrame f).size + 1)) = u := Fin.ext hm'
    simp only [S, Finset.mem_filter, Finset.mem_range, hidx, true_and, hd, hu]
  have hsat := (evalModalCodeVec_correct f v φ w).mp
    (h v hvlt w.val (by simpa [decodeFinKripkeFrame_size] using w.isLt))
  exact (satisfies_congr_of_lt (decodeFinKripkeFrame f).relProp hagree w (Nat.lt_succ_self c)).mp
    hsat

end FrameCoding

/-! ### Lemma 3.7 and Theorem 3.8: $\Pi^0_2$ complexity and cardinality dichotomy -/

section DegreeFmpDichotomy

/-- Cantor-space coded fmp span `encodeModalLogic '' modalFmpSpan L₀ L`. -/
noncomputable def codedModalFmpSpan (L₀ L : Set (UnimodalFormula ℕ)) : Set (ℕ → Bool) :=
  encodeModalLogic '' modalFmpSpan L₀ L

lemma codedModalFmpSpan_def (L₀ L : Set (UnimodalFormula ℕ)) :
    codedModalFmpSpan L₀ L = encodeModalLogic '' modalFmpSpan L₀ L := by rw [codedModalFmpSpan]

private lemma modalFFr_eq_iff_coded (L' L : Set (UnimodalFormula ℕ)) :
    modalFFr L' = modalFFr L ↔
      ∀ f : ℕ, (∀ i, encodeModalLogic L' i = true → modalValBool f i = true) ↔
        (∀ j, encodeModalLogic L j = true → modalValBool f j = true) := by
  have hc : ∀ (M : Set (UnimodalFormula ℕ)) (f : ℕ),
      (∀ i, encodeModalLogic M i = true → modalValBool f i = true) ↔
        decodeFinKripkeFrame f ∈ modalFFr M := fun M f ↦ by
    simp only [encodeModalLogic_apply_eq_true, mem_modalFFr_iff]
    refine ⟨fun h φ hφ ↦ (modalValBool_encode_iff f φ).mp (h _ ⟨φ, hφ, rfl⟩), ?_⟩
    rintro h _ ⟨φ, hφ, rfl⟩; exact (modalValBool_encode_iff f φ).mpr (h φ hφ)
  simp only [hc]
  exact ⟨fun h f ↦ by rw [h], fun h ↦ by
    ext F; obtain ⟨f, rfl⟩ := decodeFinKripkeFrame_surjective F; exact h f⟩

/-- **Lemma 3.7**: the coded fmp span `codedModalFmpSpan L₀ L` is
$\Pi^0_2(L_0 \oplus L)$ in Cantor space. -/
theorem modalFmpSpan_isPi0In_two (L₀ L : Set (UnimodalFormula ℕ)) :
    IsPi0In 2 (realJoin (encodeModalLogic L₀) (encodeModalLogic L)) (codedModalFmpSpan L₀ L) := by
  let a₀ := encodeModalLogic L₀; let aL := encodeModalLogic L; let a := realJoin a₀ aL
  have hNExt : IsPi0In 2 a (codedNExtModal L₀) :=
    ((codedNExtModal_isPi0In_one L₀).join_left).one_to_two
  have hVT : PrimrecRel fun (f i : ℕ) ↦ modalValBool f i = true :=
    Primrec.eq.comp primrec₂_modalValBool (Primrec.const true)
  have hVF : PrimrecRel fun (f i : ℕ) ↦ modalValBool f i = false :=
    Primrec.eq.comp primrec₂_modalValBool (Primrec.const false)
  have hfP : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hjP : Primrec fun p : ℕ ↦ p.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hiP : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  let Q₁ : ℕ → Set (ℕ → Bool) := fun p ↦
    ((Set.ofPred fun _ : ℕ → Bool ↦ aL p.unpair.1.unpair.2 = true)ᶜ ∪
      Set.ofPred fun _ ↦ modalValBool p.unpair.1.unpair.1 p.unpair.1.unpair.2 = true) ∪
    ({x : ℕ → Bool | x p.unpair.2 = true} ∩
      Set.ofPred fun _ ↦ modalValBool p.unpair.1.unpair.1 p.unpair.2 = false)
  have hB₁ : IsPi0In 2 a (⋂ m₁, ⋃ m₂, Q₁ (Nat.pair m₁ m₂)) :=
    isPi0In_two_iff.mpr ⟨Q₁,
      (((isRecFam_query_right aL hjP).join_right).himp
        (isRecFam_of_primrecPred a (hVT.comp hfP hjP))).union
      ((isRecFam_query_left a hiP).inter (isRecFam_of_primrecPred a (hVF.comp hfP hiP))), rfl⟩
  let Q₂ : ℕ → Set (ℕ → Bool) := fun p ↦
    (({x : ℕ → Bool | x p.unpair.1.unpair.2 = true})ᶜ ∪
      Set.ofPred fun _ ↦ modalValBool p.unpair.1.unpair.1 p.unpair.1.unpair.2 = true) ∪
    ((Set.ofPred fun _ : ℕ → Bool ↦ aL p.unpair.2 = true) ∩
      Set.ofPred fun _ ↦ modalValBool p.unpair.1.unpair.1 p.unpair.2 = false)
  have hB₂ : IsPi0In 2 a (⋂ m₁, ⋃ m₂, Q₂ (Nat.pair m₁ m₂)) :=
    isPi0In_two_iff.mpr ⟨Q₂,
      ((isRecFam_query_left a hjP).himp (isRecFam_of_primrecPred a (hVT.comp hfP hjP))).union
      (((isRecFam_query_right aL hiP).join_right).inter
        (isRecFam_of_primrecPred a (hVF.comp hfP hiP))), rfl⟩
  have heq : codedModalFmpSpan L₀ L =
      codedNExtModal L₀ ∩ ((⋂ m₁, ⋃ m₂, Q₁ (Nat.pair m₁ m₂)) ∩
        (⋂ m₁, ⋃ m₂, Q₂ (Nat.pair m₁ m₂))) := by
    ext x
    simp only [codedModalFmpSpan, codedNExtModal, Set.mem_image, Set.mem_inter_iff,
      mem_modalFmpSpan_iff, Q₁, Q₂, Set.mem_iInter, Set.mem_iUnion, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.unpair_pair]
    constructor
    · rintro ⟨L', ⟨hL', hffr⟩, rfl⟩
      have hb := (modalFFr_eq_iff_coded L' L).mp hffr
      refine ⟨⟨L', hL', rfl⟩, fun m₁ ↦ ?_, fun m₁ ↦ ?_⟩
      · by_cases hall : ∀ i, encodeModalLogic L' i = true → modalValBool m₁.unpair.1 i = true
        · refine ⟨0, Or.inl ?_⟩
          by_cases haj : aL m₁.unpair.2 = true
          · exact Or.inr ((hb m₁.unpair.1).mp hall _ haj)
          · exact Or.inl haj
        · push Not at hall; obtain ⟨i, hi, hne⟩ := hall
          exact ⟨i, Or.inr ⟨hi, by cases hb' : modalValBool m₁.unpair.1 i <;> simp_all⟩⟩
      · by_cases hall : ∀ j, aL j = true → modalValBool m₁.unpair.1 j = true
        · refine ⟨0, Or.inl ?_⟩
          by_cases hxi : encodeModalLogic L' m₁.unpair.2 = true
          · exact Or.inr ((hb m₁.unpair.1).mpr hall _ hxi)
          · exact Or.inl hxi
        · push Not at hall; obtain ⟨j, hj, hne⟩ := hall
          exact ⟨j, Or.inr ⟨hj, by cases hb' : modalValBool m₁.unpair.1 j <;> simp_all⟩⟩
    · rintro ⟨⟨L', hL', rfl⟩, hx1, hx2⟩
      refine ⟨L', ⟨hL', (modalFFr_eq_iff_coded L' L).mpr fun f ↦ ⟨fun hL'f j hj ↦ ?_,
        fun hLf i hi ↦ ?_⟩⟩, rfl⟩
      · obtain ⟨i, (hnj | hv) | ⟨hi, hf⟩⟩ := hx1 (Nat.pair f j)
        · rw [Nat.unpair_pair] at hnj; exact absurd hj hnj
        · rw [Nat.unpair_pair] at hv; exact hv
        · rw [Nat.unpair_pair] at hf; have ht := hL'f i hi; simp [hf] at ht
      · obtain ⟨j, (hni | hv) | ⟨hj, hf⟩⟩ := hx2 (Nat.pair f i)
        · rw [Nat.unpair_pair] at hni; exact absurd hi hni
        · rw [Nat.unpair_pair] at hv; exact hv
        · rw [Nat.unpair_pair] at hf; have ht := hLf j hj; simp [hf] at ht
  rw [heq]
  exact hNExt.inter_two (hB₁.inter_two hB₂)

/-- **Theorem 3.8**: for any normal modal logic `L₀` and any modal
logic `L`, the degree of fmp of `L` in `NExtModal L₀` is either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem modal_degree_fmp_dichotomy (L₀ L : Set (UnimodalFormula ℕ)) :
    modalDegreeFmp L₀ L ≤ ℵ₀ ∨ modalDegreeFmp L₀ L = 2 ^ ℵ₀ := by
  have hcard : #(codedModalFmpSpan L₀ L) = modalDegreeFmp L₀ L :=
    Cardinal.mk_image_eq encodeModalLogic_injective
  rw [← hcard]
  exact (modalFmpSpan_isPi0In_two L₀ L).card_dichotomy

/-- **Theorem 3.8 (`\label{Thm degree fmp}`, with nonemptiness)**: for any `L ∈ NExtModal L₀`,
the degree of fmp of `L` in `NExtModal L₀` is at least `1` and is either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem modal_degree_fmp_dichotomy_of_mem {L₀ L : Set (UnimodalFormula ℕ)}
    (hL : L ∈ NExtModal L₀) :
    1 ≤ modalDegreeFmp L₀ L ∧ (modalDegreeFmp L₀ L ≤ ℵ₀ ∨ modalDegreeFmp L₀ L = 2 ^ ℵ₀) :=
  ⟨one_le_modalDegreeFmp hL, modal_degree_fmp_dichotomy L₀ L⟩

end DegreeFmpDichotomy

end Papers.arxiv_2603_27203
