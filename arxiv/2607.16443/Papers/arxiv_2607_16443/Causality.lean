module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2607_16443.Supports
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Causality, Responsibility, and Deletion Robustness via Support Hypergraphs

Formalizes Section 4 of *Causality and Minimal Supports in Recursive Datalog*
(`arXiv:2607.16443`, `main.tex:317-424`), including Definitions `def:causality` and
`def:robustness-transversal`, Theorem `thm:causality-robustness`, and Proposition
`prop:responsibility`.

## Main definitions

* `Papers.arxiv_2607_16443.IsCounterfactualCause`, `IsContingency`, `IsActualCause`,
  `minContingencySizeENat`, `responsibility`: deletion-based causality and responsibility
  (`def:causality`).
* `Papers.arxiv_2607_16443.IsDestroyingDeletion`, `robustnessRadius`: deletion robustness
  radius `r_{P, D, A} ∈ ℕ∞` (`def:robustness-transversal`).
* `Papers.arxiv_2607_16443.IsTransversal`, `transversalNumber`: hypergraph transversals and
  transversal number `tr(F) ∈ ℕ∞` (`main.tex:357-364`).
* `Papers.arxiv_2607_16443.supportsWith`, `supportsWithout`, `hypergraphMinContingency`,
  `hypergraphResponsibility`: support-hypergraph formulas for contingency size and responsibility.

## Main results

* `Papers.arxiv_2607_16443.thm_causality_robustness`: Theorem `thm:causality-robustness`
  (`main.tex:366-374`).
* `Papers.arxiv_2607_16443.prop_responsibility`: Proposition `prop:responsibility`
  (`main.tex:401-416`).
-/

public section

namespace Papers.arxiv_2607_16443

universe u v w t

section Transversals

variable {α : Type*}

/-- A transversal (hitting set) of a finite set family `F ⊆ 2^U` is a subset `T ⊆ U` meeting every
member of `F` (`main.tex:357-359`). -/
def IsTransversal [DecidableEq α] (U : Finset α) (F : Finset (Finset α)) (T : Finset α) : Prop :=
  T ⊆ U ∧ ∀ S ∈ F, (T ∩ S).Nonempty

theorem isTransversal_iff [DecidableEq α] {U : Finset α} {F : Finset (Finset α)}
    {T : Finset α} :
    IsTransversal U F T ↔ T ⊆ U ∧ ∀ S ∈ F, (T ∩ S).Nonempty := by rfl

/-- The transversal number `tr(F) ∈ ℕ∞`: minimum cardinality of a transversal of `F` inside `U`,
and `⊤` (`∞`) if no transversal exists (in particular, when `∅ ∈ F`) (`main.tex:359-364`). -/
noncomputable def transversalNumber [DecidableEq α] (U : Finset α) (F : Finset (Finset α)) : ℕ∞ :=
  ⨅ (T : Finset α) (_ : IsTransversal U F T), (T.card : ℕ∞)

theorem transversalNumber_le_card [DecidableEq α] {U : Finset α} {F : Finset (Finset α)}
    {T : Finset α} (hT : IsTransversal U F T) :
    transversalNumber U F ≤ (T.card : ℕ∞) :=
  iInf₂_le T hT

theorem le_transversalNumber_iff [DecidableEq α] {U : Finset α} {F : Finset (Finset α)}
    {c : ℕ∞} :
    c ≤ transversalNumber U F ↔ ∀ T, IsTransversal U F T → c ≤ (T.card : ℕ∞) := by
  simp only [transversalNumber, le_iInf_iff]

theorem transversalNumber_eq_top_of_empty_mem [DecidableEq α] {U : Finset α}
    {F : Finset (Finset α)} (h : ∅ ∈ F) :
    transversalNumber U F = ⊤ := by
  rw [eq_top_iff, le_transversalNumber_iff]
  intro T hT
  obtain ⟨x, hx⟩ := hT.2 ∅ h
  simp at hx

theorem transversalNumber_ne_top_of_exists [DecidableEq α] {U : Finset α}
    {F : Finset (Finset α)} (h : ∃ T, IsTransversal U F T) :
    transversalNumber U F ≠ ⊤ := by
  obtain ⟨T, hT⟩ := h
  intro htop
  have hle : (⊤ : ℕ∞) ≤ (T.card : ℕ∞) := htop ▸ transversalNumber_le_card hT
  exact (ENat.natCast_lt_top T.card).not_ge hle

theorem exists_transversal_card_eq [DecidableEq α] {U : Finset α} {F : Finset (Finset α)}
    (h : ∃ T, IsTransversal U F T) :
    ∃ T, IsTransversal U F T ∧ (T.card : ℕ∞) = transversalNumber U F := by
  classical
  let C : Finset (Finset α) := U.powerset.filter (IsTransversal U F)
  have hCne : C.Nonempty := by
    obtain ⟨T, hT⟩ := h
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT.1, hT⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := C.exists_min_image Finset.card hCne
  have hT : IsTransversal U F T := (Finset.mem_filter.mp hTmem).2
  refine ⟨T, hT, le_antisymm ?_ (transversalNumber_le_card hT)⟩
  rw [le_transversalNumber_iff]
  intro T' hT'
  have hT'mem : T' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT'.1, hT'⟩
  exact Nat.cast_le.mpr (hTmin T' hT'mem)

/-- When every hyperedge of `F` is contained in `U`, `transversalNumber U F` does not depend on
the ambient superset `U`. -/
theorem transversalNumber_eq_of_subset [DecidableEq α] {U₁ U₂ : Finset α}
    {F : Finset (Finset α)} (h₁ : ∀ S ∈ F, S ⊆ U₁) (h₂ : ∀ S ∈ F, S ⊆ U₂) :
    transversalNumber U₁ F = transversalNumber U₂ F := by
  apply le_antisymm
  · rw [le_transversalNumber_iff]
    intro T hT
    have hT' : IsTransversal U₁ F (T ∩ U₁) := by
      refine ⟨Finset.inter_subset_right, fun S hS => ?_⟩
      obtain ⟨x, hx⟩ := hT.2 S hS
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, h₁ S hS hx.2⟩, hx.2⟩⟩
    exact (transversalNumber_le_card hT').trans
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
  · rw [le_transversalNumber_iff]
    intro T hT
    have hT' : IsTransversal U₂ F (T ∩ U₂) := by
      refine ⟨Finset.inter_subset_right, fun S hS => ?_⟩
      obtain ⟨x, hx⟩ := hT.2 S hS
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, h₂ S hS hx.2⟩, hx.2⟩⟩
    exact (transversalNumber_le_card hT').trans
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))

/-- Hypergraph-level minimum contingency size formula from Proposition `prop:responsibility`
(`main.tex:411-415`), taking value in `ℕ∞`. -/
noncomputable def hypergraphMinContingency [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (τ : α) : ℕ∞ :=
  ⨅ Spos ∈ F.filter (τ ∈ ·), transversalNumber (U \ Spos) (F.filter (τ ∉ ·))

theorem hypergraphMinContingency_le_transversalNumber [DecidableEq α] {U : Finset α}
    {F : Finset (Finset α)} {τ : α} {Spos : Finset α} (hSpos : Spos ∈ F.filter (τ ∈ ·)) :
    hypergraphMinContingency U F τ ≤ transversalNumber (U \ Spos) (F.filter (τ ∉ ·)) :=
  iInf₂_le Spos hSpos

theorem le_hypergraphMinContingency_iff [DecidableEq α] {U : Finset α}
    {F : Finset (Finset α)} {τ : α} {c : ℕ∞} :
    c ≤ hypergraphMinContingency U F τ ↔
      ∀ Spos ∈ F.filter (τ ∈ ·), c ≤ transversalNumber (U \ Spos) (F.filter (τ ∉ ·)) := by
  simp only [hypergraphMinContingency, le_iInf_iff]

/-- Hypergraph-level responsibility formula from Proposition `prop:responsibility`
(`main.tex:405-415`). -/
noncomputable def hypergraphResponsibility [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (τ : α) : ℝ :=
  if (F.filter (τ ∈ ·)).Nonempty then
    1 / (1 + ((hypergraphMinContingency U F τ).toNat : ℝ))
  else 0

theorem hypergraphResponsibility_of_nonempty [DecidableEq α] {U : Finset α}
    {F : Finset (Finset α)} {τ : α} (h : (F.filter (τ ∈ ·)).Nonempty) :
    hypergraphResponsibility U F τ =
      1 / (1 + ((hypergraphMinContingency U F τ).toNat : ℝ)) := by
  simp [hypergraphResponsibility, h]

theorem hypergraphResponsibility_of_not_nonempty [DecidableEq α] {U : Finset α}
    {F : Finset (Finset α)} {τ : α} (h : ¬ (F.filter (τ ∈ ·)).Nonempty) :
    hypergraphResponsibility U F τ = 0 := by
  simp [hypergraphResponsibility, h]

end Transversals

section CausalityAndRobustness

variable {Sig : Signature.{u, v}} {Var : Type w} {Const : Type t}

/-- An endogenous fact `τ ∈ D^n` is a counterfactual cause of `A` if deleting `{τ}` destroys
entailment (`def:causality`, `main.tex:326-327`). -/
def IsCounterfactualCause [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) : Prop :=
  τ ∈ I.endog ∧ ¬ Entails P (I.delete {τ}) I.goal

/-- A set `Γ ⊆ D^n \ {τ}` is a contingency set for `τ ∈ D^n` if `P ∪ (D \ Γ) ⊨ A` and
`P ∪ (D \ (Γ ∪ {τ})) ⊭ A` (`def:causality`, `main.tex:327`). -/
def IsContingency [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) (Γ : Database Sig Const) : Prop :=
  τ ∈ I.endog ∧ Γ ⊆ I.endog.erase τ ∧ Entails P (I.delete Γ) I.goal ∧
    ¬ Entails P (I.delete (insert τ Γ)) I.goal

/-- An endogenous fact `τ ∈ D^n` is an actual cause of `A` if it admits a contingency set
(`def:causality`, `main.tex:327`). -/
def IsActualCause [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) : Prop :=
  ∃ Γ, IsContingency P I τ Γ

/-- Minimum cardinality `C_{P, D, A}(τ) ∈ ℕ∞` of a contingency set for `τ` (`⊤` when `τ` is not an
actual cause) (`def:causality`, `main.tex:334-335`). -/
noncomputable def minContingencySizeENat [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) : ℕ∞ :=
  ⨅ (Γ : Database Sig Const) (_ : IsContingency P I τ Γ), (Γ.card : ℕ∞)

/-- Minimum cardinality `C_{P, D, A}(τ) ∈ ℕ` of a contingency set for an actual cause `τ`
(`def:causality`, `main.tex:334-335`). -/
noncomputable def minContingencySize [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) : ℕ :=
  (minContingencySizeENat P I τ).toNat

/-- Responsibility `R_{P, D, A}(τ)` of `τ` for `A` (`def:causality`, `main.tex:328-335`):
`1 / (1 + C_{P, D, A}(τ))` if `τ` is an actual cause, and `0` otherwise. -/
noncomputable def responsibility [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) : ℝ := by
  classical
  exact if IsActualCause P I τ then 1 / (1 + (minContingencySize P I τ : ℝ)) else 0

theorem isCounterfactualCause_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const} {τ : EdbAtom Sig Const} :
    IsCounterfactualCause P I τ ↔ τ ∈ I.endog ∧ ¬ Entails P (I.delete {τ}) I.goal := by rfl

theorem isContingency_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} {Γ : Database Sig Const} :
    IsContingency P I τ Γ ↔
      τ ∈ I.endog ∧ Γ ⊆ I.endog.erase τ ∧ Entails P (I.delete Γ) I.goal ∧
        ¬ Entails P (I.delete (insert τ Γ)) I.goal := by rfl

theorem responsibility_of_isActualCause [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const} {τ : EdbAtom Sig Const}
    (h : IsActualCause P I τ) :
    responsibility P I τ = 1 / (1 + (minContingencySize P I τ : ℝ)) := by
  classical
  simp [responsibility, h]

theorem responsibility_of_not_isActualCause [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const} {τ : EdbAtom Sig Const}
    (h : ¬ IsActualCause P I τ) :
    responsibility P I τ = 0 := by
  classical
  simp [responsibility, h]

theorem le_minContingencySizeENat_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} {c : ℕ∞} :
    c ≤ minContingencySizeENat P I τ ↔
      ∀ Γ, IsContingency P I τ Γ → c ≤ (Γ.card : ℕ∞) := by
  simp only [minContingencySizeENat, le_iInf_iff]

theorem minContingencySizeENat_le_card [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} {Γ : Database Sig Const} (hΓ : IsContingency P I τ Γ) :
    minContingencySizeENat P I τ ≤ (Γ.card : ℕ∞) :=
  iInf₂_le Γ hΓ

theorem minContingencySizeENat_ne_top_of_isActualCause [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} (h : IsActualCause P I τ) :
    minContingencySizeENat P I τ ≠ ⊤ := by
  obtain ⟨Γ, hΓ⟩ := h
  intro htop
  have hle : (⊤ : ℕ∞) ≤ (Γ.card : ℕ∞) := htop ▸ minContingencySizeENat_le_card hΓ
  exact (ENat.natCast_lt_top Γ.card).not_ge hle

theorem coe_minContingencySize [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} (h : IsActualCause P I τ) :
    (minContingencySize P I τ : ℕ∞) = minContingencySizeENat P I τ :=
  ENat.natCast_toNat (minContingencySizeENat_ne_top_of_isActualCause h)

theorem exists_contingency_card_eq [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} (h : IsActualCause P I τ) :
    ∃ Γ, IsContingency P I τ Γ ∧ Γ.card = minContingencySize P I τ := by
  classical
  let C : Finset (Database Sig Const) := I.endog.powerset.filter (IsContingency P I τ)
  have hCne : C.Nonempty := by
    obtain ⟨Γ, hΓ⟩ := h
    exact ⟨Γ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hΓ.2.1.trans (Finset.erase_subset _ _)), hΓ⟩⟩
  obtain ⟨Γ, hΓmem, hΓmin⟩ := C.exists_min_image Finset.card hCne
  have hΓ : IsContingency P I τ Γ := (Finset.mem_filter.mp hΓmem).2
  refine ⟨Γ, hΓ, ?_⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [coe_minContingencySize h]
  apply le_antisymm
  · simp only [minContingencySizeENat, le_iInf_iff]
    intro Γ' hΓ'
    have hΓ'mem : Γ' ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hΓ'.2.1.trans (Finset.erase_subset _ _)), hΓ'⟩
    exact Nat.cast_le.mpr (hΓmin Γ' hΓ'mem)
  · exact minContingencySizeENat_le_card hΓ

/-- A subset `Δ ⊆ D^n` is a destroying deletion if `P ∪ (D \ Δ) ⊭ A`
(`def:robustness-transversal`, `main.tex:347-349`). -/
def IsDestroyingDeletion [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (Δ : Database Sig Const) : Prop :=
  Δ ⊆ I.endog ∧ ¬ Entails P (I.delete Δ) I.goal

/-- Deletion robustness radius `r_{P, D, A} ∈ ℕ∞`: minimum cardinality of a destroying deletion
`Δ ⊆ D^n`, and `⊤` (`∞`) if no such deletion exists (`def:robustness-transversal`,
`main.tex:344-351`). -/
noncomputable def robustnessRadius [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) : ℕ∞ :=
  ⨅ (Δ : Database Sig Const) (_ : IsDestroyingDeletion P I Δ), (Δ.card : ℕ∞)

theorem robustnessRadius_le_card [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {Δ : Database Sig Const} (hΔ : IsDestroyingDeletion P I Δ) :
    robustnessRadius P I ≤ (Δ.card : ℕ∞) :=
  iInf₂_le Δ hΔ

theorem le_robustnessRadius_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const} {c : ℕ∞} :
    c ≤ robustnessRadius P I ↔ ∀ Δ, IsDestroyingDeletion P I Δ → c ≤ (Δ.card : ℕ∞) := by
  simp only [robustnessRadius, le_iInf_iff]

/-- Minimal supports containing `τ`, denoted `S⁺_τ` (`main.tex:397`). -/
noncomputable def supportsWith [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) : Finset (Database Sig Const) :=
  (minimalSupports P I).filter (τ ∈ ·)

theorem mem_supportsWith_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} {S : Database Sig Const} :
    S ∈ supportsWith P I τ ↔ S ∈ minimalSupports P I ∧ τ ∈ S := by
  simp [supportsWith]

/-- Minimal supports avoiding `τ`, denoted `S⁻_τ` (`main.tex:399`). -/
noncomputable def supportsWithout [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    (τ : EdbAtom Sig Const) : Finset (Database Sig Const) :=
  (minimalSupports P I).filter (τ ∉ ·)

theorem mem_supportsWithout_iff [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} {S : Database Sig Const} :
    S ∈ supportsWithout P I τ ↔ S ∈ minimalSupports P I ∧ τ ∉ S := by
  simp [supportsWithout]

/-- Theorem `thm:causality-robustness`, part 1 (`main.tex:370`):
for `τ ∈ D^n`, `τ` is an actual cause of `A` iff `τ` belongs to some minimal support. -/
theorem isActualCause_iff_exists_mem_minimalSupports [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} (hτ : τ ∈ I.endog) :
    IsActualCause P I τ ↔ ∃ S ∈ minimalSupports P I, τ ∈ S := by
  constructor
  · rintro ⟨Γ, _, _, hEnt, hNotEnt⟩
    obtain ⟨S, hSmem, hSsub⟩ := (entails_delete_iff_exists_minimalSupport_subset Γ).mp hEnt
    refine ⟨S, hSmem, ?_⟩
    by_contra hτS
    have hSsub' : S ⊆ I.endog \ insert τ Γ := by
      intro x hx
      have hxE := hSsub hx
      rw [Finset.mem_sdiff] at hxE ⊢
      refine ⟨hxE.1, fun hxins => ?_⟩
      rcases Finset.mem_insert.mp hxins with rfl | hxΓ
      · exact hτS hx
      · exact hxE.2 hxΓ
    have hEnt' : Entails P (I.delete (insert τ Γ)) I.goal :=
      (entails_delete_iff_exists_minimalSupport_subset (insert τ Γ)).mpr ⟨S, hSmem, hSsub'⟩
    exact hNotEnt hEnt'
  · rintro ⟨S, hSmem, hτS⟩
    have hSsub : S ⊆ I.endog := subset_endog_of_mem_minimalSupports hSmem
    refine ⟨I.endog \ S, hτ, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hτS), hx.1⟩
    · rw [I.delete_sdiff_self hSsub]
      exact entails_of_mem_minimalSupports hSmem
    · rw [I.delete_insert_sdiff_self hSsub τ]
      exact not_entails_ssubset_of_mem_minimalSupports hSmem (Finset.erase_ssubset hτS)

/-- Theorem `thm:causality-robustness`, part 2 (`main.tex:371`):
for `τ ∈ D^n`, `τ` is a counterfactual cause of `A` iff `τ` belongs to every minimal support. -/
theorem isCounterfactualCause_iff_forall_mem_minimalSupports
    [DecidableEq Const] {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} (hτ : τ ∈ I.endog) :
    IsCounterfactualCause P I τ ↔ ∀ S ∈ minimalSupports P I, τ ∈ S := by
  simp only [IsCounterfactualCause, hτ, true_and]
  rw [entails_delete_iff_exists_minimalSupport_subset {τ}]
  push Not
  constructor
  · intro h S hS
    by_contra hτS
    have hsub : S ⊆ I.endog \ {τ} := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨subset_endog_of_mem_minimalSupports hS hx, ?_⟩
      simp only [Finset.mem_singleton]
      rintro rfl
      exact hτS hx
    exact h S hS hsub
  · intro h S hS hsub
    have hτS := h S hS
    have hmem := hsub hτS
    simp at hmem

/-- Destroying deletions coincide with transversals of `S_{P, D, A}` (`main.tex:387-393`). -/
theorem isDestroyingDeletion_iff_isTransversal [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {Δ : Database Sig Const} :
    IsDestroyingDeletion P I Δ ↔ IsTransversal I.endog (minimalSupports P I) Δ := by
  constructor
  · rintro ⟨hΔsub, hNotEnt⟩
    refine ⟨hΔsub, fun S hS => ?_⟩
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hSsub : S ⊆ I.endog \ Δ := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨subset_endog_of_mem_minimalSupports hS hx, fun hxΔ => ?_⟩
      have : x ∈ Δ ∩ S := Finset.mem_inter.mpr ⟨hxΔ, hx⟩
      rw [hEmpty] at this
      exact Finset.notMem_empty x this
    have hEnt : Entails P (I.delete Δ) I.goal :=
      (entails_delete_iff_exists_minimalSupport_subset Δ).mpr ⟨S, hS, hSsub⟩
    exact hNotEnt hEnt
  · rintro ⟨hΔsub, hHit⟩
    refine ⟨hΔsub, fun hEnt => ?_⟩
    obtain ⟨S, hS, hSsub⟩ :=
      (entails_delete_iff_exists_minimalSupport_subset Δ).mp hEnt
    obtain ⟨x, hx⟩ := hHit S hS
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_sdiff.mp (hSsub hx.2)).2 hx.1

/-- Theorem `thm:causality-robustness`, part 3 (`main.tex:373`):
`r_{P, D, A} = tr(S_{P, D, A})`. -/
theorem robustnessRadius_eq_transversalNumber [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    robustnessRadius P I = transversalNumber I.endog (minimalSupports P I) := by
  simp only [robustnessRadius, transversalNumber, isDestroyingDeletion_iff_isTransversal]

/-- **Theorem `thm:causality-robustness`** (`main.tex:366-374`):
the support family `S = S_{P, D, A}` determines actual causes, counterfactual causes, and
deletion robustness (`r_{P, D, A} = tr(S)`). -/
theorem thm_causality_robustness [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) :
    (∀ τ ∈ I.endog, IsActualCause P I τ ↔ ∃ S ∈ minimalSupports P I, τ ∈ S) ∧
      (∀ τ ∈ I.endog, IsCounterfactualCause P I τ ↔ ∀ S ∈ minimalSupports P I, τ ∈ S) ∧
      robustnessRadius P I = transversalNumber I.endog (minimalSupports P I) :=
  ⟨fun _ hτ => isActualCause_iff_exists_mem_minimalSupports hτ,
    fun _ hτ => isCounterfactualCause_iff_forall_mem_minimalSupports hτ,
    robustnessRadius_eq_transversalNumber P I⟩

/-- Characterization of contingency sets via `S⁺_τ` and `S⁻_τ` (`main.tex:869-887`):
for `τ ∈ D^n`, `Γ` is a contingency set for `τ` iff there is `S⁺ ∈ S⁺_τ` such that
`Γ ⊆ D^n \ S⁺` and `Γ` intersects every `S⁻ ∈ S⁻_τ`. -/
theorem isContingency_iff_exists_supportTransversal [DecidableEq Const]
    {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} (hτ : τ ∈ I.endog) {Γ : Database Sig Const} :
    IsContingency P I τ Γ ↔
      ∃ Spos ∈ supportsWith P I τ,
        IsTransversal (I.endog \ Spos) (supportsWithout P I τ) Γ := by
  constructor
  · rintro ⟨_, hΓsub, hEnt, hNotEnt⟩
    have hHit : ∀ Sneg ∈ supportsWithout P I τ, (Γ ∩ Sneg).Nonempty := by
      intro Sneg hSneg
      have hSneg_mem : Sneg ∈ minimalSupports P I := (Finset.mem_filter.mp hSneg).1
      have hτ_not : τ ∉ Sneg := (Finset.mem_filter.mp hSneg).2
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hSneg_sub : Sneg ⊆ I.endog \ insert τ Γ := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨subset_endog_of_mem_minimalSupports hSneg_mem hx, ?_⟩
        intro hxins
        rcases Finset.mem_insert.mp hxins with rfl | hxΓ
        · exact hτ_not hx
        · have : x ∈ Γ ∩ Sneg := Finset.mem_inter.mpr ⟨hxΓ, hx⟩
          rw [hEmpty] at this
          exact Finset.notMem_empty x this
      exact hNotEnt ((entails_delete_iff_exists_minimalSupport_subset (insert τ Γ)).mpr
        ⟨Sneg, hSneg_mem, hSneg_sub⟩)
    obtain ⟨S, hSmem, hSsub⟩ :=
      (entails_delete_iff_exists_minimalSupport_subset Γ).mp hEnt
    have hτS : τ ∈ S := by
      by_contra hτ_not
      obtain ⟨x, hx⟩ := hHit S (Finset.mem_filter.mpr ⟨hSmem, hτ_not⟩)
      rw [Finset.mem_inter] at hx
      exact (Finset.mem_sdiff.mp (hSsub hx.2)).2 hx.1
    refine ⟨S, Finset.mem_filter.mpr ⟨hSmem, hτS⟩, ?_, hHit⟩
    intro x hxΓ
    refine Finset.mem_sdiff.mpr ⟨(Finset.erase_subset τ I.endog) (hΓsub hxΓ), fun hxS => ?_⟩
    exact (Finset.mem_sdiff.mp (hSsub hxS)).2 hxΓ
  · rintro ⟨Spos, hSpos, hΓsub, hHit⟩
    have hSpos_mem : Spos ∈ minimalSupports P I := (Finset.mem_filter.mp hSpos).1
    have hτSpos : τ ∈ Spos := (Finset.mem_filter.mp hSpos).2
    refine ⟨hτ, ?_, ?_, ?_⟩
    · intro x hxΓ
      have hx := Finset.mem_sdiff.mp (hΓsub hxΓ)
      exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hτSpos), hx.1⟩
    · apply (entails_delete_iff_exists_minimalSupport_subset Γ).mpr
      refine ⟨Spos, hSpos_mem, fun x hxSpos => ?_⟩
      exact Finset.mem_sdiff.mpr
        ⟨subset_endog_of_mem_minimalSupports hSpos_mem hxSpos,
          fun hxΓ => (Finset.mem_sdiff.mp (hΓsub hxΓ)).2 hxSpos⟩
    · intro hEnt'
      obtain ⟨S, hSmem, hSsub⟩ :=
        (entails_delete_iff_exists_minimalSupport_subset (insert τ Γ)).mp hEnt'
      by_cases hτS : τ ∈ S
      · exact (Finset.mem_sdiff.mp (hSsub hτS)).2 (Finset.mem_insert_self τ Γ)
      · obtain ⟨x, hx⟩ := hHit S (Finset.mem_filter.mpr ⟨hSmem, hτS⟩)
        rw [Finset.mem_inter] at hx
        exact (Finset.mem_sdiff.mp (hSsub hx.2)).2 (Finset.mem_insert_of_mem hx.1)

/-- For every `τ ∈ D^n`, `C_{P, D, A}(τ)` equals the double-minimum support-hypergraph formula
of Proposition `prop:responsibility` (`main.tex:411-415`). -/
theorem minContingencySizeENat_eq_hypergraphMinContingency
    [DecidableEq Const] {P : Program Sig Var Const} {I : PartitionedInstance Sig Const}
    {τ : EdbAtom Sig Const} (hτ : τ ∈ I.endog) :
    minContingencySizeENat P I τ =
      hypergraphMinContingency I.endog (minimalSupports P I) τ := by
  apply le_antisymm
  · simp only [hypergraphMinContingency, transversalNumber, le_iInf_iff]
    intro Spos hSpos Γ hΓ
    exact minContingencySizeENat_le_card
      ((isContingency_iff_exists_supportTransversal hτ).mpr ⟨Spos, hSpos, hΓ⟩)
  · simp only [minContingencySizeENat, le_iInf_iff]
    intro Γ hΓ
    obtain ⟨Spos, hSpos, hT⟩ := (isContingency_iff_exists_supportTransversal hτ).mp hΓ
    exact iInf₂_le_of_le Spos hSpos (transversalNumber_le_card hT)

/-- **Proposition `prop:responsibility`** (`main.tex:401-416`):
for every `τ ∈ D^n`, responsibility is determined by the support hypergraph via `S⁺_τ` and `S⁻_τ`,
with `C_{P, D, A}(τ)` equal to the double minimum over `S⁺ ∈ S⁺_τ` and transversals of `S⁻_τ` inside
`D^n \ S⁺`. -/
theorem prop_responsibility [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const)
    {τ : EdbAtom Sig Const} (hτ : τ ∈ I.endog) :
    responsibility P I τ = hypergraphResponsibility I.endog (minimalSupports P I) τ ∧
      minContingencySizeENat P I τ =
        hypergraphMinContingency I.endog (minimalSupports P I) τ := by
  have hC := minContingencySizeENat_eq_hypergraphMinContingency (P := P) (I := I) hτ
  refine ⟨?_, hC⟩
  classical
  have hAct : IsActualCause P I τ ↔ ((minimalSupports P I).filter (τ ∈ ·)).Nonempty := by
    rw [isActualCause_iff_exists_mem_minimalSupports hτ]
    simp only [Finset.Nonempty, Finset.mem_filter]
  simp only [responsibility, hypergraphResponsibility, minContingencySize, hAct, hC]

end CausalityAndRobustness

end Papers.arxiv_2607_16443
