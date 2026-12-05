module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Rosella, Yale Weiss, "Post
   Completeness in Conditional Logic", arXiv:2607.21320, https://arxiv.org/abs/2607.21320v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Zorn

/-!
# Post Completeness in `ω`-Multimodal Logic

This module formalizes Appendix A.2
of Giuliano Rosella and Yale Weiss, *Post Completeness in Conditional Logic*
(`arXiv:2607.21320v1`), on top of the canonical multimodal syntax and Kripke semantics in
`PaperLib.Logic.NeighborhoodModal.Syntax` and `PaperLib.Logic.NeighborhoodModal.Semantics`.
We prove that the smallest normal `ω`-multimodal logic `K^ω` has `2 ^ ℵ₀` normal Post complete
extensions, and hence `NExt(K^ω)` has `2 ^ ℵ₀` coatoms.

## Source correspondence

* `\label{Subsection:Post completeness in multimodal logic}`, `\label{Rule:RE}`: `FmOmega`,
  `ClosedMultiMP`, `ClosedMultiUS`,
  `IsMultiLogic`, `IsMultiConsistent`, `IsMultiPostComplete`, `exists_multiPostComplete_extension`,
  `multiAxiomNEC`, `multiAxiomDIST`, `ClosedMultiRE`, `IsNormalMultiLogic`, `normalMultiClosure`,
  `logicKOmega`, `isNormalMultiLogic_iff_isNormalLogic`, `normalMultiClosure_eq`,
  `logicKOmega_eq_logicK`, `NExtOmega`, `NExtOmega.isCoatom_iff`.
* `\label{Definition:MultiKripkeFrame}`, `\label{Definition:MultiKripkeModel}`:
  `MultiModal.KripkeFrame`, `SetRel.succ`, `MultiModal.Formula.KripkeSatisfies`,
  `MultiModal.Formula.kripkeTruthSet`, `MultiModal.KripkeFrame.logic`,
  `kripkeSatisfies_box_iff_succ_subset`, `isNormalMultiLogic_frameLogic`,
  `isMultiConsistent_frameLogic`.
* `\label{Definition:MuliRecursiveFrames}`: `multiGamma`, `multiRecFrame`,
  `multiRecFrame_succ_of_mem_diff`, `multiRecFrame_succ_of_not_mem_diff`,
  `multiRecFrame_succ_eq_ite`.
* `\label{Lemma}`: `multiRecFrame_logic_normal_and_consistent`, `multiRecFrame_subset_logic`,
  `multiRecFrame_neg_compl_subset_logic`, `multiRecFrame_box_congr_mem_logic`,
  `multiRecFrame_spec`.
* `\label{Theorem:MultiNormalExtensions}`: `card_normal_postComplete_extensions_logicKOmega`,
  `card_normal_postComplete_extensions_logicK`, `card_coatoms_nExtOmega_logicKOmega`.

## Formalization Notes

None. All declarations in this module depend only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_21320

universe u

open Function Order Set

/-! ### Countability and cardinality of `Fm^ω` -/

/-- Formulas `Fm^ω` of the `ω`-multimodal language over `ℕ`-indexed modalities and variables. -/
abbrev FmOmega : Type := MultiModal.Formula ℕ ℕ

private def encodeFmOmega : FmOmega → ℕ
  | .bot => Nat.pair 0 0
  | .var p => Nat.pair 1 p
  | .neg φ => Nat.pair 2 (encodeFmOmega φ)
  | .and φ ψ => Nat.pair 3 (Nat.pair (encodeFmOmega φ) (encodeFmOmega ψ))
  | .box i φ => Nat.pair 4 (Nat.pair i (encodeFmOmega φ))

private theorem encodeFmOmega_injective : Injective encodeFmOmega := by
  intro φ
  induction φ with
  | bot =>
      rintro (_ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩) h <;> first | rfl | cases (Nat.pair_eq_pair.mp h).1
  | var p =>
      rintro (_ | q | _ | ⟨_, _⟩ | ⟨_, _⟩) h <;>
        first | exact congrArg _ (Nat.pair_eq_pair.mp h).2 | cases (Nat.pair_eq_pair.mp h).1
  | neg φ ih =>
      rintro (_ | _ | ψ | ⟨_, _⟩ | ⟨_, _⟩) h <;>
        first | exact congrArg _ (ih (Nat.pair_eq_pair.mp h).2) | cases (Nat.pair_eq_pair.mp h).1
  | and φ₁ φ₂ ih₁ ih₂ =>
      rintro (_ | _ | _ | ⟨ψ₁, ψ₂⟩ | ⟨_, _⟩) h <;> first
        | (obtain ⟨_, hp⟩ := Nat.pair_eq_pair.mp h
           exact congrArg₂ _ (ih₁ (Nat.pair_eq_pair.mp hp).1) (ih₂ (Nat.pair_eq_pair.mp hp).2))
        | cases (Nat.pair_eq_pair.mp h).1
  | box i φ ih =>
      rintro (_ | _ | _ | ⟨_, _⟩ | ⟨j, ψ⟩) h <;> first
        | (obtain ⟨_, hp⟩ := Nat.pair_eq_pair.mp h
           exact congrArg₂ _ (Nat.pair_eq_pair.mp hp).1 (ih (Nat.pair_eq_pair.mp hp).2))
        | cases (Nat.pair_eq_pair.mp h).1

/-- Scoped `Countable` instance on `Fm^ω`. -/
scoped instance instCountableFmOmega : Countable FmOmega := encodeFmOmega_injective.countable

/-- The type `Fm^ω` of `ω`-multimodal formulas is countable. -/
theorem countable_fmOmega : Countable FmOmega := instCountableFmOmega

/-- Scoped `Infinite` instance on `Fm^ω`. -/
scoped instance instInfiniteFmOmega : Infinite FmOmega :=
  Infinite.of_injective MultiModal.Formula.var (fun _ _ h => by injection h)

/-- The type `Fm^ω` of `ω`-multimodal formulas is infinite. -/
theorem infinite_fmOmega : Infinite FmOmega := instInfiniteFmOmega

/-- The set of `ω`-multimodal formulas `Fm^ω` has cardinality `ℵ₀`. -/
theorem cardinal_mk_fmOmega : Cardinal.mk FmOmega = Cardinal.aleph0 := by
  refine le_antisymm ?_ ?_ <;> rw [← Cardinal.mk_nat]
  · exact Cardinal.mk_le_of_injective encodeFmOmega_injective
  · exact Cardinal.mk_le_of_injective (f := MultiModal.Formula.var) (fun _ _ h => by injection h)

/-- The powerset `Set Fm^ω` of `ω`-multimodal formulas has cardinality `2 ^ ℵ₀`. -/
theorem cardinal_mk_set_fmOmega : Cardinal.mk (Set FmOmega) = 2 ^ Cardinal.aleph0 := by
  rw [Cardinal.mk_set, cardinal_mk_fmOmega]

/-! ### `ω`-Multimodal logics, Post completeness, and Lindenbaum's lemma -/

/-- Closure of a set of `ω`-multimodal formulas under modus ponens. -/
def ClosedMultiMP (L : Set FmOmega) : Prop := ∀ {φ ψ : FmOmega}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L
@[simp] theorem closedMultiMP_iff (L : Set FmOmega) :
    ClosedMultiMP L ↔ ∀ {φ ψ : FmOmega}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L := by rfl

/-- Closure of a set of `ω`-multimodal formulas under simultaneous uniform substitution. -/
def ClosedMultiUS (L : Set FmOmega) : Prop :=
  ∀ {φ : FmOmega} (σ : ℕ → FmOmega), φ ∈ L → φ.subst σ ∈ L
@[simp] theorem closedMultiUS_iff (L : Set FmOmega) :
    ClosedMultiUS L ↔ ∀ {φ : FmOmega} (σ : ℕ → FmOmega), φ ∈ L → φ.subst σ ∈ L := by rfl

/-- An `ω`-multimodal logic is a set of formulas containing all classical propositional tautologies
and closed under modus ponens and uniform substitution. -/
def IsMultiLogic (L : Set FmOmega) : Prop :=
  (∀ φ : FmOmega, φ.IsPropositionalTautology → φ ∈ L) ∧ ClosedMultiMP L ∧ ClosedMultiUS L
@[simp] theorem isMultiLogic_iff (L : Set FmOmega) :
    IsMultiLogic L ↔ (∀ φ : FmOmega, φ.IsPropositionalTautology → φ ∈ L) ∧
      ClosedMultiMP L ∧ ClosedMultiUS L := by rfl

/-- Consistency of an `ω`-multimodal logic (`⊥ ∉ L`). -/
def IsMultiConsistent (L : Set FmOmega) : Prop := MultiModal.Formula.bot ∉ L
@[simp] theorem isMultiConsistent_iff (L : Set FmOmega) :
    IsMultiConsistent L ↔ MultiModal.Formula.bot ∉ L := by rfl

/-- An `ω`-multimodal logic equals `Set.univ` if and only if it is inconsistent. -/
theorem eq_univ_iff_not_isMultiConsistent {L : Set FmOmega} (hL : IsMultiLogic L) :
    L = Set.univ ↔ ¬ IsMultiConsistent L := by
  rw [isMultiConsistent_iff, Classical.not_not]
  exact ⟨fun h => h ▸ mem_univ _,
    fun hbot => eq_univ_of_forall fun φ => hL.2.1 hbot (hL.1 _ fun v => by simp)⟩

/-- An `ω`-multimodal logic is consistent if and only if it is a proper subset of `Fm^ω`. -/
theorem isMultiConsistent_iff_ssubset_univ {L : Set FmOmega} (hL : IsMultiLogic L) :
    IsMultiConsistent L ↔ L ⊂ Set.univ := by
  rw [ssubset_iff_subset_ne, and_iff_right (subset_univ L), Ne,
    eq_univ_iff_not_isMultiConsistent hL, Classical.not_not]

/-- An `ω`-multimodal logic containing both `φ` and `¬φ` is inconsistent. -/
theorem not_isMultiConsistent_of_mem_of_neg_mem {L : Set FmOmega} (hL : IsMultiLogic L)
    {φ : FmOmega} (hφ : φ ∈ L) (hneg : φ.neg ∈ L) : ¬ IsMultiConsistent L := by
  rw [isMultiConsistent_iff, Classical.not_not]
  exact hL.2.1 hneg (hL.2.1 hφ (hL.1 _ fun v => by simp))

/-- An `ω`-multimodal logic `L` is Post complete if it is consistent and every proper `ω`-multimodal
logic extending `L` coincides with `L`. -/
def IsMultiPostComplete (L : Set FmOmega) : Prop :=
  IsMultiLogic L ∧ IsMultiConsistent L ∧
    ∀ K : Set FmOmega, IsMultiLogic K → L ⊆ K → K ⊂ Set.univ → K = L
@[simp] theorem isMultiPostComplete_iff (L : Set FmOmega) :
    IsMultiPostComplete L ↔ IsMultiLogic L ∧ IsMultiConsistent L ∧
      ∀ K : Set FmOmega, IsMultiLogic K → L ⊆ K → K ⊂ Set.univ → K = L := by rfl

/-- Characterization of Post completeness via absence of consistent proper `ω`-multimodal
extensions. -/
theorem isMultiPostComplete_iff_no_consistent_ssuperset (L : Set FmOmega) :
    IsMultiPostComplete L ↔ IsMultiLogic L ∧ IsMultiConsistent L ∧
      ∀ K : Set FmOmega, IsMultiLogic K → L ⊂ K → ¬ IsMultiConsistent K := by
  rw [isMultiPostComplete_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h K hK hLK hCons =>
    hLK.ne (h K hK hLK.subset ((isMultiConsistent_iff_ssubset_univ hK).mp hCons)).symm,
    fun h K hK hLK hKU => Classical.byContradiction fun hne =>
      h K hK (ssubset_of_subset_of_ne hLK (Ne.symm hne))
        ((isMultiConsistent_iff_ssubset_univ hK).mpr hKU)⟩

/-- Lindenbaum's lemma for `ω`-multimodal logics: every consistent `ω`-multimodal logic extends to
a Post complete `ω`-multimodal logic. -/
theorem exists_multiPostComplete_extension {L : Set FmOmega}
    (hL : IsMultiLogic L) (hCons : IsMultiConsistent L) :
    ∃ K : Set FmOmega, L ⊆ K ∧ IsMultiPostComplete K := by
  let S : Set (Set FmOmega) := {K : Set FmOmega | IsMultiLogic K ∧ IsMultiConsistent K ∧ L ⊆ K}
  have hS_chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain ⟨K₀, hK₀⟩
    refine ⟨⋃₀ c, ⟨⟨fun φ hφ => mem_sUnion_of_mem ((hcS hK₀).1.1 φ hφ) hK₀, ?_,
        fun σ ⟨K₁, hK₁, hφ₁⟩ => mem_sUnion_of_mem ((hcS hK₁).1.2.2 σ hφ₁) hK₁⟩,
      fun ⟨K₁, hK₁, hbot⟩ => (hcS hK₁).2.1 hbot,
      Subset.trans (hcS hK₀).2.2 (subset_sUnion_of_mem hK₀)⟩, fun _ => subset_sUnion_of_mem⟩
    intro φ ψ ⟨K₁, hK₁, hφ₁⟩ ⟨K₂, hK₂, himp₂⟩
    rcases hchain.total hK₁ hK₂ with h12 | h21
    · exact mem_sUnion_of_mem ((hcS hK₂).1.2.1 (h12 hφ₁) himp₂) hK₂
    · exact mem_sUnion_of_mem ((hcS hK₁).1.2.1 hφ₁ (h21 himp₂)) hK₁
  obtain ⟨K, hLK, hKS, hKmax⟩ := zorn_subset_nonempty S hS_chain L ⟨hL, hCons, Subset.rfl⟩
  refine ⟨K, hLK, hKS.1, hKS.2.1, fun M hM hKM hMU => ?_⟩
  exact Subset.antisymm
    (hKmax ⟨hM, (isMultiConsistent_iff_ssubset_univ hM).mpr hMU, Subset.trans hLK hKM⟩ hKM) hKM

/-! ### Normal `ω`-multimodal logics and equivalence with `MultiModal.IsNormalLogic` -/

/-- The `i`-th necessitation axiom `□_i ⊤` (`NEC`). -/
def multiAxiomNEC (i : ℕ) : FmOmega := .box i .top
theorem multiAxiomNEC_def (i : ℕ) : multiAxiomNEC i = .box i .top := by rfl

/-- The `i`-th distribution axiom `□_i (φ ∧ ψ) ↔ (□_i φ ∧ □_i ψ)` (`DIST`). -/
def multiAxiomDIST (i : ℕ) (φ ψ : FmOmega) : FmOmega :=
  (MultiModal.Formula.box i (.and φ ψ)).iff (.and (.box i φ) (.box i ψ))
theorem multiAxiomDIST_def (i : ℕ) (φ ψ : FmOmega) : multiAxiomDIST i φ ψ =
    (MultiModal.Formula.box i (.and φ ψ)).iff (.and (.box i φ) (.box i ψ)) := by rfl

/-- Closure under replacement of equivalents `RE` (`φ ↔ ψ ⊢ □_i φ ↔ □_i ψ`) for every `i : ℕ`. -/
def ClosedMultiRE (L : Set FmOmega) : Prop :=
  ∀ (i : ℕ) {φ ψ : FmOmega}, φ.iff ψ ∈ L → (MultiModal.Formula.box i φ).iff (.box i ψ) ∈ L
@[simp] theorem closedMultiRE_iff (L : Set FmOmega) : ClosedMultiRE L ↔
    ∀ (i : ℕ) {φ ψ : FmOmega}, φ.iff ψ ∈ L →
      (MultiModal.Formula.box i φ).iff (.box i ψ) ∈ L := by rfl

/-- An `ω`-multimodal logic is normal if it contains `NEC` and `DIST` and is closed under `RE` for
every modality index `i : ℕ`. -/
def IsNormalMultiLogic (L : Set FmOmega) : Prop :=
  IsMultiLogic L ∧ (∀ i : ℕ, multiAxiomNEC i ∈ L) ∧
    (∀ (i : ℕ) (φ ψ : FmOmega), multiAxiomDIST i φ ψ ∈ L) ∧ ClosedMultiRE L
@[simp] theorem isNormalMultiLogic_iff (L : Set FmOmega) : IsNormalMultiLogic L ↔
    IsMultiLogic L ∧ (∀ i : ℕ, multiAxiomNEC i ∈ L) ∧
      (∀ (i : ℕ) (φ ψ : FmOmega), multiAxiomDIST i φ ψ ∈ L) ∧ ClosedMultiRE L := by rfl

/-- Equivalence between the `NEC` + `DIST` + `RE` axiomatization `IsNormalMultiLogic` and the
canonical `K` + necessitation axiomatization `MultiModal.IsNormalLogic`. -/
theorem isNormalMultiLogic_iff_isNormalLogic {L : Set FmOmega} :
    IsNormalMultiLogic L ↔ MultiModal.IsNormalLogic L := by
  constructor
  · rintro ⟨⟨htaut, hmp, hus⟩, hnec_ax, hdist, hre⟩
    refine ⟨htaut, ?_, hmp, ?_, fun hφ σ => hus σ hφ⟩
    · intro i φ ψ
      have heqv : ((φ.and (φ.imp ψ)).iff (φ.and ψ)) ∈ L := htaut _ fun v => by
        simp only [MultiModal.Formula.propEval_iff, MultiModal.Formula.propEval_and,
          MultiModal.Formula.propEval_imp]
        exact ⟨fun ⟨ha, hab⟩ => ⟨ha, hab ha⟩, fun ⟨ha, hb⟩ => ⟨ha, fun _ => hb⟩⟩
      have hd1 := hdist i φ (φ.imp ψ)
      have hd2 := hdist i φ ψ
      rw [multiAxiomDIST_def] at hd1 hd2
      have hcomb : ((((MultiModal.Formula.box i (φ.and (φ.imp ψ))).iff
          (.box i (φ.and ψ))).imp (((MultiModal.Formula.box i (φ.and (φ.imp ψ))).iff
            ((MultiModal.Formula.box i φ).and (.box i (φ.imp ψ)))).imp
          (((MultiModal.Formula.box i (φ.and ψ)).iff
            ((MultiModal.Formula.box i φ).and (.box i ψ))).imp
            (MultiModal.Formula.axiomK i φ ψ))))) ∈ L := htaut _ fun v => by
        rw [MultiModal.Formula.axiomK_def]
        simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_iff,
          MultiModal.Formula.propEval_and]
        exact fun hAB hACD hBCE hD hC => (hBCE.mp (hAB.mp (hACD.mpr ⟨hC, hD⟩))).2
      exact hmp hd2 (hmp hd1 (hmp (hre i heqv) hcomb))
    · intro i φ hφ
      have hiff_top : φ.iff .top ∈ L := hmp hφ (htaut _ fun v => by simp)
      have hbox_iff : (MultiModal.Formula.box i φ).iff (.box i .top) ∈ L := hre i hiff_top
      have htop_box : MultiModal.Formula.box i .top ∈ L := by
        simpa [multiAxiomNEC_def] using hnec_ax i
      exact hmp htop_box (hmp hbox_iff (htaut _ fun v => by
        simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_iff]
        exact fun h ht => h.mpr ht))
  · intro hL
    exact ⟨⟨hL.taut, hL.mp, fun σ hφ => hL.subst_closed hφ σ⟩,
      fun i => by rw [multiAxiomNEC_def]; exact hL.nec i (hL.taut _ fun v => by simp),
      fun i φ ψ => by rw [multiAxiomDIST_def]; exact hL.mem_box_and_iff i φ ψ,
      fun i _ _ hiff => hL.mem_iff_intro
        (hL.mem_box_mono i (hL.mem_iff_left hiff))
        (hL.mem_box_mono i (hL.mem_iff_right hiff))⟩

private theorem isNormalMultiLogic_univ : IsNormalMultiLogic Set.univ := by
  simp [IsNormalMultiLogic, IsMultiLogic, ClosedMultiMP, ClosedMultiUS, ClosedMultiRE]

private theorem isNormalMultiLogic_biInter {ι : Type*} {s : Set ι} {f : ι → Set FmOmega}
    (hf : ∀ i ∈ s, IsNormalMultiLogic (f i)) : IsNormalMultiLogic (⋂ i ∈ s, f i) :=
  ⟨⟨fun φ hφ => mem_biInter fun i hi => (hf i hi).1.1 φ hφ,
    fun hφ himp => mem_biInter fun i hi =>
      (hf i hi).1.2.1 (mem_iInter₂.mp hφ i hi) (mem_iInter₂.mp himp i hi),
    fun σ hφ => mem_biInter fun i hi => (hf i hi).1.2.2 σ (mem_iInter₂.mp hφ i hi)⟩,
    fun k => mem_biInter fun i hi => (hf i hi).2.1 k,
    fun k φ ψ => mem_biInter fun i hi => (hf i hi).2.2.1 k φ ψ,
    fun k _ _ hiff => mem_biInter fun i hi => (hf i hi).2.2.2 k (mem_iInter₂.mp hiff i hi)⟩

private theorem isNormalMultiLogic_inter {L₁ L₂ : Set FmOmega}
    (h₁ : IsNormalMultiLogic L₁) (h₂ : IsNormalMultiLogic L₂) : IsNormalMultiLogic (L₁ ∩ L₂) :=
  ⟨⟨fun φ hφ => ⟨h₁.1.1 φ hφ, h₂.1.1 φ hφ⟩,
    fun hφ himp => ⟨h₁.1.2.1 hφ.1 himp.1, h₂.1.2.1 hφ.2 himp.2⟩,
    fun σ hφ => ⟨h₁.1.2.2 σ hφ.1, h₂.1.2.2 σ hφ.2⟩⟩,
    fun i => ⟨h₁.2.1 i, h₂.2.1 i⟩, fun i φ ψ => ⟨h₁.2.2.1 i φ ψ, h₂.2.2.1 i φ ψ⟩,
    fun i _ _ hiff => ⟨h₁.2.2.2 i hiff.1, h₂.2.2.2 i hiff.2⟩⟩

/-- The smallest normal `ω`-multimodal logic containing a given set of formulas `S`. -/
def normalMultiClosure (S : Set FmOmega) : Set FmOmega :=
  ⋂₀ {L : Set FmOmega | IsNormalMultiLogic L ∧ S ⊆ L}
theorem normalMultiClosure_def (S : Set FmOmega) :
    normalMultiClosure S = ⋂₀ {L : Set FmOmega | IsNormalMultiLogic L ∧ S ⊆ L} := by rfl

/-- `normalMultiClosure` coincides with `MultiModal.normalLogicClosure`. -/
theorem normalMultiClosure_eq (S : Set FmOmega) :
    normalMultiClosure S = MultiModal.normalLogicClosure S := by
  rw [normalMultiClosure_def, MultiModal.normalLogicClosure_eq_sInter]
  exact congrArg sInter
    (Set.ext fun _ => and_congr_left fun _ => isNormalMultiLogic_iff_isNormalLogic)

/-- Inclusion, minimality, normality, and idempotence of `normalMultiClosure`. -/
theorem subset_normalMultiClosure (S : Set FmOmega) : S ⊆ normalMultiClosure S :=
  fun _ hφ _ hL => hL.2 hφ
theorem normalMultiClosure_minimal {S L : Set FmOmega}
    (hL : IsNormalMultiLogic L) (hSL : S ⊆ L) : normalMultiClosure S ⊆ L :=
  fun _ hφ => hφ L ⟨hL, hSL⟩
theorem isNormalMultiLogic_normalMultiClosure (S : Set FmOmega) :
    IsNormalMultiLogic (normalMultiClosure S) :=
  (normalMultiClosure_eq S).symm ▸
    isNormalMultiLogic_iff_isNormalLogic.mpr (MultiModal.isNormalLogic_normalLogicClosure S)
theorem normalMultiClosure_eq_self {L : Set FmOmega} (hL : IsNormalMultiLogic L) :
    normalMultiClosure L = L :=
  Subset.antisymm (normalMultiClosure_minimal hL Subset.rfl) (subset_normalMultiClosure L)

/-- The smallest normal `ω`-multimodal logic `K^ω`. -/
def logicKOmega : Set FmOmega := normalMultiClosure ∅
theorem logicKOmega_def : logicKOmega = normalMultiClosure ∅ := by rfl

/-- `logicKOmega` coincides with `MultiModal.logicK` over `ℕ`-indexed modalities and variables. -/
theorem logicKOmega_eq_logicK : logicKOmega = (MultiModal.logicK : Set FmOmega) := by
  rw [logicKOmega_def, MultiModal.logicK_def, normalMultiClosure_eq]

/-- Normality and minimality of `K^ω`. -/
theorem isNormalMultiLogic_logicKOmega : IsNormalMultiLogic logicKOmega :=
  isNormalMultiLogic_normalMultiClosure ∅
theorem logicKOmega_subset {L : Set FmOmega} (hL : IsNormalMultiLogic L) : logicKOmega ⊆ L :=
  normalMultiClosure_minimal hL (empty_subset L)

private theorem exists_maximal_normalMultiLogic {L : Set FmOmega}
    (hL : IsNormalMultiLogic L) (hCons : IsMultiConsistent L) :
    ∃ K : Set FmOmega, L ⊆ K ∧ IsNormalMultiLogic K ∧ IsMultiConsistent K ∧
      ∀ M : Set FmOmega, IsNormalMultiLogic M → K ⊂ M → ¬ IsMultiConsistent M := by
  let S : Set (Set FmOmega) := {K | IsNormalMultiLogic K ∧ IsMultiConsistent K ∧ L ⊆ K}
  have hS_chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain ⟨K₀, hK₀⟩
    refine ⟨⋃₀ c, ⟨⟨⟨fun φ hφ => mem_sUnion_of_mem ((hcS hK₀).1.1.1 φ hφ) hK₀, ?_,
        fun σ ⟨K₁, hK₁, hφ₁⟩ => mem_sUnion_of_mem ((hcS hK₁).1.1.2.2 σ hφ₁) hK₁⟩,
      fun i => mem_sUnion_of_mem ((hcS hK₀).1.2.1 i) hK₀,
      fun i φ ψ => mem_sUnion_of_mem ((hcS hK₀).1.2.2.1 i φ ψ) hK₀,
      fun i _ _ ⟨K₁, hK₁, hiff⟩ => mem_sUnion_of_mem ((hcS hK₁).1.2.2.2 i hiff) hK₁⟩,
      fun ⟨K₁, hK₁, hbot⟩ => (hcS hK₁).2.1 hbot,
      Subset.trans (hcS hK₀).2.2 (subset_sUnion_of_mem hK₀)⟩, fun _ => subset_sUnion_of_mem⟩
    intro φ ψ ⟨K₁, hK₁, hφ₁⟩ ⟨K₂, hK₂, himp₂⟩
    rcases hchain.total hK₁ hK₂ with h12 | h21
    · exact mem_sUnion_of_mem ((hcS hK₂).1.1.2.1 (h12 hφ₁) himp₂) hK₂
    · exact mem_sUnion_of_mem ((hcS hK₁).1.1.2.1 hφ₁ (h21 himp₂)) hK₁
  obtain ⟨K, hLK, hKS, hKmax⟩ := zorn_subset_nonempty S hS_chain L ⟨hL, hCons, Subset.rfl⟩
  exact ⟨K, hLK, hKS.1, hKS.2.1, fun M hM hKM hMCons =>
    hKM.not_ge (hKmax ⟨hM, hMCons, Subset.trans hLK hKM.subset⟩ hKM.subset)⟩

/-! ### The lattice `NExt(L)` of normal `ω`-multimodal extensions -/

/-- The lattice `NExt(L)` of normal `ω`-multimodal extensions of `L`, ordered by set inclusion. -/
@[expose]
def NExtOmega (L : Set FmOmega) : Type := {K : Set FmOmega // IsNormalMultiLogic K ∧ L ⊆ K}
theorem nExtOmega_def (L : Set FmOmega) :
    NExtOmega L = {K : Set FmOmega // IsNormalMultiLogic K ∧ L ⊆ K} := by rfl

/-- Underlying formula set of an element of `NExt(L)`. -/
def NExtOmega.carrier {L : Set FmOmega} (K : NExtOmega L) : Set FmOmega := K.1
theorem NExtOmega.isNormal {L : Set FmOmega} (K : NExtOmega L) :
    IsNormalMultiLogic K.carrier := K.2.1
theorem NExtOmega.subset_carrier {L : Set FmOmega} (K : NExtOmega L) : L ⊆ K.carrier := K.2.2

/-- Constructs an element of `NExt(L)` from a normal `ω`-multimodal logic containing `L`. -/
def NExtOmega.ofSet {L : Set FmOmega} (K : Set FmOmega)
    (hK : IsNormalMultiLogic K) (hLK : L ⊆ K) : NExtOmega L := ⟨K, hK, hLK⟩
@[simp] theorem NExtOmega.carrier_ofSet {L : Set FmOmega} (K : Set FmOmega)
    (hK : IsNormalMultiLogic K) (hLK : L ⊆ K) : (NExtOmega.ofSet K hK hLK).carrier = K := by rfl
@[ext] theorem NExtOmega.ext {L : Set FmOmega} {K₁ K₂ : NExtOmega L}
    (h : K₁.carrier = K₂.carrier) : K₁ = K₂ := Subtype.ext h

/-- Complete lattice structure on `NExt(L)` ordered by set inclusion. -/
instance instCompleteLatticeNExtOmega (L : Set FmOmega) : CompleteLattice (NExtOmega L) :=
  { Subtype.partialOrder _ with
    sup K₁ K₂ := ⟨normalMultiClosure (K₁.1 ∪ K₂.1), isNormalMultiLogic_normalMultiClosure _,
      Subset.trans K₁.2.2 (Subset.trans subset_union_left (subset_normalMultiClosure _))⟩
    le_sup_left _ _ := Subset.trans subset_union_left (subset_normalMultiClosure _)
    le_sup_right _ _ := Subset.trans subset_union_right (subset_normalMultiClosure _)
    sup_le _ _ M h₁ h₂ := normalMultiClosure_minimal M.2.1 (union_subset h₁ h₂)
    inf K₁ K₂ := ⟨K₁.1 ∩ K₂.1, by exact isNormalMultiLogic_inter K₁.2.1 K₂.2.1,
      subset_inter K₁.2.2 K₂.2.2⟩
    inf_le_left _ _ := inter_subset_left
    inf_le_right _ _ := inter_subset_right
    le_inf _ _ _ h₁ h₂ := subset_inter h₁ h₂
    sSup S := ⟨normalMultiClosure (L ∪ ⋃ K ∈ S, K.1), isNormalMultiLogic_normalMultiClosure _,
      Subset.trans subset_union_left (subset_normalMultiClosure _)⟩
    isLUB_sSup _ := ⟨fun _ hK => Subset.trans
        (Subset.trans (subset_biUnion_of_mem hK) subset_union_right)
        (subset_normalMultiClosure _),
      fun M hM => normalMultiClosure_minimal M.2.1
        (union_subset M.2.2 (iUnion₂_subset fun _ hK => hM hK))⟩
    sInf S := ⟨⋂ K ∈ S, K.1, by exact isNormalMultiLogic_biInter (fun K _ => K.2.1),
      fun _ hφ => mem_biInter fun K _ => K.2.2 hφ⟩
    isGLB_sInf _ := ⟨fun _ hK => biInter_subset_of_mem hK,
      fun _ hM _ hφ => mem_biInter fun _ hK => hM hK hφ⟩
    top := ⟨Set.univ, by exact isNormalMultiLogic_univ, subset_univ L⟩
    le_top K := subset_univ K.1
    bot := ⟨normalMultiClosure L, isNormalMultiLogic_normalMultiClosure L,
      subset_normalMultiClosure L⟩
    bot_le K := normalMultiClosure_minimal K.2.1 K.2.2 }

@[simp] theorem NExtOmega.le_iff_subset {L : Set FmOmega} {K₁ K₂ : NExtOmega L} :
    K₁ ≤ K₂ ↔ K₁.carrier ⊆ K₂.carrier := by rfl
@[simp] theorem NExtOmega.lt_iff_ssubset {L : Set FmOmega} {K₁ K₂ : NExtOmega L} :
    K₁ < K₂ ↔ K₁.carrier ⊂ K₂.carrier := by rfl
@[simp] theorem NExtOmega.carrier_top (L : Set FmOmega) :
    (⊤ : NExtOmega L).carrier = Set.univ := by rfl
@[simp] theorem NExtOmega.carrier_bot (L : Set FmOmega) :
    (⊥ : NExtOmega L).carrier = normalMultiClosure L := by rfl

/-- When `L` is a normal `ω`-multimodal logic, the bottom element of `NExt(L)` has carrier `L`. -/
theorem NExtOmega.carrier_bot_of_isNormal {L : Set FmOmega} (hL : IsNormalMultiLogic L) :
    (⊥ : NExtOmega L).carrier = L := by
  rw [NExtOmega.carrier_bot]; exact normalMultiClosure_eq_self hL

private theorem NExtOmega.eq_top_iff_not_isMultiConsistent {L : Set FmOmega} (K : NExtOmega L) :
    K = ⊤ ↔ ¬ IsMultiConsistent K.carrier :=
  ⟨fun h => (eq_univ_iff_not_isMultiConsistent K.isNormal.1).mp
      (by simpa [NExtOmega.carrier_top] using congrArg NExtOmega.carrier h),
    fun h => NExtOmega.ext (((eq_univ_iff_not_isMultiConsistent K.isNormal.1).mpr h).trans
      (NExtOmega.carrier_top L).symm)⟩

/-- Characterization of coatoms in `NExt(L)` as maximal consistent normal `ω`-multimodal logics
containing `L`. -/
theorem NExtOmega.isCoatom_iff {L : Set FmOmega} (K : NExtOmega L) :
    IsCoatom K ↔ IsMultiConsistent K.carrier ∧
      ∀ M : Set FmOmega, IsNormalMultiLogic M → K.carrier ⊂ M → ¬ IsMultiConsistent M := by
  constructor
  · rintro ⟨hne, hmax⟩
    have hCons : IsMultiConsistent K.carrier :=
      Classical.not_not.mp (mt K.eq_top_iff_not_isMultiConsistent.mpr hne)
    refine ⟨hCons, fun M hM hKM => ?_⟩
    let M' : NExtOmega L := NExtOmega.ofSet M hM (Subset.trans K.subset_carrier hKM.subset)
    exact M'.eq_top_iff_not_isMultiConsistent.mp (hmax M' (NExtOmega.lt_iff_ssubset.mpr hKM))
  · rintro ⟨hCons, hmax⟩
    exact ⟨fun htop => K.eq_top_iff_not_isMultiConsistent.mp htop hCons, fun M hKM =>
      M.eq_top_iff_not_isMultiConsistent.mpr
        (hmax M.carrier M.isNormal (NExtOmega.lt_iff_ssubset.mp hKM))⟩

/-- The lattice `NExt(L)` of normal `ω`-multimodal extensions is coatomic. -/
instance instIsCoatomicNExtOmega (L : Set FmOmega) : IsCoatomic (NExtOmega L) where
  eq_top_or_exists_le_coatom B := by
    by_cases htop : B = ⊤
    · exact Or.inl htop
    · right
      have hCons : IsMultiConsistent B.carrier :=
        Classical.not_not.mp (mt B.eq_top_iff_not_isMultiConsistent.mpr htop)
      obtain ⟨M, hBM, hMNorm, hMCons, hMMax⟩ := exists_maximal_normalMultiLogic B.isNormal hCons
      let A : NExtOmega L := NExtOmega.ofSet M hMNorm (Subset.trans B.subset_carrier hBM)
      exact ⟨A, (NExtOmega.isCoatom_iff A).mpr ⟨hMCons, hMMax⟩, NExtOmega.le_iff_subset.mpr hBM⟩

/-- Every normal Post complete extension of `L` defines a coatom in the lattice `NExt(L)`. -/
theorem isCoatom_nExtOmega_of_isMultiPostComplete {L K : Set FmOmega}
    (hNorm : IsNormalMultiLogic K) (hLK : L ⊆ K) (hPC : IsMultiPostComplete K) :
    IsCoatom (NExtOmega.ofSet K hNorm hLK) := by
  rw [NExtOmega.isCoatom_iff]
  exact ⟨hPC.2.1, fun M hM hKM =>
    ((isMultiPostComplete_iff_no_consistent_ssuperset K).mp hPC).2.2 M hM.1 hKM⟩

/-! ### Multimodal Kripke frames and relational successor characterization -/

/-- Relational successor characterization of `□_i φ` satisfaction in a multimodal Kripke model:
`⊨^M_w □_i φ` holds if and only if `R_i[w] ⊆ [φ]^M`. -/
theorem kripkeSatisfies_box_iff_succ_subset (F : MultiModal.KripkeFrame.{0, u} ℕ)
    (V : ℕ → Set F.World) (w : F.World) (i : ℕ) (φ : FmOmega) :
    (MultiModal.Formula.box i φ).KripkeSatisfies F.rel V w ↔
      (F.rel i).succ w ⊆ φ.kripkeTruthSet F.rel V := by
  simp [Set.subset_def, MultiModal.Formula.mem_kripkeTruthSet_iff]

/-- The logic `L(F)` of every multimodal Kripke frame `F` is a normal `ω`-multimodal logic. -/
theorem isNormalMultiLogic_frameLogic (F : MultiModal.KripkeFrame.{0, u} ℕ) :
    IsNormalMultiLogic (F.logic : Set FmOmega) :=
  isNormalMultiLogic_iff_isNormalLogic.mpr F.isNormalLogic_logic

/-- The logic `L(F)` of every multimodal Kripke frame `F` is consistent. -/
theorem isMultiConsistent_frameLogic (F : MultiModal.KripkeFrame.{0, u} ℕ) :
    IsMultiConsistent (F.logic : Set FmOmega) := by
  rw [isMultiConsistent_iff, MultiModal.KripkeFrame.mem_logic_iff,
    MultiModal.Formula.kripkeValidOnFrame_iff]
  obtain ⟨w₀⟩ := F.nonempty
  exact fun hbot => MultiModal.Formula.kripkeSatisfies_bot.mp (hbot (fun _ => ∅) w₀)

/-- The minimal normal `ω`-multimodal logic `K^ω` is consistent. -/
theorem isMultiConsistent_logicKOmega : IsMultiConsistent logicKOmega := by
  let F₀ : MultiModal.KripkeFrame.{0, 0} ℕ := { World := PUnit, rel := fun _ => ∅ }
  exact fun hbot => isMultiConsistent_frameLogic F₀
    (logicKOmega_subset (isNormalMultiLogic_frameLogic F₀) hbot)

/-! ### Recursive one-world frames and `2 ^ ℵ₀` normal Post complete extensions of `K^ω` -/

/-- The countable set `Γ = {□_i ⊥ | i < ω}` of indexed modal falsum formulas. -/
def multiGamma : Set FmOmega := {φ : FmOmega | ∃ i : ℕ, φ = .box i .bot}
theorem multiGamma_def : multiGamma = {φ : FmOmega | ∃ i : ℕ, φ = .box i .bot} := by rfl
@[simp] theorem mem_multiGamma_iff (φ : FmOmega) :
    φ ∈ multiGamma ↔ ∃ i : ℕ, φ = .box i .bot := by rfl

private theorem box_bot_mem_multiGamma (i : ℕ) : MultiModal.Formula.box i .bot ∈ multiGamma :=
  ⟨i, rfl⟩
private noncomputable def multiGammaEquivNat : ℕ ≃ multiGamma :=
  Equiv.ofBijective (fun i => ⟨.box i .bot, box_bot_mem_multiGamma i⟩)
    ⟨fun i j h => by
        have h' : (MultiModal.Formula.box i .bot : FmOmega) = .box j .bot := congrArg Subtype.val h
        injection h',
      fun ⟨φ, i, hφ⟩ => ⟨i, Subtype.ext hφ.symm⟩⟩

/-- Cardinalities of `Γ` and of its powerset `{Δ ⊆ Γ}`. -/
theorem cardinal_mk_multiGamma : Cardinal.mk multiGamma = Cardinal.aleph0 := by
  rw [← Cardinal.mk_congr multiGammaEquivNat, Cardinal.mk_nat]
theorem cardinal_mk_subsets_multiGamma :
    Cardinal.mk {Δ : Set FmOmega // Δ ⊆ multiGamma} = 2 ^ Cardinal.aleph0 := by
  rw [← cardinal_mk_multiGamma, ← Cardinal.mk_powerset]; rfl

/-- For `Δ ⊆ Γ`, the one-world multimodal Kripke frame `𝔉^Δ = ⟨{a}, {R_i}_{i < ω}⟩` on `PUnit`
where `R_i[a] = {a}` when `□_i ⊥ ∈ Γ \ Δ` and `R_i[a] = ∅` otherwise. -/
@[expose]
def multiRecFrame (Δ : Set FmOmega) : MultiModal.KripkeFrame.{0, 0} ℕ where
  World := PUnit
  rel i := {_p : PUnit × PUnit | MultiModal.Formula.box i .bot ∈ multiGamma \ Δ}

/-- When `□_i ⊥ ∈ Γ \ Δ`, the `R_i`-successor set in `𝔉^Δ` is `{PUnit.unit}`. -/
theorem multiRecFrame_succ_of_mem_diff {Δ : Set FmOmega} {i : ℕ}
    (hi : MultiModal.Formula.box i .bot ∈ multiGamma \ Δ) (w : (multiRecFrame Δ).World) :
    ((multiRecFrame Δ).rel i).succ w = {PUnit.unit} := by
  ext x
  exact ⟨fun _ => by cases x; rfl, fun _ => SetRel.mem_succ_iff.mpr hi⟩

/-- When `□_i ⊥ ∉ Γ \ Δ`, the `R_i`-successor set in `𝔉^Δ` is `∅`. -/
theorem multiRecFrame_succ_of_not_mem_diff {Δ : Set FmOmega} {i : ℕ}
    (hi : MultiModal.Formula.box i .bot ∉ multiGamma \ Δ) (w : (multiRecFrame Δ).World) :
    ((multiRecFrame Δ).rel i).succ w = ∅ := by
  ext x
  simp only [SetRel.mem_succ_iff, mem_empty_iff_false, iff_false]
  exact hi

/-- Explicit piecewise characterization of `R_i[w]` in `multiRecFrame Δ`. -/
theorem multiRecFrame_succ_eq_ite (Δ : Set FmOmega) (i : ℕ) (w : (multiRecFrame Δ).World)
    [Decidable (MultiModal.Formula.box i .bot ∈ multiGamma \ Δ)] :
    ((multiRecFrame Δ).rel i).succ w =
      if MultiModal.Formula.box i .bot ∈ multiGamma \ Δ then {PUnit.unit} else ∅ := by
  split_ifs with h
  · exact multiRecFrame_succ_of_mem_diff h w
  · exact multiRecFrame_succ_of_not_mem_diff h w

/-- The frame logic `L(𝔉^Δ)` is a consistent normal `ω`-multimodal logic. -/
theorem multiRecFrame_logic_normal_and_consistent (Δ : Set FmOmega) :
    IsNormalMultiLogic ((multiRecFrame Δ).logic : Set FmOmega) ∧
      IsMultiConsistent ((multiRecFrame Δ).logic : Set FmOmega) :=
  ⟨isNormalMultiLogic_frameLogic (multiRecFrame Δ),
    isMultiConsistent_frameLogic (multiRecFrame Δ)⟩

/-- Whenever `Δ ⊆ Γ`, `L(𝔉^Δ)` contains `Δ`. -/
theorem multiRecFrame_subset_logic {Δ : Set FmOmega} (hΔ : Δ ⊆ multiGamma) :
    Δ ⊆ ((multiRecFrame Δ).logic : Set FmOmega) := by
  intro φ hφ V w
  obtain ⟨i, rfl⟩ := hΔ hφ
  rw [kripkeSatisfies_box_iff_succ_subset (multiRecFrame Δ),
    multiRecFrame_succ_of_not_mem_diff (fun h => h.2 hφ) w]
  exact empty_subset _

/-- `L(𝔉^Δ)` contains `{¬□_k ⊥ | □_k ⊥ ∈ Γ \ Δ}`. -/
theorem multiRecFrame_neg_compl_subset_logic (Δ : Set FmOmega) :
    {φ : FmOmega | ∃ k : ℕ, MultiModal.Formula.box k .bot ∈ multiGamma \ Δ ∧
      φ = (MultiModal.Formula.box k .bot).neg} ⊆ ((multiRecFrame Δ).logic : Set FmOmega) := by
  rintro φ ⟨k, hk, rfl⟩ V w
  rw [MultiModal.Formula.kripkeSatisfies_neg,
    kripkeSatisfies_box_iff_succ_subset (multiRecFrame Δ),
    multiRecFrame_succ_of_mem_diff hk w, MultiModal.Formula.kripkeTruthSet_def]
  exact fun hsub => notMem_empty PUnit.unit (hsub (mem_singleton PUnit.unit))

/-- `L(𝔉^Δ)` contains `(φ ↔ ψ) → (□_i φ ↔ □_i ψ)` for every `i : ℕ`. -/
theorem multiRecFrame_box_congr_mem_logic (Δ : Set FmOmega) (i : ℕ) (φ ψ : FmOmega) :
    (φ.iff ψ).imp ((MultiModal.Formula.box i φ).iff (.box i ψ)) ∈
      ((multiRecFrame Δ).logic : Set FmOmega) := by
  intro V w
  rw [MultiModal.Formula.kripkeSatisfies_imp]
  intro hiff
  have hset : φ.kripkeTruthSet (multiRecFrame Δ).rel V =
      ψ.kripkeTruthSet (multiRecFrame Δ).rel V := by
    ext x
    have hx : x = w := by cases x; cases w; rfl
    subst hx
    rw [MultiModal.Formula.mem_kripkeTruthSet_iff, MultiModal.Formula.mem_kripkeTruthSet_iff]
    exact MultiModal.Formula.kripkeSatisfies_iff.mp hiff
  rw [MultiModal.Formula.kripkeSatisfies_iff,
    kripkeSatisfies_box_iff_succ_subset (multiRecFrame Δ),
    kripkeSatisfies_box_iff_succ_subset (multiRecFrame Δ), hset]

/-- Combined four-part characterization of the frame logic `L(𝔉^Δ)` for `Δ ⊆ Γ`. -/
theorem multiRecFrame_spec {Δ : Set FmOmega} (hΔ : Δ ⊆ multiGamma) :
    (IsNormalMultiLogic ((multiRecFrame Δ).logic : Set FmOmega) ∧
      IsMultiConsistent ((multiRecFrame Δ).logic : Set FmOmega)) ∧
    Δ ⊆ ((multiRecFrame Δ).logic : Set FmOmega) ∧
    {φ : FmOmega | ∃ k : ℕ, MultiModal.Formula.box k .bot ∈ multiGamma \ Δ ∧
      φ = (MultiModal.Formula.box k .bot).neg} ⊆ ((multiRecFrame Δ).logic : Set FmOmega) ∧
    ∀ (i : ℕ) (φ ψ : FmOmega),
      (φ.iff ψ).imp ((MultiModal.Formula.box i φ).iff (.box i ψ)) ∈
        ((multiRecFrame Δ).logic : Set FmOmega) :=
  ⟨multiRecFrame_logic_normal_and_consistent Δ, multiRecFrame_subset_logic hΔ,
    multiRecFrame_neg_compl_subset_logic Δ, multiRecFrame_box_congr_mem_logic Δ⟩

private theorem isNormalMultiLogic_of_multiRecFrame_logic_subset {Δ K : Set FmOmega}
    (hK : IsMultiLogic K) (hsub : ((multiRecFrame Δ).logic : Set FmOmega) ⊆ K) :
    IsNormalMultiLogic K := by
  have hF := isNormalMultiLogic_frameLogic (multiRecFrame Δ)
  refine ⟨hK, fun i => hsub (hF.2.1 i), fun i φ ψ => hsub (hF.2.2.1 i φ ψ), fun i _ _ hiff => ?_⟩
  exact hK.2.1 hiff (hsub (multiRecFrame_box_congr_mem_logic Δ i _ _))

private theorem not_consistent_of_not_subset_multiRecFrame {Δ₁ Δ₂ K : Set FmOmega}
    (hΔ₁ : Δ₁ ⊆ multiGamma) (hnot : ¬ Δ₁ ⊆ Δ₂) (hK : IsMultiLogic K)
    (h₁ : ((multiRecFrame Δ₁).logic : Set FmOmega) ⊆ K)
    (h₂ : ((multiRecFrame Δ₂).logic : Set FmOmega) ⊆ K) : ¬ IsMultiConsistent K := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := not_subset.mp hnot
  obtain ⟨k, rfl⟩ := hΔ₁ hφ₁
  exact not_isMultiConsistent_of_mem_of_neg_mem hK (h₁ (multiRecFrame_subset_logic hΔ₁ hφ₁))
    (h₂ (multiRecFrame_neg_compl_subset_logic Δ₂ ⟨k, ⟨box_bot_mem_multiGamma k, hφ₂⟩, rfl⟩))

private theorem not_isMultiConsistent_of_multiRecFrame_logic_subset_of_ne {Δ₁ Δ₂ K : Set FmOmega}
    (hΔ₁ : Δ₁ ⊆ multiGamma) (hΔ₂ : Δ₂ ⊆ multiGamma) (hne : Δ₁ ≠ Δ₂) (hK : IsMultiLogic K)
    (h₁ : ((multiRecFrame Δ₁).logic : Set FmOmega) ⊆ K)
    (h₂ : ((multiRecFrame Δ₂).logic : Set FmOmega) ⊆ K) : ¬ IsMultiConsistent K := by
  by_cases hsub : Δ₁ ⊆ Δ₂
  · exact not_consistent_of_not_subset_multiRecFrame hΔ₂
      (fun hsub₂ => hne (Subset.antisymm hsub hsub₂)) hK h₂ h₁
  · exact not_consistent_of_not_subset_multiRecFrame hΔ₁ hsub hK h₁ h₂

/-- The smallest normal `ω`-multimodal logic `K^ω` has `2 ^ ℵ₀` normal Post complete extensions. -/
theorem card_normal_postComplete_extensions_logicKOmega :
    Cardinal.mk {K : Set FmOmega //
      IsNormalMultiLogic K ∧ logicKOmega ⊆ K ∧ IsMultiPostComplete K} =
      2 ^ Cardinal.aleph0 := by
  apply le_antisymm
  · rw [← cardinal_mk_set_fmOmega]
    exact Cardinal.mk_subtype_le _
  · rw [← cardinal_mk_subsets_multiGamma]
    have hex : ∀ Δ : {Δ : Set FmOmega // Δ ⊆ multiGamma},
        ∃ K : Set FmOmega, ((multiRecFrame Δ.1).logic : Set FmOmega) ⊆ K ∧ IsMultiPostComplete K :=
      fun Δ => exists_multiPostComplete_extension
        (isNormalMultiLogic_frameLogic (multiRecFrame Δ.1)).1
        (isMultiConsistent_frameLogic (multiRecFrame Δ.1))
    let pick : {Δ : Set FmOmega // Δ ⊆ multiGamma} →
        {K : Set FmOmega // IsNormalMultiLogic K ∧ logicKOmega ⊆ K ∧ IsMultiPostComplete K} :=
      fun Δ =>
        let hK := Classical.choose_spec (hex Δ)
        have hNorm := isNormalMultiLogic_of_multiRecFrame_logic_subset hK.2.1 hK.1
        ⟨Classical.choose (hex Δ), hNorm, logicKOmega_subset hNorm, hK.2⟩
    refine Cardinal.mk_le_of_injective (f := pick) fun Δ₁ Δ₂ heq => ?_
    by_contra hne
    have hKeq : Classical.choose (hex Δ₁) = Classical.choose (hex Δ₂) := Subtype.ext_iff.mp heq
    have h₁ := Classical.choose_spec (hex Δ₁)
    have h₂ := Classical.choose_spec (hex Δ₂)
    exact not_isMultiConsistent_of_multiRecFrame_logic_subset_of_ne Δ₁.2 Δ₂.2
      (fun hval => hne (Subtype.ext hval)) h₁.2.1 h₁.1 (hKeq ▸ h₂.1) h₁.2.2.1

/-- Stated directly on `MultiModal.IsNormalLogic` and `MultiModal.logicK`, the minimal normal
`ω`-multimodal logic has `2 ^ ℵ₀` normal Post complete extensions. -/
theorem card_normal_postComplete_extensions_logicK :
    Cardinal.mk {K : Set FmOmega //
      MultiModal.IsNormalLogic K ∧ (MultiModal.logicK : Set FmOmega) ⊆ K ∧
        IsMultiPostComplete K} =
      2 ^ Cardinal.aleph0 := by
  rw [← card_normal_postComplete_extensions_logicKOmega]
  refine Cardinal.mk_congr (Equiv.subtypeEquivRight fun K => ?_)
  rw [isNormalMultiLogic_iff_isNormalLogic, logicKOmega_eq_logicK]

/-- The lattice `NExt(K^ω)` of normal `ω`-multimodal extensions of `K^ω` has `2 ^ ℵ₀` coatoms. -/
theorem card_coatoms_nExtOmega_logicKOmega :
    Cardinal.mk {K : NExtOmega logicKOmega // IsCoatom K} = 2 ^ Cardinal.aleph0 := by
  apply le_antisymm
  · rw [← cardinal_mk_set_fmOmega]
    exact Cardinal.mk_le_of_injective (f := fun K => K.1.carrier)
      (fun _ _ h => Subtype.ext (NExtOmega.ext h))
  · rw [← card_normal_postComplete_extensions_logicKOmega]
    refine Cardinal.mk_le_of_injective
      (f := fun K => ⟨NExtOmega.ofSet K.1 K.2.1 K.2.2.1,
        isCoatom_nExtOmega_of_isMultiPostComplete K.2.1 K.2.2.1 K.2.2.2⟩) ?_
    intro K₁ K₂ h
    exact Subtype.ext (by simpa using congrArg NExtOmega.carrier (congrArg Subtype.val h))

end Papers.arxiv_2607_21320
