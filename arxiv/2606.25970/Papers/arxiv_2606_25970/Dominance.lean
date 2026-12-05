module

/- Source paper attribution (adapted work):
   Adapted from: Siqiao Li, Mahnam Saeednia, Patrick Stokkink,
   "Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems",
   arXiv:2606.25970 (2026), https://arxiv.org/abs/2606.25970.
   Copyright (c) 2026 Siqiao Li, Mahnam Saeednia, Patrick Stokkink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2606_25970.Defs
public import Papers.arxiv_2606_25970.Acceleration
public import PaperLib.Order.Monotone.OrderPreservingCount

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sequence-Aware Dominance and Descriptor Necessary Conditions (`arXiv:2606.25970`)

Formalization of order-preserving mappings (OPMs), sequence-aware partial and full dominance,
aggregate packing descriptor necessary conditions with zero-false-negative candidate retrieval,
and concrete separation witnesses for the pickup and delivery problem with two-dimensional packing
constraints (2P-PDP) in `PackingPDP`.

## Main declarations

- **Order-preserving mappings & within-bin packing**:
  `IsOPM`, `isOPM_iff_monotone`, `isOPM_iff_adjacent`, `toOrderHom`,
  `toOrderHom_succ_eq_ofAdjacent`, `IsWithinBinGeomPacking`, `IsWithinBinNRPacking`,
  `isWithinBinGeomPacking_iff_forall_bin`, `isWithinBinNRPacking_iff_forall_bin`.
- **Sequence-aware partial dominance**:
  `orderRel`, `extendPlacement`, `partial_dominance_of_opm`, `partial_dominance_of_equiv`,
  `partial_dominance_nrp_of_eq`, `partial_dominance_nrp`, `partial_dominance_nrd_of_eq`,
  `partial_dominance_nrd`, `equivSortedAsc`, `equivSortedAsc_strictMono`, `soppNRPEquiv`,
  `soppNRPEquiv_nrpRel`, `soppNRDEquiv`, `soppNRDEquiv_nrdRel`.
- **Sequence-aware full dominance**:
  `IsDominatedBy`, `sequence_aware_dominance_of_opms`, `sequence_aware_dominance`,
  `sopp_dominance_of_opms`, `sopp_dominance_of_isDominatedBy`, `isDominatedBy_of_bimonotone`,
  `sequence_aware_dominance_of_bimonotone`.
- **Descriptor necessary conditions & zero-false-negative retrieval**:
  `soppTotalArea`, `soppMaxSide`, `soppMaxItemArea`, `totalArea_le_of_withinBinGeomPacking`,
  `maxSide_le_of_withinBinGeomPacking`, `maxItemArea_le_of_withinBinGeomPacking`,
  `not_withinBinGeomPacking_of_descriptor_lt`, `not_isDominatedBy_of_descriptor_lt`,
  `mem_retrievedCandidates_of_withinBinGeomPacking`, `mem_retrievedCandidates_of_dominates`.
- **Concrete non-vacuity & partial-vs-full separation witnesses**:
  `witnessTrunk`, `witnessBinItem`, `witnessBinRef`, `witnessBinOrdIp`, `witnessBinOrdId`,
  `witnessPieceItem`, `witnessPieceOrdJp`, `witnessPieceOrdJd`, `witnessPartialFd`,
  `witnessPartialPlan`, `witnessFullFp`, `witnessFullFd`, `witnessFullPlan`,
  `witnessBinRef_feasible`, `witnessPartial_isWithinBinNRPacking`,
  `witnessPartial_nrd_and_not_nrp`, `witnessFull_isDominatedBy`, `witnessFull_feasible`.

## Source correspondence

- `1main.tex` `\label{def:opm}` (lines 224--228): `IsOPM`, `isOPM_iff_monotone`,
  `isOPM_iff_adjacent`, `toOrderHom`, `toOrderHom_succ_eq_ofAdjacent`,
  `IsWithinBinGeomPacking`, `IsWithinBinNRPacking`, `isWithinBinGeomPacking_iff_forall_bin`,
  `isWithinBinNRPacking_iff_forall_bin`.
- `1main.tex` `\label{lemma:dom_d}` (lines 232--243): `partial_dominance_of_opm`,
  `partial_dominance_of_equiv`, `partial_dominance_nrp_of_eq`, `partial_dominance_nrp`,
  `partial_dominance_nrd_of_eq`, `partial_dominance_nrd`, `equivSortedAsc`,
  `equivSortedAsc_strictMono`, `soppNRPEquiv`, `soppNRDEquiv`.
- `1main.tex` `\label{prop:domi}` (lines 247--258): `IsDominatedBy`,
  `sequence_aware_dominance_of_opms`, `sequence_aware_dominance`, `sopp_dominance_of_opms`,
  `sopp_dominance_of_isDominatedBy`, `isDominatedBy_of_bimonotone`,
  `sequence_aware_dominance_of_bimonotone`.
- `1main.tex` `\label{fig:dom_pd}` (lines 260--266): `witnessTrunk`, `witnessBinItem`,
  `witnessBinRef`, `witnessPieceItem`, `witnessPartialPlan`, `witnessFullPlan`,
  `witnessBinRef_feasible`, `witnessPartial_nrd_and_not_nrp`, `witnessFull_isDominatedBy`,
  `witnessFull_feasible`.
- `1main.tex` `\label{sec:strategies_descriptor}` (lines 367--373) and
  `3electronic_companion.tex` `\label{sec:supp_descriptor_retrieval}` (lines 25--67):
  `soppTotalArea`, `soppMaxSide`, `soppMaxItemArea`, `totalArea_le_of_withinBinGeomPacking`,
  `maxSide_le_of_withinBinGeomPacking`, `maxItemArea_le_of_withinBinGeomPacking`,
  `not_withinBinGeomPacking_of_descriptor_lt`, `not_isDominatedBy_of_descriptor_lt`,
  `mem_retrievedCandidates_of_withinBinGeomPacking`, `mem_retrievedCandidates_of_dominates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PackingPDP

/-! ### 1. Order-Preserving Mappings and Within-Bin Packing -/

section OPMAndWithinBin

/-- Adjacent-step order-preserving mapping (OPM) predicate for `f : Fin m → Fin n`:
every pair of consecutive pieces satisfies `f j ≤ f (j + 1)`. -/
def IsOPM {m n : ℕ} (f : Fin m → Fin n) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < m), f ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ f ⟨j + 1, hj⟩

/-- Definitional unfolding of `PackingPDP.IsOPM`. -/
theorem isOPM_def {m n : ℕ} (f : Fin m → Fin n) :
    IsOPM f = (∀ (j : ℕ) (hj : j + 1 < m), f ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ f ⟨j + 1, hj⟩) := rfl

/-- Characterization of `PackingPDP.IsOPM`. -/
@[simp, grind =] theorem isOPM_iff {m n : ℕ} {f : Fin m → Fin n} :
    IsOPM f ↔ ∀ (j : ℕ) (hj : j + 1 < m), f ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ f ⟨j + 1, hj⟩ :=
  Iff.rfl

/-- Adjacent-step characterization on nonempty piece sequences `Fin (m + 1) → Fin n`:
`IsOPM f` holds iff `f i.castSucc ≤ f i.succ` for all `i : Fin m`. -/
theorem isOPM_iff_adjacent {m n : ℕ} {f : Fin (m + 1) → Fin n} :
    IsOPM f ↔ ∀ i : Fin m, f i.castSucc ≤ f i.succ := by
  constructor
  · intro hf i
    exact hf i.1 (Nat.succ_lt_succ i.2)
  · intro hf j hj
    exact hf ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Equivalence between the adjacent-step OPM predicate `PackingPDP.IsOPM` and Mathlib's
`Monotone` on `Fin m → Fin n`. -/
theorem isOPM_iff_monotone {m n : ℕ} {f : Fin m → Fin n} :
    IsOPM f ↔ Monotone f := by
  cases m with
  | zero =>
    constructor
    · intro _ i; exact i.elim0
    · intro _ _ hj; omega
  | succ m =>
    rw [isOPM_iff_adjacent, Fin.monotone_iff_le_succ]

/-- Every bundled order homomorphism `f : Fin m →o Fin n` satisfies `PackingPDP.IsOPM`. -/
theorem isOPM_coe {m n : ℕ} (f : Fin m →o Fin n) : IsOPM f :=
  isOPM_iff_monotone.mpr f.monotone

/-- Bundle an adjacent-step OPM `f : Fin m → Fin n` into a Mathlib `Fin m →o Fin n`. -/
def toOrderHom {m n : ℕ} (f : Fin m → Fin n) (hf : IsOPM f) : Fin m →o Fin n :=
  ⟨f, isOPM_iff_monotone.mp hf⟩

/-- Definitional unfolding of `PackingPDP.toOrderHom`. -/
theorem toOrderHom_def {m n : ℕ} (f : Fin m → Fin n) (hf : IsOPM f) :
    toOrderHom f hf = ⟨f, isOPM_iff_monotone.mp hf⟩ := rfl

/-- Pointwise evaluation of `PackingPDP.toOrderHom`. -/
@[simp, grind =] theorem toOrderHom_apply {m n : ℕ} (f : Fin m → Fin n) (hf : IsOPM f)
    (i : Fin m) : toOrderHom f hf i = f i := rfl

/-- On nonempty piece sequences `Fin (m + 1) → Fin n`, `PackingPDP.toOrderHom` coincides with
`OrderHom.ofAdjacent`. -/
theorem toOrderHom_succ_eq_ofAdjacent {m n : ℕ} (f : Fin (m + 1) → Fin n) (hf : IsOPM f) :
    toOrderHom f hf = OrderHom.ofAdjacent f (isOPM_iff_adjacent.mp hf) := rfl

/-- Geometric within-bin packing feasibility of piece placement `π` with respect to an OPM
`f : Fin m →o Fin n` and reference bin packing `(binItem, πRef)`: each piece fits inside its
assigned reference bin and pieces sharing a bin do not overlap. -/
def IsWithinBinGeomPacking {m n : ℕ} (binItem : Fin n → RectItem) (πRef : Fin n → Placement)
    (pieceItem : Fin m → RectItem) (f : Fin m →o Fin n) (π : Fin m → Placement) : Prop :=
  (∀ j : Fin m, (π j).FitsInRect (pieceItem j) (πRef (f j)) (binItem (f j))) ∧
    (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → f j₁ = f j₂ →
      (π j₁).NonOverlapping (pieceItem j₁) (π j₂) (pieceItem j₂))

/-- Definitional unfolding of `PackingPDP.IsWithinBinGeomPacking`. -/
theorem isWithinBinGeomPacking_def {m n : ℕ} (binItem : Fin n → RectItem) (πRef : Fin n → Placement)
    (pieceItem : Fin m → RectItem) (f : Fin m →o Fin n) (π : Fin m → Placement) :
    IsWithinBinGeomPacking binItem πRef pieceItem f π =
      ((∀ j : Fin m, (π j).FitsInRect (pieceItem j) (πRef (f j)) (binItem (f j))) ∧
        (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → f j₁ = f j₂ →
          (π j₁).NonOverlapping (pieceItem j₁) (π j₂) (pieceItem j₂))) := rfl

/-- Characterization of `PackingPDP.IsWithinBinGeomPacking`. -/
@[simp, grind =] theorem isWithinBinGeomPacking_iff {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement} :
    IsWithinBinGeomPacking binItem πRef pieceItem f π ↔
      (∀ j : Fin m, (π j).FitsInRect (pieceItem j) (πRef (f j)) (binItem (f j))) ∧
        (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → f j₁ = f j₂ →
          (π j₁).NonOverlapping (pieceItem j₁) (π j₂) (pieceItem j₂)) := Iff.rfl

/-- Sequence-aware within-bin packing feasibility for an OPM `f : Fin m →o Fin n`: geometric
within-bin packing plus local rear-end accessibility (`j₁ < j₂` within the same bin implies
`(π j₁).RearAccessibleOver ... (π j₂) ...`). -/
def IsWithinBinNRPacking {m n : ℕ} (binItem : Fin n → RectItem) (πRef : Fin n → Placement)
    (pieceItem : Fin m → RectItem) (f : Fin m →o Fin n) (π : Fin m → Placement) : Prop :=
  IsWithinBinGeomPacking binItem πRef pieceItem f π ∧
    (∀ j₁ j₂ : Fin m, j₁ < j₂ → f j₁ = f j₂ →
      (π j₁).RearAccessibleOver (pieceItem j₁) (π j₂) (pieceItem j₂))

/-- Definitional unfolding of `PackingPDP.IsWithinBinNRPacking`. -/
theorem isWithinBinNRPacking_def {m n : ℕ} (binItem : Fin n → RectItem) (πRef : Fin n → Placement)
    (pieceItem : Fin m → RectItem) (f : Fin m →o Fin n) (π : Fin m → Placement) :
    IsWithinBinNRPacking binItem πRef pieceItem f π =
      (IsWithinBinGeomPacking binItem πRef pieceItem f π ∧
        (∀ j₁ j₂ : Fin m, j₁ < j₂ → f j₁ = f j₂ →
          (π j₁).RearAccessibleOver (pieceItem j₁) (π j₂) (pieceItem j₂))) := rfl

/-- Characterization of `PackingPDP.IsWithinBinNRPacking`. -/
@[simp, grind =] theorem isWithinBinNRPacking_iff {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement} :
    IsWithinBinNRPacking binItem πRef pieceItem f π ↔
      IsWithinBinGeomPacking binItem πRef pieceItem f π ∧
        (∀ j₁ j₂ : Fin m, j₁ < j₂ → f j₁ = f j₂ →
          (π j₁).RearAccessibleOver (pieceItem j₁) (π j₂) (pieceItem j₂)) := Iff.rfl

/-- Equivalence between `PackingPDP.IsWithinBinGeomPacking` and bin-by-bin local geometric
feasibility `PackingPDP.IsGeomFeasibleOn` in each reference bin's shifted coordinate frame. -/
theorem isWithinBinGeomPacking_iff_forall_bin {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement} :
    IsWithinBinGeomPacking binItem πRef pieceItem f π ↔
      ∀ i : Fin n, IsGeomFeasibleOn ((πRef i).toRectBin (binItem i)) pieceItem
        (f.fiberFinset i) (fun j ↦ (π j).shift (-(πRef i).x) (-(πRef i).y)) := by
  simp only [isWithinBinGeomPacking_iff, isGeomFeasibleOn_toRectBin_shift_iff,
    OrderHom.mem_fiberFinset_iff]
  constructor
  · rintro ⟨hfit, hnov⟩ i
    refine ⟨fun j hj ↦ ?_, fun j₁ hj₁ j₂ hj₂ hne ↦ hnov j₁ j₂ hne (hj₁.trans hj₂.symm)⟩
    rw [← hj]
    exact hfit j
  · intro hall
    refine ⟨fun j ↦ (hall (f j)).1 j rfl,
      fun j₁ j₂ hne hfeq ↦ (hall (f j₁)).2 j₁ rfl j₂ hfeq.symm hne⟩

/-- Equivalence between `PackingPDP.IsWithinBinNRPacking` and bin-by-bin local partial CP
feasibility `PackingPDP.IsPartialCPFeasibleOn` in each reference bin's shifted coordinate frame. -/
theorem isWithinBinNRPacking_iff_forall_bin {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement} :
    IsWithinBinNRPacking binItem πRef pieceItem f π ↔
      ∀ i : Fin n, IsPartialCPFeasibleOn ((πRef i).toRectBin (binItem i)) pieceItem
        (f.fiberFinset i) (· < ·) (fun j ↦ (π j).shift (-(πRef i).x) (-(πRef i).y)) := by
  simp only [isWithinBinNRPacking_iff, isPartialCPFeasibleOn_iff, forall_and,
    isWithinBinGeomPacking_iff_forall_bin, satisfiesNR_iff,
    Placement.RearAccessibleOver.shift_iff, OrderHom.mem_fiberFinset_iff]
  refine and_congr_right fun _ ↦ ⟨fun hnr i j₁ hj₁ j₂ hj₂ hlt ↦ hnr j₁ j₂ hlt (hj₁.trans hj₂.symm),
    fun hall j₁ j₂ hlt hfeq ↦ hall (f j₁) j₁ rfl j₂ hfeq.symm hlt⟩

end OPMAndWithinBin

/-! ### 2. Sequence-Aware Partial Dominance -/

section PartialDominance

/-- Strict precedence relation induced on `α` by a sequence indexing `ord : Fin n ≃ α`. -/
def orderRel {α : Type*} {n : ℕ} (ord : Fin n ≃ α) (a b : α) : Prop :=
  ord.symm a < ord.symm b

/-- Definitional unfolding of `PackingPDP.orderRel`. -/
theorem orderRel_def {α : Type*} {n : ℕ} (ord : Fin n ≃ α) (a b : α) :
    orderRel ord a b = (ord.symm a < ord.symm b) := rfl

/-- Characterization of `PackingPDP.orderRel`. -/
@[simp, grind =] theorem orderRel_iff {α : Type*} {n : ℕ} {ord : Fin n ≃ α} {a b : α} :
    orderRel ord a b ↔ ord.symm a < ord.symm b := Iff.rfl

/-- Applying `PackingPDP.orderRel ord` to `ord a` and `ord b` reduces to `a < b`. -/
theorem orderRel_apply_iff {α : Type*} {n : ℕ} (ord : Fin n ≃ α) (a b : Fin n) :
    orderRel ord (ord a) (ord b) ↔ a < b := by
  simp [orderRel_iff]

/-- Extend a sequence-indexed placement `π : Fin m → Placement` along `ord : Fin m ≃ {r // r ∈ A}`
to a placement function on the ambient item type `ι`, defaulting to `(0, 0, false)` outside `A`. -/
noncomputable def extendPlacement {ι : Type*} {m : ℕ} {A : Finset ι} (ord : Fin m ≃ {r // r ∈ A})
    (π : Fin m → Placement) (r : ι) : Placement := by
  classical
  exact if h : r ∈ A then π (ord.symm ⟨r, h⟩) else ⟨0, 0, false⟩

/-- Definitional unfolding of `PackingPDP.extendPlacement`. -/
theorem extendPlacement_def {ι : Type*} {m : ℕ} {A : Finset ι} (ord : Fin m ≃ {r // r ∈ A})
    (π : Fin m → Placement) (r : ι) :
    extendPlacement ord π r =
      (by classical exact if h : r ∈ A then π (ord.symm ⟨r, h⟩) else ⟨0, 0, false⟩) := rfl

/-- Evaluating `PackingPDP.extendPlacement ord π` on `(ord u).1` recovers `π u`. -/
@[simp, grind =] theorem extendPlacement_apply {ι : Type*} {m : ℕ} {A : Finset ι}
    (ord : Fin m ≃ {r // r ∈ A}) (π : Fin m → Placement) (u : Fin m) :
    extendPlacement ord π (ord u).1 = π u := by
  classical
  simp [extendPlacement_def, (ord u).2]

/-- Evaluating `PackingPDP.extendPlacement ord π` on any `r ∈ A` recovers `π (ord.symm ⟨r, hr⟩)`. -/
theorem extendPlacement_of_mem {ι : Type*} {m : ℕ} {A : Finset ι}
    (ord : Fin m ≃ {r // r ∈ A}) (π : Fin m → Placement) {r : ι} (hr : r ∈ A) :
    extendPlacement ord π r = π (ord.symm ⟨r, hr⟩) := by
  classical
  simp [extendPlacement_def, hr]

/-- **Unified order-indexed partial dominance**: if reference bin placements `πRef` are partially
CP-feasible in `B` under `(· < ·)`, and piece placements `π` satisfy `IsWithinBinNRPacking` with
respect to an OPM `f : Fin m →o Fin n`, then `π` is globally partially CP-feasible in `B` under
`(· < ·)`. -/
theorem partial_dominance_of_opm {m n : ℕ} {B : RectBin}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement}
    (hRef : IsPartialCPFeasibleOn B binItem Finset.univ (· < ·) πRef)
    (hPack : IsWithinBinNRPacking binItem πRef pieceItem f π) :
    IsPartialCPFeasibleOn B pieceItem Finset.univ (· < ·) π := by
  refine ⟨⟨fun j _ ↦ (hPack.1.1 j).fitsInBin (hRef.1.1 (f j) (Finset.mem_univ _)),
    fun j₁ _ j₂ _ hne ↦ ?_⟩, fun j₁ _ j₂ _ hlt ↦ ?_⟩
  · by_cases hfeq : f j₁ = f j₂
    · exact hPack.1.2 j₁ j₂ hne hfeq
    · exact Placement.NonOverlapping.of_fitsInRect (hPack.1.1 j₁) (hPack.1.1 j₂)
        (hRef.1.2 (f j₁) (Finset.mem_univ _) (f j₂) (Finset.mem_univ _) hfeq)
  · rcases lt_or_eq_of_le (f.monotone hlt.le) with hflt | hfeq
    · exact Placement.RearAccessibleOver.of_fitsInRect (hPack.1.1 j₁) (hPack.1.1 j₂)
        (hRef.2 (f j₁) (Finset.mem_univ _) (f j₂) (Finset.mem_univ _) hflt)
    · exact hPack.2 j₁ j₂ hlt hfeq

private lemma partialCPFeasible_pullback_equiv {ι : Type*} {n : ℕ} {B : RectBin}
    {item : ι → RectItem} {A : Finset ι} {θ : ι → ι → Prop} {π : ι → Placement}
    (ord : Fin n ≃ {r // r ∈ A})
    (hord : ∀ a b : Fin n, a < b → θ (ord a).1 (ord b).1)
    (hfeas : IsPartialCPFeasibleOn B item A θ π) :
    IsPartialCPFeasibleOn B (fun a ↦ item (ord a).1) Finset.univ (· < ·)
      (fun a ↦ π (ord a).1) := by
  refine ⟨⟨fun a _ ↦ hfeas.1.1 (ord a).1 (ord a).2, fun a _ b _ hne ↦ ?_⟩,
    fun a _ b _ hlt ↦ hfeas.2 (ord a).1 (ord a).2 (ord b).1 (ord b).2 (hord a b hlt)⟩
  have hne' : (ord a).1 ≠ (ord b).1 := fun heq ↦ hne (ord.injective (Subtype.ext heq))
  exact hfeas.1.2 (ord a).1 (ord a).2 (ord b).1 (ord b).2 hne'

private lemma partialCPFeasible_pushforward_equiv {ι : Type*} {m : ℕ} {B : RectBin}
    {item : ι → RectItem} {A : Finset ι} {θ : ι → ι → Prop}
    {π : Fin m → Placement} {πA : ι → Placement}
    (ord : Fin m ≃ {r // r ∈ A})
    (hord : ∀ u v : Fin m, θ (ord u).1 (ord v).1 → u < v)
    (hagree : ∀ u : Fin m, πA (ord u).1 = π u)
    (hfeas : IsPartialCPFeasibleOn B (fun u ↦ item (ord u).1) Finset.univ (· < ·) π) :
    IsPartialCPFeasibleOn B item A θ πA := by
  have heq_apply : ∀ (r : ι) (hr : r ∈ A), πA r = π (ord.symm ⟨r, hr⟩) := fun r hr ↦ by
    have h := hagree (ord.symm ⟨r, hr⟩)
    simpa only [Equiv.apply_symm_apply] using h
  refine ⟨⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩, fun r₁ hr₁ r₂ hr₂ hrel ↦ ?_⟩
  · rw [heq_apply r hr]
    simpa only [Equiv.apply_symm_apply] using hfeas.1.1 (ord.symm ⟨r, hr⟩) (Finset.mem_univ _)
  · rw [heq_apply r₁ hr₁, heq_apply r₂ hr₂]
    have hne' : ord.symm ⟨r₁, hr₁⟩ ≠ ord.symm ⟨r₂, hr₂⟩ := fun heq ↦
      hne (congrArg Subtype.val (ord.symm.injective heq))
    simpa only [Equiv.apply_symm_apply] using
      hfeas.1.2 (ord.symm ⟨r₁, hr₁⟩) (Finset.mem_univ _)
        (ord.symm ⟨r₂, hr₂⟩) (Finset.mem_univ _) hne'
  · rw [heq_apply r₁ hr₁, heq_apply r₂ hr₂]
    have hlt : ord.symm ⟨r₁, hr₁⟩ < ord.symm ⟨r₂, hr₂⟩ := by
      apply hord
      simpa only [Equiv.apply_symm_apply] using hrel
    simpa only [Equiv.apply_symm_apply] using
      hfeas.2 (ord.symm ⟨r₁, hr₁⟩) (Finset.mem_univ _)
        (ord.symm ⟨r₂, hr₂⟩) (Finset.mem_univ _) hlt

/-- **Partial dominance via sequence equivalences**: transports
`PackingPDP.partial_dominance_of_opm` between arbitrary finite item sets `I` and `J` equipped with
order-compatible indexings `ordI` and `ordJ`. -/
theorem partial_dominance_of_equiv {ιI ιJ : Type*} {n m : ℕ} {B : RectBin}
    {itemI : ιI → RectItem} {I : Finset ιI} {θI : ιI → ιI → Prop} {πRef : ιI → Placement}
    {itemJ : ιJ → RectItem} {J : Finset ιJ} {θJ : ιJ → ιJ → Prop}
    (ordI : Fin n ≃ {i // i ∈ I}) (ordJ : Fin m ≃ {j // j ∈ J})
    (hordI : ∀ a b : Fin n, a < b → θI (ordI a).1 (ordI b).1)
    (hordJ : ∀ u v : Fin m, θJ (ordJ u).1 (ordJ v).1 → u < v)
    {f : Fin m →o Fin n} {π : Fin m → Placement} {πJ : ιJ → Placement}
    (hagree : ∀ u : Fin m, πJ (ordJ u).1 = π u)
    (hRef : IsPartialCPFeasibleOn B itemI I θI πRef)
    (hPack : IsWithinBinNRPacking (fun a ↦ itemI (ordI a).1) (fun a ↦ πRef (ordI a).1)
      (fun u ↦ itemJ (ordJ u).1) f π) :
    IsPartialCPFeasibleOn B itemJ J θJ πJ :=
  partialCPFeasible_pushforward_equiv ordJ hordJ hagree
    (partial_dominance_of_opm (partialCPFeasible_pullback_equiv ordI hordI hRef) hPack)

private lemma lt_of_asym_order {α : Type*} {m : ℕ} {θ : α → α → Prop}
    (hirr : ∀ a, ¬ θ a a) (hasym : ∀ a b, θ a b → ¬ θ b a)
    {seq : Fin m → α} (hseq : ∀ u v : Fin m, u < v → θ (seq u) (seq v))
    {u v : Fin m} (hrel : θ (seq u) (seq v)) : u < v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact hlt
  · exact absurd hrel (hirr _)
  · exact absurd (hseq v u hgt) (hasym _ _ hrel)

/-- **Sequence-aware partial dominance for NR-p (explicit placement)**: given two 2P-PDP SOPPs
in identical trunks indexed in reverse pickup order, an OPM `fp` and within-bin NR-feasible
placement `π` certify that any placement `πJ` agreeing with `π` on `ordJ` satisfies (P1), (P2),
and global NR-p. -/
theorem partial_dominance_nrp_of_eq {N₁ R₁ N₂ R₂ : Type*} {n m : ℕ}
    {inst₁ : PDPInstance N₁ R₁} {κ₁ : List N₁} {S₁ : Finset R₁} {ℓ₁ : ℕ}
    {inst₂ : PDPInstance N₂ R₂} {κ₂ : List N₂} {S₂ : Finset R₂} {ℓ₂ : ℕ}
    (hTrunk : inst₁.trunk = inst₂.trunk)
    (ordI : Fin n ≃ {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁})
    (ordJ : Fin m ≃ {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂})
    (hordI : ∀ a b : Fin n, a < b → nrpRel inst₁ κ₁ (ordI a).1 (ordI b).1)
    (hordJ : ∀ u v : Fin m, u < v → nrpRel inst₂ κ₂ (ordJ u).1 (ordJ v).1)
    {πRef : R₁ → Placement} {fp : Fin m →o Fin n} {π : Fin m → Placement} {πJ : R₂ → Placement}
    (hagree : ∀ u : Fin m, πJ (ordJ u).1 = π u)
    (hRef : IsPartialCPFeasibleOn inst₁.trunk inst₁.item (soppAt inst₁ κ₁ S₁ ℓ₁)
      (nrpRel inst₁ κ₁) πRef)
    (hPack : IsWithinBinNRPacking (fun a ↦ inst₁.item (ordI a).1) (fun a ↦ πRef (ordI a).1)
      (fun u ↦ inst₂.item (ordJ u).1) fp π) :
    IsPartialCPFeasibleOn inst₂.trunk inst₂.item (soppAt inst₂ κ₂ S₂ ℓ₂) (nrpRel inst₂ κ₂) πJ := by
  rw [← hTrunk]
  exact partial_dominance_of_equiv ordI ordJ hordI
    (fun u v hrel ↦ lt_of_asym_order (θ := nrpRel inst₂ κ₂) (seq := fun k ↦ (ordJ k).1)
      (fun _ h ↦ lt_irrefl _ h) (fun _ _ h ↦ lt_asymm h) hordJ hrel)
    hagree hRef hPack

/-- **Sequence-aware partial dominance for NR-p (existential form)**: under reverse-pickup
orderings of two SOPPs in identical trunks, existence of an OPM `fp` and within-bin NR-feasible
placement `π` implies existence of a feasible packing plan for the target SOPP satisfying (P1),
(P2), and global NR-p. -/
theorem partial_dominance_nrp {N₁ R₁ N₂ R₂ : Type*} {n m : ℕ}
    {inst₁ : PDPInstance N₁ R₁} {κ₁ : List N₁} {S₁ : Finset R₁} {ℓ₁ : ℕ}
    {inst₂ : PDPInstance N₂ R₂} {κ₂ : List N₂} {S₂ : Finset R₂} {ℓ₂ : ℕ}
    (hTrunk : inst₁.trunk = inst₂.trunk)
    (ordI : Fin n ≃ {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁})
    (ordJ : Fin m ≃ {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂})
    (hordI : ∀ a b : Fin n, a < b → nrpRel inst₁ κ₁ (ordI a).1 (ordI b).1)
    (hordJ : ∀ u v : Fin m, u < v → nrpRel inst₂ κ₂ (ordJ u).1 (ordJ v).1)
    {πRef : R₁ → Placement} {fp : Fin m →o Fin n} {π : Fin m → Placement}
    (hRef : IsPartialCPFeasibleOn inst₁.trunk inst₁.item (soppAt inst₁ κ₁ S₁ ℓ₁)
      (nrpRel inst₁ κ₁) πRef)
    (hPack : IsWithinBinNRPacking (fun a ↦ inst₁.item (ordI a).1) (fun a ↦ πRef (ordI a).1)
      (fun u ↦ inst₂.item (ordJ u).1) fp π) :
    ∃ πJ : R₂ → Placement,
      IsPartialCPFeasibleOn inst₂.trunk inst₂.item (soppAt inst₂ κ₂ S₂ ℓ₂)
        (nrpRel inst₂ κ₂) πJ :=
  ⟨extendPlacement ordJ π,
    partial_dominance_nrp_of_eq hTrunk ordI ordJ hordI hordJ (extendPlacement_apply ordJ π)
      hRef hPack⟩

/-- **Sequence-aware partial dominance for NR-d (explicit placement)**: given two 2P-PDP SOPPs
in identical trunks indexed in delivery order, an OPM `fd` and within-bin NR-feasible placement
`π` certify that any placement `πJ` agreeing with `π` on `ordJ` satisfies (P1), (P2), and global
NR-d. -/
theorem partial_dominance_nrd_of_eq {N₁ R₁ N₂ R₂ : Type*} {n m : ℕ}
    {inst₁ : PDPInstance N₁ R₁} {κ₁ : List N₁} {S₁ : Finset R₁} {ℓ₁ : ℕ}
    {inst₂ : PDPInstance N₂ R₂} {κ₂ : List N₂} {S₂ : Finset R₂} {ℓ₂ : ℕ}
    (hTrunk : inst₁.trunk = inst₂.trunk)
    (ordI : Fin n ≃ {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁})
    (ordJ : Fin m ≃ {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂})
    (hordI : ∀ a b : Fin n, a < b → nrdRel inst₁ κ₁ (ordI a).1 (ordI b).1)
    (hordJ : ∀ u v : Fin m, u < v → nrdRel inst₂ κ₂ (ordJ u).1 (ordJ v).1)
    {πRef : R₁ → Placement} {fd : Fin m →o Fin n} {π : Fin m → Placement} {πJ : R₂ → Placement}
    (hagree : ∀ u : Fin m, πJ (ordJ u).1 = π u)
    (hRef : IsPartialCPFeasibleOn inst₁.trunk inst₁.item (soppAt inst₁ κ₁ S₁ ℓ₁)
      (nrdRel inst₁ κ₁) πRef)
    (hPack : IsWithinBinNRPacking (fun a ↦ inst₁.item (ordI a).1) (fun a ↦ πRef (ordI a).1)
      (fun u ↦ inst₂.item (ordJ u).1) fd π) :
    IsPartialCPFeasibleOn inst₂.trunk inst₂.item (soppAt inst₂ κ₂ S₂ ℓ₂) (nrdRel inst₂ κ₂) πJ := by
  rw [← hTrunk]
  exact partial_dominance_of_equiv ordI ordJ hordI
    (fun u v hrel ↦ lt_of_asym_order (θ := nrdRel inst₂ κ₂) (seq := fun k ↦ (ordJ k).1)
      (fun _ h ↦ lt_irrefl _ h) (fun _ _ h ↦ lt_asymm h) hordJ hrel)
    hagree hRef hPack

/-- **Sequence-aware partial dominance for NR-d (existential form)**: under delivery orderings of
two SOPPs in identical trunks, existence of an OPM `fd` and within-bin NR-feasible placement `π`
implies existence of a feasible packing plan for the target SOPP satisfying (P1), (P2), and global
NR-d. -/
theorem partial_dominance_nrd {N₁ R₁ N₂ R₂ : Type*} {n m : ℕ}
    {inst₁ : PDPInstance N₁ R₁} {κ₁ : List N₁} {S₁ : Finset R₁} {ℓ₁ : ℕ}
    {inst₂ : PDPInstance N₂ R₂} {κ₂ : List N₂} {S₂ : Finset R₂} {ℓ₂ : ℕ}
    (hTrunk : inst₁.trunk = inst₂.trunk)
    (ordI : Fin n ≃ {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁})
    (ordJ : Fin m ≃ {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂})
    (hordI : ∀ a b : Fin n, a < b → nrdRel inst₁ κ₁ (ordI a).1 (ordI b).1)
    (hordJ : ∀ u v : Fin m, u < v → nrdRel inst₂ κ₂ (ordJ u).1 (ordJ v).1)
    {πRef : R₁ → Placement} {fd : Fin m →o Fin n} {π : Fin m → Placement}
    (hRef : IsPartialCPFeasibleOn inst₁.trunk inst₁.item (soppAt inst₁ κ₁ S₁ ℓ₁)
      (nrdRel inst₁ κ₁) πRef)
    (hPack : IsWithinBinNRPacking (fun a ↦ inst₁.item (ordI a).1) (fun a ↦ πRef (ordI a).1)
      (fun u ↦ inst₂.item (ordJ u).1) fd π) :
    ∃ πJ : R₂ → Placement,
      IsPartialCPFeasibleOn inst₂.trunk inst₂.item (soppAt inst₂ κ₂ S₂ ℓ₂)
        (nrdRel inst₂ κ₂) πJ :=
  ⟨extendPlacement ordJ π,
    partial_dominance_nrd_of_eq hTrunk ordI ordJ hordI hordJ (extendPlacement_apply ordJ π)
      hRef hPack⟩

/-- Canonical strictly-ascending indexing `Fin A.card ≃ {r // r ∈ A}` determined by an injective
key `key : R → ℕ` on `A`. -/
noncomputable def equivSortedAsc {R : Type*} (A : Finset R) (key : R → ℕ)
    (hinj : Set.InjOn key A) : Fin A.card ≃ {r // r ∈ A} := by
  classical
  let eKey : {r // r ∈ A} ≃ {k // k ∈ A.image key} :=
    Equiv.ofBijective (fun r ↦ ⟨key r.1, Finset.mem_image_of_mem key r.2⟩)
      ⟨fun r₁ r₂ h ↦ Subtype.ext (hinj r₁.2 r₂.2 (congrArg Subtype.val h)),
       fun ⟨k, hk⟩ ↦
         let ⟨r, hr, hkr⟩ := Finset.mem_image.mp hk
         ⟨⟨r, hr⟩, Subtype.ext hkr⟩⟩
  let eOrd : Fin A.card ≃ {k // k ∈ A.image key} :=
    ((A.image key).orderIsoOfFin (Finset.card_image_of_injOn hinj)).toEquiv
  exact eOrd.trans eKey.symm

/-- `PackingPDP.equivSortedAsc` orders elements of `A` strictly in increasing `key` order. -/
theorem equivSortedAsc_strictMono {R : Type*} (A : Finset R) (key : R → ℕ)
    (hinj : Set.InjOn key A) {a b : Fin A.card} (hab : a < b) :
    key (equivSortedAsc A key hinj a).1 < key (equivSortedAsc A key hinj b).1 := by
  classical
  let eKey : {r // r ∈ A} ≃ {k // k ∈ A.image key} :=
    Equiv.ofBijective (fun r ↦ ⟨key r.1, Finset.mem_image_of_mem key r.2⟩)
      ⟨fun r₁ r₂ h ↦ Subtype.ext (hinj r₁.2 r₂.2 (congrArg Subtype.val h)),
       fun ⟨k, hk⟩ ↦
         let ⟨r, hr, hkr⟩ := Finset.mem_image.mp hk
         ⟨⟨r, hr⟩, Subtype.ext hkr⟩⟩
  let iso := (A.image key).orderIsoOfFin (Finset.card_image_of_injOn hinj)
  have hkey : ∀ i : Fin A.card, key (equivSortedAsc A key hinj i).1 = (iso i).1 := fun i ↦ by
    have h := eKey.apply_symm_apply (iso i)
    exact congrArg Subtype.val h
  rw [hkey a, hkey b]
  exact iso.strictMono hab

/-- Canonical reverse-pickup indexing `Fin (soppAt inst κ S ℓ).card ≃ {r // r ∈ soppAt ...}` for
any well-formed 2P-PDP instance and route serving `S`. -/
noncomputable def soppNRPEquiv {N R : Type*} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ) :
    Fin (soppAt inst κ S ℓ).card ≃ {r // r ∈ soppAt inst κ S ℓ} :=
  Fin.revPerm.trans
    (equivSortedAsc (soppAt inst κ S ℓ) (pickupPos inst κ)
      ((pickupPos_injOn hwf hS).mono (onboardAt_subset inst κ S ℓ)))

/-- `PackingPDP.soppNRPEquiv` indexes the SOPP strictly in reverse pickup order (`nrpRel`). -/
theorem soppNRPEquiv_nrpRel {N R : Type*} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ)
    {a b : Fin (soppAt inst κ S ℓ).card} (hab : a < b) :
    nrpRel inst κ (soppNRPEquiv hwf hS ℓ a).1 (soppNRPEquiv hwf hS ℓ b).1 := by
  rw [nrpRel_iff]
  exact equivSortedAsc_strictMono (soppAt inst κ S ℓ) (pickupPos inst κ)
    ((pickupPos_injOn hwf hS).mono (onboardAt_subset inst κ S ℓ))
    (Fin.rev_lt_rev.mpr hab)

/-- Canonical delivery-order indexing `Fin (soppAt inst κ S ℓ).card ≃ {r // r ∈ soppAt ...}` for
any well-formed 2P-PDP instance and route serving `S`. -/
noncomputable def soppNRDEquiv {N R : Type*} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ) :
    Fin (soppAt inst κ S ℓ).card ≃ {r // r ∈ soppAt inst κ S ℓ} :=
  equivSortedAsc (soppAt inst κ S ℓ) (deliveryPos inst κ)
    ((deliveryPos_injOn hwf hS).mono (onboardAt_subset inst κ S ℓ))

/-- `PackingPDP.soppNRDEquiv` indexes the SOPP strictly in delivery order (`nrdRel`). -/
theorem soppNRDEquiv_nrdRel {N R : Type*} {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) (ℓ : ℕ)
    {a b : Fin (soppAt inst κ S ℓ).card} (hab : a < b) :
    nrdRel inst κ (soppNRDEquiv hwf hS ℓ a).1 (soppNRDEquiv hwf hS ℓ b).1 := by
  rw [nrdRel_iff]
  exact equivSortedAsc_strictMono (soppAt inst κ S ℓ) (deliveryPos inst κ)
    ((deliveryPos_injOn hwf hS).mono (onboardAt_subset inst κ S ℓ)) hab

end PartialDominance

/-! ### 3. Sequence-Aware Full Dominance -/

section FullDominance

/-- Sequence-aware full dominance relation: piece set `J` (indexed by `ordJp` in reverse pickup
order and `ordJd` in delivery order) is dominated by reference bin set `I` (indexed by `ordIp` and
`ordId`, with reference packing `πRef`) via a pair of OPMs `fp, fd : Fin m →o Fin n` inducing a
common packing plan for `J`. -/
def IsDominatedBy {I J : Type*} {n m : ℕ}
    (binItem : I → RectItem) (πRef : I → Placement) (pieceItem : J → RectItem)
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J) : Prop :=
  ∃ (fp fd : Fin m →o Fin n) (πp πd : Fin m → Placement),
    IsWithinBinNRPacking (binItem ∘ ordIp) (πRef ∘ ordIp) (pieceItem ∘ ordJp) fp πp ∧
    IsWithinBinNRPacking (binItem ∘ ordId) (πRef ∘ ordId) (pieceItem ∘ ordJd) fd πd ∧
    ∀ j : J, πp (ordJp.symm j) = πd (ordJd.symm j)

/-- Definitional unfolding of `PackingPDP.IsDominatedBy`. -/
theorem isDominatedBy_def {I J : Type*} {n m : ℕ}
    (binItem : I → RectItem) (πRef : I → Placement) (pieceItem : J → RectItem)
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J) :
    IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd =
      (∃ (fp fd : Fin m →o Fin n) (πp πd : Fin m → Placement),
        IsWithinBinNRPacking (binItem ∘ ordIp) (πRef ∘ ordIp) (pieceItem ∘ ordJp) fp πp ∧
        IsWithinBinNRPacking (binItem ∘ ordId) (πRef ∘ ordId) (pieceItem ∘ ordJd) fd πd ∧
        ∀ j : J, πp (ordJp.symm j) = πd (ordJd.symm j)) := rfl

/-- Characterization of `PackingPDP.IsDominatedBy`. -/
@[simp, grind =] theorem isDominatedBy_iff {I J : Type*} {n m : ℕ}
    {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    {ordIp ordId : Fin n ≃ I} {ordJp ordJd : Fin m ≃ J} :
    IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd ↔
      ∃ (fp fd : Fin m →o Fin n) (πp πd : Fin m → Placement),
        IsWithinBinNRPacking (binItem ∘ ordIp) (πRef ∘ ordIp) (pieceItem ∘ ordJp) fp πp ∧
        IsWithinBinNRPacking (binItem ∘ ordId) (πRef ∘ ordId) (pieceItem ∘ ordJd) fd πd ∧
        ∀ j : J, πp (ordJp.symm j) = πd (ordJd.symm j) := Iff.rfl

private lemma partialCPFeasible_univ_of_equiv {α : Type*} [Fintype α] {n : ℕ} {B : RectBin}
    {item : α → RectItem} {π : α → Placement} (ord : Fin n ≃ α)
    (hfeas : IsPartialCPFeasibleOn B item Finset.univ (orderRel ord) π) :
    IsPartialCPFeasibleOn B (item ∘ ord) Finset.univ (· < ·) (π ∘ ord) := by
  refine ⟨⟨fun a _ ↦ hfeas.1.1 (ord a) (Finset.mem_univ _),
    fun a _ b _ hne ↦ hfeas.1.2 (ord a) (Finset.mem_univ _) (ord b) (Finset.mem_univ _)
      (fun heq ↦ hne (ord.injective heq))⟩,
    fun a _ b _ hlt ↦ hfeas.2 (ord a) (Finset.mem_univ _) (ord b) (Finset.mem_univ _)
      ((orderRel_apply_iff ord a b).mpr hlt)⟩

private lemma partialCPFeasible_of_univ_equiv {α : Type*} [Fintype α] {m : ℕ} {B : RectBin}
    {item : α → RectItem} {π : Fin m → Placement} {πStar : α → Placement} (ord : Fin m ≃ α)
    (hagree : ∀ a : α, πStar a = π (ord.symm a))
    (hfeas : IsPartialCPFeasibleOn B (item ∘ ord) Finset.univ (· < ·) π) :
    IsPartialCPFeasibleOn B item Finset.univ (orderRel ord) πStar := by
  refine ⟨⟨fun a _ ↦ ?_, fun a _ b _ hne ↦ ?_⟩, fun a _ b _ hrel ↦ ?_⟩
  · rw [hagree a]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hfeas.1.1 (ord.symm a) (Finset.mem_univ _)
  · rw [hagree a, hagree b]
    have hne' : ord.symm a ≠ ord.symm b := fun heq ↦ hne (ord.symm.injective heq)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hfeas.1.2 (ord.symm a) (Finset.mem_univ _) (ord.symm b) (Finset.mem_univ _) hne'
  · rw [hagree a, hagree b]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hfeas.2 (ord.symm a) (Finset.mem_univ _) (ord.symm b) (Finset.mem_univ _) hrel

/-- **Sequence-aware full dominance (explicit common packing plan)**: if `πRef` is feasible for
`I` under (P1), (P2), NR-p (`ordIp`), and NR-d (`ordId`), and OPMs `(fp, πp)` and `(fd, πd)`
satisfy within-bin NR packing and agree on every piece `j : J`, then the common plan
`fun j ↦ πp (ordJp.symm j)` satisfies (P1), (P2), NR-p, and NR-d simultaneously. -/
theorem sequence_aware_dominance_of_opms {I J : Type*} [Fintype I] [Fintype J] {n m : ℕ}
    {B : RectBin} {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J)
    {fp fd : Fin m →o Fin n} {πp πd : Fin m → Placement}
    (hRefGeom : IsGeomFeasibleOn B binItem Finset.univ πRef)
    (hRefNRp : SatisfiesNR binItem Finset.univ (orderRel ordIp) πRef)
    (hRefNRd : SatisfiesNR binItem Finset.univ (orderRel ordId) πRef)
    (hPackP : IsWithinBinNRPacking (binItem ∘ ordIp) (πRef ∘ ordIp) (pieceItem ∘ ordJp) fp πp)
    (hPackD : IsWithinBinNRPacking (binItem ∘ ordId) (πRef ∘ ordId) (pieceItem ∘ ordJd) fd πd)
    (hCommon : ∀ j : J, πp (ordJp.symm j) = πd (ordJd.symm j)) :
    IsGeomFeasibleOn B pieceItem Finset.univ (fun j ↦ πp (ordJp.symm j)) ∧
      SatisfiesNR pieceItem Finset.univ (orderRel ordJp) (fun j ↦ πp (ordJp.symm j)) ∧
      SatisfiesNR pieceItem Finset.univ (orderRel ordJd) (fun j ↦ πp (ordJp.symm j)) := by
  have hP : IsPartialCPFeasibleOn B pieceItem Finset.univ (orderRel ordJp)
      (fun j ↦ πp (ordJp.symm j)) :=
    partialCPFeasible_of_univ_equiv ordJp (fun _ ↦ rfl)
      (partial_dominance_of_opm
        (partialCPFeasible_univ_of_equiv ordIp ⟨hRefGeom, hRefNRp⟩) hPackP)
  have hD : IsPartialCPFeasibleOn B pieceItem Finset.univ (orderRel ordJd)
      (fun j ↦ πp (ordJp.symm j)) :=
    partialCPFeasible_of_univ_equiv ordJd hCommon
      (partial_dominance_of_opm
        (partialCPFeasible_univ_of_equiv ordId ⟨hRefGeom, hRefNRd⟩) hPackD)
  exact ⟨hP.1, hP.2, hD.2⟩

/-- **Sequence-aware full dominance**: if `πRef` is feasible for `I` under (P1), (P2), NR-p, and
NR-d, and `IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd` holds, then `J` admits a
single packing plan satisfying (P1), (P2), NR-p, and NR-d simultaneously. -/
theorem sequence_aware_dominance {I J : Type*} [Fintype I] [Fintype J] {n m : ℕ}
    {B : RectBin} {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J)
    (hRefGeom : IsGeomFeasibleOn B binItem Finset.univ πRef)
    (hRefNRp : SatisfiesNR binItem Finset.univ (orderRel ordIp) πRef)
    (hRefNRd : SatisfiesNR binItem Finset.univ (orderRel ordId) πRef)
    (hDom : IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd) :
    ∃ πStar : J → Placement,
      IsGeomFeasibleOn B pieceItem Finset.univ πStar ∧
      SatisfiesNR pieceItem Finset.univ (orderRel ordJp) πStar ∧
      SatisfiesNR pieceItem Finset.univ (orderRel ordJd) πStar := by
  obtain ⟨fp, fd, πp, πd, hPackP, hPackD, hCommon⟩ := hDom
  exact ⟨fun j ↦ πp (ordJp.symm j),
    sequence_aware_dominance_of_opms ordIp ordId ordJp ordJd hRefGeom hRefNRp hRefNRd
      hPackP hPackD hCommon⟩

/-- **Direct 2P-PDP SOPP full dominance from explicit OPMs**: given two SOPPs in identical trunks,
a feasible reference SOPP plan `πRef`, and a compatible pair of OPMs `(fp, πp)` and `(fd, πd)`
inducing a common packing plan, `extendPlacement ordJp πp` is a full `IsSOPPPackingPlan` for the
target SOPP. -/
theorem sopp_dominance_of_opms {N₁ R₁ N₂ R₂ : Type*} {n m : ℕ}
    {inst₁ : PDPInstance N₁ R₁} {κ₁ : List N₁} {S₁ : Finset R₁} {ℓ₁ : ℕ}
    {inst₂ : PDPInstance N₂ R₂} {κ₂ : List N₂} {S₂ : Finset R₂} {ℓ₂ : ℕ}
    (hTrunk : inst₁.trunk = inst₂.trunk)
    (ordIp ordId : Fin n ≃ {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁})
    (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂})
    (hIp : ∀ a b : Fin n, a < b → nrpRel inst₁ κ₁ (ordIp a).1 (ordIp b).1)
    (hId : ∀ a b : Fin n, a < b → nrdRel inst₁ κ₁ (ordId a).1 (ordId b).1)
    (hJp : ∀ u v : Fin m, u < v → nrpRel inst₂ κ₂ (ordJp u).1 (ordJp v).1)
    (hJd : ∀ u v : Fin m, u < v → nrdRel inst₂ κ₂ (ordJd u).1 (ordJd v).1)
    {πRef : R₁ → Placement} {fp fd : Fin m →o Fin n} {πp πd : Fin m → Placement}
    (hRef : IsSOPPPackingPlan inst₁ κ₁ S₁ ℓ₁ πRef)
    (hPackP : IsWithinBinNRPacking (fun a ↦ inst₁.item (ordIp a).1) (fun a ↦ πRef (ordIp a).1)
      (fun u ↦ inst₂.item (ordJp u).1) fp πp)
    (hPackD : IsWithinBinNRPacking (fun a ↦ inst₁.item (ordId a).1) (fun a ↦ πRef (ordId a).1)
      (fun u ↦ inst₂.item (ordJd u).1) fd πd)
    (hCommon : ∀ j : {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂}, πp (ordJp.symm j) = πd (ordJd.symm j)) :
    IsSOPPPackingPlan inst₂ κ₂ S₂ ℓ₂ (extendPlacement ordJp πp) := by
  have hP := partial_dominance_nrp_of_eq hTrunk ordIp ordJp hIp hJp (extendPlacement_apply ordJp πp)
    ⟨hRef.1, hRef.2.1⟩ hPackP
  have hagreeD : ∀ u : Fin m, extendPlacement ordJp πp (ordJd u).1 = πd u := fun u ↦ by
    rw [extendPlacement_of_mem ordJp πp (ordJd u).2, hCommon (ordJd u), Equiv.symm_apply_apply]
  have hD := partial_dominance_nrd_of_eq hTrunk ordId ordJd hId hJd hagreeD
    ⟨hRef.1, hRef.2.2⟩ hPackD
  exact ⟨hP.1, hP.2, hD.2⟩

/-- **Direct 2P-PDP SOPP full dominance from `IsDominatedBy`**: if a target SOPP is dominated by
a feasible reference SOPP in an identical trunk, then `IsSOPPPackingFeasible` holds for the target
SOPP. -/
theorem sopp_dominance_of_isDominatedBy {N₁ R₁ N₂ R₂ : Type*} {n m : ℕ}
    {inst₁ : PDPInstance N₁ R₁} {κ₁ : List N₁} {S₁ : Finset R₁} {ℓ₁ : ℕ}
    {inst₂ : PDPInstance N₂ R₂} {κ₂ : List N₂} {S₂ : Finset R₂} {ℓ₂ : ℕ}
    (hTrunk : inst₁.trunk = inst₂.trunk)
    (ordIp ordId : Fin n ≃ {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁})
    (ordJp ordJd : Fin m ≃ {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂})
    (hIp : ∀ a b : Fin n, a < b → nrpRel inst₁ κ₁ (ordIp a).1 (ordIp b).1)
    (hId : ∀ a b : Fin n, a < b → nrdRel inst₁ κ₁ (ordId a).1 (ordId b).1)
    (hJp : ∀ u v : Fin m, u < v → nrpRel inst₂ κ₂ (ordJp u).1 (ordJp v).1)
    (hJd : ∀ u v : Fin m, u < v → nrdRel inst₂ κ₂ (ordJd u).1 (ordJd v).1)
    {πRef : R₁ → Placement}
    (hRef : IsSOPPPackingPlan inst₁ κ₁ S₁ ℓ₁ πRef)
    (hDom : IsDominatedBy (fun i : {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁} ↦ inst₁.item i.1)
      (fun i : {r // r ∈ soppAt inst₁ κ₁ S₁ ℓ₁} ↦ πRef i.1)
      (fun j : {r // r ∈ soppAt inst₂ κ₂ S₂ ℓ₂} ↦ inst₂.item j.1)
      ordIp ordId ordJp ordJd) :
    IsSOPPPackingFeasible inst₂ κ₂ S₂ ℓ₂ := by
  obtain ⟨fp, fd, πp, πd, hPackP, hPackD, hCommon⟩ := hDom
  exact ⟨extendPlacement ordJp πp,
    sopp_dominance_of_opms hTrunk ordIp ordId ordJp ordJd hIp hId hJp hJd
      hRef hPackP hPackD hCommon⟩

/-- **Single-OPM / bi-monotone dominance criterion**: if a single bin-assignment map `g : J → I`
is monotone in both the reverse-pickup and delivery orders and a single placement
`π : J → Placement` satisfies within-bin containment, non-overlap, local NR-p, and local NR-d, then
`IsDominatedBy` holds. -/
theorem isDominatedBy_of_bimonotone {I J : Type*} {n m : ℕ}
    {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J)
    (g : J → I) (π : J → Placement)
    (hMonoP : ∀ j₁ j₂ : J, orderRel ordJp j₁ j₂ → ordIp.symm (g j₁) ≤ ordIp.symm (g j₂))
    (hMonoD : ∀ j₁ j₂ : J, orderRel ordJd j₁ j₂ → ordId.symm (g j₁) ≤ ordId.symm (g j₂))
    (hFit : ∀ j : J, (π j).FitsInRect (pieceItem j) (πRef (g j)) (binItem (g j)))
    (hNov : ∀ j₁ j₂ : J, j₁ ≠ j₂ → g j₁ = g j₂ →
      (π j₁).NonOverlapping (pieceItem j₁) (π j₂) (pieceItem j₂))
    (hNRp : ∀ j₁ j₂ : J, orderRel ordJp j₁ j₂ → g j₁ = g j₂ →
      (π j₁).RearAccessibleOver (pieceItem j₁) (π j₂) (pieceItem j₂))
    (hNRd : ∀ j₁ j₂ : J, orderRel ordJd j₁ j₂ → g j₁ = g j₂ →
      (π j₁).RearAccessibleOver (pieceItem j₁) (π j₂) (pieceItem j₂)) :
    IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd := by
  let fp : Fin m →o Fin n :=
    ⟨fun u ↦ ordIp.symm (g (ordJp u)), fun u v huv ↦ by
      rcases lt_or_eq_of_le huv with hlt | rfl
      · exact hMonoP (ordJp u) (ordJp v) ((orderRel_apply_iff ordJp u v).mpr hlt)
      · exact le_rfl⟩
  let fd : Fin m →o Fin n :=
    ⟨fun u ↦ ordId.symm (g (ordJd u)), fun u v huv ↦ by
      rcases lt_or_eq_of_le huv with hlt | rfl
      · exact hMonoD (ordJd u) (ordJd v) ((orderRel_apply_iff ordJd u v).mpr hlt)
      · exact le_rfl⟩
  refine ⟨fp, fd, π ∘ ordJp, π ∘ ordJd, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u
    change (π (ordJp u)).FitsInRect (pieceItem (ordJp u))
      (πRef (ordIp (ordIp.symm (g (ordJp u))))) (binItem (ordIp (ordIp.symm (g (ordJp u)))))
    simpa only [Equiv.apply_symm_apply] using hFit (ordJp u)
  · intro u₁ u₂ hne hfeq
    have hge : g (ordJp u₁) = g (ordJp u₂) := ordIp.symm.injective hfeq
    exact hNov (ordJp u₁) (ordJp u₂) (fun h ↦ hne (ordJp.injective h)) hge
  · intro u₁ u₂ hlt hfeq
    have hge : g (ordJp u₁) = g (ordJp u₂) := ordIp.symm.injective hfeq
    exact hNRp (ordJp u₁) (ordJp u₂) ((orderRel_apply_iff ordJp u₁ u₂).mpr hlt) hge
  · intro u
    change (π (ordJd u)).FitsInRect (pieceItem (ordJd u))
      (πRef (ordId (ordId.symm (g (ordJd u))))) (binItem (ordId (ordId.symm (g (ordJd u)))))
    simpa only [Equiv.apply_symm_apply] using hFit (ordJd u)
  · intro u₁ u₂ hne hfeq
    have hge : g (ordJd u₁) = g (ordJd u₂) := ordId.symm.injective hfeq
    exact hNov (ordJd u₁) (ordJd u₂) (fun h ↦ hne (ordJd.injective h)) hge
  · intro u₁ u₂ hlt hfeq
    have hge : g (ordJd u₁) = g (ordJd u₂) := ordId.symm.injective hfeq
    exact hNRd (ordJd u₁) (ordJd u₂) ((orderRel_apply_iff ordJd u₁ u₂).mpr hlt) hge
  · intro j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- **Bi-monotone full dominance theorem**: a single bi-monotone bin assignment `g : J → I` and
within-bin feasible placement `π : J → Placement` directly certify simultaneous global (P1), (P2),
NR-p, and NR-d feasibility of `π`. -/
theorem sequence_aware_dominance_of_bimonotone {I J : Type*} [Fintype I] [Fintype J] {n m : ℕ}
    {B : RectBin} {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J)
    (g : J → I) (π : J → Placement)
    (hRefGeom : IsGeomFeasibleOn B binItem Finset.univ πRef)
    (hRefNRp : SatisfiesNR binItem Finset.univ (orderRel ordIp) πRef)
    (hRefNRd : SatisfiesNR binItem Finset.univ (orderRel ordId) πRef)
    (hMonoP : ∀ j₁ j₂ : J, orderRel ordJp j₁ j₂ → ordIp.symm (g j₁) ≤ ordIp.symm (g j₂))
    (hMonoD : ∀ j₁ j₂ : J, orderRel ordJd j₁ j₂ → ordId.symm (g j₁) ≤ ordId.symm (g j₂))
    (hFit : ∀ j : J, (π j).FitsInRect (pieceItem j) (πRef (g j)) (binItem (g j)))
    (hNov : ∀ j₁ j₂ : J, j₁ ≠ j₂ → g j₁ = g j₂ →
      (π j₁).NonOverlapping (pieceItem j₁) (π j₂) (pieceItem j₂))
    (hNRp : ∀ j₁ j₂ : J, orderRel ordJp j₁ j₂ → g j₁ = g j₂ →
      (π j₁).RearAccessibleOver (pieceItem j₁) (π j₂) (pieceItem j₂))
    (hNRd : ∀ j₁ j₂ : J, orderRel ordJd j₁ j₂ → g j₁ = g j₂ →
      (π j₁).RearAccessibleOver (pieceItem j₁) (π j₂) (pieceItem j₂)) :
    IsGeomFeasibleOn B pieceItem Finset.univ π ∧
      SatisfiesNR pieceItem Finset.univ (orderRel ordJp) π ∧
      SatisfiesNR pieceItem Finset.univ (orderRel ordJd) π := by
  let fp : Fin m →o Fin n :=
    ⟨fun u ↦ ordIp.symm (g (ordJp u)), fun u v huv ↦ by
      rcases lt_or_eq_of_le huv with hlt | rfl
      · exact hMonoP (ordJp u) (ordJp v) ((orderRel_apply_iff ordJp u v).mpr hlt)
      · exact le_rfl⟩
  let fd : Fin m →o Fin n :=
    ⟨fun u ↦ ordId.symm (g (ordJd u)), fun u v huv ↦ by
      rcases lt_or_eq_of_le huv with hlt | rfl
      · exact hMonoD (ordJd u) (ordJd v) ((orderRel_apply_iff ordJd u v).mpr hlt)
      · exact le_rfl⟩
  have hPackP : IsWithinBinNRPacking (binItem ∘ ordIp) (πRef ∘ ordIp)
      (pieceItem ∘ ordJp) fp (π ∘ ordJp) :=
    ⟨⟨fun u ↦ by
        change (π (ordJp u)).FitsInRect (pieceItem (ordJp u))
          (πRef (ordIp (ordIp.symm (g (ordJp u))))) (binItem (ordIp (ordIp.symm (g (ordJp u)))))
        simpa only [Equiv.apply_symm_apply] using hFit (ordJp u),
      fun u₁ u₂ hne hfeq ↦ hNov (ordJp u₁) (ordJp u₂) (fun h ↦ hne (ordJp.injective h))
        (ordIp.symm.injective hfeq)⟩,
     fun u₁ u₂ hlt hfeq ↦ hNRp (ordJp u₁) (ordJp u₂) ((orderRel_apply_iff ordJp u₁ u₂).mpr hlt)
       (ordIp.symm.injective hfeq)⟩
  have hPackD : IsWithinBinNRPacking (binItem ∘ ordId) (πRef ∘ ordId)
      (pieceItem ∘ ordJd) fd (π ∘ ordJd) :=
    ⟨⟨fun u ↦ by
        change (π (ordJd u)).FitsInRect (pieceItem (ordJd u))
          (πRef (ordId (ordId.symm (g (ordJd u))))) (binItem (ordId (ordId.symm (g (ordJd u)))))
        simpa only [Equiv.apply_symm_apply] using hFit (ordJd u),
      fun u₁ u₂ hne hfeq ↦ hNov (ordJd u₁) (ordJd u₂) (fun h ↦ hne (ordJd.injective h))
        (ordId.symm.injective hfeq)⟩,
     fun u₁ u₂ hlt hfeq ↦ hNRd (ordJd u₁) (ordJd u₂) ((orderRel_apply_iff ordJd u₁ u₂).mpr hlt)
       (ordId.symm.injective hfeq)⟩
  have hres := sequence_aware_dominance_of_opms ordIp ordId ordJp ordJd hRefGeom hRefNRp hRefNRd
    hPackP hPackD (fun j ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply])
  have hpi : (fun j : J ↦ (π ∘ ordJp) (ordJp.symm j)) = π := by
    funext j; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  simpa only [hpi] using hres

end FullDominance

/-! ### 4. Necessary Descriptor Conditions and Zero-False-Negative Retrieval -/

section DescriptorNecessaryConditions

/-- Total item area descriptor `A(ψ)` for a finite set `s` of rectangular items. -/
noncomputable def soppTotalArea {ι : Type*} (item : ι → RectItem) (s : Finset ι) : ℝ :=
  totalItemArea s (fun i ↦ (item i).width) (fun i ↦ (item i).length)

/-- Function-level unfolding of `PackingPDP.soppTotalArea`. -/
theorem soppTotalArea_def {ι : Type*} (item : ι → RectItem) :
    soppTotalArea item = fun s ↦ totalItemArea s (fun i ↦ (item i).width)
      (fun i ↦ (item i).length) := rfl

/-- Pointwise evaluation of `PackingPDP.soppTotalArea`. -/
@[simp, grind =] theorem soppTotalArea_apply {ι : Type*} (item : ι → RectItem) (s : Finset ι) :
    soppTotalArea item s = ∑ i ∈ s, (item i).area := by
  simp only [soppTotalArea, totalItemArea_apply, RectItem.area_def]

/-- Maximum item side-length descriptor `S(ψ)` for a finite set `s` of rectangular items. -/
noncomputable def soppMaxSide {ι : Type*} (item : ι → RectItem) (s : Finset ι) : ℝ :=
  maxItemSide s (fun i ↦ (item i).width) (fun i ↦ (item i).length)

/-- Function-level unfolding of `PackingPDP.soppMaxSide`. -/
theorem soppMaxSide_def {ι : Type*} (item : ι → RectItem) :
    soppMaxSide item = fun s ↦ maxItemSide s (fun i ↦ (item i).width)
      (fun i ↦ (item i).length) := rfl

/-- Pointwise evaluation of `PackingPDP.soppMaxSide` in terms of `PackingPDP.maxItemSide`. -/
@[simp, grind =] theorem soppMaxSide_apply {ι : Type*} (item : ι → RectItem) (s : Finset ι) :
    soppMaxSide item s = maxItemSide s (fun i ↦ (item i).width) (fun i ↦ (item i).length) := rfl

/-- Maximum single-item area descriptor `M(ψ)` for a finite set `s` of rectangular items. -/
noncomputable def soppMaxItemArea {ι : Type*} (item : ι → RectItem) (s : Finset ι) : ℝ :=
  maxItemArea s (fun i ↦ (item i).width) (fun i ↦ (item i).length)

/-- Function-level unfolding of `PackingPDP.soppMaxItemArea`. -/
theorem soppMaxItemArea_def {ι : Type*} (item : ι → RectItem) :
    soppMaxItemArea item = fun s ↦ maxItemArea s (fun i ↦ (item i).width)
      (fun i ↦ (item i).length) := rfl

/-- Pointwise evaluation of `PackingPDP.soppMaxItemArea` in terms of `PackingPDP.maxItemArea`. -/
@[simp, grind =] theorem soppMaxItemArea_apply {ι : Type*} (item : ι → RectItem) (s : Finset ι) :
    soppMaxItemArea item s = maxItemArea s (fun i ↦ (item i).width) (fun i ↦ (item i).length) := rfl

/-- Re-indexing invariance of `PackingPDP.soppTotalArea` along a sequence bijection
`ord : Fin n ≃ {i // i ∈ s}`. -/
theorem soppTotalArea_reindex {ι : Type*} {n : ℕ} (item : ι → RectItem) {s : Finset ι}
    (ord : Fin n ≃ {i // i ∈ s}) :
    soppTotalArea (fun a ↦ item (ord a).1) Finset.univ = soppTotalArea item s := by
  rw [soppTotalArea_apply, soppTotalArea_apply]
  refine Finset.sum_bij (fun a _ ↦ (ord a).1) (fun a _ ↦ (ord a).2)
    (fun a _ b _ h ↦ ord.injective (Subtype.ext h))
    (fun i hi ↦ ⟨ord.symm ⟨i, hi⟩, Finset.mem_univ _,
      congrArg Subtype.val (ord.apply_symm_apply _)⟩)
    (fun _ _ ↦ rfl)

/-- Re-indexing invariance of `PackingPDP.soppMaxSide` along a sequence bijection
`ord : Fin n ≃ {i // i ∈ s}`. -/
theorem soppMaxSide_reindex {ι : Type*} {n : ℕ} (item : ι → RectItem) {s : Finset ι}
    (ord : Fin n ≃ {i // i ∈ s}) :
    soppMaxSide (fun a ↦ item (ord a).1) Finset.univ = soppMaxSide item s := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hs
    have hfin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨ord.symm ⟨i₀, hi₀⟩, Finset.mem_univ _⟩
    rw [soppMaxSide_apply, soppMaxSide_apply, maxItemSide_of_nonempty hfin,
      maxItemSide_of_nonempty ⟨i₀, hi₀⟩]
    apply le_antisymm
    · refine Finset.sup'_le hfin _ fun a _ ↦ ?_
      exact Finset.le_sup' (fun i ↦ max (item i).width (item i).length) (ord a).2
    · refine Finset.sup'_le ⟨i₀, hi₀⟩ _ fun i hi ↦ ?_
      have hle := Finset.le_sup'
        (f := fun a : Fin n ↦ max (item (ord a).1).width (item (ord a).1).length)
        (Finset.mem_univ (ord.symm ⟨i, hi⟩))
      simpa only [Equiv.apply_symm_apply] using hle
  · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hfinempty : (Finset.univ : Finset (Fin n)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a _
      exact hs ⟨(ord a).1, (ord a).2⟩
    have hlhs : soppMaxSide (fun a ↦ item (ord a).1) Finset.univ = 0 := by
      rw [soppMaxSide_apply, hfinempty, maxItemSide_empty]
    have hrhs : soppMaxSide item s = 0 := by
      rw [soppMaxSide_apply, hsempty, maxItemSide_empty]
    exact hlhs.trans hrhs.symm

/-- Re-indexing invariance of `PackingPDP.soppMaxItemArea` along a sequence bijection
`ord : Fin n ≃ {i // i ∈ s}`. -/
theorem soppMaxItemArea_reindex {ι : Type*} {n : ℕ} (item : ι → RectItem) {s : Finset ι}
    (ord : Fin n ≃ {i // i ∈ s}) :
    soppMaxItemArea (fun a ↦ item (ord a).1) Finset.univ = soppMaxItemArea item s := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hs
    have hfin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨ord.symm ⟨i₀, hi₀⟩, Finset.mem_univ _⟩
    rw [soppMaxItemArea_apply, soppMaxItemArea_apply, maxItemArea_of_nonempty hfin,
      maxItemArea_of_nonempty ⟨i₀, hi₀⟩]
    apply le_antisymm
    · refine Finset.sup'_le hfin _ fun a _ ↦ ?_
      exact Finset.le_sup' (fun i ↦ (item i).width * (item i).length) (ord a).2
    · refine Finset.sup'_le ⟨i₀, hi₀⟩ _ fun i hi ↦ ?_
      have hle := Finset.le_sup'
        (f := fun a : Fin n ↦ (item (ord a).1).width * (item (ord a).1).length)
        (Finset.mem_univ (ord.symm ⟨i, hi⟩))
      simpa only [Equiv.apply_symm_apply] using hle
  · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hfinempty : (Finset.univ : Finset (Fin n)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a _
      exact hs ⟨(ord a).1, (ord a).2⟩
    have hlhs : soppMaxItemArea (fun a ↦ item (ord a).1) Finset.univ = 0 := by
      rw [soppMaxItemArea_apply, hfinempty, maxItemArea_empty]
    have hrhs : soppMaxItemArea item s = 0 := by
      rw [soppMaxItemArea_apply, hsempty, maxItemArea_empty]
    exact hlhs.trans hrhs.symm

/-- **Necessary condition 1 (total item area)**: geometric within-bin packing along an OPM `f`
implies `soppTotalArea pieceItem Finset.univ ≤ soppTotalArea binItem Finset.univ`. -/
theorem totalArea_le_of_withinBinGeomPacking {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement}
    (hPiece : ∀ j : Fin m, (pieceItem j).IsNonneg)
    (hBin : ∀ i : Fin n, (binItem i).IsNonneg)
    (hPack : IsWithinBinGeomPacking binItem πRef pieceItem f π) :
    soppTotalArea pieceItem Finset.univ ≤ soppTotalArea binItem Finset.univ := by
  refine totalItemArea_le_of_binFit (f := f) (fun j _ ↦ Finset.mem_univ (f j)) fun i _ ↦ ?_
  have hsum := sum_area_le_of_fitsInRect
    (item := pieceItem) (J := Finset.univ.filter fun j : Fin m ↦ f j = i)
    (q := πRef i) (binIt := binItem i) (π := π)
    (fun j hj ↦ by
      have hfj : f j = i := (Finset.mem_filter.mp hj).2
      rw [← hfj]
      exact hPack.1 j)
    (fun j₁ hj₁ j₂ hj₂ hne ↦
      hPack.2 j₁ j₂ hne ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm))
    (fun j _ ↦ hPiece j) (hBin i)
  refine le_trans (le_of_eq ?_) (le_trans hsum (le_of_eq (RectItem.area_def (binItem i))))
  refine Finset.sum_congr ?_ (fun j _ ↦ (RectItem.area_def (pieceItem j)).symm)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Necessary condition 2 (maximum item side length)**: geometric within-bin packing along an OPM
`f` implies `soppMaxSide pieceItem Finset.univ ≤ soppMaxSide binItem Finset.univ`. -/
theorem maxSide_le_of_withinBinGeomPacking {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement}
    (hBin : ∀ i : Fin n, (binItem i).IsNonneg)
    (hPack : IsWithinBinGeomPacking binItem πRef pieceItem f π) :
    soppMaxSide pieceItem Finset.univ ≤ soppMaxSide binItem Finset.univ := by
  refine maxItemSide_le_of_binFit (f := f) (fun j _ ↦ Finset.mem_univ (f j))
    (fun i _ ↦ le_max_of_le_left (hBin i).1) fun j _ ↦ ?_
  simpa only [RectItem.maxSide_def] using (hPack.1 j).maxSide_le

/-- **Necessary condition 3 (maximum single-item area)**: geometric within-bin packing along an OPM
`f` implies `soppMaxItemArea pieceItem Finset.univ ≤ soppMaxItemArea binItem Finset.univ`. -/
theorem maxItemArea_le_of_withinBinGeomPacking {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {f : Fin m →o Fin n} {π : Fin m → Placement}
    (hPiece : ∀ j : Fin m, (pieceItem j).IsNonneg)
    (hBin : ∀ i : Fin n, (binItem i).IsNonneg)
    (hPack : IsWithinBinGeomPacking binItem πRef pieceItem f π) :
    soppMaxItemArea pieceItem Finset.univ ≤ soppMaxItemArea binItem Finset.univ := by
  rw [soppMaxItemArea_apply, soppMaxItemArea_apply]
  by_cases hne : (Finset.univ : Finset (Fin m)).Nonempty
  · rw [maxItemArea_of_nonempty hne]
    refine Finset.sup'_le hne _ fun j _ ↦ ?_
    have hle : (pieceItem j).width * (pieceItem j).length ≤
        (binItem (f j)).width * (binItem (f j)).length := by
      simpa only [RectItem.area_def] using (hPack.1 j).area_le (hPiece j)
    exact le_trans hle (le_maxItemArea (w := fun i ↦ (binItem i).width)
      (h := fun i ↦ (binItem i).length) (Finset.mem_univ (f j)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, maxItemArea_empty]
    exact maxItemArea_nonneg (fun i _ ↦ (hBin i).1) (fun i _ ↦ (hBin i).2)

/-- **Contrapositive prescreening elimination (within-bin packing)**: if any of the three aggregate
descriptors `A`, `S`, or `M` of the reference bins is strictly smaller than that of the pieces, no
OPM `f` and placement `π` can satisfy `IsWithinBinGeomPacking`. -/
theorem not_withinBinGeomPacking_of_descriptor_lt {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem}
    (hPiece : ∀ j : Fin m, (pieceItem j).IsNonneg)
    (hBin : ∀ i : Fin n, (binItem i).IsNonneg)
    (hlt : soppTotalArea binItem Finset.univ < soppTotalArea pieceItem Finset.univ ∨
      soppMaxSide binItem Finset.univ < soppMaxSide pieceItem Finset.univ ∨
      soppMaxItemArea binItem Finset.univ < soppMaxItemArea pieceItem Finset.univ)
    (f : Fin m →o Fin n) (π : Fin m → Placement) :
    ¬ IsWithinBinGeomPacking binItem πRef pieceItem f π := by
  intro hPack
  rcases hlt with hA | hS | hM
  · exact not_le_of_gt hA (totalArea_le_of_withinBinGeomPacking hPiece hBin hPack)
  · exact not_le_of_gt hS (maxSide_le_of_withinBinGeomPacking hBin hPack)
  · exact not_le_of_gt hM (maxItemArea_le_of_withinBinGeomPacking hPiece hBin hPack)

/-- **Contrapositive prescreening elimination (full dominance)**: if any of the three aggregate
descriptors `A`, `S`, or `M` of reference SOPP `I` is strictly smaller than that of target SOPP
`J`, then `I` cannot sequence-aware dominate `J`. -/
theorem not_isDominatedBy_of_descriptor_lt {I J : Type*} {n m : ℕ}
    {binItem : I → RectItem} {πRef : I → Placement} {pieceItem : J → RectItem}
    (ordIp ordId : Fin n ≃ I) (ordJp ordJd : Fin m ≃ J)
    (hPiece : ∀ j : J, (pieceItem j).IsNonneg)
    (hBin : ∀ i : I, (binItem i).IsNonneg)
    (hlt : soppTotalArea (binItem ∘ ordIp) Finset.univ <
        soppTotalArea (pieceItem ∘ ordJp) Finset.univ ∨
      soppMaxSide (binItem ∘ ordIp) Finset.univ <
        soppMaxSide (pieceItem ∘ ordJp) Finset.univ ∨
      soppMaxItemArea (binItem ∘ ordIp) Finset.univ <
        soppMaxItemArea (pieceItem ∘ ordJp) Finset.univ) :
    ¬ IsDominatedBy binItem πRef pieceItem ordIp ordId ordJp ordJd := by
  rintro ⟨fp, _, πp, _, hPackP, _, _⟩
  exact not_withinBinGeomPacking_of_descriptor_lt
    (fun j ↦ hPiece (ordJp j)) (fun i ↦ hBin (ordIp i)) hlt fp πp hPackP.1

/-- **Zero-false-negative candidate retrieval (from within-bin geometric packing)**: for any
repository `repo` and positive bucket widths `ΔA, ΔS, ΔM > 0`, every verified SOPP `r ∈ repo` that
geometrically embeds an unverified SOPP `ψ` via an OPM is retained in `retrievedCandidates`. -/
theorem mem_retrievedCandidates_of_withinBinGeomPacking {α ι : Type*} {n m : ℕ}
    {repo : Finset α} (items : α → Finset ι) (item : ι → RectItem)
    {ΔA ΔS ΔM : ℝ} {ψ r : α}
    (hr : r ∈ repo) (hΔA : 0 < ΔA) (hΔS : 0 < ΔS) (hΔM : 0 < ΔM)
    (hψ : ∀ j ∈ items ψ, (item j).IsNonneg) (hrnn : ∀ i ∈ items r, (item i).IsNonneg)
    (ordI : Fin n ≃ {i // i ∈ items r}) (ordJ : Fin m ≃ {j // j ∈ items ψ})
    {πRef : Fin n → Placement} {f : Fin m →o Fin n} {π : Fin m → Placement}
    (hPack : IsWithinBinGeomPacking (fun a ↦ item (ordI a).1) πRef (fun u ↦ item (ordJ u).1) f π) :
    r ∈ retrievedCandidates repo
      (fun s ↦ soppTotalArea item (items s))
      (fun s ↦ soppMaxSide item (items s))
      (fun s ↦ soppMaxItemArea item (items s))
      ΔA ΔS ΔM ψ := by
  have hA : soppTotalArea item (items ψ) ≤ soppTotalArea item (items r) := by
    rw [← soppTotalArea_reindex item ordJ, ← soppTotalArea_reindex item ordI]
    exact totalArea_le_of_withinBinGeomPacking
      (fun u ↦ hψ _ (ordJ u).2) (fun a ↦ hrnn _ (ordI a).2) hPack
  have hS : soppMaxSide item (items ψ) ≤ soppMaxSide item (items r) := by
    rw [← soppMaxSide_reindex item ordJ, ← soppMaxSide_reindex item ordI]
    exact maxSide_le_of_withinBinGeomPacking (fun a ↦ hrnn _ (ordI a).2) hPack
  have hM : soppMaxItemArea item (items ψ) ≤ soppMaxItemArea item (items r) := by
    rw [← soppMaxItemArea_reindex item ordJ, ← soppMaxItemArea_reindex item ordI]
    exact maxItemArea_le_of_withinBinGeomPacking
      (fun u ↦ hψ _ (ordJ u).2) (fun a ↦ hrnn _ (ordI a).2) hPack
  exact mem_retrievedCandidates_of_le hr hΔA hΔS hΔM hA hS hM

/-- **Zero-false-negative candidate retrieval (from full dominance)**: for any repository `repo`
and positive bucket widths `ΔA, ΔS, ΔM > 0`, every verified SOPP `r ∈ repo` that sequence-aware
dominates an unverified SOPP `ψ` is guaranteed to appear in `retrievedCandidates`. -/
theorem mem_retrievedCandidates_of_dominates {α ι : Type*} {n m : ℕ}
    {repo : Finset α} (items : α → Finset ι) (item : ι → RectItem)
    {ΔA ΔS ΔM : ℝ} {ψ r : α}
    (hr : r ∈ repo) (hΔA : 0 < ΔA) (hΔS : 0 < ΔS) (hΔM : 0 < ΔM)
    (hψ : ∀ j ∈ items ψ, (item j).IsNonneg) (hrnn : ∀ i ∈ items r, (item i).IsNonneg)
    (ordIp ordId : Fin n ≃ {i // i ∈ items r}) (ordJp ordJd : Fin m ≃ {j // j ∈ items ψ})
    {πRef : {i // i ∈ items r} → Placement}
    (hDom : IsDominatedBy (fun i : {i // i ∈ items r} ↦ item i.1) πRef
      (fun j : {j // j ∈ items ψ} ↦ item j.1) ordIp ordId ordJp ordJd) :
    r ∈ retrievedCandidates repo
      (fun s ↦ soppTotalArea item (items s))
      (fun s ↦ soppMaxSide item (items s))
      (fun s ↦ soppMaxItemArea item (items s))
      ΔA ΔS ΔM ψ := by
  obtain ⟨fp, _, πp, _, hPackP, _, _⟩ := hDom
  exact mem_retrievedCandidates_of_withinBinGeomPacking items item hr hΔA hΔS hΔM hψ hrnn
    ordIp ordJp hPackP.1

end DescriptorNecessaryConditions

/-! ### 5. Concrete Non-Vacuity and Partial-vs-Full Separation Witnesses -/

section ConcreteWitness

/-- Vehicle trunk `40 × 20` for the concrete partial-vs-full dominance separation witness. -/
def witnessTrunk : RectBin := ⟨40, 20⟩

/-- Three positive-dimension reference bin items for SOPP1 (`16 × 10`, `16 × 10`, and `16 × 16`). -/
def witnessBinItem : Fin 3 → RectItem
  | 0 => ⟨16, 10⟩
  | 1 => ⟨16, 10⟩
  | 2 => ⟨16, 16⟩

/-- Reference packing plan for SOPP1 in the `40 × 20` trunk: bin `0` at rear-left `[0,16]×[10,20]`,
bin `1` at front-left `[0,16]×[0,10]`, and bin `2` at right `[20,36]×[0,16]`. -/
def witnessBinRef : Fin 3 → Placement
  | 0 => ⟨0, 10, false⟩
  | 1 => ⟨0, 0, false⟩
  | 2 => ⟨20, 0, false⟩

/-- Reverse-pickup indexing `[2, 0, 1]` of SOPP1 reference bins. -/
def witnessBinOrdIp : Fin 3 ≃ Fin 3 where
  toFun | 0 => 2 | 1 => 0 | 2 => 1
  invFun | 0 => 1 | 1 => 2 | 2 => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Delivery-order indexing `[0, 1, 2]` of SOPP1 reference bins. -/
def witnessBinOrdId : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)

/-- Three positive-dimension piece items for SOPP2 (`12 × 8`, `10 × 6`, and `14 × 8`). -/
def witnessPieceItem : Fin 3 → RectItem
  | 0 => ⟨12, 8⟩
  | 1 => ⟨10, 6⟩
  | 2 => ⟨14, 8⟩

/-- Reverse-pickup indexing `[1, 2, 0]` of SOPP2 pieces (piece `1` loaded last, piece `0` first). -/
def witnessPieceOrdJp : Fin 3 ≃ Fin 3 where
  toFun | 0 => 1 | 1 => 2 | 2 => 0
  invFun | 0 => 2 | 1 => 0 | 2 => 1
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Delivery-order indexing `[0, 1, 2]` of SOPP2 pieces (piece `0` delivered first, `2` last). -/
def witnessPieceOrdJd : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)

/-- Delivery-order OPM `[0, 1, 2]` witnessing partial NR-d dominance for `witnessPartialPlan`. -/
def witnessPartialFd : Fin 3 →o Fin 3 :=
  OrderHom.ofAdjacent (fun j : Fin 3 ↦ j) (fun i : Fin 2 ↦ by fin_cases i <;> decide)

/-- Partial-dominance realization `π₁` for SOPP2: satisfies (P1), (P2), and NR-d, but violates
NR-p because piece `1` is placed in front of piece `0` despite being picked up later. -/
def witnessPartialPlan : Fin 3 → Placement
  | 0 => ⟨0, 10, false⟩
  | 1 => ⟨0, 0, false⟩
  | 2 => ⟨20, 0, false⟩

/-- Reverse-pickup OPM `[0, 0, 1]` (mapping pieces `1, 2` to bin `2` and piece `0` to bin `0`)
for full dominance of SOPP2. -/
def witnessFullFp : Fin 3 →o Fin 3 :=
  OrderHom.ofAdjacent (fun j : Fin 3 ↦ match j with | 0 => 0 | 1 => 0 | 2 => 1)
    (fun i : Fin 2 ↦ by fin_cases i <;> decide)

/-- Delivery-order OPM `[0, 2, 2]` (mapping piece `0` to bin `0` and pieces `1, 2` to bin `2`)
for full dominance of SOPP2. -/
def witnessFullFd : Fin 3 →o Fin 3 :=
  OrderHom.ofAdjacent (fun j : Fin 3 ↦ match j with | 0 => 0 | 1 => 2 | 2 => 2)
    (fun i : Fin 2 ↦ by fin_cases i <;> decide)

/-- Full-dominance common realization `π*` for SOPP2: piece `0` in bin `0` at `(0, 10)`, piece `1`
in the rear of bin `2` at `(20, 8)`, and piece `2` in the front of bin `2` at `(20, 0)`. -/
def witnessFullPlan : Fin 3 → Placement
  | 0 => ⟨0, 10, false⟩
  | 1 => ⟨20, 8, false⟩
  | 2 => ⟨20, 0, false⟩

/-- All reference bin items and piece items in the concrete witness have strictly positive
dimensions. -/
theorem witness_items_positive :
    (∀ i : Fin 3, (witnessBinItem i).IsPositive) ∧
      (∀ j : Fin 3, (witnessPieceItem j).IsPositive) := by
  constructor
  · intro i; fin_cases i <;> simp [witnessBinItem]
  · intro j; fin_cases j <;> simp [witnessPieceItem]

/-- The reference packing plan `witnessBinRef` for SOPP1 is feasible under (P1), (P2), NR-p
(`witnessBinOrdIp`), and NR-d (`witnessBinOrdId`) in `witnessTrunk`. -/
theorem witnessBinRef_feasible :
    IsGeomFeasibleOn witnessTrunk witnessBinItem Finset.univ witnessBinRef ∧
      SatisfiesNR witnessBinItem Finset.univ (orderRel witnessBinOrdIp) witnessBinRef ∧
      SatisfiesNR witnessBinItem Finset.univ (orderRel witnessBinOrdId) witnessBinRef := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i _
    fin_cases i <;>
      simp [witnessTrunk, witnessBinItem, witnessBinRef, Placement.fitsInBin_iff] <;> norm_num
  · intro i₁ _ i₂ _ hne
    fin_cases i₁ <;> fin_cases i₂ <;>
      (first
        | exact absurd rfl hne
        | (simp only [witnessBinItem, witnessBinRef, Placement.nonOverlapping_iff,
            Placement.effWidth_false, Placement.effLength_false]; norm_num))
  · intro i₁ _ i₂ _ hrel
    rw [orderRel_iff] at hrel
    fin_cases i₁ <;> fin_cases i₂ <;>
      (first
        | (exfalso; revert hrel; decide)
        | (simp only [witnessBinItem, witnessBinRef, Placement.rearAccessibleOver_iff,
            Placement.effWidth_false, Placement.effLength_false]; norm_num))
  · intro i₁ _ i₂ _ hrel
    rw [orderRel_iff] at hrel
    fin_cases i₁ <;> fin_cases i₂ <;>
      (first
        | (exfalso; revert hrel; decide)
        | (simp only [witnessBinItem, witnessBinRef, Placement.rearAccessibleOver_iff,
            Placement.effWidth_false, Placement.effLength_false]; norm_num))

/-- `witnessPartialPlan` satisfies within-bin NR-d packing under `witnessPartialFd`. -/
theorem witnessPartial_isWithinBinNRPacking :
    IsWithinBinNRPacking (witnessBinItem ∘ witnessBinOrdId) (witnessBinRef ∘ witnessBinOrdId)
      (witnessPieceItem ∘ witnessPieceOrdJd) witnessPartialFd
      (witnessPartialPlan ∘ witnessPieceOrdJd) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;>
      (simp only [Function.comp_apply, witnessBinOrdId, witnessPieceOrdJd, Equiv.refl_apply,
        witnessPartialFd, OrderHom.ofAdjacent_apply, witnessBinItem, witnessBinRef,
        witnessPieceItem, witnessPartialPlan, Placement.fitsInRect_iff,
        Placement.effWidth_false, Placement.effLength_false]; norm_num)
  · intro j₁ j₂ hne hfeq
    exact absurd hfeq hne
  · intro j₁ j₂ hlt hfeq
    exact absurd hfeq (ne_of_lt hlt)

/-- **Partial-vs-full dominance separation**: `witnessPartialPlan` is certified partially feasible
under (P1), (P2), and NR-d via `partial_dominance_of_opm`, yet strictly violates NR-p under
`witnessPieceOrdJp`. -/
theorem witnessPartial_nrd_and_not_nrp :
    IsPartialCPFeasibleOn witnessTrunk witnessPieceItem Finset.univ
        (orderRel witnessPieceOrdJd) witnessPartialPlan ∧
      ¬ SatisfiesNR witnessPieceItem Finset.univ (orderRel witnessPieceOrdJp)
          witnessPartialPlan := by
  refine ⟨?_, ?_⟩
  · have hP := partial_dominance_of_opm
      (partialCPFeasible_univ_of_equiv witnessBinOrdId
        ⟨witnessBinRef_feasible.1, witnessBinRef_feasible.2.2⟩)
      witnessPartial_isWithinBinNRPacking
    exact partialCPFeasible_of_univ_equiv witnessPieceOrdJd (fun _ ↦ rfl) hP
  · intro hnrp
    have hrel : orderRel witnessPieceOrdJp (1 : Fin 3) (0 : Fin 3) := by
      rw [orderRel_iff]; decide
    have hacc := hnrp 1 (Finset.mem_univ _) 0 (Finset.mem_univ _) hrel
    simp only [witnessPieceItem, witnessPartialPlan, Placement.rearAccessibleOver_iff,
      Placement.effWidth_false, Placement.effLength_false] at hacc
    norm_num at hacc

/-- `witnessFullFp`, `witnessFullFd`, and `witnessFullPlan` witness full sequence-aware dominance
`IsDominatedBy` of SOPP2 by SOPP1. -/
theorem witnessFull_isDominatedBy :
    IsDominatedBy witnessBinItem witnessBinRef witnessPieceItem
      witnessBinOrdIp witnessBinOrdId witnessPieceOrdJp witnessPieceOrdJd := by
  let g : Fin 3 → Fin 3 := fun j ↦ match j with | 0 => 0 | 1 => 2 | 2 => 2
  refine isDominatedBy_of_bimonotone
    witnessBinOrdIp witnessBinOrdId witnessPieceOrdJp witnessPieceOrdJd g witnessFullPlan
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro j₁ j₂ hrel
    rw [orderRel_iff] at hrel
    fin_cases j₁ <;> fin_cases j₂ <;> (first | (exfalso; revert hrel; decide) | decide)
  · intro j₁ j₂ hrel
    rw [orderRel_iff] at hrel
    fin_cases j₁ <;> fin_cases j₂ <;> (first | (exfalso; revert hrel; decide) | decide)
  · intro j
    fin_cases j <;>
      (simp only [g, witnessBinItem, witnessBinRef, witnessPieceItem, witnessFullPlan,
        Placement.fitsInRect_iff, Placement.effWidth_false, Placement.effLength_false]; norm_num)
  · intro j₁ j₂ hne hge
    fin_cases j₁ <;> fin_cases j₂ <;>
      (first
        | exact absurd rfl hne
        | (exfalso; revert hge; decide)
        | (simp only [witnessPieceItem, witnessFullPlan, Placement.nonOverlapping_iff,
            Placement.effWidth_false, Placement.effLength_false]; norm_num))
  · intro j₁ j₂ hrel hge
    rw [orderRel_iff] at hrel
    fin_cases j₁ <;> fin_cases j₂ <;>
      (first
        | (exfalso; revert hrel; decide)
        | (exfalso; revert hge; decide)
        | (simp only [witnessPieceItem, witnessFullPlan, Placement.rearAccessibleOver_iff,
            Placement.effWidth_false, Placement.effLength_false]; norm_num))
  · intro j₁ j₂ hrel hge
    rw [orderRel_iff] at hrel
    fin_cases j₁ <;> fin_cases j₂ <;>
      (first
        | (exfalso; revert hrel; decide)
        | (exfalso; revert hge; decide)
        | (simp only [witnessPieceItem, witnessFullPlan, Placement.rearAccessibleOver_iff,
            Placement.effWidth_false, Placement.effLength_false]; norm_num))

/-- Via `sequence_aware_dominance_of_opms` on `witnessFullFp` and `witnessFullFd`, `witnessFullPlan`
simultaneously satisfies (P1), (P2), NR-p, and NR-d in `witnessTrunk`. -/
theorem witnessFull_feasible :
    IsGeomFeasibleOn witnessTrunk witnessPieceItem Finset.univ witnessFullPlan ∧
      SatisfiesNR witnessPieceItem Finset.univ (orderRel witnessPieceOrdJp) witnessFullPlan ∧
      SatisfiesNR witnessPieceItem Finset.univ (orderRel witnessPieceOrdJd) witnessFullPlan := by
  have hPackP : IsWithinBinNRPacking (witnessBinItem ∘ witnessBinOrdIp)
      (witnessBinRef ∘ witnessBinOrdIp) (witnessPieceItem ∘ witnessPieceOrdJp)
      witnessFullFp (witnessFullPlan ∘ witnessPieceOrdJp) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u; fin_cases u <;>
        (simp only [Function.comp_apply, witnessFullFp, OrderHom.ofAdjacent_apply,
          witnessBinOrdIp, witnessPieceOrdJp, witnessBinItem, witnessBinRef,
          witnessPieceItem, witnessFullPlan, Placement.fitsInRect_iff]
         norm_num [Placement.effWidth_def, Placement.effLength_def])
    · intro u₁ u₂ hne hfeq; fin_cases u₁ <;> fin_cases u₂ <;>
        (first | exact absurd rfl hne | (exfalso; revert hfeq; decide) |
          (simp only [Function.comp_apply, witnessPieceOrdJp, witnessPieceItem, witnessFullPlan,
            Placement.nonOverlapping_iff]
           norm_num [Placement.effWidth_def, Placement.effLength_def]))
    · intro u₁ u₂ hlt hfeq; fin_cases u₁ <;> fin_cases u₂ <;>
        (first | (exfalso; revert hlt; decide) | (exfalso; revert hfeq; decide) |
          (simp only [Function.comp_apply, witnessPieceOrdJp, witnessPieceItem, witnessFullPlan,
            Placement.rearAccessibleOver_iff]
           norm_num [Placement.effWidth_def, Placement.effLength_def]))
  have hPackD : IsWithinBinNRPacking (witnessBinItem ∘ witnessBinOrdId)
      (witnessBinRef ∘ witnessBinOrdId) (witnessPieceItem ∘ witnessPieceOrdJd)
      witnessFullFd (witnessFullPlan ∘ witnessPieceOrdJd) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u; fin_cases u <;>
        (simp only [Function.comp_apply, witnessFullFd, OrderHom.ofAdjacent_apply,
          witnessBinOrdId, witnessPieceOrdJd, Equiv.refl_apply, witnessBinItem, witnessBinRef,
          witnessPieceItem, witnessFullPlan, Placement.fitsInRect_iff]
         norm_num [Placement.effWidth_def, Placement.effLength_def])
    · intro u₁ u₂ hne hfeq; fin_cases u₁ <;> fin_cases u₂ <;>
        (first | exact absurd rfl hne | (exfalso; revert hfeq; decide) |
          (simp only [Function.comp_apply, witnessPieceOrdJd, Equiv.refl_apply, witnessPieceItem,
            witnessFullPlan, Placement.nonOverlapping_iff]
           norm_num [Placement.effWidth_def, Placement.effLength_def]))
    · intro u₁ u₂ hlt hfeq; fin_cases u₁ <;> fin_cases u₂ <;>
        (first | (exfalso; revert hlt; decide) | (exfalso; revert hfeq; decide) |
          (simp only [Function.comp_apply, witnessPieceOrdJd, Equiv.refl_apply, witnessPieceItem,
            witnessFullPlan, Placement.rearAccessibleOver_iff]
           norm_num [Placement.effWidth_def, Placement.effLength_def]))
  have hres := sequence_aware_dominance_of_opms
    witnessBinOrdIp witnessBinOrdId witnessPieceOrdJp witnessPieceOrdJd
    witnessBinRef_feasible.1 witnessBinRef_feasible.2.1 witnessBinRef_feasible.2.2
    hPackP hPackD (fun _ ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply])
  have hpi : (fun j : Fin 3 ↦ (witnessFullPlan ∘ witnessPieceOrdJp) (witnessPieceOrdJp.symm j)) =
      witnessFullPlan := by
    funext j; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  simpa only [hpi] using hres

end ConcreteWitness

end PackingPDP
