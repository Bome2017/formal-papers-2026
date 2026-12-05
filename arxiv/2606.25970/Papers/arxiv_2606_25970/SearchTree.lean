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

public import PaperLib.Order.Monotone.OrderPreservingCount
public import Papers.arxiv_2606_25970.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# OPM Search Tree and Pruning Rules (`arXiv:2606.25970`)

Formalization of Sections 4.2.2 and 4.2.3 of Siqiao Li, Mahnam Saeednia, and Patrick Stokkink,
*Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems*
(`arXiv:2606.25970`, `1main.tex`): the order-preserving mapping
(OPM) search tree, exact enumeration of nodes and leaves, open and closed bins, local bin packing
feasibility, the four pruning rules (closed-bin infeasibility, cross-order monotonicity,
inherited-placement consistency, and sibling-node dominance), precomputed admissible bin sets, and
concrete two-dimensional non-vacuity witnesses.

## Main declarations

- **Partial OPMs and search tree structure**: `IsPartialOPMOn`, `isPartialOPMOn_iff_monotoneOn`,
  `partialOPMToPrefix`, `OPMTree`, `opmRoot`, `opmDepthOneEquiv`, `card_opmTree_depth`,
  `card_opmTree_leaves`, `card_opmTree_eq_sum`, `card_opmTree_eq_choose`,
  `isPrefixExtension_child_iff`.
- **Used, open, and closed bins**: `usedBins`, `usedBinsFinset`, `openBin`, `closedBins`,
  `closedBinsFinset`, `binPieces`, `mappedBinPieces`, `mappedBinPieces_eq_of_mem_closedBins`,
  `mappedBinPieces_subset_of_isPrefixExtension`.
- **Bin packing feasibility**: `IsBinFeasibleAt`, `isBinFeasibleAt_iff_exists_isCPFeasibleOn`,
  `IsPartialBinFeasibleAt`, `isPartialBinFeasibleAt_iff_exists_isPartialCPFeasibleOn`,
  `IsCompleteOPMFeasible`, `IsPartialCompleteOPMFeasible`, `not_isPartialBinFeasibleAt_of_area_gt`,
  `not_isBinFeasibleAt_of_area_gt`.
- **Pruning rules**: `prune_closedBin_infeasible`, `prune_closedBin_infeasible_partial`,
  `prune_monotonicity_rel`, `prune_monotonicity_perm`, `unique_bin_of_fitsInRect`,
  `eq_of_isCompleteOPMFeasible_of_mem_fixed`, `prune_consistency`,
  `prune_consistency_of_nonOverlapping`, `mappedBinPieces_snocSucc_eq_insert`,
  `mappedBinPieces_snocSucc_ssubset`, `prune_sibling_dominance`,
  `prune_sibling_dominance_extensions`, `prune_sibling_dominance_partial`.
- **Precomputed admissible bin sets**: `treeMonoBins`, `crossMonoBins`, `consistentBins`,
  `admissibleBins`, `last_mem_admissibleBins_of_extension`,
  `last_mem_admissibleBins_of_completeOPMFeasible`.
- **Concrete 2D non-vacuity witnesses**: `treeWitnessBinItem`, `treeWitnessRefPlace`,
  `treeWitnessPieceItem`, `treeWitnessFixed`, `treeWitnessFixedBin`,
  `treeWitness_completeOPM_feasible`, `treeWitness_closedBin_pruned`,
  `treeWitness_monotonicity_pruned`, `treeWitness_consistency_pruned`,
  `treeWitness_sibling_pruned`, `treeWitness_admissibleBins_root`.

## Source correspondence

- `1main.tex` `\label{sec:opm_tree}` (exact OPM count `C(|I| + |J| - 1, |J|)`):
  `OrderHom.card_fin_eq_choose` (imported), `OPMTree`, `card_opmTree_depth`,
  `card_opmTree_leaves`, `card_opmTree_eq_sum`, `card_opmTree_eq_choose`.
- `1main.tex` `\label{def:partial_opm}`: `IsPartialOPMOn`, `isPartialOPMOn_iff_monotoneOn`,
  `isPartialOPMOn_prefix_of_orderHom`, `partialOPMToPrefix`.
- `1main.tex` `\label{def:opm_tree}`: `OPMTree`, `opmRoot`, `opmRoot_unique`, `opmDepthOneEquiv`,
  `isPrefixExtension_child_iff`.
- `1main.tex` `\label{def:open_bins}`: `usedBins`, `usedBinsFinset`, `openBin`, `closedBins`,
  `closedBinsFinset`, `binPieces`, `mappedBinPieces`, `mappedBinPieces_eq_of_mem_closedBins`.
- `1main.tex` `\label{prop:prune}`: `IsBinFeasibleAt`, `IsPartialBinFeasibleAt`,
  `IsCompleteOPMFeasible`, `IsPartialCompleteOPMFeasible`, `prune_closedBin_infeasible`,
  `prune_closedBin_infeasible_partial`.
- `1main.tex` `\label{prop:mono_cut}`: `prune_monotonicity_rel`, `prune_monotonicity_perm`.
- `1main.tex` `\label{prop:cons_cut}`: `unique_bin_of_fitsInRect`,
  `eq_of_isCompleteOPMFeasible_of_mem_fixed`, `prune_consistency`,
  `prune_consistency_of_nonOverlapping`.
- `1main.tex` `\label{prop:sibling}`, `\label{remark:sibling}`:
  `mappedBinPieces_snocSucc_eq_insert`, `mappedBinPieces_snocSucc_ssubset`,
  `prune_sibling_dominance`, `prune_sibling_dominance_extensions`,
  `prune_sibling_dominance_partial`.
- `1main.tex` `\label{sec:tree_cut}` (precomputed admissible bin set & `\label{fig:opm_tree}`):
  `treeMonoBins`, `crossMonoBins`, `consistentBins`, `admissibleBins`,
  `last_mem_admissibleBins_of_extension`, `last_mem_admissibleBins_of_completeOPMFeasible`,
  `treeWitness_*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PackingPDP

/-! ### 1. Partial OPMs and OPM Search Tree Structure -/

section PartialOPMAndTree

/-- A function `f : Fin m → Fin n` is a partial order-preserving mapping (partial OPM) on a subset
`s ⊆ Fin m` if `j₁ < j₂` implies `f j₁ ≤ f j₂` for all `j₁, j₂ ∈ s`. -/
def IsPartialOPMOn {m n : ℕ} (s : Set (Fin m)) (f : Fin m → Fin n) : Prop :=
  ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ < j₂ → f j₁ ≤ f j₂
theorem isPartialOPMOn_def {m n : ℕ} (s : Set (Fin m)) (f : Fin m → Fin n) :
    IsPartialOPMOn s f = (∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ < j₂ → f j₁ ≤ f j₂) := rfl
@[simp, grind =] theorem isPartialOPMOn_iff {m n : ℕ} {s : Set (Fin m)} {f : Fin m → Fin n} :
    IsPartialOPMOn s f ↔ ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ < j₂ → f j₁ ≤ f j₂ := Iff.rfl

/-- Being a partial OPM on `s` is equivalent to `MonotoneOn f s`. -/
theorem isPartialOPMOn_iff_monotoneOn {m n : ℕ} {s : Set (Fin m)} {f : Fin m → Fin n} :
    IsPartialOPMOn s f ↔ MonotoneOn f s := by
  refine ⟨fun h j₁ hj₁ j₂ hj₂ hle ↦ ?_, fun h j₁ hj₁ j₂ hj₂ hlt ↦ h hj₁ hj₂ hlt.le⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact h j₁ hj₁ j₂ hj₂ hlt

/-- Restricting a partial OPM to a smaller piece subset preserves the partial OPM property. -/
theorem IsPartialOPMOn.mono_subset {m n : ℕ} {s t : Set (Fin m)} {f : Fin m → Fin n}
    (hsub : t ⊆ s) (h : IsPartialOPMOn s f) : IsPartialOPMOn t f :=
  fun j₁ hj₁ j₂ hj₂ hlt ↦ h j₁ (hsub hj₁) j₂ (hsub hj₂) hlt

/-- Every monotone prefix map `f : Fin ρ →o Fin n` (`ρ ≤ m`) induces a partial OPM on the prefix
piece set `{j : Fin m | j.1 < ρ}` for any function `g : Fin m → Fin n` agreeing with `f` on that
prefix. -/
theorem isPartialOPMOn_prefix_of_orderHom {ρ m n : ℕ} (hρ : ρ ≤ m) (f : Fin ρ →o Fin n)
    (g : Fin m → Fin n) (hg : ∀ i : Fin ρ, g (Fin.castLE hρ i) = f i) :
    IsPartialOPMOn {j : Fin m | j.1 < ρ} g := by
  intro j₁ hj₁ j₂ hj₂ hlt
  have h1 : g j₁ = f ⟨j₁.1, hj₁⟩ := by simpa only [Fin.castLE_mk] using hg ⟨j₁.1, hj₁⟩
  have h2 : g j₂ = f ⟨j₂.1, hj₂⟩ := by simpa only [Fin.castLE_mk] using hg ⟨j₂.1, hj₂⟩
  rw [h1, h2]
  exact f.monotone (Fin.mk_le_mk.mpr hlt.le)

/-- Convert a partial OPM defined on the prefix `{j : Fin m | j.1 < ρ}` into a bundled prefix
order homomorphism `Fin ρ →o Fin n`. -/
def partialOPMToPrefix {ρ m n : ℕ} (hρ : ρ ≤ m) (g : Fin m → Fin n)
    (hg : IsPartialOPMOn {j : Fin m | j.1 < ρ} g) : Fin ρ →o Fin n where
  toFun i := g (Fin.castLE hρ i)
  monotone' i₁ i₂ hle := (isPartialOPMOn_iff_monotoneOn.mp hg) i₁.isLt i₂.isLt hle
theorem partialOPMToPrefix_def {ρ m n : ℕ} (hρ : ρ ≤ m) (g : Fin m → Fin n)
    (hg : IsPartialOPMOn {j : Fin m | j.1 < ρ} g) :
    partialOPMToPrefix hρ g hg =
      ⟨fun i ↦ g (Fin.castLE hρ i),
        fun _ _ hle ↦ (isPartialOPMOn_iff_monotoneOn.mp hg) (by simp) (by simp) hle⟩ := rfl
@[simp, grind =] theorem partialOPMToPrefix_apply {ρ m n : ℕ} (hρ : ρ ≤ m) (g : Fin m → Fin n)
    (hg : IsPartialOPMOn {j : Fin m | j.1 < ρ} g) (i : Fin ρ) :
    partialOPMToPrefix hρ g hg i = g (Fin.castLE hρ i) := rfl

/-- The rooted OPM search tree of depth `m` for `m` ordered pieces and `n` ordered bins: each node
consists of a depth `ρ ∈ Fin (m + 1)` and a monotone prefix map `Fin ρ.1 →o Fin n`. -/
def OPMTree (m n : ℕ) : Type := Σ ρ : Fin (m + 1), (Fin ρ.1 →o Fin n)
theorem opmTree_def (m n : ℕ) : OPMTree m n = (Σ ρ : Fin (m + 1), (Fin ρ.1 →o Fin n)) := rfl

/-- The OPM search tree has finitely many nodes. -/
instance instFintypeOPMTree (m n : ℕ) : Fintype (OPMTree m n) := Sigma.instFintype

/-- The unique root partial OPM at depth `0`, representing the empty piece-to-bin assignment. -/
def opmRoot (n : ℕ) : Fin 0 →o Fin n := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
theorem opmRoot_def (n : ℕ) : opmRoot n = ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩ := rfl

/-- Uniqueness of the depth-`0` root partial OPM. -/
theorem opmRoot_unique {n : ℕ} (f : Fin 0 →o Fin n) : f = opmRoot n := by ext i; exact i.elim0

/-- Canonical `Unique` instance on depth-`0` OPM search-tree nodes `Fin 0 →o Fin n`. -/
instance instUniqueOPMRoot (n : ℕ) : Unique (Fin 0 →o Fin n) where
  default := opmRoot n
  uniq := opmRoot_unique

/-- Canonical bijection `(Fin 1 →o Fin n) ≃ Fin n` identifying depth-`1` OPM search-tree nodes
with the bin assigned to the first piece. -/
def opmDepthOneEquiv (n : ℕ) : (Fin 1 →o Fin n) ≃ Fin n where
  toFun f := f 0
  invFun i := ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩
  left_inv f := by ext k; fin_cases k; rfl
  right_inv _ := rfl
theorem opmDepthOneEquiv_def (n : ℕ) (f : Fin 1 →o Fin n) : opmDepthOneEquiv n f = f 0 := rfl
@[simp, grind =] theorem opmDepthOneEquiv_apply (n : ℕ) (f : Fin 1 →o Fin n) :
    opmDepthOneEquiv n f = f 0 := rfl
@[simp, grind =] theorem opmDepthOneEquiv_symm_apply (n : ℕ) (i : Fin n) (k : Fin 1) :
    (opmDepthOneEquiv n).symm i k = i := rfl

/-- Equivalence between nodes of `OPMTree m n` at fixed depth `ρ` and `Fin ρ.1 →o Fin n`. -/
def opmTreeDepthEquiv (m n : ℕ) (ρ : Fin (m + 1)) :
    {v : OPMTree m n // v.1 = ρ} ≃ (Fin ρ.1 →o Fin n) where
  toFun v := v.2 ▸ v.1.2
  invFun f := ⟨⟨ρ, f⟩, rfl⟩
  left_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl
  right_inv _ := rfl
theorem opmTreeDepthEquiv_def (m n : ℕ) (ρ : Fin (m + 1)) (v : {v : OPMTree m n // v.1 = ρ}) :
    opmTreeDepthEquiv m n ρ v = (v.2 ▸ v.1.2) := rfl
@[simp, grind =] theorem opmTreeDepthEquiv_symm_apply (m n : ℕ) (ρ : Fin (m + 1))
    (f : Fin ρ.1 →o Fin n) :
    (opmTreeDepthEquiv m n ρ).symm f = ⟨⟨ρ, f⟩, rfl⟩ := rfl

/-- Exact number of nodes at depth `ρ` in `OPMTree m n`: `Nat.choose (n + ρ.1 - 1) ρ.1`. -/
theorem card_opmTree_depth (m n : ℕ) (ρ : Fin (m + 1)) :
    Fintype.card {v : OPMTree m n // v.1 = ρ} = Nat.choose (n + ρ.1 - 1) ρ.1 := by
  rw [Fintype.card_congr (opmTreeDepthEquiv m n ρ), OrderHom.card_fin_eq_choose]

/-- Exact number of leaf nodes (complete OPMs at depth `m`) in `OPMTree m n`:
`Nat.choose (n + m - 1) m`. -/
theorem card_opmTree_leaves (m n : ℕ) :
    Fintype.card {v : OPMTree m n // v.1 = Fin.last m} = Nat.choose (n + m - 1) m := by
  simpa only [Fin.val_last] using card_opmTree_depth m n (Fin.last m)

/-- Total number of nodes in `OPMTree m n` expressed as the sum of level sizes across depths
`0, …, m`. -/
theorem card_opmTree_eq_sum (m n : ℕ) :
    Fintype.card (OPMTree m n) = ∑ ρ : Fin (m + 1), Nat.choose (n + ρ.1 - 1) ρ.1 := by
  change Fintype.card (Σ ρ : Fin (m + 1), (Fin ρ.1 →o Fin n)) = _
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun ρ _ ↦ OrderHom.card_fin_eq_choose ρ.1 n

private lemma sum_choose_add_sub_one (m n : ℕ) :
    (∑ ρ : Fin (m + 1), Nat.choose (n + ρ.1 - 1) ρ.1) = Nat.choose (n + m) m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hcast :
        (∑ ρ : Fin (k + 1), Nat.choose (n + (ρ.castSucc : Fin (k + 2)).1 - 1)
          (ρ.castSucc : Fin (k + 2)).1) =
        ∑ ρ : Fin (k + 1), Nat.choose (n + ρ.1 - 1) ρ.1 := by simp only [Fin.val_castSucc]
    rw [hcast, ih]
    cases n with
    | zero => simp
    | succ n' =>
      have hsub : n' + 1 + (k + 1) - 1 = n' + 1 + k := by omega
      have hadd : n' + 1 + (k + 1) = (n' + 1 + k) + 1 := by omega
      rw [hsub, hadd, Nat.choose_succ_succ]

/-- Closed-form total node count of `OPMTree m n` for all `m, n : ℕ`:
`Fintype.card (OPMTree m n) = Nat.choose (n + m) m`. -/
theorem card_opmTree_eq_choose (m n : ℕ) :
    Fintype.card (OPMTree m n) = Nat.choose (n + m) m := by
  rw [card_opmTree_eq_sum, sum_choose_add_sub_one]

/-- Child-node characterization at depth `ρ + 1 ≥ 1`: a node `g : Fin (ρ + 2) →o Fin n` extends
`f : Fin (ρ + 1) →o Fin n` if and only if `f (Fin.last ρ) ≤ g (Fin.last (ρ + 1))` and `g` equals
`f.snocSucc (g (Fin.last (ρ + 1)))` with that inequality. -/
theorem isPrefixExtension_child_iff {ρ n : ℕ} {f : Fin (ρ + 1) →o Fin n}
    {g : Fin (ρ + 2) →o Fin n} :
    OrderHom.IsPrefixExtension (Nat.le_succ (ρ + 1)) f g ↔
      ∃ hle : f (Fin.last ρ) ≤ g (Fin.last (ρ + 1)),
        g = f.snocSucc (g (Fin.last (ρ + 1))) hle := by
  constructor
  · intro h
    have hle : f (Fin.last ρ) ≤ g (Fin.last (ρ + 1)) :=
      (h.apply_castSucc (Fin.last ρ)).symm ▸ g.monotone (Fin.le_last _)
    refine ⟨hle, ?_⟩
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp [h.apply_castSucc j]
  · rintro ⟨hle, hg⟩
    rw [hg]
    exact OrderHom.isPrefixExtension_snocSucc f (g (Fin.last (ρ + 1))) hle

end PartialOPMAndTree

/-! ### 2. Used, Open, and Closed Bins and Assigned Piece Sets -/

section BinsAndPieces

/-- Set of bins `ℐ_ρ` that have received at least one piece under `f : Fin ρ →o Fin n`. -/
def usedBins {ρ n : ℕ} (f : Fin ρ →o Fin n) : Set (Fin n) := f.usedTargets
theorem usedBins_def {ρ n : ℕ} (f : Fin ρ →o Fin n) : usedBins f = f.usedTargets := rfl
@[simp, grind =] theorem mem_usedBins_iff {ρ n : ℕ} {f : Fin ρ →o Fin n} {i : Fin n} :
    i ∈ usedBins f ↔ ∃ j : Fin ρ, f j = i := Iff.rfl

/-- Finite set of bins that have received at least one piece under `f : Fin ρ →o Fin n`. -/
def usedBinsFinset {ρ n : ℕ} (f : Fin ρ →o Fin n) : Finset (Fin n) := Finset.univ.image f
theorem usedBinsFinset_def {ρ n : ℕ} (f : Fin ρ →o Fin n) :
    usedBinsFinset f = Finset.univ.image f := rfl
@[simp, grind =] theorem mem_usedBinsFinset_iff {ρ n : ℕ} {f : Fin ρ →o Fin n} {i : Fin n} :
    i ∈ usedBinsFinset f ↔ ∃ j : Fin ρ, f j = i := by simp [usedBinsFinset_def]
@[simp, grind =] theorem coe_usedBinsFinset {ρ n : ℕ} (f : Fin ρ →o Fin n) :
    (usedBinsFinset f : Set (Fin n)) = usedBins f := by ext i; simp

/-- The open bin `f (Fin.last ρ)` at depth `ρ + 1 ≥ 1`, which remains available for subsequent
piece assignments. -/
def openBin {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) : Fin n := f.openTarget
theorem openBin_def {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) : openBin f = f.openTarget := rfl
@[simp, grind =] theorem openBin_eq_last {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) :
    openBin f = f (Fin.last ρ) := rfl

/-- The set of closed bins `ℐ_ρ \ {f (Fin.last ρ)}` at depth `ρ + 1 ≥ 1`. -/
def closedBins {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) : Set (Fin n) := f.closedTargets
theorem closedBins_def {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) :
    closedBins f = f.closedTargets := rfl
@[simp, grind =] theorem mem_closedBins_iff {ρ n : ℕ} {f : Fin (ρ + 1) →o Fin n} {i : Fin n} :
    i ∈ closedBins f ↔ (∃ j : Fin (ρ + 1), f j = i) ∧ i ≠ f (Fin.last ρ) := Iff.rfl

/-- Finite set of closed bins `usedBinsFinset f \ {openBin f}` at depth `ρ + 1 ≥ 1`. -/
def closedBinsFinset {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) : Finset (Fin n) :=
  usedBinsFinset f \ {openBin f}
theorem closedBinsFinset_def {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) :
    closedBinsFinset f = usedBinsFinset f \ {openBin f} := rfl
@[simp, grind =] theorem mem_closedBinsFinset_iff {ρ n : ℕ} {f : Fin (ρ + 1) →o Fin n}
    {i : Fin n} :
    i ∈ closedBinsFinset f ↔ (∃ j : Fin (ρ + 1), f j = i) ∧ i ≠ f (Fin.last ρ) := by
  simp [closedBinsFinset_def]
@[simp, grind =] theorem coe_closedBinsFinset {ρ n : ℕ} (f : Fin (ρ + 1) →o Fin n) :
    (closedBinsFinset f : Set (Fin n)) = closedBins f := by ext i; simp

/-- The finite set of prefix piece indices `Fin ρ` assigned to bin `i` under `f : Fin ρ →o Fin n`.
-/
def binPieces {ρ n : ℕ} (f : Fin ρ →o Fin n) (i : Fin n) : Finset (Fin ρ) := f.fiberFinset i
theorem binPieces_def {ρ n : ℕ} (f : Fin ρ →o Fin n) (i : Fin n) :
    binPieces f i = f.fiberFinset i := rfl
@[simp, grind =] theorem mem_binPieces_iff {ρ n : ℕ} {f : Fin ρ →o Fin n} {i : Fin n}
    {j : Fin ρ} : j ∈ binPieces f i ↔ f j = i := OrderHom.mem_fiberFinset_iff

/-- The finite set of global piece indices `Fin m` assigned to bin `i` under a depth-`ρ` partial
OPM `f : Fin ρ →o Fin n` (`ρ ≤ m`). -/
def mappedBinPieces {ρ m n : ℕ} (hρ : ρ ≤ m) (f : Fin ρ →o Fin n) (i : Fin n) : Finset (Fin m) :=
  (f.fiberFinset i).map (Fin.castLEEmb hρ)
theorem mappedBinPieces_def {ρ m n : ℕ} (hρ : ρ ≤ m) (f : Fin ρ →o Fin n) (i : Fin n) :
    mappedBinPieces hρ f i = (f.fiberFinset i).map (Fin.castLEEmb hρ) := rfl
@[simp, grind =] theorem mem_mappedBinPieces_iff {ρ m n : ℕ} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    {i : Fin n} {k : Fin m} :
    k ∈ mappedBinPieces hρ f i ↔ ∃ j : Fin ρ, f j = i ∧ Fin.castLE hρ j = k := by
  simp [mappedBinPieces_def]
@[simp, grind =] theorem mappedBinPieces_refl {m n : ℕ} (f : Fin m →o Fin n) (i : Fin n) :
    mappedBinPieces le_rfl f i = f.fiberFinset i := by ext k; simp

/-- Closed-bin piece-set invariance: any extension `g : Fin m →o Fin n` of
`f : Fin (ρ + 1) →o Fin n` assigns the exact same piece set to every closed bin
`i ∈ closedBins f`. -/
theorem mappedBinPieces_eq_of_mem_closedBins {ρ m n : ℕ} {hρ : ρ + 1 ≤ m}
    {f : Fin (ρ + 1) →o Fin n} {g : Fin m →o Fin n} (h : OrderHom.IsPrefixExtension hρ f g)
    {i : Fin n} (hi : i ∈ closedBins f) :
    mappedBinPieces hρ f i = mappedBinPieces le_rfl g i := by
  rw [mappedBinPieces_def, mappedBinPieces_refl, Finset.map_eq_image]
  exact OrderHom.image_fiberFinset_eq_of_mem_closedTargets h hi

/-- Extending a partial OPM can only grow (never shrink) the set of pieces assigned to any bin `i`.
-/
theorem mappedBinPieces_subset_of_isPrefixExtension {ρ m n : ℕ} {hρ : ρ ≤ m}
    {f : Fin ρ →o Fin n} {g : Fin m →o Fin n} (h : OrderHom.IsPrefixExtension hρ f g)
    (i : Fin n) : mappedBinPieces hρ f i ⊆ mappedBinPieces le_rfl g i := by
  intro k hk
  obtain ⟨j, hfj, rfl⟩ := mem_mappedBinPieces_iff.mp hk
  rw [mappedBinPieces_refl, OrderHom.mem_fiberFinset_iff, h.apply_castLE j]
  exact hfj

end BinsAndPieces

/-! ### 3. Bin Packing Feasibility for Partial and Complete OPMs -/

section BinPackingFeasibility

variable {ρ m n : ℕ} (binItem : Fin n → RectItem) (πRef : Fin n → Placement)
  (pieceItem : Fin m → RectItem) (θp θd θ : Fin m → Fin m → Prop)
  (Jfix : Finset (Fin m)) (fixed : Fin m → Placement)

/-- Full local packing feasibility of bin `i` under a depth-`ρ` partial OPM `f : Fin ρ →o Fin n`:
the pieces assigned to bin `i` admit placements inside `(πRef i, binItem i)` that are pairwise
non-overlapping, satisfy both pickup and delivery no-relocation precedences `θp` and `θd`, and
respect all fixed placements on `Jfix`. -/
def IsBinFeasibleAt (hρ : ρ ≤ m) (f : Fin ρ →o Fin n) (i : Fin n) : Prop :=
  ∃ π : Fin m → Placement,
    (∀ j ∈ mappedBinPieces hρ f i, (π j).FitsInRect (pieceItem j) (πRef i) (binItem i)) ∧
    (∀ j ∈ mappedBinPieces hρ f i, ∀ j' ∈ mappedBinPieces hρ f i, j ≠ j' →
      (π j).NonOverlapping (pieceItem j) (π j') (pieceItem j')) ∧
    SatisfiesNR pieceItem (mappedBinPieces hρ f i) θp π ∧
    SatisfiesNR pieceItem (mappedBinPieces hρ f i) θd π ∧
    RespectsFixed (mappedBinPieces hρ f i) Jfix fixed π
theorem isBinFeasibleAt_def (hρ : ρ ≤ m) (f : Fin ρ →o Fin n) (i : Fin n) :
    IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ f i =
      (∃ π : Fin m → Placement,
        (∀ j ∈ mappedBinPieces hρ f i, (π j).FitsInRect (pieceItem j) (πRef i) (binItem i)) ∧
        (∀ j ∈ mappedBinPieces hρ f i, ∀ j' ∈ mappedBinPieces hρ f i, j ≠ j' →
          (π j).NonOverlapping (pieceItem j) (π j') (pieceItem j')) ∧
        SatisfiesNR pieceItem (mappedBinPieces hρ f i) θp π ∧
        SatisfiesNR pieceItem (mappedBinPieces hρ f i) θd π ∧
        RespectsFixed (mappedBinPieces hρ f i) Jfix fixed π) := rfl
@[simp, grind =] theorem isBinFeasibleAt_iff {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    {i : Fin n} :
    IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ f i ↔
      ∃ π : Fin m → Placement,
        (∀ j ∈ mappedBinPieces hρ f i, (π j).FitsInRect (pieceItem j) (πRef i) (binItem i)) ∧
        (∀ j ∈ mappedBinPieces hρ f i, ∀ j' ∈ mappedBinPieces hρ f i, j ≠ j' →
          (π j).NonOverlapping (pieceItem j) (π j') (pieceItem j')) ∧
        SatisfiesNR pieceItem (mappedBinPieces hρ f i) θp π ∧
        SatisfiesNR pieceItem (mappedBinPieces hρ f i) θd π ∧
        RespectsFixed (mappedBinPieces hρ f i) Jfix fixed π := Iff.rfl

/-- Translation equivalence between `IsBinFeasibleAt` in global coordinates and `IsCPFeasibleOn`
inside the shifted local container `(πRef i).toRectBin (binItem i)`. -/
theorem isBinFeasibleAt_iff_exists_isCPFeasibleOn {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    {i : Fin n} :
    IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ f i ↔
      ∃ π' : Fin m → Placement,
        IsCPFeasibleOn ((πRef i).toRectBin (binItem i)) pieceItem (mappedBinPieces hρ f i)
          θp θd Jfix (fun j ↦ (fixed j).shift (-(πRef i).x) (-(πRef i).y)) π' := by
  constructor
  · rintro ⟨π, hfit, hnov, hnrp, hnrd, hfix⟩
    refine ⟨fun j ↦ (π j).shift (-(πRef i).x) (-(πRef i).y),
      isGeomFeasibleOn_toRectBin_shift_iff.mpr ⟨hfit, hnov⟩,
      (satisfiesNR_shift_iff _ _ _ _ _ _).mpr hnrp,
      (satisfiesNR_shift_iff _ _ _ _ _ _).mpr hnrd, fun j hj hjfix ↦ ?_⟩
    dsimp only; rw [hfix j hj hjfix]
  · rintro ⟨π', hgeom, hnrp, hnrd, hfix⟩
    let π : Fin m → Placement := fun j ↦ (π' j).shift (πRef i).x (πRef i).y
    have hshift : (fun j ↦ (π j).shift (-(πRef i).x) (-(πRef i).y)) = π' := by funext j; simp [π]
    have hgn := isGeomFeasibleOn_toRectBin_shift_iff.mp (hshift ▸ hgeom)
    refine ⟨π, hgn.1, hgn.2,
      (satisfiesNR_shift_iff (-(πRef i).x) (-(πRef i).y) _ _ _ π).mp (hshift ▸ hnrp),
      (satisfiesNR_shift_iff (-(πRef i).x) (-(πRef i).y) _ _ _ π).mp (hshift ▸ hnrd),
      fun j hj hjfix ↦ ?_⟩
    have h1 := hfix j hj hjfix
    change (π' j).shift (πRef i).x (πRef i).y = fixed j
    rw [h1, Placement.shift_shift, neg_add_cancel, neg_add_cancel, Placement.shift_zero]

/-- Subset monotonicity of `IsBinFeasibleAt`: shrinking the assigned piece set preserves local
bin feasibility. -/
theorem IsBinFeasibleAt.of_mappedBinPieces_subset {ρ₁ ρ₂ : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement}
    {hρ₁ : ρ₁ ≤ m} {hρ₂ : ρ₂ ≤ m} {f₁ : Fin ρ₁ →o Fin n} {f₂ : Fin ρ₂ →o Fin n} {i : Fin n}
    (hsub : mappedBinPieces hρ₁ f₁ i ⊆ mappedBinPieces hρ₂ f₂ i)
    (hfeas : IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ₂ f₂ i) :
    IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ₁ f₁ i := by
  rw [isBinFeasibleAt_iff_exists_isCPFeasibleOn] at hfeas ⊢
  exact let ⟨π', hπ'⟩ := hfeas; ⟨π', hπ'.mono_subset hsub⟩

/-- Partial (single-order, unfixed) local packing feasibility of bin `i` under `f : Fin ρ →o Fin n`,
applicable to partial-dominance search trees. -/
def IsPartialBinFeasibleAt (hρ : ρ ≤ m) (f : Fin ρ →o Fin n) (i : Fin n) : Prop :=
  ∃ π : Fin m → Placement,
    (∀ j ∈ mappedBinPieces hρ f i, (π j).FitsInRect (pieceItem j) (πRef i) (binItem i)) ∧
    (∀ j ∈ mappedBinPieces hρ f i, ∀ j' ∈ mappedBinPieces hρ f i, j ≠ j' →
      (π j).NonOverlapping (pieceItem j) (π j') (pieceItem j')) ∧
    SatisfiesNR pieceItem (mappedBinPieces hρ f i) θ π
theorem isPartialBinFeasibleAt_def (hρ : ρ ≤ m) (f : Fin ρ →o Fin n) (i : Fin n) :
    IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ f i =
      (∃ π : Fin m → Placement,
        (∀ j ∈ mappedBinPieces hρ f i, (π j).FitsInRect (pieceItem j) (πRef i) (binItem i)) ∧
        (∀ j ∈ mappedBinPieces hρ f i, ∀ j' ∈ mappedBinPieces hρ f i, j ≠ j' →
          (π j).NonOverlapping (pieceItem j) (π j') (pieceItem j')) ∧
        SatisfiesNR pieceItem (mappedBinPieces hρ f i) θ π) := rfl
@[simp, grind =] theorem isPartialBinFeasibleAt_iff {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θ : Fin m → Fin m → Prop}
    {hρ : ρ ≤ m} {f : Fin ρ →o Fin n} {i : Fin n} :
    IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ f i ↔
      ∃ π : Fin m → Placement,
        (∀ j ∈ mappedBinPieces hρ f i, (π j).FitsInRect (pieceItem j) (πRef i) (binItem i)) ∧
        (∀ j ∈ mappedBinPieces hρ f i, ∀ j' ∈ mappedBinPieces hρ f i, j ≠ j' →
          (π j).NonOverlapping (pieceItem j) (π j') (pieceItem j')) ∧
        SatisfiesNR pieceItem (mappedBinPieces hρ f i) θ π := Iff.rfl

/-- Translation equivalence between `IsPartialBinFeasibleAt` in global coordinates and
`IsPartialCPFeasibleOn` inside `(πRef i).toRectBin (binItem i)`. -/
theorem isPartialBinFeasibleAt_iff_exists_isPartialCPFeasibleOn {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θ : Fin m → Fin m → Prop}
    {hρ : ρ ≤ m} {f : Fin ρ →o Fin n} {i : Fin n} :
    IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ f i ↔
      ∃ π' : Fin m → Placement,
        IsPartialCPFeasibleOn ((πRef i).toRectBin (binItem i)) pieceItem
          (mappedBinPieces hρ f i) θ π' := by
  constructor
  · rintro ⟨π, hfit, hnov, hnr⟩
    exact ⟨fun j ↦ (π j).shift (-(πRef i).x) (-(πRef i).y),
      isGeomFeasibleOn_toRectBin_shift_iff.mpr ⟨hfit, hnov⟩,
      (satisfiesNR_shift_iff _ _ _ _ _ _).mpr hnr⟩
  · rintro ⟨π', hgeom, hnr⟩
    let π : Fin m → Placement := fun j ↦ (π' j).shift (πRef i).x (πRef i).y
    have hshift : (fun j ↦ (π j).shift (-(πRef i).x) (-(πRef i).y)) = π' := by funext j; simp [π]
    have hgn := isGeomFeasibleOn_toRectBin_shift_iff.mp (hshift ▸ hgeom)
    exact ⟨π, hgn.1, hgn.2,
      (satisfiesNR_shift_iff (-(πRef i).x) (-(πRef i).y) _ _ _ π).mp (hshift ▸ hnr)⟩

/-- Subset monotonicity of `IsPartialBinFeasibleAt`. -/
theorem IsPartialBinFeasibleAt.of_mappedBinPieces_subset {ρ₁ ρ₂ : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {θ : Fin m → Fin m → Prop}
    {hρ₁ : ρ₁ ≤ m} {hρ₂ : ρ₂ ≤ m} {f₁ : Fin ρ₁ →o Fin n} {f₂ : Fin ρ₂ →o Fin n} {i : Fin n}
    (hsub : mappedBinPieces hρ₁ f₁ i ⊆ mappedBinPieces hρ₂ f₂ i)
    (hfeas : IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ₂ f₂ i) :
    IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ₁ f₁ i := by
  rw [isPartialBinFeasibleAt_iff_exists_isPartialCPFeasibleOn] at hfeas ⊢
  exact let ⟨π', hπ'⟩ := hfeas; ⟨π', hπ'.mono_subset hsub⟩

/-- Full local bin feasibility implies partial local bin feasibility for the first precedence order.
-/
theorem IsBinFeasibleAt.toPartial_left {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    {i : Fin n} (h : IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ f i) :
    IsPartialBinFeasibleAt binItem πRef pieceItem θp hρ f i :=
  let ⟨π, hfit, hnov, hnrp, _, _⟩ := h; ⟨π, hfit, hnov, hnrp⟩

/-- Full packing feasibility of a complete OPM `f : Fin m →o Fin n`: every bin `i : Fin n` admits
a feasible local packing of its assigned pieces. -/
def IsCompleteOPMFeasible (f : Fin m →o Fin n) : Prop :=
  ∀ i : Fin n, IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed le_rfl f i
theorem isCompleteOPMFeasible_def (f : Fin m →o Fin n) :
    IsCompleteOPMFeasible binItem πRef pieceItem θp θd Jfix fixed f =
      (∀ i : Fin n, IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed le_rfl f i) := rfl
@[simp, grind =] theorem isCompleteOPMFeasible_iff {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {f : Fin m →o Fin n} :
    IsCompleteOPMFeasible binItem πRef pieceItem θp θd Jfix fixed f ↔
      ∀ i : Fin n, IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed le_rfl f i := Iff.rfl

/-- Partial (single-order, unfixed) packing feasibility of a complete OPM `f : Fin m →o Fin n`. -/
def IsPartialCompleteOPMFeasible (f : Fin m →o Fin n) : Prop :=
  ∀ i : Fin n, IsPartialBinFeasibleAt binItem πRef pieceItem θ le_rfl f i
theorem isPartialCompleteOPMFeasible_def (f : Fin m →o Fin n) :
    IsPartialCompleteOPMFeasible binItem πRef pieceItem θ f =
      (∀ i : Fin n, IsPartialBinFeasibleAt binItem πRef pieceItem θ le_rfl f i) := rfl
@[simp, grind =] theorem isPartialCompleteOPMFeasible_iff {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θ : Fin m → Fin m → Prop}
    {f : Fin m →o Fin n} :
    IsPartialCompleteOPMFeasible binItem πRef pieceItem θ f ↔
      ∀ i : Fin n, IsPartialBinFeasibleAt binItem πRef pieceItem θ le_rfl f i := Iff.rfl

/-- Area-excess infeasibility criterion for partial local bin packing: if the total area of
nonnegative pieces assigned to bin `i` exceeds `(binItem i).area`, bin `i` is infeasible. -/
theorem not_isPartialBinFeasibleAt_of_area_gt {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θ : Fin m → Fin m → Prop}
    {hρ : ρ ≤ m} {f : Fin ρ →o Fin n} {i : Fin n}
    (hnonneg : ∀ j ∈ mappedBinPieces hρ f i, (pieceItem j).IsNonneg)
    (hbin : (binItem i).IsNonneg)
    (hgt : (binItem i).area < ∑ j ∈ mappedBinPieces hρ f i, (pieceItem j).area) :
    ¬ IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ f i :=
  fun ⟨_, hfit, hnov, _⟩ ↦ not_le_of_gt hgt (sum_area_le_of_fitsInRect hfit hnov hnonneg hbin)

/-- Area-excess infeasibility criterion for full local bin packing. -/
theorem not_isBinFeasibleAt_of_area_gt {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    {i : Fin n} (hnonneg : ∀ j ∈ mappedBinPieces hρ f i, (pieceItem j).IsNonneg)
    (hbin : (binItem i).IsNonneg)
    (hgt : (binItem i).area < ∑ j ∈ mappedBinPieces hρ f i, (pieceItem j).area) :
    ¬ IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ f i :=
  fun h ↦ not_isPartialBinFeasibleAt_of_area_gt hnonneg hbin hgt h.toPartial_left

end BinPackingFeasibility

/-! ### 4. Pruning by Closed-Bin Infeasibility -/

section ClosedBinPruning

/-- **Pruning by closed-bin infeasibility (full CP feasibility)**: if a partial OPM
`f : Fin (ρ + 1) →o Fin n` (`ρ + 1 ≤ m`) has an infeasible closed bin `iStar ∈ closedBins f`,
then no complete OPM `g : Fin m →o Fin n` extending `f` is feasible. -/
theorem prune_closedBin_infeasible {ρ m n : ℕ} {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {hρ : ρ + 1 ≤ m}
    {f : Fin (ρ + 1) →o Fin n} {iStar : Fin n} (hclosed : iStar ∈ closedBins f)
    (hinfeas : ¬ IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ f iStar) :
    ¬ ∃ g : Fin m →o Fin n, OrderHom.IsPrefixExtension hρ f g ∧
      IsCompleteOPMFeasible binItem πRef pieceItem θp θd Jfix fixed g :=
  fun ⟨_, hext, hfeas⟩ ↦ hinfeas ((hfeas iStar).of_mappedBinPieces_subset
    (mappedBinPieces_eq_of_mem_closedBins hext hclosed).subset)

/-- **Pruning by closed-bin infeasibility (partial single-order feasibility)**: if a partial OPM
`f : Fin (ρ + 1) →o Fin n` (`ρ + 1 ≤ m`) has a closed bin `iStar ∈ closedBins f` infeasible under
single-order packing constraints `θ`, then no complete extension of `f` is feasible under `θ`. -/
theorem prune_closedBin_infeasible_partial {ρ m n : ℕ} {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θ : Fin m → Fin m → Prop}
    {hρ : ρ + 1 ≤ m} {f : Fin (ρ + 1) →o Fin n} {iStar : Fin n}
    (hclosed : iStar ∈ closedBins f)
    (hinfeas : ¬ IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ f iStar) :
    ¬ ∃ g : Fin m →o Fin n, OrderHom.IsPrefixExtension hρ f g ∧
      IsPartialCompleteOPMFeasible binItem πRef pieceItem θ g :=
  fun ⟨_, hext, hfeas⟩ ↦ hinfeas ((hfeas iStar).of_mappedBinPieces_subset
    (mappedBinPieces_eq_of_mem_closedBins hext hclosed).subset)

end ClosedBinPruning

/-! ### 5. Cross-Order Monotonicity Pruning -/

section MonotonicityPruning

/-- **Monotonicity pruning (general order-relation form)**: if a partial OPM `f : Fin ρ →o Fin n`
(`ρ ≤ m`) violates monotonicity with respect to complementary order relations `otherPieceLt` on
pieces and `otherBinLE` on bins, then no complete OPM `g : Fin m →o Fin n` extending `f` satisfies
the complementary monotonicity condition. -/
theorem prune_monotonicity_rel {ρ m n : ℕ} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    {otherPieceLt : Fin m → Fin m → Prop} {otherBinLE : Fin n → Fin n → Prop}
    (hviol : ∃ j_s j_t : Fin ρ,
      otherPieceLt (Fin.castLE hρ j_s) (Fin.castLE hρ j_t) ∧ ¬ otherBinLE (f j_s) (f j_t)) :
    ¬ ∃ g : Fin m →o Fin n, OrderHom.IsPrefixExtension hρ f g ∧
      ∀ a b : Fin m, otherPieceLt a b → otherBinLE (g a) (g b) := by
  rintro ⟨g, hext, hmono⟩
  obtain ⟨j_s, j_t, hlt, hnot⟩ := hviol
  have hle := hmono (Fin.castLE hρ j_s) (Fin.castLE hρ j_t) hlt
  rw [hext.apply_castLE j_s, hext.apply_castLE j_t] at hle
  exact hnot hle

/-- Monotonicity of a permutation-conjugated mapping `σI ∘ g ∘ σJ.symm` equals preservation of the
induced `σJ`-rank order into the `σI`-rank order. -/
theorem monotone_comp_perm_iff {m n : ℕ} (σJ : Equiv.Perm (Fin m)) (σI : Equiv.Perm (Fin n))
    (g : Fin m → Fin n) :
    Monotone (fun k : Fin m ↦ σI (g (σJ.symm k))) ↔
      ∀ a b : Fin m, σJ a ≤ σJ b → σI (g a) ≤ σI (g b) :=
  ⟨fun h a b hab ↦ by simpa only [Equiv.symm_apply_apply] using h hab,
    fun h k₁ k₂ hk ↦ h (σJ.symm k₁) (σJ.symm k₂) (by simpa only [Equiv.apply_symm_apply] using hk)⟩

/-- **Monotonicity pruning (permutation-indexed pickup/delivery form)**: given rank permutations
`σJ : Equiv.Perm (Fin m)` and `σI : Equiv.Perm (Fin n)` translating from the search-tree order to
the complementary order, if `f : Fin ρ →o Fin n` reverses the complementary order on some pair of
already-assigned pieces, then no complete extension `g : Fin m →o Fin n` induces a monotone map
`σI ∘ g ∘ σJ.symm`. -/
theorem prune_monotonicity_perm {ρ m n : ℕ} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    (σJ : Equiv.Perm (Fin m)) (σI : Equiv.Perm (Fin n))
    (hviol : ∃ j_s j_t : Fin ρ,
      σJ (Fin.castLE hρ j_s) < σJ (Fin.castLE hρ j_t) ∧ σI (f j_t) < σI (f j_s)) :
    ¬ ∃ g : Fin m →o Fin n, OrderHom.IsPrefixExtension hρ f g ∧
      Monotone (fun k : Fin m ↦ σI (g (σJ.symm k))) := by
  rintro ⟨g, hext, hmono⟩
  obtain ⟨j_s, j_t, hltJ, hltI⟩ := hviol
  exact prune_monotonicity_rel
    (otherPieceLt := fun a b ↦ σJ a < σJ b)
    (otherBinLE := fun i₁ i₂ ↦ σI i₁ ≤ σI i₂)
    ⟨j_s, j_t, hltJ, not_le_of_gt hltI⟩
    ⟨g, hext, fun a b hab ↦ (monotone_comp_perm_iff σJ σI g).mp hmono a b hab.le⟩

end MonotonicityPruning

/-! ### 6. Inherited-Placement Consistency Pruning -/

section ConsistencyPruning

/-- **Uniqueness of containing reference bin**: if reference bin placements `(πRef i, binItem i)`
are pairwise non-overlapping and piece `it` has strictly positive dimensions, then at most one
reference bin can contain a given placement `p` of `it`. -/
theorem unique_bin_of_fitsInRect {n : ℕ} {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {it : RectItem} {p : Placement}
    (hnov : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (πRef i₁).NonOverlapping (binItem i₁) (πRef i₂) (binItem i₂))
    (hit : it.IsPositive) {i₁ i₂ : Fin n}
    (h₁ : p.FitsInRect it (πRef i₁) (binItem i₁))
    (h₂ : p.FitsInRect it (πRef i₂) (binItem i₂)) : i₁ = i₂ := by
  by_contra hne
  have hself := Placement.NonOverlapping.of_fitsInRect h₁ h₂ (hnov i₁ i₂ hne)
  have hw := p.effWidth_pos hit; have hl := p.effLength_pos hit
  rcases hself with h | h | h | h <;> linarith

/-- Any feasible complete OPM must map each positive shared piece `k ∈ Jfix`, whose inherited
placement `fixed k` fits inside reference bin `φ k`, to bin `φ k` whenever the reference bins are
pairwise non-overlapping. -/
theorem eq_of_isCompleteOPMFeasible_of_mem_fixed {m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {φ : Fin m → Fin n}
    {g : Fin m →o Fin n}
    (hnov : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (πRef i₁).NonOverlapping (binItem i₁) (πRef i₂) (binItem i₂))
    (hfeas : IsCompleteOPMFeasible binItem πRef pieceItem θp θd Jfix fixed g)
    {k : Fin m} (hk : k ∈ Jfix) (hpos : (pieceItem k).IsPositive)
    (hfitφ : (fixed k).FitsInRect (pieceItem k) (πRef (φ k)) (binItem (φ k))) :
    g k = φ k := by
  obtain ⟨π, hfit, -, -, -, hfix⟩ := hfeas (g k)
  have hkMem : k ∈ mappedBinPieces le_rfl g (g k) := by simp
  have hfitg : (fixed k).FitsInRect (pieceItem k) (πRef (g k)) (binItem (g k)) := by
    rw [← hfix k hkMem hk]; exact hfit k hkMem
  exact unique_bin_of_fitsInRect hnov hpos hfitg hfitφ

/-- **Consistency pruning (direct form)**: if a partial OPM `f : Fin ρ →o Fin n` (`ρ ≤ m`) assigns
some shared piece `Fin.castLE hρ j ∈ Jfix` to a bin different from its inherited bin
`φ (Fin.castLE hρ j)`, then no complete extension `g : Fin m →o Fin n` satisfies
`∀ k ∈ Jfix, g k = φ k`. -/
theorem prune_consistency {ρ m n : ℕ} {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    {Jfix : Finset (Fin m)} {φ : Fin m → Fin n}
    (hviol : ∃ j : Fin ρ, Fin.castLE hρ j ∈ Jfix ∧ f j ≠ φ (Fin.castLE hρ j)) :
    ¬ ∃ g : Fin m →o Fin n, OrderHom.IsPrefixExtension hρ f g ∧ ∀ k ∈ Jfix, g k = φ k :=
  OrderHom.not_exists_isPrefixExtension_eqOn hρ f (Jfix : Set (Fin m)) φ hviol

/-- **Consistency pruning (geometric feasibility consequence)**: under pairwise non-overlapping
reference bins where every shared piece `k ∈ Jfix` has positive dimensions and inherited placement
fitting inside reference bin `φ k`, any partial OPM disagreeing with `φ` on an already-assigned
shared piece admits no feasible complete extension. -/
theorem prune_consistency_of_nonOverlapping {ρ m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {φ : Fin m → Fin n}
    {hρ : ρ ≤ m} {f : Fin ρ →o Fin n}
    (hnov : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (πRef i₁).NonOverlapping (binItem i₁) (πRef i₂) (binItem i₂))
    (hpos : ∀ k ∈ Jfix, (pieceItem k).IsPositive)
    (hfit : ∀ k ∈ Jfix, (fixed k).FitsInRect (pieceItem k) (πRef (φ k)) (binItem (φ k)))
    (hviol : ∃ j : Fin ρ, Fin.castLE hρ j ∈ Jfix ∧ f j ≠ φ (Fin.castLE hρ j)) :
    ¬ ∃ g : Fin m →o Fin n, OrderHom.IsPrefixExtension hρ f g ∧
      IsCompleteOPMFeasible binItem πRef pieceItem θp θd Jfix fixed g :=
  fun ⟨g, hext, hfeas⟩ ↦ prune_consistency hviol ⟨g, hext, fun k hk ↦
    eq_of_isCompleteOPMFeasible_of_mem_fixed hnov hfeas hk (hpos k hk) (hfit k hk)⟩

end ConsistencyPruning

/-! ### 7. Sibling-Node Dominance Rule -/

section SiblingDominance

/-- Exact piece-set insertion identity for sibling children: when siblings `f, f' : Fin (ρ + 1) →o
Fin n` agree on all earlier pieces and `f (Fin.last ρ) < f' (Fin.last ρ)`, extending both by
assigning piece `j_{ρ+1}` to bin `i' := f' (Fin.last ρ)` inserts piece `ρ` into the piece set of
bin `i'`. -/
theorem mappedBinPieces_snocSucc_eq_insert {ρ m n : ℕ} (hρ : ρ + 2 ≤ m)
    {f f' : Fin (ρ + 1) →o Fin n}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ)) :
    mappedBinPieces hρ (f'.snocSucc (f' (Fin.last ρ)) le_rfl) (f' (Fin.last ρ)) =
      insert (Fin.castLE hρ (Fin.last ρ).castSucc)
        (mappedBinPieces hρ (f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)) (f' (Fin.last ρ))) := by
  simp only [mappedBinPieces_def]
  rw [OrderHom.fiberFinset_snocSucc_eq_insert hcast hlt, Finset.map_insert]
  rfl

/-- Strict piece-set containment for sibling children: under the hypotheses of
`mappedBinPieces_snocSucc_eq_insert`, bin `i' := f' (Fin.last ρ)` receives strictly fewer pieces
under `f.snocSucc i'` than under `f'.snocSucc i'`. -/
theorem mappedBinPieces_snocSucc_ssubset {ρ m n : ℕ} (hρ : ρ + 2 ≤ m)
    {f f' : Fin (ρ + 1) →o Fin n}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ)) :
    mappedBinPieces hρ (f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)) (f' (Fin.last ρ)) ⊂
      mappedBinPieces hρ (f'.snocSucc (f' (Fin.last ρ)) le_rfl) (f' (Fin.last ρ)) := by
  simp only [mappedBinPieces_def]
  exact Finset.map_ssubset_map.mpr (OrderHom.fiberFinset_snocSucc_ssubset hcast hlt)

/-- **Sibling-node dominance (full local bin feasibility)**: given siblings
`f, f' : Fin (ρ + 1) →o Fin n` agreeing on all earlier pieces with
`f (Fin.last ρ) < f' (Fin.last ρ) =: i'`, if the child `f.snocSucc i'` is infeasible at bin `i'`,
then the sibling child `f'.snocSucc i'` is also infeasible at bin `i'`. -/
theorem prune_sibling_dominance {ρ m n : ℕ} {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {hρ : ρ + 2 ≤ m}
    {f f' : Fin (ρ + 1) →o Fin n}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ))
    (hinfeas : ¬ IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ
      (f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)) (f' (Fin.last ρ))) :
    ¬ IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ
      (f'.snocSucc (f' (Fin.last ρ)) le_rfl) (f' (Fin.last ρ)) :=
  fun hfeas ↦
    hinfeas (hfeas.of_mappedBinPieces_subset (mappedBinPieces_snocSucc_ssubset hρ hcast hlt).subset)

/-- **Sibling-node dominance subtree pruning**: under the hypotheses of `prune_sibling_dominance`,
no complete OPM `h : Fin m →o Fin n` extending the dominated sibling child `f'.snocSucc i'` is
feasible. -/
theorem prune_sibling_dominance_extensions {ρ m n : ℕ} {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {hρ : ρ + 2 ≤ m}
    {f f' : Fin (ρ + 1) →o Fin n}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ))
    (hinfeas : ¬ IsBinFeasibleAt binItem πRef pieceItem θp θd Jfix fixed hρ
      (f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)) (f' (Fin.last ρ))) :
    ¬ ∃ h : Fin m →o Fin n,
      OrderHom.IsPrefixExtension hρ (f'.snocSucc (f' (Fin.last ρ)) le_rfl) h ∧
      IsCompleteOPMFeasible binItem πRef pieceItem θp θd Jfix fixed h :=
  fun ⟨_, hext, hfeas⟩ ↦ prune_sibling_dominance hcast hlt hinfeas
    ((hfeas (f' (Fin.last ρ))).of_mappedBinPieces_subset
      (mappedBinPieces_subset_of_isPrefixExtension hext (f' (Fin.last ρ))))

/-- **Sibling-node dominance (partial single-order feasibility)**: single-order version of
`prune_sibling_dominance` for `IsPartialBinFeasibleAt`. -/
theorem prune_sibling_dominance_partial {ρ m n : ℕ} {binItem : Fin n → RectItem}
    {πRef : Fin n → Placement} {pieceItem : Fin m → RectItem} {θ : Fin m → Fin m → Prop}
    {hρ : ρ + 2 ≤ m} {f f' : Fin (ρ + 1) →o Fin n}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ))
    (hinfeas : ¬ IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ
      (f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)) (f' (Fin.last ρ))) :
    ¬ IsPartialBinFeasibleAt binItem πRef pieceItem θ hρ
      (f'.snocSucc (f' (Fin.last ρ)) le_rfl) (f' (Fin.last ρ)) :=
  fun hfeas ↦
    hinfeas (hfeas.of_mappedBinPieces_subset (mappedBinPieces_snocSucc_ssubset hρ hcast hlt).subset)

end SiblingDominance

/-! ### 8. Precomputed Admissible Bin Sets -/

section AdmissibleBins

/-- Bins admissible for the next piece under the search-tree monotonicity requirement alone. -/
def treeMonoBins {ρ n : ℕ} (f : Fin ρ →o Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun b ↦ ∀ k : Fin ρ, f k ≤ b
theorem treeMonoBins_def {ρ n : ℕ} (f : Fin ρ →o Fin n) :
    treeMonoBins f = Finset.univ.filter (fun b ↦ ∀ k : Fin ρ, f k ≤ b) := rfl
@[simp, grind =] theorem mem_treeMonoBins_iff {ρ n : ℕ} {f : Fin ρ →o Fin n} {b : Fin n} :
    b ∈ treeMonoBins f ↔ ∀ k : Fin ρ, f k ≤ b := by simp [treeMonoBins_def]

/-- At positive depth `ρ + 1`, tree monotonicity for the next piece reduces to `openBin f ≤ b`. -/
theorem mem_treeMonoBins_succ_iff {ρ n : ℕ} {f : Fin (ρ + 1) →o Fin n} {b : Fin n} :
    b ∈ treeMonoBins f ↔ openBin f ≤ b := by
  rw [mem_treeMonoBins_iff, openBin_eq_last]
  exact ⟨fun h ↦ h (Fin.last ρ), fun h k ↦ (f.monotone (Fin.le_last k)).trans h⟩

/-- Bins admissible for the next piece `⟨ρ, hρ⟩` under cross-order monotonicity relative to the
already-assigned prefix `f : Fin ρ →o Fin n`. -/
def crossMonoBins {ρ m n : ℕ} (otherPieceLt : Fin m → Fin m → Prop) [DecidableRel otherPieceLt]
    (otherBinLE : Fin n → Fin n → Prop) [DecidableRel otherBinLE]
    (hρ : ρ + 1 ≤ m) (f : Fin ρ →o Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun b ↦
    (∀ k : Fin ρ, otherPieceLt (Fin.castLE (Nat.le_of_succ_le hρ) k) ⟨ρ, hρ⟩ →
      otherBinLE (f k) b) ∧
    (∀ k : Fin ρ, otherPieceLt ⟨ρ, hρ⟩ (Fin.castLE (Nat.le_of_succ_le hρ) k) →
      otherBinLE b (f k))
theorem crossMonoBins_def {ρ m n : ℕ} (otherPieceLt : Fin m → Fin m → Prop)
    [DecidableRel otherPieceLt] (otherBinLE : Fin n → Fin n → Prop) [DecidableRel otherBinLE]
    (hρ : ρ + 1 ≤ m) (f : Fin ρ →o Fin n) :
    crossMonoBins otherPieceLt otherBinLE hρ f =
      Finset.univ.filter (fun b ↦
        (∀ k : Fin ρ, otherPieceLt (Fin.castLE (Nat.le_of_succ_le hρ) k) ⟨ρ, hρ⟩ →
          otherBinLE (f k) b) ∧
        (∀ k : Fin ρ, otherPieceLt ⟨ρ, hρ⟩ (Fin.castLE (Nat.le_of_succ_le hρ) k) →
          otherBinLE b (f k))) := rfl
@[simp, grind =] theorem mem_crossMonoBins_iff {ρ m n : ℕ}
    {otherPieceLt : Fin m → Fin m → Prop} [DecidableRel otherPieceLt]
    {otherBinLE : Fin n → Fin n → Prop} [DecidableRel otherBinLE]
    {hρ : ρ + 1 ≤ m} {f : Fin ρ →o Fin n} {b : Fin n} :
    b ∈ crossMonoBins otherPieceLt otherBinLE hρ f ↔
      (∀ k : Fin ρ, otherPieceLt (Fin.castLE (Nat.le_of_succ_le hρ) k) ⟨ρ, hρ⟩ →
        otherBinLE (f k) b) ∧
      (∀ k : Fin ρ, otherPieceLt ⟨ρ, hρ⟩ (Fin.castLE (Nat.le_of_succ_le hρ) k) →
        otherBinLE b (f k)) := by simp [crossMonoBins_def]

/-- Bins admissible for piece `j` under inherited-placement consistency (`{φ j}` if `j ∈ Jfix`,
otherwise all bins `Finset.univ`). -/
def consistentBins {m n : ℕ} (Jfix : Finset (Fin m)) (φ : Fin m → Fin n) (j : Fin m) :
    Finset (Fin n) :=
  if j ∈ Jfix then {φ j} else Finset.univ
theorem consistentBins_def {m n : ℕ} (Jfix : Finset (Fin m)) (φ : Fin m → Fin n) (j : Fin m) :
    consistentBins Jfix φ j = if j ∈ Jfix then {φ j} else Finset.univ := rfl
@[simp, grind =] theorem mem_consistentBins_iff {m n : ℕ} {Jfix : Finset (Fin m)}
    {φ : Fin m → Fin n} {j : Fin m} {b : Fin n} :
    b ∈ consistentBins Jfix φ j ↔ (j ∈ Jfix → b = φ j) := by
  by_cases hj : j ∈ Jfix <;> simp [consistentBins_def, hj]

/-- Precomputed admissible bin set for extending `f : Fin ρ →o Fin n` (`ρ + 1 ≤ m`) to piece
`⟨ρ, hρ⟩`: the intersection of tree-monotone, cross-order-monotone, and consistency-compatible
bins. -/
def admissibleBins {ρ m n : ℕ} (otherPieceLt : Fin m → Fin m → Prop) [DecidableRel otherPieceLt]
    (otherBinLE : Fin n → Fin n → Prop) [DecidableRel otherBinLE]
    (Jfix : Finset (Fin m)) (φ : Fin m → Fin n) (hρ : ρ + 1 ≤ m) (f : Fin ρ →o Fin n) :
    Finset (Fin n) :=
  treeMonoBins f ∩ crossMonoBins otherPieceLt otherBinLE hρ f ∩ consistentBins Jfix φ ⟨ρ, hρ⟩
theorem admissibleBins_def {ρ m n : ℕ} (otherPieceLt : Fin m → Fin m → Prop)
    [DecidableRel otherPieceLt] (otherBinLE : Fin n → Fin n → Prop) [DecidableRel otherBinLE]
    (Jfix : Finset (Fin m)) (φ : Fin m → Fin n) (hρ : ρ + 1 ≤ m) (f : Fin ρ →o Fin n) :
    admissibleBins otherPieceLt otherBinLE Jfix φ hρ f =
      treeMonoBins f ∩ crossMonoBins otherPieceLt otherBinLE hρ f ∩
        consistentBins Jfix φ ⟨ρ, hρ⟩ := rfl
@[simp, grind =] theorem mem_admissibleBins_iff {ρ m n : ℕ}
    {otherPieceLt : Fin m → Fin m → Prop} [DecidableRel otherPieceLt]
    {otherBinLE : Fin n → Fin n → Prop} [DecidableRel otherBinLE]
    {Jfix : Finset (Fin m)} {φ : Fin m → Fin n} {hρ : ρ + 1 ≤ m} {f : Fin ρ →o Fin n}
    {b : Fin n} :
    b ∈ admissibleBins otherPieceLt otherBinLE Jfix φ hρ f ↔
      (∀ k : Fin ρ, f k ≤ b) ∧
      ((∀ k : Fin ρ, otherPieceLt (Fin.castLE (Nat.le_of_succ_le hρ) k) ⟨ρ, hρ⟩ →
          otherBinLE (f k) b) ∧
        (∀ k : Fin ρ, otherPieceLt ⟨ρ, hρ⟩ (Fin.castLE (Nat.le_of_succ_le hρ) k) →
          otherBinLE b (f k))) ∧
      (⟨ρ, hρ⟩ ∈ Jfix → b = φ ⟨ρ, hρ⟩) := by simp [admissibleBins_def, and_assoc]

/-- Any complete OPM `g : Fin m →o Fin n` extending `f : Fin ρ →o Fin n` that satisfies both
cross-order monotonicity and fixed-bin consistency must assign piece `⟨ρ, hρ⟩` to a bin in
`admissibleBins`. -/
theorem last_mem_admissibleBins_of_extension {ρ m n : ℕ}
    {otherPieceLt : Fin m → Fin m → Prop} [DecidableRel otherPieceLt]
    {otherBinLE : Fin n → Fin n → Prop} [DecidableRel otherBinLE]
    {Jfix : Finset (Fin m)} {φ : Fin m → Fin n} {hρ : ρ + 1 ≤ m}
    {f : Fin ρ →o Fin n} {g : Fin m →o Fin n}
    (hext : OrderHom.IsPrefixExtension (Nat.le_of_succ_le hρ) f g)
    (hcross : ∀ a b : Fin m, otherPieceLt a b → otherBinLE (g a) (g b))
    (hcons : ∀ k ∈ Jfix, g k = φ k) :
    g ⟨ρ, hρ⟩ ∈ admissibleBins otherPieceLt otherBinLE Jfix φ hρ f := by
  rw [mem_admissibleBins_iff]
  refine ⟨fun k ↦ ?_, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun hmem ↦ hcons ⟨ρ, hρ⟩ hmem⟩
  · rw [← hext.apply_castLE k]; exact g.monotone (Fin.mk_le_mk.mpr k.isLt.le)
  · rw [← hext.apply_castLE k]; exact hcross _ _ hk
  · rw [← hext.apply_castLE k]; exact hcross _ _ hk

/-- Geometric soundness of `admissibleBins`: under pairwise non-overlapping reference bins with
positive shared pieces fitting in `φ`, any cross-order-monotone complete feasible OPM extending
`f` must choose its next bin inside `admissibleBins`. -/
theorem last_mem_admissibleBins_of_completeOPMFeasible {ρ m n : ℕ}
    {binItem : Fin n → RectItem} {πRef : Fin n → Placement}
    {pieceItem : Fin m → RectItem} {θp θd : Fin m → Fin m → Prop}
    {otherPieceLt : Fin m → Fin m → Prop} [DecidableRel otherPieceLt]
    {otherBinLE : Fin n → Fin n → Prop} [DecidableRel otherBinLE]
    {Jfix : Finset (Fin m)} {fixed : Fin m → Placement} {φ : Fin m → Fin n}
    {hρ : ρ + 1 ≤ m} {f : Fin ρ →o Fin n} {g : Fin m →o Fin n}
    (hnov : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (πRef i₁).NonOverlapping (binItem i₁) (πRef i₂) (binItem i₂))
    (hpos : ∀ k ∈ Jfix, (pieceItem k).IsPositive)
    (hfit : ∀ k ∈ Jfix, (fixed k).FitsInRect (pieceItem k) (πRef (φ k)) (binItem (φ k)))
    (hext : OrderHom.IsPrefixExtension (Nat.le_of_succ_le hρ) f g)
    (hcross : ∀ a b : Fin m, otherPieceLt a b → otherBinLE (g a) (g b))
    (hfeas : IsCompleteOPMFeasible binItem πRef pieceItem θp θd Jfix fixed g) :
    g ⟨ρ, hρ⟩ ∈ admissibleBins otherPieceLt otherBinLE Jfix φ hρ f :=
  last_mem_admissibleBins_of_extension hext hcross fun k hk ↦
    eq_of_isCompleteOPMFeasible_of_mem_fixed hnov hfeas hk (hpos k hk) (hfit k hk)

end AdmissibleBins

/-! ### 9. Concrete Positive-Dimension 2D Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete 3-bin reference items inside a `40 × 20` trunk: `10 × 10`, `15 × 15`, and `15 × 20`.
-/
def treeWitnessBinItem : Fin 3 → RectItem := ![⟨10, 10⟩, ⟨15, 15⟩, ⟨15, 20⟩]
theorem treeWitnessBinItem_def :
    treeWitnessBinItem = ![⟨10, 10⟩, ⟨15, 15⟩, ⟨15, 20⟩] := rfl
@[simp, grind =] theorem treeWitnessBinItem_apply (i : Fin 3) :
    treeWitnessBinItem i = (![⟨10, 10⟩, ⟨15, 15⟩, ⟨15, 20⟩] : Fin 3 → RectItem) i := rfl

/-- Pairwise non-overlapping reference placements of the 3 bins in `[0, 40] × [0, 20]`. -/
def treeWitnessRefPlace : Fin 3 → Placement := ![⟨0, 0, false⟩, ⟨10, 0, false⟩, ⟨25, 0, false⟩]
theorem treeWitnessRefPlace_def :
    treeWitnessRefPlace = ![⟨0, 0, false⟩, ⟨10, 0, false⟩, ⟨25, 0, false⟩] := rfl
@[simp, grind =] theorem treeWitnessRefPlace_apply (i : Fin 3) :
    treeWitnessRefPlace i =
      (![⟨0, 0, false⟩, ⟨10, 0, false⟩, ⟨25, 0, false⟩] : Fin 3 → Placement) i := rfl

/-- Concrete 4 positive pieces: `8 × 8`, `10 × 10`, `15 × 16`, and `15 × 4`. -/
def treeWitnessPieceItem : Fin 4 → RectItem := ![⟨8, 8⟩, ⟨10, 10⟩, ⟨15, 16⟩, ⟨15, 4⟩]
theorem treeWitnessPieceItem_def :
    treeWitnessPieceItem = ![⟨8, 8⟩, ⟨10, 10⟩, ⟨15, 16⟩, ⟨15, 4⟩] := rfl
@[simp, grind =] theorem treeWitnessPieceItem_apply (j : Fin 4) :
    treeWitnessPieceItem j =
      (![⟨8, 8⟩, ⟨10, 10⟩, ⟨15, 16⟩, ⟨15, 4⟩] : Fin 4 → RectItem) j := rfl

/-- Inherited fixed placement for shared piece `0` inside reference bin `0`. -/
def treeWitnessFixed : Fin 4 → Placement := fun _ ↦ ⟨0, 0, false⟩
theorem treeWitnessFixed_def : treeWitnessFixed = fun _ ↦ ⟨0, 0, false⟩ := rfl
@[simp, grind =] theorem treeWitnessFixed_apply (j : Fin 4) :
    treeWitnessFixed j = ⟨0, 0, false⟩ := rfl

/-- Inherited bin assignment mapping shared piece `0` to bin `0`. -/
def treeWitnessFixedBin : Fin 4 → Fin 3 := fun _ ↦ 0
theorem treeWitnessFixedBin_def : treeWitnessFixedBin = fun _ ↦ 0 := rfl
@[simp, grind =] theorem treeWitnessFixedBin_apply (j : Fin 4) :
    treeWitnessFixedBin j = 0 := rfl

/-- All 3 witness reference bins fit inside the `40 × 20` trunk and are pairwise non-overlapping.
-/
theorem treeWitness_bins_geomFeasible :
    IsGeomFeasibleOn ⟨40, 20⟩ treeWitnessBinItem Finset.univ treeWitnessRefPlace := by
  refine ⟨fun i _ ↦ ?_, fun i₁ _ i₂ _ hne ↦ ?_⟩
  · fin_cases i <;> simp [Placement.fitsInBin_iff] <;> norm_num
  · fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Placement.nonOverlapping_iff] <;> norm_num

private lemma treeWitness_bins_nonOverlapping :
    ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ →
      (treeWitnessRefPlace i₁).NonOverlapping (treeWitnessBinItem i₁)
        (treeWitnessRefPlace i₂) (treeWitnessBinItem i₂) :=
  fun i₁ i₂ hne ↦ treeWitness_bins_geomFeasible.2 i₁ (Finset.mem_univ _) i₂ (Finset.mem_univ _) hne

private lemma treeWitness_pieces_isPositive (j : Fin 4) : (treeWitnessPieceItem j).IsPositive := by
  fin_cases j <;> simp [RectItem.isPositive_iff]

private lemma treeWitness_bins_isNonneg (i : Fin 3) : (treeWitnessBinItem i).IsNonneg := by
  fin_cases i <;> simp [RectItem.isNonneg_iff]

/-- Exact search-tree cardinality check for `m = 4` pieces and `n = 3` bins: `15` leaves and `35`
total tree nodes. -/
theorem treeWitness_card_counts :
    Fintype.card {v : OPMTree 4 3 // v.1 = Fin.last 4} = 15 ∧
      Fintype.card (OPMTree 4 3) = 35 := by
  rw [card_opmTree_leaves, card_opmTree_eq_choose]; decide

/-- Concrete non-vacuity witness showing the 3-bin, 4-piece instance admits a genuinely feasible
complete OPM `![0, 1, 2, 2]` respecting pickup and delivery precedences `j' < j` and the fixed
placement of piece `0` in bin `0`. -/
theorem treeWitness_completeOPM_feasible :
    IsCompleteOPMFeasible treeWitnessBinItem treeWitnessRefPlace treeWitnessPieceItem
      (fun j j' ↦ j' < j) (fun j j' ↦ j' < j) {0} treeWitnessFixed
      (OrderHom.ofAdjacent (![0, 1, 2, 2] : Fin 4 → Fin 3) (by decide)) := by
  let π : Fin 4 → Placement := ![⟨0, 0, false⟩, ⟨10, 0, false⟩, ⟨25, 0, false⟩, ⟨25, 16, false⟩]
  intro i
  refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [mappedBinPieces_refl, OrderHom.mem_fiberFinset_iff] at hj
    fin_cases i <;> fin_cases j <;> simp_all [π, Placement.fitsInRect_iff] <;> norm_num
  · intro j hj j' hj' hne
    rw [mappedBinPieces_refl, OrderHom.mem_fiberFinset_iff] at hj hj'
    fin_cases i <;> fin_cases j <;> fin_cases j' <;> simp_all [π, Placement.nonOverlapping_iff]
  · intro j hj j' hj' hlt
    rw [mappedBinPieces_refl, OrderHom.mem_fiberFinset_iff] at hj hj'
    fin_cases i <;> fin_cases j <;> fin_cases j' <;> simp_all [π, Placement.rearAccessibleOver_iff]
  · intro j hj j' hj' hlt
    rw [mappedBinPieces_refl, OrderHom.mem_fiberFinset_iff] at hj hj'
    fin_cases i <;> fin_cases j <;> fin_cases j' <;> simp_all [π, Placement.rearAccessibleOver_iff]
  · intro j _ hjfix
    rw [Finset.mem_singleton] at hjfix; subst hjfix; rfl

/-- Concrete witness for closed-bin infeasibility pruning: at internal depth `3 < 4`, node
`![0, 0, 1]` closes bin `0` with pieces `{0, 1}` of combined area `164 > 100`, pruning all complete
extensions in `Fin 4 →o Fin 3`. -/
theorem treeWitness_closedBin_pruned :
    ¬ ∃ g : Fin 4 →o Fin 3,
      OrderHom.IsPrefixExtension (by decide : 3 ≤ 4)
        (OrderHom.ofAdjacent (![0, 0, 1] : Fin 3 → Fin 3) (by decide)) g ∧
      IsCompleteOPMFeasible treeWitnessBinItem treeWitnessRefPlace treeWitnessPieceItem
        (fun j j' ↦ j' < j) (fun j j' ↦ j' < j) {0} treeWitnessFixed g := by
  let f : Fin 3 →o Fin 3 := OrderHom.ofAdjacent ![0, 0, 1] (by decide)
  have hclosed : (0 : Fin 3) ∈ closedBins f :=
    mem_closedBins_iff.mpr ⟨⟨0, by simp [f]⟩, by simp [f]⟩
  have hset : mappedBinPieces (by decide : 3 ≤ 4) f 0 = ({0, 1} : Finset (Fin 4)) := by
    ext j
    simp only [mem_mappedBinPieces_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases j
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, by simp [f], rfl⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, by simp [f], rfl⟩⟩
    · exact ⟨by rintro ⟨k, hk, hkeq⟩; fin_cases k <;> simp [f] at hk hkeq, by decide⟩
    · exact ⟨by rintro ⟨k, hk, hkeq⟩; fin_cases k <;> simp [f] at hk hkeq, by decide⟩
  have hinfeas : ¬ IsBinFeasibleAt treeWitnessBinItem treeWitnessRefPlace treeWitnessPieceItem
      (fun j j' ↦ j' < j) (fun j j' ↦ j' < j) {0} treeWitnessFixed (by decide : 3 ≤ 4) f 0 := by
    refine not_isBinFeasibleAt_of_area_gt (fun j _ ↦ (treeWitness_pieces_isPositive j).isNonneg)
      (treeWitness_bins_isNonneg 0) ?_
    rw [hset]; simp [RectItem.area_def]
  exact prune_closedBin_infeasible hclosed hinfeas

/-- Concrete witness for cross-order monotonicity pruning: if the delivery order swaps pieces `0`
and `1` (`Equiv.swap 0 1`), then internal node `![0, 1]` at depth `2 < 4` admits no complete
extension monotone in the delivery order. -/
theorem treeWitness_monotonicity_pruned :
    ¬ ∃ g : Fin 4 →o Fin 3,
      OrderHom.IsPrefixExtension (by decide : 2 ≤ 4)
        (OrderHom.ofAdjacent (![0, 1] : Fin 2 → Fin 3) (by decide)) g ∧
      Monotone (fun k : Fin 4 ↦ g ((Equiv.swap (0 : Fin 4) 1).symm k)) :=
  prune_monotonicity_perm (Equiv.swap (0 : Fin 4) 1) (Equiv.refl (Fin 3)) ⟨1, 0, by decide, by simp⟩

/-- Concrete witness for inherited-placement consistency pruning: assigning shared piece `0` (fixed
in bin `0`) to bin `1` at depth `1 < 4` yields no feasible complete extension. -/
theorem treeWitness_consistency_pruned :
    ¬ ∃ g : Fin 4 →o Fin 3,
      OrderHom.IsPrefixExtension (by decide : 1 ≤ 4)
        ((opmDepthOneEquiv 3).symm 1) g ∧
      IsCompleteOPMFeasible treeWitnessBinItem treeWitnessRefPlace treeWitnessPieceItem
        (fun j j' ↦ j' < j) (fun j j' ↦ j' < j) {0} treeWitnessFixed g := by
  refine prune_consistency_of_nonOverlapping (φ := treeWitnessFixedBin)
    treeWitness_bins_nonOverlapping (fun k _ ↦ treeWitness_pieces_isPositive k) (fun k hk ↦ ?_)
    ⟨0, by simp, by simp⟩
  rw [Finset.mem_singleton] at hk; subst hk; simp [Placement.fitsInRect_iff]; norm_num

/-- Concrete witness for sibling-node dominance pruning: for sibling parents `![0, 0]` and
`![0, 1]` at depth `2`, assigning piece `2` (`15 × 16`, area `240 > 225`) to bin `1` makes
`![0, 0, 1]` infeasible at bin `1`, hence prunes the sibling child `![0, 1, 1]` and its entire
subtree in `Fin 4 →o Fin 3`. -/
theorem treeWitness_sibling_pruned :
    ¬ ∃ h : Fin 4 →o Fin 3,
      OrderHom.IsPrefixExtension (by decide : 3 ≤ 4)
        (OrderHom.ofAdjacent (![0, 1, 1] : Fin 3 → Fin 3) (by decide)) h ∧
      IsCompleteOPMFeasible treeWitnessBinItem treeWitnessRefPlace treeWitnessPieceItem
        (fun j j' ↦ j' < j) (fun j j' ↦ j' < j) {0} treeWitnessFixed h := by
  let f : Fin 2 →o Fin 3 := OrderHom.ofAdjacent ![0, 0] (by decide)
  let f' : Fin 2 →o Fin 3 := OrderHom.ofAdjacent ![0, 1] (by decide)
  have hcast : ∀ k : Fin 1, f k.castSucc = f' k.castSucc := fun k ↦ by fin_cases k; rfl
  have hlt : f (Fin.last 1) < f' (Fin.last 1) := by change (0 : Fin 3) < 1; decide
  have hg : f.snocSucc (f' (Fin.last 1)) (le_of_lt hlt) =
      OrderHom.ofAdjacent (![0, 0, 1] : Fin 3 → Fin 3) (by decide) := by ext i; fin_cases i <;> rfl
  have hg' : OrderHom.ofAdjacent (![0, 1, 1] : Fin 3 → Fin 3) (by decide) =
      f'.snocSucc (f' (Fin.last 1)) le_rfl := by ext i; fin_cases i <;> rfl
  have hflast : f' (Fin.last 1) = 1 := rfl
  have hset : mappedBinPieces (by decide : 3 ≤ 4)
      (f.snocSucc (f' (Fin.last 1)) (le_of_lt hlt)) (f' (Fin.last 1)) = ({2} : Finset (Fin 4)) := by
    rw [hg, hflast]; ext j; simp only [mem_mappedBinPieces_iff, Finset.mem_singleton]
    fin_cases j
    · exact ⟨by rintro ⟨k, hk, hkeq⟩; fin_cases k <;> simp at hk hkeq, by decide⟩
    · exact ⟨by rintro ⟨k, hk, hkeq⟩; fin_cases k <;> simp at hk hkeq, by decide⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨2, by simp, rfl⟩⟩
    · exact ⟨by rintro ⟨k, hk, hkeq⟩; fin_cases k <;> simp at hk hkeq, by decide⟩
  have hinfeas : ¬ IsBinFeasibleAt treeWitnessBinItem treeWitnessRefPlace treeWitnessPieceItem
      (fun j j' ↦ j' < j) (fun j j' ↦ j' < j) {0} treeWitnessFixed (by decide : 3 ≤ 4)
      (f.snocSucc (f' (Fin.last 1)) (le_of_lt hlt)) (f' (Fin.last 1)) := by
    refine not_isBinFeasibleAt_of_area_gt (fun j _ ↦ (treeWitness_pieces_isPositive j).isNonneg)
      (treeWitness_bins_isNonneg 1) ?_
    rw [hset, hflast]; simp [RectItem.area_def]; norm_num
  rw [hg']
  exact prune_sibling_dominance_extensions hcast hlt hinfeas

/-- At the root of the witness search tree, precomputing admissible bins restricts piece `0`
(shared and fixed in bin `0`) immediately to the singleton `{0}`. -/
theorem treeWitness_admissibleBins_root :
    admissibleBins (fun a b : Fin 4 ↦ a < b) (fun i₁ i₂ : Fin 3 ↦ i₁ ≤ i₂)
      {0} treeWitnessFixedBin (by decide : 0 + 1 ≤ 4) (opmRoot 3) = {0} := by
  ext b; simp only [mem_admissibleBins_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2.2 (by simp), fun hb ↦ by
    subst hb; exact ⟨fun k ↦ k.elim0, ⟨fun k ↦ k.elim0, fun k ↦ k.elim0⟩, fun _ ↦ rfl⟩⟩

end ConcreteWitnesses

end PackingPDP
