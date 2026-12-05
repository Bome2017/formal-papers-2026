module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Soumya Nalli, Karthikeya Polisetty,
   Jayalal Sarma, "On Condensation of Block Sensitivity, Certificate Complexity and the
   $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity", arXiv:2602.01042,
   https://arxiv.org/abs/2602.01042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01042.CheatSheetDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Self-Contained Restriction Upper Bound for $(\mathsf{TRIBES}_n)_{CS}$

This module proves, completely from scratch under standard Lean axioms (with no external axioms or
megatheorems), the Göös–Newman–Riazanov–Sokolov restriction upper bound for
$(\mathsf{TRIBES}_n)_{CS}$ cited in Section 4 of `arXiv:2602.01042`.

## Main definitions

* `Papers.arxiv_2602_01042.extendBy`: non-overwriting extension of a partial assignment on a
  finite coordinate set `S`.
* `Papers.arxiv_2602_01042.tribesCheatSheetOn`: restriction of $(\mathsf{TRIBES}_n)_{CS}$ to a
  subset `C` of cheat-sheet cells.

## Main results

* `Papers.arxiv_2602_01042.complexity_comp_fill_le_card_add`: querying a coordinate set `S`
  reduces decision-tree complexity to `S.card + d`.
* `Papers.arxiv_2602_01042.complexity_or_le`: subadditivity of decision-tree complexity under
  disjunction.
* `Papers.arxiv_2602_01042.decisionTree_complexity_tribesCheatSheet_restrict_le`: for any
  restriction `ρ` and parameter `1 ≤ t ≤ n`,
  $\mathsf{D}((\mathsf{TRIBES}_n)_{CS} \circ \rho.\mathrm{fill}) \le
    (|\rho.\mathrm{free}| / t + c n)(2 \lceil \log_2 n \rceil + 1) +
    c (2 t (c + 1) n + 4 n (2 c + 1)) + 2 (c (2 \lceil \log_2 n \rceil n) + c n)$.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.DecisionTree Finset

/-! ## Decision-Tree Composition and Bit-Flip Helpers -/

/-- Extend a partial assignment `ρ` on a finite set of coordinates `S` using values from `a`,
leaving coordinates already fixed by `ρ` unchanged. -/
@[expose] def extendBy {ι : Type*} [DecidableEq ι]
    (ρ : PartialAssignment ι) (S : Finset ι) (a : ι → Bool) : PartialAssignment ι :=
  fun i ↦ match ρ i with
    | some b => some b
    | none => if i ∈ S then some (a i) else none

/-- `extendBy ρ S a` always extends `ρ`. -/
theorem extends_extendBy {ι : Type*} [DecidableEq ι]
    (ρ : PartialAssignment ι) (S : Finset ι) (a : ι → Bool) :
    (extendBy ρ S a).Extends ρ := by
  intro i b h
  simp only [extendBy, h]

/-- Every coordinate in `S` is fixed by `extendBy ρ S a`. -/
theorem isSome_extendBy_of_mem {ι : Type*} [DecidableEq ι]
    (ρ : PartialAssignment ι) {S : Finset ι} {i : ι} (hi : i ∈ S) (a : ι → Bool) :
    (extendBy ρ S a i).isSome = true := by
  simp only [extendBy]
  cases ρ i with
  | some b => rfl
  | none => simp only [hi, ↓reduceIte, Option.isSome_some]

/-- If `a` agrees with `x` on `S`, then `(extendBy ρ S a).fill x = ρ.fill x`. -/
theorem fill_extendBy_eq_fill {ι : Type*} [DecidableEq ι]
    (ρ : PartialAssignment ι) (S : Finset ι) {a x : ι → Bool}
    (hag : ∀ i ∈ S, a i = x i) :
    (extendBy ρ S a).fill x = ρ.fill x := by
  funext i
  simp only [PartialAssignment.fill, extendBy]
  cases hρ : ρ i with
  | some b => rfl
  | none =>
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Option.getD_some, Option.getD_none, hag i hi]
    · simp only [hi, ↓reduceIte, Option.getD_none]

/-- Querying all coordinates in `S` and branching on the answers reduces
`DecisionTree.complexity (f ∘ ρ.fill)` to `S.card + d` whenever every extension `extendBy ρ S a`
has complexity at most `d`. -/
theorem complexity_comp_fill_le_card_add {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (ρ : PartialAssignment ι) (S : Finset ι) {d : ℕ}
    (h : ∀ a : ι → Bool, DecisionTree.complexity (f ∘ (extendBy ρ S a).fill) ≤ d) :
    DecisionTree.complexity (f ∘ ρ.fill) ≤ S.card + d := by
  classical
  have hex : ∀ a : ι → Bool,
      ∃ t : DecisionTree ι Bool, t.Computes (f ∘ (extendBy ρ S a).fill) ∧ t.depth ≤ d := by
    intro a
    obtain ⟨t, ht, hd⟩ :=
      DecisionTree.exists_computes_depth_eq_complexity (f ∘ (extendBy ρ S a).fill)
    exact ⟨t, ht, hd.le.trans (h a)⟩
  let ta : (ι → Bool) → DecisionTree ι Bool := fun a ↦ (hex a).choose
  let t : DecisionTree ι Bool := DecisionTree.graft S.toList ta (fun _ ↦ false)
  have ht_comp : t.Computes (f ∘ ρ.fill) := by
    intro x
    dsimp only [t]
    rw [DecisionTree.eval_graft]
    set a : ι → Bool := fun j ↦ if j ∈ S.toList then x j else false
    have hag : ∀ i ∈ S, a i = x i := by
      intro i hi
      have hmem : i ∈ S.toList := (Finset.mem_toList).mpr hi
      simp only [a, hmem, ↓reduceIte]
    have hta : (ta a).eval x = (f ∘ (extendBy ρ S a).fill) x := (hex a).choose_spec.1 x
    have hfill : (extendBy ρ S a).fill x = ρ.fill x := fill_extendBy_eq_fill ρ S hag
    rw [hta, Function.comp_apply, Function.comp_apply, hfill]
  have hdepth : t.depth ≤ S.card + d := by
    have h1 := DecisionTree.depth_graft_le S.toList ta (fun _ ↦ false) (d := d) fun a ↦
      (hex a).choose_spec.2
    rwa [Finset.length_toList] at h1
  exact (DecisionTree.complexity_le_depth ht_comp).trans hdepth

/-- Graft `t₂` onto every `false`-leaf of `t₁` to compute `t₁ || t₂`. -/
private def orTree {ι : Type*} :
    DecisionTree ι Bool → DecisionTree ι Bool → DecisionTree ι Bool
  | .leaf true, _ => .leaf true
  | .leaf false, t₂ => t₂
  | .node i l r, t₂ => .node i (orTree l t₂) (orTree r t₂)

private theorem eval_orTree {ι : Type*} (t₁ t₂ : DecisionTree ι Bool) (x : ι → Bool) :
    (orTree t₁ t₂).eval x = (t₁.eval x || t₂.eval x) := by
  induction t₁ with
  | leaf b => cases b <;> rfl
  | node i l r ihl ihr =>
    simp only [orTree, DecisionTree.eval_node]
    cases x i <;> simp [ihl, ihr]

private theorem depth_orTree_le {ι : Type*} (t₁ t₂ : DecisionTree ι Bool) :
    (orTree t₁ t₂).depth ≤ t₁.depth + t₂.depth := by
  induction t₁ with
  | leaf b => cases b <;> simp [orTree]
  | node i l r ihl ihr =>
    simp only [orTree, DecisionTree.depth_node]
    omega

/-- Decision-tree complexity of a disjunction is subadditive. -/
theorem complexity_or_le {ι : Type*} [Finite ι] (g₁ g₂ : (ι → Bool) → Bool) :
    DecisionTree.complexity (fun x ↦ g₁ x || g₂ x) ≤
      DecisionTree.complexity g₁ + DecisionTree.complexity g₂ := by
  obtain ⟨t₁, ht₁, hd₁⟩ := DecisionTree.exists_computes_depth_eq_complexity g₁
  obtain ⟨t₂, ht₂, hd₂⟩ := DecisionTree.exists_computes_depth_eq_complexity g₂
  have hcomp : (orTree t₁ t₂).Computes (fun x ↦ g₁ x || g₂ x) := fun x ↦ by
    rw [eval_orTree, ht₁ x, ht₂ x]
  calc DecisionTree.complexity (fun x ↦ g₁ x || g₂ x)
      ≤ (orTree t₁ t₂).depth := DecisionTree.complexity_le_depth hcomp
    _ ≤ t₁.depth + t₂.depth := depth_orTree_le t₁ t₂
    _ = DecisionTree.complexity g₁ + DecisionTree.complexity g₂ := by rw [hd₁, hd₂]

/-- A constant Boolean function has decision-tree complexity `0`. -/
private theorem complexity_eq_zero_of_const {ι : Type*} [Finite ι]
    {g : (ι → Bool) → Bool} {v : Bool} (hg : ∀ x, g x = v) :
    DecisionTree.complexity g = 0 := by
  have hcomp : (DecisionTree.leaf v : DecisionTree ι Bool).Computes g := fun x ↦ (hg x).symm
  exact Nat.eq_zero_of_le_zero (DecisionTree.complexity_le_depth hcomp)

/-- Swap the `false` and `true` subtrees at every internal node of a decision tree (preserving
leaf labels). -/
private def swapTree {ι : Type*} : DecisionTree ι Bool → DecisionTree ι Bool
  | .leaf b => .leaf b
  | .node i l r => .node i (swapTree r) (swapTree l)

private theorem eval_swapTree {ι : Type*} (t : DecisionTree ι Bool) (x : ι → Bool) :
    (swapTree t).eval x = t.eval (fun i ↦ !x i) := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr =>
    simp only [swapTree, DecisionTree.eval_node]
    cases x i <;> simp [ihl, ihr]

private theorem depth_swapTree {ι : Type*} (t : DecisionTree ι Bool) :
    (swapTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr => simp [swapTree, ihl, ihr, Nat.max_comm]

private theorem zeroDepth_swapTree {ι : Type*} (t : DecisionTree ι Bool) :
    zeroDepth (swapTree t) = oneDepth t := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr => simp [swapTree, ihl, ihr, Nat.max_comm]

private theorem oneDepth_swapTree {ι : Type*} (t : DecisionTree ι Bool) :
    oneDepth (swapTree t) = zeroDepth t := by
  induction t with
  | leaf b => rfl
  | node i l r ihl ihr => simp [swapTree, ihl, ihr, Nat.max_comm]

/-- Flipping all input bits preserves decision-tree complexity. -/
theorem decisionTree_complexity_comp_not {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    DecisionTree.complexity (fun x ↦ f (fun i ↦ !x i)) = DecisionTree.complexity f := by
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
    have hcomp : (swapTree t).Computes (fun x ↦ f (fun i ↦ !x i)) := fun x ↦ by
      rw [eval_swapTree, ht]
    exact (DecisionTree.complexity_le_depth hcomp).trans_eq ((depth_swapTree t).trans hd)
  · obtain ⟨t, ht, hd⟩ :=
      DecisionTree.exists_computes_depth_eq_complexity (fun x ↦ f (fun i ↦ !x i))
    have hcomp : (swapTree t).Computes f := fun x ↦ by
      rw [eval_swapTree, ht]
      dsimp only
      congr 1; funext i; exact Bool.not_not (x i)
    exact (DecisionTree.complexity_le_depth hcomp).trans_eq ((depth_swapTree t).trans hd)

/-- Flipping all input bits turns `0`-depth complexity into `1`-depth complexity (with no outer
negation needed). -/
theorem oneComplexity_comp_not {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    oneComplexity (fun x ↦ f (fun i ↦ !x i)) = zeroComplexity f := by
  apply le_antisymm
  · obtain ⟨t, ht, hd⟩ := exists_computes_zeroDepth_eq f
    have hcomp : (swapTree t).Computes (fun x ↦ f (fun i ↦ !x i)) := fun x ↦ by
      rw [eval_swapTree, ht]
    exact (oneComplexity_le_oneDepth hcomp).trans_eq ((oneDepth_swapTree t).trans hd)
  · obtain ⟨t, ht, hd⟩ :=
      exists_computes_oneDepth_eq (fun x ↦ f (fun i ↦ !x i))
    have hcomp : (swapTree t).Computes f := fun x ↦ by
      rw [eval_swapTree, ht]
      dsimp only
      congr 1; funext i; exact Bool.not_not (x i)
    exact (zeroComplexity_le_zeroDepth hcomp).trans_eq ((zeroDepth_swapTree t).trans hd)

/-- Partitioning a finite set by a predicate `p` splits its cardinality. -/
private theorem card_filter_add_card_filter_not' {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ s, ((if p x then 1 else 0) + (if ¬p x then 1 else 0))
      = ∑ _x ∈ s, 1 := Finset.sum_congr rfl fun x _ ↦ by by_cases h : p x <;> simp [h]
    _ = s.card := by simp

/-! ## Cell-Restricted Cheat Sheet and Single-Cell Upper Bound -/

/-- Filtered cheat sheet checking whether any cell `ℓ ∈ C` is valid. -/
@[expose] noncomputable def tribesCheatSheetOn (n c : ℕ) (C : Finset (Fin c → Bool))
    (z : CheatSheetIdx n c → Bool) : Bool :=
  @decide (∃ ℓ ∈ C, ValidCell n c z ℓ) (Classical.propDecidable _)

/-- `tribesCheatSheetOn n c C z = true` iff some `ℓ ∈ C` is a valid cell. -/
theorem tribesCheatSheetOn_eq_true_iff {n c : ℕ} {C : Finset (Fin c → Bool)}
    {z : CheatSheetIdx n c → Bool} :
    tribesCheatSheetOn n c C z = true ↔ ∃ ℓ ∈ C, ValidCell n c z ℓ := by
  simp only [tribesCheatSheetOn, decide_eq_true_eq]

/-- Filtering to `Finset.univ` recovers `tribesCheatSheet n c`. -/
theorem tribesCheatSheetOn_univ (n c : ℕ) (z : CheatSheetIdx n c → Bool) :
    tribesCheatSheetOn n c Finset.univ z = tribesCheatSheet n c z := by
  apply Bool.eq_iff_iff.mpr
  rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheet_eq_true_iff]
  simp

/-- `tribesCheatSheetOn` distributes over unions as Boolean `||`. -/
theorem tribesCheatSheetOn_union (n c : ℕ) (C₁ C₂ : Finset (Fin c → Bool))
    (z : CheatSheetIdx n c → Bool) :
    tribesCheatSheetOn n c (C₁ ∪ C₂) z =
      (tribesCheatSheetOn n c C₁ z || tribesCheatSheetOn n c C₂ z) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, tribesCheatSheetOn_eq_true_iff, mem_union]
  constructor
  · rintro ⟨ℓ, h1 | h2, hv⟩
    · exact Or.inl ⟨ℓ, h1, hv⟩
    · exact Or.inr ⟨ℓ, h2, hv⟩
  · rintro (⟨ℓ, h1, hv⟩ | ⟨ℓ, h2, hv⟩)
    · exact ⟨ℓ, Or.inl h1, hv⟩
    · exact ⟨ℓ, Or.inr h2, hv⟩

/-- `tribesCheatSheetOn` on the empty cell set is identically `false`. -/
theorem tribesCheatSheetOn_empty (n c : ℕ) (z : CheatSheetIdx n c → Bool) :
    tribesCheatSheetOn n c ∅ z = false := by
  rw [← Bool.not_eq_true, tribesCheatSheetOn_eq_true_iff]
  simp

/-- Set of all cheat-sheet coordinates belonging to cell `ℓ`. -/
private def cellCoords (n c : ℕ) (ℓ : Fin c → Bool) :
    Finset (CheatSheetIdx n c) :=
  (Finset.univ (α := Fin c × Fin n × Bool × Fin (Nat.clog 2 n))).map
    ⟨fun p ↦ Sum.inr (ℓ, p.1, p.2.1, p.2.2.1, p.2.2.2), fun a b h ↦ by
      have h' := Sum.inr.inj h; cases a; cases b; simp_all⟩

/-- Set of all `2 * Nat.clog 2 n` coordinates belonging to slot `(ℓ, a, s)`. -/
private def slotCoords (n c : ℕ) (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) :
    Finset (CheatSheetIdx n c) :=
  (Finset.univ (α := Bool × Fin (Nat.clog 2 n))).map
    ⟨fun p ↦ Sum.inr (ℓ, a, s, p.1, p.2), fun p₁ p₂ h ↦ by
      have h' := Sum.inr.inj h; cases p₁; cases p₂; simp_all⟩

private theorem card_cellCoords (n c : ℕ) (ℓ : Fin c → Bool) :
    (cellCoords n c ℓ).card = c * (2 * Nat.clog 2 n * n) := by
  simp only [cellCoords, Finset.card_map, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

private theorem card_slotCoords (n c : ℕ) (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) :
    (slotCoords n c ℓ a s).card = 2 * Nat.clog 2 n := by
  simp only [slotCoords, Finset.card_map, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]

private theorem mem_cellCoords {n c : ℕ} (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n)
    (isCol : Bool) (k : Fin (Nat.clog 2 n)) :
    Sum.inr (ℓ, a, s, isCol, k) ∈ cellCoords n c ℓ :=
  mem_map.mpr ⟨(a, s, isCol, k), mem_univ _, rfl⟩

private theorem mem_slotCoords {n c : ℕ} (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n)
    (isCol : Bool) (k : Fin (Nat.clog 2 n)) :
    Sum.inr (ℓ, a, s, isCol, k) ∈ slotCoords n c ℓ a s :=
  mem_map.mpr ⟨(isCol, k), mem_univ _, rfl⟩

private theorem slotCoords_subset_cellCoords (n c : ℕ) (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) :
    slotCoords n c ℓ a s ⊆ cellCoords n c ℓ := by
  intro idx hidx
  obtain ⟨⟨isCol, k⟩, _, rfl⟩ := mem_map.mp hidx
  exact mem_cellCoords ℓ a s isCol k

/-- **Single-cell verification bound**: checking a single cell `ℓ` under any restriction `ρ` takes
at most `c * (2 * Nat.clog 2 n * n) + c * n` queries. -/
theorem complexity_tribesCheatSheetOn_singleton_le (n c : ℕ) (ℓ : Fin c → Bool)
    (ρ : PartialAssignment (CheatSheetIdx n c)) :
    DecisionTree.complexity (tribesCheatSheetOn n c {ℓ} ∘ ρ.fill) ≤
      c * (2 * Nat.clog 2 n * n) + c * n := by
  classical
  rw [← card_cellCoords n c ℓ]
  refine complexity_comp_fill_le_card_add _ ρ (cellCoords n c ℓ) fun a₁ ↦ ?_
  let ρ₁ := extendBy ρ (cellCoords n c ℓ) a₁
  let zCell : CheatSheetIdx n c → Bool := ρ₁.fill (fun _ ↦ false)
  let validSlots : Finset (Fin c × Fin n) :=
    Finset.univ.filter fun p : Fin c × Fin n ↦
      csSlotRow zCell ℓ p.1 p.2 < n ∧ csSlotCol zCell ℓ p.1 p.2 < n
  let inPtrs : Finset (CheatSheetIdx n c) :=
    validSlots.attach.image fun ⟨p, hp⟩ ↦
      let h := (mem_filter.mp hp).2
      Sum.inl (p.1, ⟨csSlotRow zCell ℓ p.1 p.2, h.1⟩, ⟨csSlotCol zCell ℓ p.1 p.2, h.2⟩)
  have hinCard : inPtrs.card ≤ c * n := by
    calc inPtrs.card ≤ validSlots.attach.card := Finset.card_image_le
      _ = validSlots.card := Finset.card_attach
      _ ≤ (Finset.univ (α := Fin c × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = c * n := by simp [card_univ, Fintype.card_prod]
  refine (complexity_comp_fill_le_card_add _ ρ₁ inPtrs (d := 0) fun a₂ ↦ ?_).trans (by omega)
  let ρ₂ := extendBy ρ₁ inPtrs a₂
  let zRef : CheatSheetIdx n c → Bool := ρ₂.fill (fun _ ↦ false)
  have hconst : ∀ z : CheatSheetIdx n c → Bool,
      (tribesCheatSheetOn n c {ℓ} ∘ ρ₂.fill) z = tribesCheatSheetOn n c {ℓ} zRef := by
    intro z
    simp only [Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
    simp only [mem_singleton, exists_eq_left]
    have hρ₂_ext : ρ₂.Extends ρ₁ := extends_extendBy ρ₁ inPtrs a₂
    have hslot_any (w : CheatSheetIdx n c → Bool) (a : Fin c) (s : Fin n) :
        csSlotRow (ρ₂.fill w) ℓ a s = csSlotRow zCell ℓ a s ∧
        csSlotCol (ρ₂.fill w) ℓ a s = csSlotCol zCell ℓ a s := by
      have hbit (isCol : Bool) (k : Fin (Nat.clog 2 n)) :
          ρ₂.fill w (Sum.inr (ℓ, a, s, isCol, k)) = zCell (Sum.inr (ℓ, a, s, isCol, k)) := by
        obtain ⟨b, hb⟩ :=
          Option.isSome_iff_exists.mp (isSome_extendBy_of_mem ρ (mem_cellCoords ℓ a s isCol k) a₁)
        have hb₂ : ρ₂ (Sum.inr (ℓ, a, s, isCol, k)) = some b := hρ₂_ext _ _ hb
        simp only [zCell, PartialAssignment.fill, ρ₁, hb, hb₂, Option.getD_some]
      exact ⟨csSlotRow_congr (hbit false), csSlotCol_congr (hbit true)⟩
    have hslot₂ := hslot_any z
    have hslotRef := hslot_any (fun _ ↦ false)
    have hin_eq (a : Fin c) (s : Fin n)
        (hr : csSlotRow zCell ℓ a s < n) (hc' : csSlotCol zCell ℓ a s < n) :
        ρ₂.fill z (Sum.inl (a, ⟨csSlotRow zCell ℓ a s, hr⟩, ⟨csSlotCol zCell ℓ a s, hc'⟩)) =
        zRef (Sum.inl (a, ⟨csSlotRow zCell ℓ a s, hr⟩, ⟨csSlotCol zCell ℓ a s, hc'⟩)) := by
      have hp : (a, s) ∈ validSlots := mem_filter.mpr ⟨mem_univ _, hr, hc'⟩
      have hmem : Sum.inl (a, ⟨csSlotRow zCell ℓ a s, hr⟩, ⟨csSlotCol zCell ℓ a s, hc'⟩) ∈
          inPtrs := mem_image.mpr ⟨⟨(a, s), hp⟩, mem_attach _ _, rfl⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_extendBy_of_mem ρ₁ hmem a₂)
      simp only [zRef, PartialAssignment.fill, ρ₂, hb, Option.getD_some]
    refine forall_congr' fun a ↦ ?_
    cases hℓa : ℓ a with
    | true =>
      rw [validCopyCert_true_iff hℓa, validCopyCert_true_iff hℓa]
      refine forall_congr' fun s ↦ ?_
      rw [(hslot₂ a s).1, (hslot₂ a s).2, (hslotRef a s).1, (hslotRef a s).2]
      refine and_congr_right fun hrow ↦ ?_
      refine exists_congr fun hj ↦ ?_
      have hs_eq : (⟨csSlotRow zCell ℓ a s, hrow.symm ▸ s.isLt⟩ : Fin n) = s := Fin.ext hrow
      have hpt := hin_eq a s (hrow.symm ▸ s.isLt) hj
      rw [hs_eq] at hpt
      rw [hpt]
    | false =>
      rw [validCopyCert_false_iff hℓa, validCopyCert_false_iff hℓa]
      refine exists_congr fun i ↦ ?_
      have hslots : (∀ s : Fin n, csSlotRow (ρ₂.fill z) ℓ a s = i.val ∧
          csSlotCol (ρ₂.fill z) ℓ a s = s.val) ↔
          (∀ s : Fin n, csSlotRow zRef ℓ a s = i.val ∧ csSlotCol zRef ℓ a s = s.val) := by
        refine forall_congr' fun s ↦ ?_
        rw [(hslot₂ a s).1, (hslot₂ a s).2, (hslotRef a s).1, (hslotRef a s).2]
      have hval_iff (hmatch : ∀ s : Fin n, csSlotRow zRef ℓ a s = i.val ∧
          csSlotCol zRef ℓ a s = s.val) :
          (∀ j : Fin n, ρ₂.fill z (Sum.inl (a, i, j)) = false) ↔
          (∀ j : Fin n, zRef (Sum.inl (a, i, j)) = false) := by
        refine forall_congr' fun j ↦ ?_
        have hjr : csSlotRow zCell ℓ a j = i.val := by
          rw [← (hslotRef a j).1]; exact (hmatch j).1
        have hjc : csSlotCol zCell ℓ a j = j.val := by
          rw [← (hslotRef a j).2]; exact (hmatch j).2
        have hpt := hin_eq a j (hjr.symm ▸ i.isLt) (hjc.symm ▸ j.isLt)
        have hi_eq : (⟨csSlotRow zCell ℓ a j, hjr.symm ▸ i.isLt⟩ : Fin n) = i := Fin.ext hjr
        have hj_eq : (⟨csSlotCol zCell ℓ a j, hjc.symm ▸ j.isLt⟩ : Fin n) = j := Fin.ext hjc
        rw [hi_eq, hj_eq] at hpt
        rw [hpt]
      exact ⟨fun ⟨hm, hf⟩ ↦ ⟨hslots.mp hm, (hval_iff (hslots.mp hm)).mp hf⟩,
        fun ⟨hm, hf⟩ ↦ ⟨hslots.mpr hm, (hval_iff hm).mpr hf⟩⟩
  exact (complexity_eq_zero_of_const hconst).le

/-! ## Phase 1: Heavy-Cell Elimination -/

/-- Number of free coordinates in cell `ℓ` under partial assignment `ρ`. -/
private noncomputable def cellFreeCount {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (ℓ : Fin c → Bool) : ℕ :=
  ((cellCoords n c ℓ).filter fun idx ↦ ρ idx = none).card

/-- Number of free coordinates in slot `(ℓ, a, s)` under partial assignment `ρ`. -/
private noncomputable def slotFreeCount {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) : ℕ :=
  ((slotCoords n c ℓ a s).filter fun idx ↦ ρ idx = none).card

private theorem cellFreeCount_le_of_extends {n c : ℕ}
    {ρ ρ' : PartialAssignment (CheatSheetIdx n c)} (hext : ρ'.Extends ρ) (ℓ : Fin c → Bool) :
    cellFreeCount ρ' ℓ ≤ cellFreeCount ρ ℓ := by
  classical
  refine Finset.card_le_card fun idx hidx ↦ ?_
  have ⟨h1, h2⟩ := mem_filter.mp hidx
  refine mem_filter.mpr ⟨h1, ?_⟩
  cases hρ : ρ idx with
  | none => rfl
  | some b =>
    have := hext idx b hρ
    rw [this] at h2
    simp at h2

private theorem sum_cellFreeCount_le {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) :
    ∑ ℓ : Fin c → Bool, cellFreeCount ρ ℓ ≤ ρ.free.card := by
  classical
  have hdisj : Pairwise fun ℓ₁ ℓ₂ : Fin c → Bool ↦
      Disjoint ((cellCoords n c ℓ₁).filter fun idx ↦ ρ idx = none)
        ((cellCoords n c ℓ₂).filter fun idx ↦ ρ idx = none) := by
    intro ℓ₁ ℓ₂ hne
    refine disjoint_left.mpr fun idx h1 h2 ↦ ?_
    obtain ⟨p₁, _, rfl⟩ := mem_map.mp (mem_filter.mp h1).1
    obtain ⟨p₂, _, heq⟩ := mem_map.mp (mem_filter.mp h2).1
    exact hne (congrArg Prod.fst (Sum.inr.inj heq)).symm
  have hsub : (Finset.univ.biUnion fun ℓ : Fin c → Bool ↦
      (cellCoords n c ℓ).filter fun idx ↦ ρ idx = none) ⊆ ρ.free := by
    intro idx hidx
    obtain ⟨ℓ, _, hmem⟩ := mem_biUnion.mp hidx
    exact PartialAssignment.mem_free.mpr (mem_filter.mp hmem).2
  calc ∑ ℓ : Fin c → Bool, cellFreeCount ρ ℓ
      = (Finset.univ.biUnion fun ℓ : Fin c → Bool ↦
          (cellCoords n c ℓ).filter fun idx ↦ ρ idx = none).card := by
        rw [Finset.card_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦ hdisj hne)]
        rfl
    _ ≤ ρ.free.card := Finset.card_le_card hsub

private theorem card_heavyCells_le {n c t : ℕ} (ht : 1 ≤ t)
    (ρ : PartialAssignment (CheatSheetIdx n c)) :
    (Finset.univ.filter fun ℓ : Fin c → Bool ↦ t ≤ cellFreeCount ρ ℓ).card ≤
      ρ.free.card / t := by
  classical
  let H := Finset.univ.filter fun ℓ : Fin c → Bool ↦ t ≤ cellFreeCount ρ ℓ
  have hmul : H.card * t ≤ ρ.free.card := by
    calc H.card * t = ∑ _ℓ ∈ H, t := by simp
      _ ≤ ∑ ℓ ∈ H, cellFreeCount ρ ℓ := Finset.sum_le_sum fun ℓ hℓ ↦ (mem_filter.mp hℓ).2
      _ ≤ ∑ ℓ : Fin c → Bool, cellFreeCount ρ ℓ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ ρ.free.card := sum_cellFreeCount_le ρ
  exact (Nat.le_div_iff_mul_le ht).mpr hmul

private abbrev rowHasTrue {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (a : Fin c) (i : Fin n) : Prop :=
  ∃ j : Fin n, ρ (Sum.inl (a, i, j)) = some true

private def unfinishedRows {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) : Finset (Fin c × Fin n) :=
  Finset.univ.filter fun p : Fin c × Fin n ↦ ¬rowHasTrue ρ p.1 p.2

private def copyKnownTrue {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (a : Fin c) : Prop :=
  ∀ i : Fin n, rowHasTrue ρ a i

private theorem unfinishedRows_subset_of_extends {n c : ℕ}
    {ρ ρ' : PartialAssignment (CheatSheetIdx n c)} (hext : ρ'.Extends ρ) :
    unfinishedRows ρ' ⊆ unfinishedRows ρ := by
  classical
  intro p hp
  simp only [unfinishedRows, mem_filter, mem_univ, true_and] at hp ⊢
  intro ⟨j, hj⟩
  exact hp ⟨j, hext _ _ hj⟩

private theorem card_unfinishedRows_le {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) :
    (unfinishedRows ρ).card ≤ c * n := by
  calc (unfinishedRows ρ).card
      ≤ (Finset.univ (α := Fin c × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = c * n := by simp [card_univ, Fintype.card_prod]

private theorem eval_eq_true_of_copyKnownTrue {n c : ℕ}
    {ρ : PartialAssignment (CheatSheetIdx n c)} {a : Fin c}
    (hkt : copyKnownTrue ρ a) (z : CheatSheetIdx n c → Bool) :
    tribesAndOr n (csInputCopy (ρ.fill z) a) = true := by
  rw [tribesAndOr_eq_true_iff]
  intro i
  obtain ⟨j, hj⟩ := hkt i
  refine ⟨j, ?_⟩
  simp only [csInputCopy_apply, Equiv.symm_apply_apply, PartialAssignment.fill, hj,
    Option.getD_some]

/-- **Phase 1 (Heavy-cell elimination)**. -/
private theorem complexity_tribesCheatSheetOn_heavy_le (n c : ℕ)
    (C : Finset (Fin c → Bool)) (ρ : PartialAssignment (CheatSheetIdx n c)) :
    DecisionTree.complexity (tribesCheatSheetOn n c C ∘ ρ.fill) ≤
      (C.card + (unfinishedRows ρ).card) * (2 * Nat.clog 2 n + 1) +
        c * (2 * Nat.clog 2 n * n) + c * n := by
  classical
  suffices ∀ M : ℕ, ∀ (C : Finset (Fin c → Bool)) (ρ : PartialAssignment (CheatSheetIdx n c)),
      C.card + (unfinishedRows ρ).card ≤ M →
      DecisionTree.complexity (tribesCheatSheetOn n c C ∘ ρ.fill) ≤
        M * (2 * Nat.clog 2 n + 1) + c * (2 * Nat.clog 2 n * n) + c * n from
    this (C.card + (unfinishedRows ρ).card) C ρ le_rfl
  intro M
  induction M with
  | zero =>
    intro C ρ hM
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hC0
    have hconst : ∀ z, (tribesCheatSheetOn n c ∅ ∘ ρ.fill) z = false :=
      fun z ↦ tribesCheatSheetOn_empty n c (ρ.fill z)
    rw [complexity_eq_zero_of_const hconst]
    exact Nat.zero_le _
  | succ M ih =>
    intro C ρ hM
    let C' := C.filter fun ℓ ↦ ∀ a : Fin c, copyKnownTrue ρ a → ℓ a = true
    have hC'_eq : tribesCheatSheetOn n c C ∘ ρ.fill = tribesCheatSheetOn n c C' ∘ ρ.fill := by
      funext z
      simp only [Function.comp_apply]
      apply Bool.eq_iff_iff.mpr
      rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
      constructor
      · rintro ⟨ℓ, hℓC, hv⟩
        refine ⟨ℓ, mem_filter.mpr ⟨hℓC, fun a hkt ↦ ?_⟩, hv⟩
        have ha := congrFun (eq_index_of_validCell hv) a
        rw [← ha, eval_eq_true_of_copyKnownTrue hkt z]
      · rintro ⟨ℓ, hℓ', hv⟩
        exact ⟨ℓ, (mem_filter.mp hℓ').1, hv⟩
    rw [hC'_eq]
    have hC'_le : C'.card ≤ C.card := Finset.card_le_card (Finset.filter_subset _ C)
    by_cases hle1 : C'.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hC'0 : C' = ∅ := Finset.card_eq_zero.mp h0
        rw [hC'0]
        have hconst : ∀ z, (tribesCheatSheetOn n c ∅ ∘ ρ.fill) z = false :=
          fun z ↦ tribesCheatSheetOn_empty n c (ρ.fill z)
        rw [complexity_eq_zero_of_const hconst]
        exact Nat.zero_le _
      · obtain ⟨ℓ, hC'1⟩ := Finset.card_eq_one.mp h1
        rw [hC'1]
        exact (complexity_tribesCheatSheetOn_singleton_le n c ℓ ρ).trans (by omega)
    · let ℓ₀ : Fin c → Bool := fun a ↦ decide (copyKnownTrue ρ a)
      have hne_set : (C'.erase ℓ₀).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.pred_card_le_card_erase (s := C') (a := ℓ₀)
        omega
      obtain ⟨ℓ, hℓ_er⟩ := hne_set
      have hℓ_ne : ℓ ≠ ℓ₀ := (mem_erase.mp hℓ_er).1
      have hℓ_mem : ℓ ∈ C' := (mem_erase.mp hℓ_er).2
      have hdiff : ∃ a : Fin c, ℓ a ≠ ℓ₀ a := by
        by_contra hall
        push Not at hall
        exact hℓ_ne (funext hall)
      obtain ⟨a, ha_ne⟩ := hdiff
      have hnot_kt : ¬copyKnownTrue ρ a := by
        intro hkt
        have h1 : ℓ a = true := (mem_filter.mp hℓ_mem).2 a hkt
        have h2 : ℓ₀ a = true := by simp [ℓ₀, hkt]
        exact ha_ne (h1.trans h2.symm)
      have hℓa_true : ℓ a = true := by
        have h2 : ℓ₀ a = false := by simp [ℓ₀, hnot_kt]
        cases hval : ℓ a
        · exact absurd (hval.trans h2.symm) ha_ne
        · rfl
      have hex_unfin : ∃ s : Fin n, ¬rowHasTrue ρ a s := by
        by_contra hall
        push Not at hall
        exact hnot_kt hall
      obtain ⟨s, hs_unfin⟩ := hex_unfin
      have hs_mem : (a, s) ∈ unfinishedRows ρ := by
        simp only [unfinishedRows, mem_filter, mem_univ, true_and]
        exact hs_unfin
      have hstep : DecisionTree.complexity (tribesCheatSheetOn n c C' ∘ ρ.fill) ≤
          (slotCoords n c ℓ a s).card +
            (1 + (M * (2 * Nat.clog 2 n + 1) + c * (2 * Nat.clog 2 n * n) + c * n)) := by
        refine complexity_comp_fill_le_card_add _ ρ (slotCoords n c ℓ a s) fun val₁ ↦ ?_
        let ρ₁ := extendBy ρ (slotCoords n c ℓ a s) val₁
        let z₁ := ρ₁.fill (fun _ ↦ false)
        have hslot₁ (z : CheatSheetIdx n c → Bool) :
            csSlotRow (ρ₁.fill z) ℓ a s = csSlotRow z₁ ℓ a s ∧
            csSlotCol (ρ₁.fill z) ℓ a s = csSlotCol z₁ ℓ a s := by
          have hbit (isCol : Bool) (k : Fin (Nat.clog 2 n)) :
              ρ₁.fill z (Sum.inr (ℓ, a, s, isCol, k)) = z₁ (Sum.inr (ℓ, a, s, isCol, k)) := by
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
              (isSome_extendBy_of_mem ρ (mem_slotCoords ℓ a s isCol k) val₁)
            simp only [z₁, PartialAssignment.fill, ρ₁, hb, Option.getD_some]
          exact ⟨csSlotRow_congr (hbit false), csSlotCol_congr (hbit true)⟩
        have hunfin₁ : (unfinishedRows ρ₁).card ≤ (unfinishedRows ρ).card :=
          Finset.card_le_card (unfinishedRows_subset_of_extends (extends_extendBy _ _ _))
        by_cases hsyn : csSlotRow z₁ ℓ a s = s.val ∧ csSlotCol z₁ ℓ a s < n
        · let j₀ : Fin n := ⟨csSlotCol z₁ ℓ a s, hsyn.2⟩
          have h1 : DecisionTree.complexity (tribesCheatSheetOn n c C' ∘ ρ₁.fill) ≤
              ({Sum.inl (a, s, j₀)} : Finset (CheatSheetIdx n c)).card +
                (M * (2 * Nat.clog 2 n + 1) + c * (2 * Nat.clog 2 n * n) + c * n) := by
            refine complexity_comp_fill_le_card_add _ ρ₁ {Sum.inl (a, s, j₀)} fun val₂ ↦ ?_
            let ρ₂ := extendBy ρ₁ {Sum.inl (a, s, j₀)} val₂
            have hρ₂_ext₁ : ρ₂.Extends ρ₁ := extends_extendBy _ _ _
            have hρ₂_ext : ρ₂.Extends ρ := fun i b h ↦ hρ₂_ext₁ i b (extends_extendBy _ _ _ i b h)
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
              (isSome_extendBy_of_mem ρ₁ (mem_singleton_self (Sum.inl (a, s, j₀))) val₂)
            cases b with
            | false =>
              have hdrop : tribesCheatSheetOn n c C' ∘ ρ₂.fill =
                  tribesCheatSheetOn n c (C'.erase ℓ) ∘ ρ₂.fill := by
                funext z
                simp only [Function.comp_apply]
                apply Bool.eq_iff_iff.mpr
                rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
                constructor
                · rintro ⟨ℓ', hℓ'C, hv⟩
                  refine ⟨ℓ', mem_erase.mpr ⟨?_, hℓ'C⟩, hv⟩
                  intro heq
                  rw [heq] at hv
                  have hcopy := (validCopyCert_true_iff hℓa_true).mp (hv a)
                  obtain ⟨_, hj, htrue⟩ := hcopy s
                  have hcol₂ : csSlotCol (ρ₂.fill z) ℓ a s = csSlotCol z₁ ℓ a s :=
                    csSlotCol_congr fun k ↦ by
                      obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp
                        (isSome_extendBy_of_mem ρ (mem_slotCoords ℓ a s true k) val₁)
                      have hv₂ : ρ₂ (Sum.inr (ℓ, a, s, true, k)) = some v := hρ₂_ext₁ _ _ hv'
                      simp only [z₁, PartialAssignment.fill, ρ₁, hv', hv₂, Option.getD_some]
                  have hj_eq : (⟨csSlotCol (ρ₂.fill z) ℓ a s, hj⟩ : Fin n) = j₀ := Fin.ext hcol₂
                  rw [hj_eq, PartialAssignment.fill_of_eq_some hb] at htrue
                  exact Bool.false_ne_true htrue
                · rintro ⟨ℓ', hℓ', hv⟩
                  exact ⟨ℓ', (mem_erase.mp hℓ').2, hv⟩
              rw [hdrop]
              have hcard_er : (C'.erase ℓ).card + 1 = C'.card := Finset.card_erase_add_one hℓ_mem
              have hunfin₂ : (unfinishedRows ρ₂).card ≤ (unfinishedRows ρ).card :=
                Finset.card_le_card (unfinishedRows_subset_of_extends hρ₂_ext)
              exact ih (C'.erase ℓ) ρ₂ (by omega)
            | true =>
              have hsub : unfinishedRows ρ₂ ⊆ (unfinishedRows ρ).erase (a, s) := by
                intro p hp
                refine mem_erase.mpr ⟨?_, unfinishedRows_subset_of_extends hρ₂_ext hp⟩
                intro heq; subst heq
                simp only [unfinishedRows, mem_filter, mem_univ, true_and] at hp
                exact hp ⟨j₀, hb⟩
              have hunfin₂ : (unfinishedRows ρ₂).card + 1 ≤ (unfinishedRows ρ).card := by
                have h1' := Finset.card_le_card hsub
                have h2' := Finset.card_erase_add_one hs_mem
                omega
              exact ih C' ρ₂ (by omega)
          simpa only [card_singleton] using h1
        · have hdrop : tribesCheatSheetOn n c C' ∘ ρ₁.fill =
              tribesCheatSheetOn n c (C'.erase ℓ) ∘ ρ₁.fill := by
            funext z
            simp only [Function.comp_apply]
            apply Bool.eq_iff_iff.mpr
            rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
            constructor
            · rintro ⟨ℓ', hℓ'C, hv⟩
              refine ⟨ℓ', mem_erase.mpr ⟨?_, hℓ'C⟩, hv⟩
              intro heq
              rw [heq] at hv
              have hcopy := (validCopyCert_true_iff hℓa_true).mp (hv a)
              obtain ⟨hr, hc', _⟩ := hcopy s
              rw [(hslot₁ z).1] at hr
              rw [(hslot₁ z).2] at hc'
              exact hsyn ⟨hr, hc'⟩
            · rintro ⟨ℓ', hℓ', hv⟩
              exact ⟨ℓ', (mem_erase.mp hℓ').2, hv⟩
          rw [hdrop]
          have hcard_er : (C'.erase ℓ).card + 1 = C'.card := Finset.card_erase_add_one hℓ_mem
          exact (ih (C'.erase ℓ) ρ₁ (by omega)).trans (Nat.le_add_left _ 1)
      rw [card_slotCoords] at hstep
      exact hstep.trans_eq (by ring)

/-! ## Pure-ℕ Decay and Combinatorial Counting for Light Cells -/

private theorem nat_bernoulli_succ (k m : ℕ) :
    k ^ (m + 1) + (m + 1) * k ^ m ≤ (k + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc k ^ (m + 2) + (m + 2) * k ^ (m + 1)
        ≤ k ^ (m + 2) + (m + 2) * k ^ (m + 1) + (m + 1) * k ^ m := Nat.le_add_right _ _
      _ = (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) := by ring
      _ ≤ (k + 1) ^ (m + 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) ih
      _ = (k + 1) ^ (m + 2) := (pow_succ (k + 1) (m + 1)).symm

private theorem two_mul_pred_pow_lt {B : ℕ} (hB : 1 ≤ B) :
    2 * (B - 1) ^ B < B ^ B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hB
  have h1 := nat_bernoulli_succ k k
  have hpos : 1 ≤ k ^ k := by
    cases k with
    | zero => simp
    | succ m => exact Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hexp : 2 * k ^ (k + 1) + k ^ k = k ^ (k + 1) + (k + 1) * k ^ k := by
    rw [pow_succ]; ring
  have : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [this]
  omega

private theorem pred_pow_mul_two_pow_lt {B : ℕ} (hB : 1 ≤ B) (D : ℕ) :
    (B - 1) ^ (B * (D + 1)) * 2 ^ D < B ^ (B * (D + 1)) := by
  have hbase : 2 * (B - 1) ^ B < B ^ B := two_mul_pred_pow_lt hB
  have hpow : (2 * (B - 1) ^ B) ^ (D + 1) < (B ^ B) ^ (D + 1) :=
    Nat.pow_lt_pow_left hbase (Nat.succ_ne_zero D)
  calc (B - 1) ^ (B * (D + 1)) * 2 ^ D
      ≤ (B - 1) ^ (B * (D + 1)) * 2 ^ (D + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ D))
    _ = (2 * (B - 1) ^ B) ^ (D + 1) := by rw [mul_pow, pow_mul, mul_comm]
    _ < (B ^ B) ^ (D + 1) := hpow
    _ = B ^ (B * (D + 1)) := (pow_mul B B (D + 1)).symm

private theorem shrink_of_heavy {B a b c : ℕ} (hB : 1 ≤ B) (hsum : a + b = c)
    (hheavy : c ≤ B * b) : B * a ≤ (B - 1) * c := by
  have h1 : B * a + B * b = B * c := by rw [← mul_add, hsum]
  have h2 : (B - 1) * c + c = B * c := by
    have : B - 1 + 1 = B := by omega
    calc (B - 1) * c + c = (B - 1 + 1) * c := by ring
      _ = B * c := by rw [this]
  omega

private theorem pot_step_lt {B q x y : ℕ} (hq : 1 ≤ q)
    (hshrink : B * x ≤ (B - 1) * y) (hpot : (B - 1) ^ q * y < B ^ q) :
    (B - 1) ^ (q - 1) * x < B ^ (q - 1) := by
  have hq_eq : (q - 1) + 1 = q := by omega
  have hmul : ((B - 1) ^ (q - 1) * x) * B < B ^ (q - 1) * B := by
    calc ((B - 1) ^ (q - 1) * x) * B = (B - 1) ^ (q - 1) * (B * x) := by ring
      _ ≤ (B - 1) ^ (q - 1) * ((B - 1) * y) := Nat.mul_le_mul_left _ hshrink
      _ = (B - 1) ^ ((q - 1) + 1) * y := by rw [pow_succ]; ring
      _ = (B - 1) ^ q * y := by rw [hq_eq]
      _ < B ^ q := hpot
      _ = B ^ ((q - 1) + 1) := by rw [hq_eq]
      _ = B ^ (q - 1) * B := pow_succ _ _
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Case-B combinatorial counting lemma**. -/
private theorem exists_heavy_coord_pair {α : Type*} {n t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) {L₀ L₁ : Finset α}
    (hL₀ : L₀.Nonempty)
    (rowOf : α → Fin n) (R : α → Finset (Fin n)) (colOf : α → Fin n → Fin n)
    (hR : ∀ ℓ ∈ L₁, n < (R ℓ).card + t)
    (hlight : ∀ i : Fin n, 2 * t * (L₀.filter fun ℓ ↦ rowOf ℓ = i).card < L₀.card) :
    ∃ i j : Fin n,
      L₀.card ≤ 4 * n * (L₀.filter fun ℓ ↦ rowOf ℓ = i).card ∧
      L₁.card ≤ 4 * n * (L₁.filter fun ℓ ↦ i ∈ R ℓ ∧ colOf ℓ i = j).card := by
  classical
  have hn : 1 ≤ n := le_trans ht htn
  have hL₀_pos : 0 < L₀.card := Finset.card_pos.mpr hL₀
  let c₀ (i : Fin n) : ℕ := (L₀.filter fun ℓ ↦ rowOf ℓ = i).card
  let c₁ (i j : Fin n) : ℕ := (L₁.filter fun ℓ ↦ i ∈ R ℓ ∧ colOf ℓ i = j).card
  have hsum_c₀ : ∑ i : Fin n, c₀ i = L₀.card := by
    have := Finset.card_eq_sum_card_fiberwise (s := L₀) (t := (Finset.univ : Finset (Fin n)))
      (f := rowOf) (fun _ _ ↦ mem_univ _)
    exact this.symm
  let G : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ L₀.card ≤ 4 * n * c₀ i
  have hbad_sum : 4 * n * (∑ i ∈ Finset.univ \ G, c₀ i) ≤ n * L₀.card := by
    calc 4 * n * (∑ i ∈ Finset.univ \ G, c₀ i)
        = ∑ i ∈ Finset.univ \ G, 4 * n * c₀ i := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.univ \ G, L₀.card := Finset.sum_le_sum fun i hi ↦ by
          have hnot : i ∉ G := (mem_sdiff.mp hi).2
          simp only [G, mem_filter, mem_univ, true_and, not_le] at hnot
          exact hnot.le
      _ = (Finset.univ \ G).card * L₀.card := by simp
      _ ≤ n * L₀.card := Nat.mul_le_mul_right _ (by
          calc (Finset.univ \ G).card ≤ (Finset.univ (α := Fin n)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp)
  have hsplit : ∑ i ∈ G, c₀ i + ∑ i ∈ Finset.univ \ G, c₀ i = L₀.card := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ G)]
    exact hsum_c₀
  have hG_sum_lb : 3 * L₀.card ≤ 4 * ∑ i ∈ G, c₀ i := by
    have hmul : 3 * n * L₀.card ≤ 4 * n * ∑ i ∈ G, c₀ i := by
      have h1 : 4 * n * ∑ i ∈ G, c₀ i + 4 * n * ∑ i ∈ Finset.univ \ G, c₀ i = 4 * n * L₀.card := by
        rw [← mul_add, hsplit]
      have h43 : 4 * n * L₀.card = 3 * n * L₀.card + n * L₀.card := by ring
      omega
    have heq1 : 3 * n * L₀.card = n * (3 * L₀.card) := by ring
    have heq2 : 4 * n * ∑ i ∈ G, c₀ i = n * (4 * ∑ i ∈ G, c₀ i) := by ring
    rw [heq1, heq2] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hn
  have hG_sum_ub : 2 * t * ∑ i ∈ G, c₀ i ≤ G.card * L₀.card := by
    calc 2 * t * ∑ i ∈ G, c₀ i
        = ∑ i ∈ G, 2 * t * c₀ i := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ G, L₀.card := Finset.sum_le_sum fun i _ ↦ (hlight i).le
      _ = G.card * L₀.card := by simp
  have hG_card : 3 * t ≤ 2 * G.card := by
    have hmul : 3 * t * L₀.card ≤ 2 * G.card * L₀.card := by
      calc 3 * t * L₀.card = t * (3 * L₀.card) := by ring
        _ ≤ t * (4 * ∑ i ∈ G, c₀ i) := Nat.mul_le_mul_left t hG_sum_lb
        _ = 2 * (2 * t * ∑ i ∈ G, c₀ i) := by ring
        _ ≤ 2 * (G.card * L₀.card) := Nat.mul_le_mul_left 2 hG_sum_ub
        _ = 2 * G.card * L₀.card := by ring
    exact Nat.le_of_mul_le_mul_right hmul hL₀_pos
  have hG_pos : 0 < G.card := by omega
  have hGR : ∀ ℓ ∈ L₁, G.card ≤ 3 * (G ∩ R ℓ).card := by
    intro ℓ hℓ
    have hsub : G ⊆ (G ∩ R ℓ) ∪ (Finset.univ \ R ℓ) := by
      intro i hi
      by_cases hiR : i ∈ R ℓ
      · exact mem_union_left _ (mem_inter.mpr ⟨hi, hiR⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ i, hiR⟩)
    have hle1 : G.card ≤ (G ∩ R ℓ).card + (Finset.univ \ R ℓ).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmiss : (Finset.univ \ R ℓ).card + (R ℓ).card = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), card_univ, Fintype.card_fin]
    have hRℓ := hR ℓ hℓ
    omega
  have hdouble : ∑ i ∈ G, ∑ j : Fin n, c₁ i j = ∑ ℓ ∈ L₁, (G ∩ R ℓ).card := by
    have hinner (i : Fin n) : ∑ j : Fin n, c₁ i j = (L₁.filter fun ℓ ↦ i ∈ R ℓ).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := L₁.filter fun ℓ ↦ i ∈ R ℓ) (t := (Finset.univ : Finset (Fin n)))
        (f := fun ℓ ↦ colOf ℓ i) (fun _ _ ↦ mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c₁]
      congr 1
      ext ℓ
      simp only [mem_filter, and_assoc]
    simp_rw [hinner]
    calc ∑ i ∈ G, (L₁.filter fun ℓ ↦ i ∈ R ℓ).card
        = ∑ i ∈ G, ∑ ℓ ∈ L₁, if i ∈ R ℓ then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ ℓ ∈ L₁, ∑ i ∈ G, if i ∈ R ℓ then 1 else 0 := Finset.sum_comm
      _ = ∑ ℓ ∈ L₁, (G ∩ R ℓ).card := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hsum_lb : G.card * L₁.card ≤ 3 * ∑ i ∈ G, ∑ j : Fin n, c₁ i j := by
    rw [hdouble, Finset.mul_sum]
    calc G.card * L₁.card = ∑ _ℓ ∈ L₁, G.card := by simp [mul_comm]
      _ ≤ ∑ ℓ ∈ L₁, 3 * (G ∩ R ℓ).card := Finset.sum_le_sum hGR
  by_contra hnone
  push Not at hnone
  have hlt : ∀ i ∈ G, ∀ j : Fin n, 4 * n * c₁ i j < L₁.card := fun i hi j ↦
    hnone i j ((mem_filter.mp hi).2)
  have hsum_lt : 4 * n * (∑ i ∈ G, ∑ j : Fin n, c₁ i j) < G.card * n * L₁.card := by
    have hpair_ne : (G ×ˢ (Finset.univ : Finset (Fin n))).Nonempty :=
      Finset.Nonempty.product (Finset.card_pos.mp hG_pos)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    calc 4 * n * (∑ i ∈ G, ∑ j : Fin n, c₁ i j)
        = 4 * n * ∑ p ∈ G ×ˢ (Finset.univ : Finset (Fin n)), c₁ p.1 p.2 := by
          rw [Finset.sum_product]
      _ = ∑ p ∈ G ×ˢ (Finset.univ : Finset (Fin n)), 4 * n * c₁ p.1 p.2 := Finset.mul_sum _ _ _
      _ < ∑ _p ∈ G ×ˢ (Finset.univ : Finset (Fin n)), L₁.card :=
          Finset.sum_lt_sum_of_nonempty hpair_ne fun p hp ↦
            hlt p.1 (mem_product.mp hp).1 p.2
      _ = G.card * n * L₁.card := by simp [card_product]
  have hcontrad : 4 * n * (G.card * L₁.card) ≤ 3 * (4 * n * ∑ i ∈ G, ∑ j : Fin n, c₁ i j) := by
    calc 4 * n * (G.card * L₁.card)
        ≤ 4 * n * (3 * ∑ i ∈ G, ∑ j : Fin n, c₁ i j) := Nat.mul_le_mul_left _ hsum_lb
      _ = 3 * (4 * n * ∑ i ∈ G, ∑ j : Fin n, c₁ i j) := by ring
  have hcontrad2 : 3 * (4 * n * ∑ i ∈ G, ∑ j : Fin n, c₁ i j) < 3 * (G.card * n * L₁.card) :=
    Nat.mul_lt_mul_of_pos_left hsum_lt (by decide)
  have hEq : 4 * n * (G.card * L₁.card) = 4 * (G.card * n * L₁.card) := by ring
  omega

/-! ## Phase 2: Light-Cell Elimination -/

private noncomputable def fixedSlots {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (ℓ : Fin c → Bool) (a : Fin c) : Finset (Fin n) :=
  Finset.univ.filter fun s : Fin n ↦ slotFreeCount ρ ℓ a s = 0

private def fixedRow {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) : ℕ :=
  csSlotRow (ρ.fill (fun _ ↦ false)) ℓ a s

private def fixedCol {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (ℓ : Fin c → Bool) (a : Fin c) (s : Fin n) : ℕ :=
  csSlotCol (ρ.fill (fun _ ↦ false)) ℓ a s

private theorem slot_eq_fixed_of_mem_fixedSlots {n c : ℕ}
    {ρ : PartialAssignment (CheatSheetIdx n c)} {ℓ : Fin c → Bool} {a : Fin c} {s : Fin n}
    (hs : s ∈ fixedSlots ρ ℓ a) (z : CheatSheetIdx n c → Bool) :
    csSlotRow (ρ.fill z) ℓ a s = fixedRow ρ ℓ a s ∧
    csSlotCol (ρ.fill z) ℓ a s = fixedCol ρ ℓ a s := by
  have hzero : slotFreeCount ρ ℓ a s = 0 := (mem_filter.mp hs).2
  have hbit (isCol : Bool) (k : Fin (Nat.clog 2 n)) :
      ρ.fill z (Sum.inr (ℓ, a, s, isCol, k)) =
        ρ.fill (fun _ ↦ false) (Sum.inr (ℓ, a, s, isCol, k)) := by
    have hnot : Sum.inr (ℓ, a, s, isCol, k) ∉
        (slotCoords n c ℓ a s).filter fun idx ↦ ρ idx = none := by
      rw [Finset.card_eq_zero.mp hzero]
      exact Finset.notMem_empty _
    have hne : ρ (Sum.inr (ℓ, a, s, isCol, k)) ≠ none := fun hnone ↦
      hnot (mem_filter.mpr ⟨mem_slotCoords ℓ a s isCol k, hnone⟩)
    cases hρ : ρ (Sum.inr (ℓ, a, s, isCol, k)) with
    | none => exact absurd hρ hne
    | some b => simp only [PartialAssignment.fill, hρ, Option.getD_some]
  exact ⟨csSlotRow_congr (hbit false), csSlotCol_congr (hbit true)⟩

private theorem lt_card_fixedSlots_add {n c t : ℕ}
    {ρ : PartialAssignment (CheatSheetIdx n c)} {ℓ : Fin c → Bool}
    (hlight : cellFreeCount ρ ℓ < t) (a : Fin c) :
    n < (fixedSlots ρ ℓ a).card + t := by
  classical
  have hdisj : Pairwise fun s₁ s₂ : Fin n ↦
      Disjoint ((slotCoords n c ℓ a s₁).filter fun idx ↦ ρ idx = none)
        ((slotCoords n c ℓ a s₂).filter fun idx ↦ ρ idx = none) := by
    intro s₁ s₂ hne
    refine disjoint_left.mpr fun idx h1 h2 ↦ ?_
    obtain ⟨p₁, _, rfl⟩ := mem_map.mp (mem_filter.mp h1).1
    obtain ⟨p₂, _, heq⟩ := mem_map.mp (mem_filter.mp h2).1
    have h' := Sum.inr.inj heq
    exact hne (congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd h'))).symm
  have hsub : (Finset.univ.biUnion fun s : Fin n ↦
      (slotCoords n c ℓ a s).filter fun idx ↦ ρ idx = none) ⊆
      (cellCoords n c ℓ).filter fun idx ↦ ρ idx = none := by
    intro idx hidx
    obtain ⟨s, _, hs⟩ := mem_biUnion.mp hidx
    exact mem_filter.mpr ⟨slotCoords_subset_cellCoords n c ℓ a s (mem_filter.mp hs).1,
      (mem_filter.mp hs).2⟩
  have hsum_le : ∑ s : Fin n, slotFreeCount ρ ℓ a s ≤ cellFreeCount ρ ℓ := by
    calc ∑ s : Fin n, slotFreeCount ρ ℓ a s
        = (Finset.univ.biUnion fun s : Fin n ↦
            (slotCoords n c ℓ a s).filter fun idx ↦ ρ idx = none).card := by
          rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne ↦ hdisj hne)]
          rfl
      _ ≤ cellFreeCount ρ ℓ := Finset.card_le_card hsub
  have hmiss : (Finset.univ \ fixedSlots ρ ℓ a).card ≤ ∑ s : Fin n, slotFreeCount ρ ℓ a s := by
    calc (Finset.univ \ fixedSlots ρ ℓ a).card
        = ∑ _s ∈ Finset.univ \ fixedSlots ρ ℓ a, 1 := by simp
      _ ≤ ∑ s ∈ Finset.univ \ fixedSlots ρ ℓ a, slotFreeCount ρ ℓ a s :=
          Finset.sum_le_sum fun s hs ↦ by
            have hnot : s ∉ fixedSlots ρ ℓ a := (mem_sdiff.mp hs).2
            simp only [fixedSlots, mem_filter, mem_univ, true_and] at hnot
            exact Nat.pos_of_ne_zero hnot
      _ ≤ ∑ s : Fin n, slotFreeCount ρ ℓ a s :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have htot : (Finset.univ \ fixedSlots ρ ℓ a).card + (fixedSlots ρ ℓ a).card = n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), card_univ, Fintype.card_fin]
  omega

private def SyntacticallyAlive {n c : ℕ}
    (ρ : PartialAssignment (CheatSheetIdx n c)) (ℓ : Fin c → Bool) (a : Fin c) : Prop :=
  if ℓ a = true then
    ∀ s ∈ fixedSlots ρ ℓ a, fixedRow ρ ℓ a s = s.val ∧ fixedCol ρ ℓ a s < n
  else
    ∃ i : Fin n, ∀ s ∈ fixedSlots ρ ℓ a, fixedRow ρ ℓ a s = i.val ∧ fixedCol ρ ℓ a s = s.val

private theorem syntacticallyAlive_of_validCell {n c : ℕ}
    {ρ : PartialAssignment (CheatSheetIdx n c)} {ℓ : Fin c → Bool} {z : CheatSheetIdx n c → Bool}
    (hv : ValidCell n c (ρ.fill z) ℓ) (a : Fin c) :
    SyntacticallyAlive ρ ℓ a := by
  unfold SyntacticallyAlive
  cases hℓa : ℓ a with
  | true =>
    simp only [↓reduceIte]
    have hcopy := (validCopyCert_true_iff hℓa).mp (hv a)
    intro s hs
    obtain ⟨hr, hc', _⟩ := hcopy s
    rw [(slot_eq_fixed_of_mem_fixedSlots hs z).1] at hr
    rw [(slot_eq_fixed_of_mem_fixedSlots hs z).2] at hc'
    exact ⟨hr, hc'⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, _⟩ := (validCopyCert_false_iff hℓa).mp (hv a)
    refine ⟨i, fun s hs ↦ ?_⟩
    obtain ⟨hr, hc'⟩ := hi s
    rw [(slot_eq_fixed_of_mem_fixedSlots hs z).1] at hr
    rw [(slot_eq_fixed_of_mem_fixedSlots hs z).2] at hc'
    exact ⟨hr, hc'⟩

private theorem complexity_tribesCheatSheetOn_elim_copy {n c t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) (a : Fin c) {R : ℕ} :
    ∀ (M : ℕ) (qA qB : ℕ), qA + qB ≤ M →
    ∀ (C : Finset (Fin c → Bool)) (ρ : PartialAssignment (CheatSheetIdx n c)),
      (∀ ℓ ∈ C, cellFreeCount ρ ℓ < t) →
      (2 * t - 1) ^ qA * (C.filter fun ℓ ↦ ℓ a = false).card < (2 * t) ^ qA →
      (4 * n - 1) ^ qB * ((C.filter fun ℓ ↦ ℓ a = false).card *
        (C.filter fun ℓ ↦ ℓ a = true).card) < (4 * n) ^ qB →
      (∀ (ρ' : PartialAssignment (CheatSheetIdx n c)) (C' : Finset (Fin c → Bool)),
        ρ'.Extends ρ → C' ⊆ C → (∀ ℓ₁ ∈ C', ∀ ℓ₂ ∈ C', ℓ₁ a = ℓ₂ a) →
        DecisionTree.complexity (tribesCheatSheetOn n c C' ∘ ρ'.fill) ≤ R) →
      DecisionTree.complexity (tribesCheatSheetOn n c C ∘ ρ.fill) ≤ qA * n + qB + R := by
  classical
  have hn : 1 ≤ n := le_trans ht htn
  intro M
  induction M with
  | zero =>
    intro qA qB hM C ρ _ hpotA _ hcont
    have hqA0 : qA = 0 := by omega
    have hqB0 : qB = 0 := by omega
    subst hqA0; subst hqB0
    simp only [pow_zero, one_mul, Nat.lt_one_iff, Finset.card_eq_zero] at hpotA
    refine (hcont ρ C (fun _ _ h ↦ h) Subset.rfl fun ℓ₁ h₁ ℓ₂ h₂ ↦ ?_).trans (by omega)
    have hf (ℓ : Fin c → Bool) (hℓ : ℓ ∈ C) : ℓ a = true := by
      cases hval : ℓ a
      · have : ℓ ∈ C.filter fun ℓ ↦ ℓ a = false := mem_filter.mpr ⟨hℓ, hval⟩
        rw [hpotA] at this; exact (Finset.notMem_empty _ this).elim
      · rfl
    rw [hf ℓ₁ h₁, hf ℓ₂ h₂]
  | succ M ih =>
    intro qA qB hM C ρ hlight hpotA hpotB hcont
    let C₁ := C.filter fun ℓ ↦ SyntacticallyAlive ρ ℓ a
    have hC₁_sub : C₁ ⊆ C := Finset.filter_subset _ C
    have hC₁_eq : tribesCheatSheetOn n c C ∘ ρ.fill = tribesCheatSheetOn n c C₁ ∘ ρ.fill := by
      funext z
      simp only [Function.comp_apply]
      apply Bool.eq_iff_iff.mpr
      rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
      constructor
      · rintro ⟨ℓ, hℓC, hv⟩
        exact ⟨ℓ, mem_filter.mpr ⟨hℓC, syntacticallyAlive_of_validCell hv a⟩, hv⟩
      · rintro ⟨ℓ, hℓ, hv⟩
        exact ⟨ℓ, (mem_filter.mp hℓ).1, hv⟩
    rw [hC₁_eq]
    let L₀ := C₁.filter fun ℓ ↦ ℓ a = false
    let L₁ := C₁.filter fun ℓ ↦ ℓ a = true
    have hL₀_le : L₀.card ≤ (C.filter fun ℓ ↦ ℓ a = false).card :=
      Finset.card_le_card fun ℓ hℓ ↦
        mem_filter.mpr ⟨hC₁_sub (mem_filter.mp hℓ).1, (mem_filter.mp hℓ).2⟩
    have hL₁_le : L₁.card ≤ (C.filter fun ℓ ↦ ℓ a = true).card :=
      Finset.card_le_card fun ℓ hℓ ↦
        mem_filter.mpr ⟨hC₁_sub (mem_filter.mp hℓ).1, (mem_filter.mp hℓ).2⟩
    have hpotA₁ : (2 * t - 1) ^ qA * L₀.card < (2 * t) ^ qA :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hL₀_le) hpotA
    have hpotB₁ : (4 * n - 1) ^ qB * (L₀.card * L₁.card) < (4 * n) ^ qB :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul hL₀_le hL₁_le)) hpotB
    by_cases hmono : L₀ = ∅ ∨ L₁ = ∅
    · refine (hcont ρ C₁ (fun _ _ h ↦ h) hC₁_sub fun ℓ₁ h₁ ℓ₂ h₂ ↦ ?_).trans (Nat.le_add_left _ _)
      rcases hmono with h0 | h1
      · have htrue (ℓ : Fin c → Bool) (hℓ : ℓ ∈ C₁) : ℓ a = true := by
          cases hval : ℓ a
          · have : ℓ ∈ L₀ := mem_filter.mpr ⟨hℓ, hval⟩
            rw [h0] at this; exact (Finset.notMem_empty _ this).elim
          · rfl
        rw [htrue ℓ₁ h₁, htrue ℓ₂ h₂]
      · have hfalse (ℓ : Fin c → Bool) (hℓ : ℓ ∈ C₁) : ℓ a = false := by
          cases hval : ℓ a
          · rfl
          · have : ℓ ∈ L₁ := mem_filter.mpr ⟨hℓ, hval⟩
            rw [h1] at this; exact (Finset.notMem_empty _ this).elim
        rw [hfalse ℓ₁ h₁, hfalse ℓ₂ h₂]
    · push Not at hmono
      have hL₀_ne : L₀.Nonempty := hmono.1
      have hL₁_ne : L₁.Nonempty := hmono.2
      let rowOf (ℓ : Fin c → Bool) : Fin n :=
        if h : ∃ i : Fin n, ∀ s ∈ fixedSlots ρ ℓ a, fixedRow ρ ℓ a s = i.val ∧
            fixedCol ρ ℓ a s = s.val then h.choose else ⟨0, hn⟩
      have hrowOf_spec {ℓ : Fin c → Bool} (hℓ : ℓ ∈ L₀) :
          ∀ s ∈ fixedSlots ρ ℓ a, fixedRow ρ ℓ a s = (rowOf ℓ).val ∧ fixedCol ρ ℓ a s = s.val := by
        have hsyn := (mem_filter.mp (mem_filter.mp hℓ).1).2
        have hf := (mem_filter.mp hℓ).2
        unfold SyntacticallyAlive at hsyn
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hsyn
        simp only [rowOf, hsyn, ↓reduceDIte]
        exact hsyn.choose_spec
      have hrowOf_eq_of_valid {ℓ : Fin c → Bool} (hℓ : ℓ ∈ L₀)
          {ρ' : PartialAssignment (CheatSheetIdx n c)} (hext : ρ'.Extends ρ)
          {z : CheatSheetIdx n c → Bool} (hv : ValidCell n c (ρ'.fill z) ℓ) :
          ∀ j : Fin n, ρ'.fill z (Sum.inl (a, rowOf ℓ, j)) = false := by
        have hf := (mem_filter.mp hℓ).2
        obtain ⟨i, hi, hall⟩ := (validCopyCert_false_iff hf).mp (hv a)
        have hfs_ne : (fixedSlots ρ ℓ a).Nonempty := by
          have hlt := lt_card_fixedSlots_add (hlight ℓ (hC₁_sub (mem_filter.mp hℓ).1)) a
          exact Finset.card_pos.mp (by omega)
        obtain ⟨s₀, hs₀⟩ := hfs_ne
        have hrow_eq : i = rowOf ℓ := by
          apply Fin.ext
          have h1 := (hi s₀).1
          have h2 := (hrowOf_spec hℓ s₀ hs₀).1
          have h3 : csSlotRow (ρ'.fill z) ℓ a s₀ = fixedRow ρ ℓ a s₀ := by
            have hfill : ρ'.fill z = ρ.fill (ρ'.fill z) :=
              (PartialAssignment.fill_fill_of_extends hext z).symm
            rw [hfill]
            exact (slot_eq_fixed_of_mem_fixedSlots hs₀ (ρ'.fill z)).1
          omega
        rwa [← hrow_eq]
      let colOf (ℓ : Fin c → Bool) (s : Fin n) : Fin n :=
        if h : fixedCol ρ ℓ a s < n then ⟨fixedCol ρ ℓ a s, h⟩ else ⟨0, hn⟩
      have hcolOf_eq_of_valid {ℓ : Fin c → Bool} (hℓ : ℓ ∈ L₁) {s : Fin n}
          (hs : s ∈ fixedSlots ρ ℓ a)
          {ρ' : PartialAssignment (CheatSheetIdx n c)} (hext : ρ'.Extends ρ)
          {z : CheatSheetIdx n c → Bool} (hv : ValidCell n c (ρ'.fill z) ℓ) :
          ρ'.fill z (Sum.inl (a, s, colOf ℓ s)) = true := by
        have ht' := (mem_filter.mp hℓ).2
        obtain ⟨_, hj, htrue⟩ := (validCopyCert_true_iff ht').mp (hv a) s
        have hcol_eq : csSlotCol (ρ'.fill z) ℓ a s = fixedCol ρ ℓ a s := by
          have hfill : ρ'.fill z = ρ.fill (ρ'.fill z) :=
            (PartialAssignment.fill_fill_of_extends hext z).symm
          rw [hfill]
          exact (slot_eq_fixed_of_mem_fixedSlots hs (ρ'.fill z)).2
        have hlt : fixedCol ρ ℓ a s < n := hcol_eq ▸ hj
        have hfin : (⟨csSlotCol (ρ'.fill z) ℓ a s, hj⟩ : Fin n) = colOf ℓ s := by
          apply Fin.ext
          simp only [colOf, hlt, ↓reduceDIte, hcol_eq]
        rwa [← hfin]
      by_cases hCaseA : ∃ i₀ : Fin n, L₀.card ≤ 2 * t * (L₀.filter fun ℓ ↦ rowOf ℓ = i₀).card
      · obtain ⟨i₀, hi₀⟩ := hCaseA
        have hqA_pos : 1 ≤ qA := by
          by_contra h0
          have hq0 : qA = 0 := by omega
          rw [hq0, pow_zero, one_mul, pow_zero] at hpotA₁
          have := Finset.card_pos.mpr hL₀_ne
          omega
        let Srow : Finset (CheatSheetIdx n c) :=
          Finset.univ.image fun j : Fin n ↦ Sum.inl (a, i₀, j)
        have hSrow_card : Srow.card = n := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
            have := Sum.inl.inj h; exact (Prod.mk.inj (Prod.mk.inj this).2).2)]
          simp
        have hstep : DecisionTree.complexity (tribesCheatSheetOn n c C₁ ∘ ρ.fill) ≤
            Srow.card + ((qA - 1) * n + qB + R) := by
          refine complexity_comp_fill_le_card_add _ ρ Srow fun val ↦ ?_
          let ρ' := extendBy ρ Srow val
          have hext : ρ'.Extends ρ := extends_extendBy _ _ _
          by_cases hall_false : ∀ j : Fin n, ρ' (Sum.inl (a, i₀, j)) = some false
          · have hdrop : tribesCheatSheetOn n c C₁ ∘ ρ'.fill =
                tribesCheatSheetOn n c L₀ ∘ ρ'.fill := by
              funext z
              simp only [Function.comp_apply]
              apply Bool.eq_iff_iff.mpr
              rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
              constructor
              · rintro ⟨ℓ, hℓ, hv⟩
                refine ⟨ℓ, mem_filter.mpr ⟨hℓ, ?_⟩, hv⟩
                have hidx := congrFun (eq_index_of_validCell hv) a
                rw [← hidx, ← Bool.not_eq_true, tribesAndOr_eq_true_iff]
                intro hall
                obtain ⟨j, hj⟩ := hall i₀
                simp only [csInputCopy_apply, Equiv.symm_apply_apply, PartialAssignment.fill,
                  hall_false j, Option.getD_some] at hj
                exact Bool.false_ne_true hj
              · rintro ⟨ℓ, hℓ, hv⟩
                exact ⟨ℓ, (mem_filter.mp hℓ).1, hv⟩
            rw [hdrop]
            have hL₀_sub : L₀ ⊆ C := (Finset.filter_subset _ C₁).trans hC₁_sub
            refine (hcont ρ' L₀ hext hL₀_sub fun ℓ₁ h₁ ℓ₂ h₂ ↦ ?_).trans (Nat.le_add_left _ _)
            rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2]
          · push Not at hall_false
            obtain ⟨j₀, hj₀_ne⟩ := hall_false
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
              (isSome_extendBy_of_mem ρ (mem_image_of_mem _ (mem_univ j₀)) val)
            have hj₀_true : ρ' (Sum.inl (a, i₀, j₀)) = some true := by
              cases b with
              | false => exact absurd hb hj₀_ne
              | true => exact hb
            let C₂ := C₁.filter fun ℓ ↦ ¬(ℓ a = false ∧ rowOf ℓ = i₀)
            have hdrop : tribesCheatSheetOn n c C₁ ∘ ρ'.fill =
                tribesCheatSheetOn n c C₂ ∘ ρ'.fill := by
              funext z
              simp only [Function.comp_apply]
              apply Bool.eq_iff_iff.mpr
              rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
              constructor
              · rintro ⟨ℓ, hℓ, hv⟩
                refine ⟨ℓ, mem_filter.mpr ⟨hℓ, ?_⟩, hv⟩
                rintro ⟨hfa, hri⟩
                have hf := hrowOf_eq_of_valid (mem_filter.mpr ⟨hℓ, hfa⟩) hext hv j₀
                rw [hri, PartialAssignment.fill_of_eq_some hj₀_true] at hf
                exact Bool.false_ne_true hf.symm
              · rintro ⟨ℓ, hℓ, hv⟩
                exact ⟨ℓ, (mem_filter.mp hℓ).1, hv⟩
            rw [hdrop]
            have hC₂_sub : C₂ ⊆ C := (Finset.filter_subset _ C₁).trans hC₁_sub
            let L₀' := C₂.filter fun ℓ ↦ ℓ a = false
            let L₁' := C₂.filter fun ℓ ↦ ℓ a = true
            have hL₀'_card : L₀'.card + (L₀.filter fun ℓ ↦ rowOf ℓ = i₀).card = L₀.card := by
              have heq : L₀' = L₀.filter fun ℓ ↦ ¬(rowOf ℓ = i₀) := by
                ext ℓ; simp only [L₀', C₂, L₀, mem_filter]; tauto
              rw [heq, add_comm]
              exact card_filter_add_card_filter_not' L₀ (fun ℓ ↦ rowOf ℓ = i₀)
            have hshrink : 2 * t * L₀'.card ≤ (2 * t - 1) * L₀.card :=
              shrink_of_heavy (by omega) hL₀'_card hi₀
            have hpotA' : (2 * t - 1) ^ (qA - 1) * L₀'.card < (2 * t) ^ (qA - 1) :=
              pot_step_lt hqA_pos hshrink hpotA₁
            have hL₀'_le : L₀'.card ≤ L₀.card := by omega
            have hL₁'_le : L₁'.card ≤ L₁.card := Finset.card_le_card fun ℓ hℓ ↦
              mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hℓ).1).1, (mem_filter.mp hℓ).2⟩
            have hpotB' : (4 * n - 1) ^ qB * (L₀'.card * L₁'.card) < (4 * n) ^ qB :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul hL₀'_le hL₁'_le)) hpotB₁
            exact ih (qA - 1) qB (by omega) C₂ ρ'
              (fun ℓ hℓ ↦ (cellFreeCount_le_of_extends hext ℓ).trans_lt (hlight ℓ (hC₂_sub hℓ)))
              hpotA' hpotB' fun ρ'' C'' hext'' hsub'' hmono'' ↦
                hcont ρ'' C'' (fun i v hv ↦ hext'' i v (hext i v hv))
                  (hsub''.trans hC₂_sub) hmono''
        rw [hSrow_card] at hstep
        have harith : n + ((qA - 1) * n + qB + R) = qA * n + qB + R := by
          have : (qA - 1) + 1 = qA := by omega
          calc n + ((qA - 1) * n + qB + R) = ((qA - 1) + 1) * n + qB + R := by ring
            _ = qA * n + qB + R := by rw [this]
        exact hstep.trans_eq harith
      · push Not at hCaseA
        have hqB_pos : 1 ≤ qB := by
          by_contra h0
          have hq0 : qB = 0 := by omega
          rw [hq0, pow_zero, one_mul, pow_zero] at hpotB₁
          have hpos0 := Finset.card_pos.mpr hL₀_ne
          have hpos1 := Finset.card_pos.mpr hL₁_ne
          have : 1 ≤ L₀.card * L₁.card := Nat.mul_pos hpos0 hpos1
          omega
        obtain ⟨i₀, j₀, hi₀, hj₀⟩ := exists_heavy_coord_pair (L₁ := L₁) ht htn hL₀_ne rowOf
          (fun ℓ ↦ fixedSlots ρ ℓ a) colOf
          (fun ℓ hℓ ↦ lt_card_fixedSlots_add (hlight ℓ (hC₁_sub (mem_filter.mp hℓ).1)) a)
          hCaseA
        have hstep : DecisionTree.complexity (tribesCheatSheetOn n c C₁ ∘ ρ.fill) ≤
            ({Sum.inl (a, i₀, j₀)} : Finset (CheatSheetIdx n c)).card +
              (qA * n + (qB - 1) + R) := by
          refine complexity_comp_fill_le_card_add _ ρ {Sum.inl (a, i₀, j₀)} fun val ↦ ?_
          let ρ' := extendBy ρ {Sum.inl (a, i₀, j₀)} val
          have hext : ρ'.Extends ρ := extends_extendBy _ _ _
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
            (isSome_extendBy_of_mem ρ (mem_singleton_self (Sum.inl (a, i₀, j₀))) val)
          cases b with
          | true =>
            let C₂ := C₁.filter fun ℓ ↦ ¬(ℓ a = false ∧ rowOf ℓ = i₀)
            have hdrop : tribesCheatSheetOn n c C₁ ∘ ρ'.fill =
                tribesCheatSheetOn n c C₂ ∘ ρ'.fill := by
              funext z
              simp only [Function.comp_apply]
              apply Bool.eq_iff_iff.mpr
              rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
              constructor
              · rintro ⟨ℓ, hℓ, hv⟩
                refine ⟨ℓ, mem_filter.mpr ⟨hℓ, ?_⟩, hv⟩
                rintro ⟨hfa, hri⟩
                have hf := hrowOf_eq_of_valid (mem_filter.mpr ⟨hℓ, hfa⟩) hext hv j₀
                rw [hri, PartialAssignment.fill_of_eq_some hb] at hf
                exact Bool.false_ne_true hf.symm
              · rintro ⟨ℓ, hℓ, hv⟩
                exact ⟨ℓ, (mem_filter.mp hℓ).1, hv⟩
            rw [hdrop]
            have hC₂_sub : C₂ ⊆ C := (Finset.filter_subset _ C₁).trans hC₁_sub
            let L₀' := C₂.filter fun ℓ ↦ ℓ a = false
            let L₁' := C₂.filter fun ℓ ↦ ℓ a = true
            have hL₀'_card : L₀'.card + (L₀.filter fun ℓ ↦ rowOf ℓ = i₀).card = L₀.card := by
              have heq : L₀' = L₀.filter fun ℓ ↦ ¬(rowOf ℓ = i₀) := by
                ext ℓ; simp only [L₀', C₂, L₀, mem_filter]; tauto
              rw [heq, add_comm]
              exact card_filter_add_card_filter_not' L₀ (fun ℓ ↦ rowOf ℓ = i₀)
            have hshrink : 4 * n * L₀'.card ≤ (4 * n - 1) * L₀.card :=
              shrink_of_heavy (by omega) hL₀'_card hi₀
            have hL₀'_le : L₀'.card ≤ L₀.card := by omega
            have hL₁'_le : L₁'.card ≤ L₁.card := Finset.card_le_card fun ℓ hℓ ↦
              mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hℓ).1).1, (mem_filter.mp hℓ).2⟩
            have hpotA' : (2 * t - 1) ^ qA * L₀'.card < (2 * t) ^ qA :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ hL₀'_le) hpotA₁
            have hprod_shrink : 4 * n * (L₀'.card * L₁'.card) ≤
                (4 * n - 1) * (L₀.card * L₁.card) := by
              calc 4 * n * (L₀'.card * L₁'.card) = (4 * n * L₀'.card) * L₁'.card := by ring
                _ ≤ ((4 * n - 1) * L₀.card) * L₁.card := Nat.mul_le_mul hshrink hL₁'_le
                _ = (4 * n - 1) * (L₀.card * L₁.card) := by ring
            have hpotB' := pot_step_lt hqB_pos hprod_shrink hpotB₁
            exact ih qA (qB - 1) (by omega) C₂ ρ'
              (fun ℓ hℓ ↦ (cellFreeCount_le_of_extends hext ℓ).trans_lt (hlight ℓ (hC₂_sub hℓ)))
              hpotA' hpotB' fun ρ'' C'' hext'' hsub'' hmono'' ↦
                hcont ρ'' C'' (fun i v hv ↦ hext'' i v (hext i v hv))
                  (hsub''.trans hC₂_sub) hmono''
          | false =>
            let C₂ := C₁.filter fun ℓ ↦
              ¬(ℓ a = true ∧ i₀ ∈ fixedSlots ρ ℓ a ∧ colOf ℓ i₀ = j₀)
            have hdrop : tribesCheatSheetOn n c C₁ ∘ ρ'.fill =
                tribesCheatSheetOn n c C₂ ∘ ρ'.fill := by
              funext z
              simp only [Function.comp_apply]
              apply Bool.eq_iff_iff.mpr
              rw [tribesCheatSheetOn_eq_true_iff, tribesCheatSheetOn_eq_true_iff]
              constructor
              · rintro ⟨ℓ, hℓ, hv⟩
                refine ⟨ℓ, mem_filter.mpr ⟨hℓ, ?_⟩, hv⟩
                rintro ⟨hta, hi₀s, hcolj⟩
                have ht1 := hcolOf_eq_of_valid (mem_filter.mpr ⟨hℓ, hta⟩) hi₀s hext hv
                rw [hcolj, PartialAssignment.fill_of_eq_some hb] at ht1
                exact Bool.false_ne_true ht1
              · rintro ⟨ℓ, hℓ, hv⟩
                exact ⟨ℓ, (mem_filter.mp hℓ).1, hv⟩
            rw [hdrop]
            have hC₂_sub : C₂ ⊆ C := (Finset.filter_subset _ C₁).trans hC₁_sub
            let L₀' := C₂.filter fun ℓ ↦ ℓ a = false
            let L₁' := C₂.filter fun ℓ ↦ ℓ a = true
            have hL₁'_card : L₁'.card +
                (L₁.filter fun ℓ ↦ i₀ ∈ fixedSlots ρ ℓ a ∧ colOf ℓ i₀ = j₀).card = L₁.card := by
              have heq : L₁' = L₁.filter fun ℓ ↦ ¬(i₀ ∈ fixedSlots ρ ℓ a ∧ colOf ℓ i₀ = j₀) := by
                ext ℓ; simp only [L₁', C₂, L₁, mem_filter]; tauto
              rw [heq, add_comm]
              exact card_filter_add_card_filter_not' L₁
                (fun ℓ ↦ i₀ ∈ fixedSlots ρ ℓ a ∧ colOf ℓ i₀ = j₀)
            have hshrink : 4 * n * L₁'.card ≤ (4 * n - 1) * L₁.card :=
              shrink_of_heavy (by omega) hL₁'_card hj₀
            have hL₀'_le : L₀'.card ≤ L₀.card := Finset.card_le_card fun ℓ hℓ ↦
              mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hℓ).1).1, (mem_filter.mp hℓ).2⟩
            have hpotA' : (2 * t - 1) ^ qA * L₀'.card < (2 * t) ^ qA :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ hL₀'_le) hpotA₁
            have hprod_shrink : 4 * n * (L₀'.card * L₁'.card) ≤
                (4 * n - 1) * (L₀.card * L₁.card) := by
              calc 4 * n * (L₀'.card * L₁'.card) = L₀'.card * (4 * n * L₁'.card) := by ring
                _ ≤ L₀.card * ((4 * n - 1) * L₁.card) := Nat.mul_le_mul hL₀'_le hshrink
                _ = (4 * n - 1) * (L₀.card * L₁.card) := by ring
            have hpotB' := pot_step_lt hqB_pos hprod_shrink hpotB₁
            exact ih qA (qB - 1) (by omega) C₂ ρ'
              (fun ℓ hℓ ↦ (cellFreeCount_le_of_extends hext ℓ).trans_lt (hlight ℓ (hC₂_sub hℓ)))
              hpotA' hpotB' fun ρ'' C'' hext'' hsub'' hmono'' ↦
                hcont ρ'' C'' (fun i v hv ↦ hext'' i v (hext i v hv))
                  (hsub''.trans hC₂_sub) hmono''
        rw [card_singleton] at hstep
        exact hstep.trans_eq (by omega)

/-- **Phase 2 (Light-cell elimination)**. -/
private theorem complexity_tribesCheatSheetOn_light_le {n c t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (C : Finset (Fin c → Bool)) (ρ : PartialAssignment (CheatSheetIdx n c))
    (hlight : ∀ ℓ ∈ C, cellFreeCount ρ ℓ < t) :
    DecisionTree.complexity (tribesCheatSheetOn n c C ∘ ρ.fill) ≤
      c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
        c * (2 * Nat.clog 2 n * n) + c * n := by
  classical
  have hn : 1 ≤ n := le_trans ht htn
  suffices ∀ (r : ℕ), r ≤ c →
      ∀ (C : Finset (Fin c → Bool)) (ρ : PartialAssignment (CheatSheetIdx n c)),
        (∀ ℓ ∈ C, cellFreeCount ρ ℓ < t) →
        (∀ ℓ₁ ∈ C, ∀ ℓ₂ ∈ C, ∀ a : Fin c, a.val < c - r → ℓ₁ a = ℓ₂ a) →
        DecisionTree.complexity (tribesCheatSheetOn n c C ∘ ρ.fill) ≤
          r * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
            c * (2 * Nat.clog 2 n * n) + c * n by
    exact this c le_rfl C ρ hlight (fun _ _ _ _ a ha ↦ by omega)
  intro r
  induction r with
  | zero =>
    intro _ C ρ _ hagree
    by_cases hC : C = ∅
    · rw [hC]
      have hconst : ∀ z, (tribesCheatSheetOn n c ∅ ∘ ρ.fill) z = false :=
        fun z ↦ tribesCheatSheetOn_empty n c (ρ.fill z)
      rw [complexity_eq_zero_of_const hconst]
      exact Nat.zero_le _
    · obtain ⟨ℓ₀, hℓ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC
      have hsing : C = {ℓ₀} := by
        ext ℓ
        simp only [mem_singleton]
        constructor
        · intro hℓ
          funext a
          exact hagree ℓ hℓ ℓ₀ hℓ₀ a (by have := a.isLt; omega)
        · rintro rfl; exact hℓ₀
      rw [hsing, zero_mul, zero_add]
      exact complexity_tribesCheatSheetOn_singleton_le n c ℓ₀ ρ
  | succ r ih =>
    intro hr C ρ hlight' hagree
    let a : Fin c := ⟨c - (r + 1), by omega⟩
    let qA := 2 * t * (c + 1)
    let qB := 4 * n * (2 * c + 1)
    have hcard_le : ∀ S : Finset (Fin c → Bool), S.card ≤ 2 ^ c := fun S ↦ by
      calc S.card ≤ (Finset.univ (α := Fin c → Bool)).card := Finset.card_le_card (subset_univ S)
        _ = 2 ^ c := by simp [card_univ]
    have hpotA : (2 * t - 1) ^ qA * (C.filter fun ℓ ↦ ℓ a = false).card < (2 * t) ^ qA := by
      have h1 := pred_pow_mul_two_pow_lt (B := 2 * t) (by omega) c
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hcard_le _)) h1
    have hpotB : (4 * n - 1) ^ qB * ((C.filter fun ℓ ↦ ℓ a = false).card *
        (C.filter fun ℓ ↦ ℓ a = true).card) < (4 * n) ^ qB := by
      have hprod : (C.filter fun ℓ ↦ ℓ a = false).card *
          (C.filter fun ℓ ↦ ℓ a = true).card ≤ 2 ^ (2 * c) := by
        calc (C.filter fun ℓ ↦ ℓ a = false).card * (C.filter fun ℓ ↦ ℓ a = true).card
            ≤ 2 ^ c * 2 ^ c := Nat.mul_le_mul (hcard_le _) (hcard_le _)
          _ = 2 ^ (2 * c) := by rw [← pow_add, two_mul]
      have h1 := pred_pow_mul_two_pow_lt (B := 4 * n) (by omega) (2 * c)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hprod) h1
    have hstep := complexity_tribesCheatSheetOn_elim_copy ht htn a (qA + qB) qA qB le_rfl C ρ
      hlight' hpotA hpotB
      (R := r * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
        c * (2 * Nat.clog 2 n * n) + c * n)
      fun ρ' C' hext hsub hmono ↦ by
        refine ih (by omega) C' ρ'
          (fun ℓ hℓ ↦ (cellFreeCount_le_of_extends hext ℓ).trans_lt (hlight' ℓ (hsub hℓ)))
          fun ℓ₁ h₁ ℓ₂ h₂ a' ha' ↦ ?_
        by_cases hlt : a'.val < c - (r + 1)
        · exact hagree ℓ₁ (hsub h₁) ℓ₂ (hsub h₂) a' hlt
        · have heqa : a' = a := Fin.ext (by dsimp only [a]; omega)
          rw [heqa]
          exact hmono ℓ₁ h₁ ℓ₂ h₂
    exact hstep.trans_eq (by dsimp only [qA, qB]; ring)

/-! ## Combined Göös–Newman–Riazanov–Sokolov Restriction Upper Bound -/

/-- **Self-contained Göös–Newman–Riazanov–Sokolov restriction upper bound** (cited in Section 4 of
`arXiv:2602.01042`): for every `n, c, t` with `1 ≤ t ≤ n` and every partial assignment `ρ` on
$(\mathsf{TRIBES}_n)_{CS}$,
$$\mathsf{D}((\mathsf{TRIBES}_n)_{CS} \circ \rho.\mathrm{fill}) \le
  \left(\lfloor |\rho.\mathrm{free}| / t \rfloor + c n\right) (2 \lceil \log_2 n \rceil + 1) +
  c (2 t (c + 1) n + 4 n (2 c + 1)) + 2 (c (2 \lceil \log_2 n \rceil n) + c n).$$ -/
theorem decisionTree_complexity_tribesCheatSheet_restrict_le {n c t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) (ρ : PartialAssignment (CheatSheetIdx n c)) :
    DecisionTree.complexity (tribesCheatSheet n c ∘ ρ.fill) ≤
      (ρ.free.card / t + c * n) * (2 * Nat.clog 2 n + 1) +
        c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
        2 * (c * (2 * Nat.clog 2 n * n) + c * n) := by
  classical
  let H : Finset (Fin c → Bool) := Finset.univ.filter fun ℓ ↦ t ≤ cellFreeCount ρ ℓ
  let L : Finset (Fin c → Bool) := Finset.univ.filter fun ℓ ↦ cellFreeCount ρ ℓ < t
  have hunion : H ∪ L = Finset.univ := by
    ext ℓ
    simp only [H, L, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have heq : tribesCheatSheet n c ∘ ρ.fill =
      fun z ↦ (tribesCheatSheetOn n c H ∘ ρ.fill) z || (tribesCheatSheetOn n c L ∘ ρ.fill) z := by
    funext z
    simp only [Function.comp_apply, ← tribesCheatSheetOn_union, hunion, tribesCheatSheetOn_univ]
  rw [heq]
  have hH := complexity_tribesCheatSheetOn_heavy_le n c H ρ
  have hHcard : H.card ≤ ρ.free.card / t := card_heavyCells_le ht ρ
  have hunfin : (unfinishedRows ρ).card ≤ c * n := card_unfinishedRows_le ρ
  have hH' : DecisionTree.complexity (tribesCheatSheetOn n c H ∘ ρ.fill) ≤
      (ρ.free.card / t + c * n) * (2 * Nat.clog 2 n + 1) +
        c * (2 * Nat.clog 2 n * n) + c * n := by
    calc DecisionTree.complexity (tribesCheatSheetOn n c H ∘ ρ.fill)
        ≤ (H.card + (unfinishedRows ρ).card) * (2 * Nat.clog 2 n + 1) +
            c * (2 * Nat.clog 2 n * n) + c * n := hH
      _ ≤ (ρ.free.card / t + c * n) * (2 * Nat.clog 2 n + 1) +
            c * (2 * Nat.clog 2 n * n) + c * n := by gcongr
  have hL : DecisionTree.complexity (tribesCheatSheetOn n c L ∘ ρ.fill) ≤
      c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
        c * (2 * Nat.clog 2 n * n) + c * n :=
    complexity_tribesCheatSheetOn_light_le ht htn L ρ fun ℓ hℓ ↦ (mem_filter.mp hℓ).2
  calc DecisionTree.complexity
        (fun z ↦ (tribesCheatSheetOn n c H ∘ ρ.fill) z || (tribesCheatSheetOn n c L ∘ ρ.fill) z)
      ≤ DecisionTree.complexity (tribesCheatSheetOn n c H ∘ ρ.fill) +
          DecisionTree.complexity (tribesCheatSheetOn n c L ∘ ρ.fill) := complexity_or_le _ _
    _ ≤ ((ρ.free.card / t + c * n) * (2 * Nat.clog 2 n + 1) +
            c * (2 * Nat.clog 2 n * n) + c * n) +
          (c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
            c * (2 * Nat.clog 2 n * n) + c * n) := Nat.add_le_add hH' hL
    _ = (ρ.free.card / t + c * n) * (2 * Nat.clog 2 n + 1) +
          c * (2 * t * (c + 1) * n + 4 * n * (2 * c + 1)) +
          2 * (c * (2 * Nat.clog 2 n * n) + c * n) := by ring

end Papers.arxiv_2602_01042
