module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.ExcursionForest

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-`m` Excursion Forest Bijection and Cyclic Fiber Formula

This module establishes the exact probabilistic bijection between `WellLabelledTree 0` fibers over
`truncateTree m t = t₀` and cyclically admissible pairs of positive/negative tree excursion lists
`(L⁺, L⁻)`, proving `bgwLaw_levelM_fiber_eq`:

- Under `bgwLaw ξ η hξ₁ hξm 0`, the weight of the fiber `{t | truncateTree m t = t₀,
  (posExcursions m t).length = p, (negExcursions m t).length = r}` weighted by any
  permutation-invariant functionals `g⁺(posExcursions m t)` and `g⁻(negExcursions m t)` equals
  `(k₀ / p) * truncWeight m ξ η t₀` times the product of the independent `posExcLaw` sum over
  `Lpos : Fin p → PosTree` with `∑ n(Lpos) = r` and `negExcLaw` sum over
  `Lneg : Fin r → NegTree` with `∑ n(L⁻) + k₀ = p`.

## Source correspondence

- `CombinatoireProfilVertical.tex` (`arXiv:2611.12525v1`):
  - Section 4.1: `PosTree`, `NegTree`, `TruncTree`,
    `encodePosForest_eq_excursions`.
  - Section 4.3 (`\ref{MP}`), via the level-`m` excursion forest bijection and the deterministic
    cyclic lemma (`cyclic_lemma`): `decodePosForestOpt`, `bgwLaw_levelM_fiber_eq`.

## Formalization Notes

None in the results of this module.
-/

public section

namespace Papers.arxiv_2611_12525

open scoped ENNReal

/-- A positive tree excursion (`\mathcal{E}_+`) as a subtype of `OrderedTree ℤ`. -/
abbrev PosTree : Type := {τ : OrderedTree ℤ // IsPosExcursion τ}

/-- A negative tree excursion (`\mathcal{E}_-`) as a subtype of `OrderedTree ℤ`. -/
abbrev NegTree : Type := {τ : OrderedTree ℤ // IsNegExcursion τ}

/-- A valid `m`-truncated tree rooted at `0`. -/
abbrev TruncTree (m : ℕ) : Type := {t₀ : OrderedTree ℤ // IsTruncatedAt (m : ℤ) t₀}

/-! ### 1. Excursion shifting, DFS excursion encoding, and weight factorization -/

private theorem truncateTree_shiftTree (l₀ d : ℤ) (t : OrderedTree ℤ) :
    truncateTree (l₀ + d) (shiftTree d t) = shiftTree d (truncateTree l₀ t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, truncateTree_node, truncateTree_node]
    by_cases h : l = l₀
    · simp [h, shiftTree_node]
    · have h1 : l + d ≠ l₀ + d := by omega
      simp only [h, h1, ↓reduceIte, shiftTree_node, List.map_map]
      congr 1; exact List.map_congr_left ih

theorem posExcursions_shiftTree {m₁ m₂ : ℕ} {d : ℤ} (h : (m₂ : ℤ) = (m₁ : ℤ) + d)
    (t : OrderedTree ℤ) :
    posExcursions m₂ (shiftTree d t) = posExcursions m₁ t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, posExcursions_node, posExcursions_node]
    congr 1; simp only [List.map_map]
    refine List.map_congr_left fun c hc ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    · have hcond :
          (l + d = (m₂ : ℤ) - 1 ∧ (shiftTree d c).label = (m₂ : ℤ)) ↔
            (l = (m₁ : ℤ) - 1 ∧ c.label = (m₁ : ℤ)) := by
        rw [shiftTree_label]; omega
      by_cases h1 : l + d = (m₂ : ℤ) - 1 ∧ (shiftTree d c).label = (m₂ : ℤ)
      · have h2 := hcond.mp h1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
        congr 1
        rw [show ((m₂ : ℤ) - 1) = ((m₁ : ℤ) - 1) + d by omega,
          truncateTree_shiftTree, shiftTree_shiftTree, neg_add_eq_sub]
        congr 1; omega
      · have h2 : ¬(l = (m₁ : ℤ) - 1 ∧ c.label = (m₁ : ℤ)) :=
          fun hc2 ↦ h1 (hcond.mpr hc2)
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
    · exact ih c hc

theorem negExcursions_shiftTree {m₁ m₂ : ℕ} {d : ℤ} (h : (m₂ : ℤ) = (m₁ : ℤ) + d)
    (t : OrderedTree ℤ) :
    negExcursions m₂ (shiftTree d t) = negExcursions m₁ t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, negExcursions_node, negExcursions_node]
    congr 1; simp only [List.map_map]
    refine List.map_congr_left fun c hc ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    · have hcond :
          (l + d = (m₂ : ℤ) ∧ (shiftTree d c).label = (m₂ : ℤ) - 1) ↔
            (l = (m₁ : ℤ) ∧ c.label = (m₁ : ℤ) - 1) := by
        rw [shiftTree_label]; omega
      by_cases h1 : l + d = (m₂ : ℤ) ∧ (shiftTree d c).label = (m₂ : ℤ) - 1
      · have h2 := hcond.mp h1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
        congr 1
        rw [show (m₂ : ℤ) = (m₁ : ℤ) + d by omega,
          truncateTree_shiftTree, shiftTree_shiftTree]
        congr 1; omega
      · have h2 : ¬(l = (m₁ : ℤ) ∧ c.label = (m₁ : ℤ) - 1) :=
          fun hc2 ↦ h1 (hcond.mpr hc2)
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
    · exact ih c hc

private theorem excursions_collect_below {m : ℕ} (_hm : 1 ≤ m) {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) (hl : t.label < (m : ℤ)) :
    posExcursions m t = ((collectAtLabel (m : ℤ) t).map fun s ↦
        truncateTree 0 (shiftTree (-((m : ℤ) - 1)) s) ::
          posExcursions 1 (shiftTree (-((m : ℤ) - 1)) s)).flatten ∧
      negExcursions m t = ((collectAtLabel (m : ℤ) t).map fun s ↦
        negExcursions 1 (shiftTree (-((m : ℤ) - 1)) s)).flatten := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [OrderedTree.label_node] at hl
    have hlm : l ≠ (m : ℤ) := by omega
    rw [collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hlm),
      posExcursions_node, negExcursions_node]
    simp only [List.map_flatten, List.flatten_flatten, List.map_map]
    constructor
    · congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      by_cases hcm : c.label = (m : ℤ)
      · have hlm1 : l = (m : ℤ) - 1 := by rcases hinc with h | h | h <;> omega
        have hcol : collectAtLabel (m : ℤ) c = [c] := by
          cases c with | node x ts =>
            rw [OrderedTree.label_node] at hcm
            simp [collectAtLabel_node, hcm]
        simp only [Function.comp_apply, hlm1, hcm, true_and, ↓reduceIte, List.cons_append,
          List.nil_append, hcol, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        congr 1
        · rw [show (0 : ℤ) = ((m : ℤ) - 1) + (-((m : ℤ) - 1)) by omega,
            truncateTree_shiftTree ((m : ℤ) - 1) (-((m : ℤ) - 1))]
        · calc
            posExcursions m c = posExcursions m
                (shiftTree ((m : ℤ) - 1) (shiftTree (-((m : ℤ) - 1)) c)) := by
              rw [shiftTree_shiftTree, add_neg_cancel, shiftTree_zero]
            _ = posExcursions 1 (shiftTree (-((m : ℤ) - 1)) c) :=
              posExcursions_shiftTree (m₁ := 1) (m₂ := m) (d := (m : ℤ) - 1) (by omega) _
      · have hnot : ¬(l = (m : ℤ) - 1 ∧ c.label = (m : ℤ)) := fun h ↦ hcm h.2
        have hclt : c.label < (m : ℤ) := by rcases hinc with h | h | h <;> omega
        simp only [Function.comp_apply, hnot, ↓reduceIte, List.nil_append]
        exact (ih c hc hcw hclt).1
    · congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      have hnot : ¬(l = (m : ℤ) ∧ c.label = (m : ℤ) - 1) := fun h ↦ hlm h.1
      simp only [Function.comp_apply, hnot, ↓reduceIte, List.nil_append]
      by_cases hcm : c.label = (m : ℤ)
      · have hcol : collectAtLabel (m : ℤ) c = [c] := by
          cases c with | node x ts =>
            rw [OrderedTree.label_node] at hcm
            simp [collectAtLabel_node, hcm]
        simp only [hcol, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        calc
          negExcursions m c = negExcursions m
              (shiftTree ((m : ℤ) - 1) (shiftTree (-((m : ℤ) - 1)) c)) := by
            rw [shiftTree_shiftTree, add_neg_cancel, shiftTree_zero]
          _ = negExcursions 1 (shiftTree (-((m : ℤ) - 1)) c) :=
            negExcursions_shiftTree (m₁ := 1) (m₂ := m) (d := (m : ℤ) - 1) (by omega) _
      · have hclt : c.label < (m : ℤ) := by rcases hinc with h | h | h <;> omega
        exact (ih c hc hcw hclt).2

private theorem excursions_collect_above {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) (hl : 0 < t.label) :
    posExcursions 1 t = ((collectAtLabel 0 t).map (posExcursions 1)).flatten ∧
      negExcursions 1 t = ((collectAtLabel 0 t).map fun s ↦
        truncateTree 0 (shiftTree (-1) s) :: negExcursions 1 s).flatten := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [OrderedTree.label_node] at hl
    have hl0 : l ≠ 0 := by omega
    rw [collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl0),
      posExcursions_node, negExcursions_node]
    simp only [List.map_flatten, List.flatten_flatten, List.map_map]
    constructor
    · congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      have hnot : ¬(l = ((1 : ℕ) : ℤ) - 1 ∧ c.label = (1 : ℕ)) := fun h ↦ hl0 (by omega)
      simp only [Function.comp_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), List.nil_append]
      by_cases hc0 : c.label = 0
      · have hcol : collectAtLabel 0 c = [c] := by
          cases c with | node x ts =>
            rw [OrderedTree.label_node] at hc0
            simp [collectAtLabel_node, hc0]
        simp [hcol]
      · have hcgt : 0 < c.label := by rcases hinc with h | h | h <;> omega
        exact (ih c hc hcw hcgt).1
    · congr 1; refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨hinc, hcw⟩ := ht c hc
      by_cases hc0 : c.label = 0
      · have hl1 : l = 1 := by rcases hinc with h | h | h <;> omega
        have hcol : collectAtLabel 0 c = [c] := by
          cases c with | node x ts =>
            rw [OrderedTree.label_node] at hc0
            simp [collectAtLabel_node, hc0]
        simp only [Function.comp_apply, hl1, hc0, Nat.cast_one, sub_self, and_self, ↓reduceIte,
          List.cons_append, List.nil_append, hcol, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        congr 1
        rw [show (0 : ℤ) = 1 + (-1) by omega, truncateTree_shiftTree 1 (-1)]
      · have hnot : ¬(l = ((1 : ℕ) : ℤ) ∧ c.label = ((1 : ℕ) : ℤ) - 1) :=
          fun h ↦ hc0 (by omega)
        have hcgt : 0 < c.label := by rcases hinc with h | h | h <;> omega
        simp only [Function.comp_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), List.nil_append]
        exact (ih c hc hcw hcgt).2

theorem leavesAtLabel_truncateTree (l₀ : ℤ) (t : OrderedTree ℤ) :
    LeavesAtLabel l₀ (truncateTree l₀ t) := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    rw [truncateTree_node]
    split_ifs with hx
    · simp [leavesAtLabel_node_iff]
    · simp only [leavesAtLabel_node_iff, List.mem_map]
      exact ⟨fun h ↦ absurd h hx, fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc⟩

theorem isWellLabelled_shiftTree {x : ℤ} (d : ℤ) {t : OrderedTree ℤ}
    (ht : IsWellLabelled x t) : IsWellLabelled (x + d) (shiftTree d t) := by
  rw [isWellLabelled_iff] at ht ⊢
  exact ⟨by rw [shiftTree_label, ht.1], isWellIncrement_shiftTree d ht.2⟩

private theorem nodeCount_shiftTree (d : ℤ) (t : OrderedTree ℤ) :
    (shiftTree d t).nodeCount = t.nodeCount := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, OrderedTree.nodeCount_node, OrderedTree.nodeCount_node, List.map_map]
    congr 2; exact List.map_congr_left ih

private theorem sum_nodeCount_collectAtLabel_lt {l₀ : ℤ} {t : OrderedTree ℤ}
    (hl : t.label ≠ l₀) :
    ((collectAtLabel l₀ t).map OrderedTree.nodeCount).sum < t.nodeCount := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [OrderedTree.label_node] at hl
    rw [collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl),
      OrderedTree.nodeCount_node, List.map_flatten, List.sum_flatten, List.map_map]
    have hle : ∀ c ∈ cs,
        ((collectAtLabel l₀ c).map OrderedTree.nodeCount).sum ≤ c.nodeCount := by
      intro c hc
      by_cases hcl : c.label = l₀
      · cases c with | node x ts =>
          rw [OrderedTree.label_node] at hcl; simp [collectAtLabel_node, hcl]
      · exact Nat.le_of_lt (ih c hc hcl)
    have hsum : (cs.map fun c ↦ ((collectAtLabel l₀ c).map OrderedTree.nodeCount).sum).sum ≤
        (cs.map OrderedTree.nodeCount).sum := by
      clear hl ih
      induction cs with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hle c List.mem_cons_self)
          (ihc fun d hd ↦ hle d (List.mem_cons_of_mem c hd))
    rw [List.map_map]
    simp only [Function.comp_def]
    omega

private theorem nodeCount_mem_collectAtLabel_lt {l₀ : ℤ} {t : OrderedTree ℤ}
    (hl : t.label ≠ l₀) {s : OrderedTree ℤ} (hs : s ∈ collectAtLabel l₀ t) :
    s.nodeCount < t.nodeCount := by
  have hsum := sum_nodeCount_collectAtLabel_lt hl
  have hmem : s.nodeCount ≤ ((collectAtLabel l₀ t).map OrderedTree.nodeCount).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  omega

private theorem truncateTree_posExcursion (u : WellLabelledTree 1) :
    IsPosExcursion (truncateTree 0 u.1) := by
  have hu := (isWellLabelled_iff 1 u.1).mp u.2
  rw [isPosExcursion_def, isWellLabelled_iff]
  refine ⟨⟨by simp [hu.1], isWellIncrement_truncateTree 0 hu.2⟩, ?_,
    leavesAtLabel_truncateTree 0 u.1⟩
  have haux : ∀ t : OrderedTree ℤ, IsWellIncrement t → 0 ≤ t.label →
      AllLabels (0 ≤ ·) (truncateTree 0 t) := by
    intro t ht h0
    induction t using OrderedTree.ind with
    | node l cs ih =>
      rw [isWellIncrement_node_iff] at ht
      rw [OrderedTree.label_node] at h0
      rw [truncateTree_node]
      split_ifs with hl0
      · simp [hl0]
      · simp only [allLabels_node_iff, List.mem_map]
        refine ⟨h0, fun _ ⟨c, hc, hce⟩ ↦ ?_⟩
        obtain ⟨hinc, hcw⟩ := ht c hc
        exact hce ▸ ih c hc hcw (by rcases hinc with h | h | h <;> omega)
  exact haux u.1 hu.2 (by omega)

private theorem truncateTree_negExcursion (w : WellLabelledTree (-1)) :
    IsNegExcursion (truncateTree 0 w.1) := by
  have hw := (isWellLabelled_iff (-1) w.1).mp w.2
  rw [isNegExcursion_def, isWellLabelled_iff]
  refine ⟨⟨by simp [hw.1], isWellIncrement_truncateTree 0 hw.2⟩, ?_,
    leavesAtLabel_truncateTree 0 w.1⟩
  have haux : ∀ t : OrderedTree ℤ, IsWellIncrement t → t.label ≤ 0 →
      AllLabels (· ≤ 0) (truncateTree 0 t) := by
    intro t ht h0
    induction t using OrderedTree.ind with
    | node l cs ih =>
      rw [isWellIncrement_node_iff] at ht
      rw [OrderedTree.label_node] at h0
      rw [truncateTree_node]
      split_ifs with hl0
      · simp [hl0]
      · simp only [allLabels_node_iff, List.mem_map]
        refine ⟨h0, fun _ ⟨c, hc, hce⟩ ↦ ?_⟩
        obtain ⟨hinc, hcw⟩ := ht c hc
        exact hce ▸ ih c hc hcw (by rcases hinc with h | h | h <;> omega)
  exact haux w.1 hw.2 (by omega)

theorem mem_collectAtLabel_wellLabelled {l₀ : ℤ} {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) : ∀ s ∈ collectAtLabel l₀ t, IsWellLabelled l₀ s := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [collectAtLabel_node]
    split_ifs with hll₀
    · simp only [List.mem_singleton]; rintro s rfl
      rw [isWellLabelled_iff, OrderedTree.label_node]
      exact ⟨hll₀, isWellIncrement_node_iff _ _ |>.mpr ht⟩
    · simp only [List.mem_flatten, List.mem_map]
      rintro s ⟨_, ⟨c, hc, rfl⟩, hs⟩
      exact ih c hc (ht c hc).2 s hs

private theorem sum_nodeCount_attach_shift (d : ℤ) (L : List (OrderedTree ℤ))
    (f : ∀ s, s ∈ L → WellLabelledTree (1))
    (hf : ∀ s h, (f s h).1 = shiftTree d s) :
    ((L.attach.map fun p ↦ (f p.1 p.2).1.nodeCount)).sum =
      (L.map OrderedTree.nodeCount).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, hf, nodeCount_shiftTree]
    congr 1
    have := ih (fun s hs ↦ f s (List.mem_cons_of_mem a hs))
      (fun s hs ↦ hf s (List.mem_cons_of_mem a hs))
    simp [List.map_map] at this ⊢

private theorem sum_nodeCount_attach_shift_neg (d : ℤ) (L : List (OrderedTree ℤ))
    (f : ∀ s, s ∈ L → WellLabelledTree (-1))
    (hf : ∀ s h, (f s h).1 = shiftTree d s) :
    ((L.attach.map fun p ↦ (f p.1 p.2).1.nodeCount)).sum =
      (L.map OrderedTree.nodeCount).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, hf, nodeCount_shiftTree]
    congr 1
    have := ih (fun s hs ↦ f s (List.mem_cons_of_mem a hs))
      (fun s hs ↦ hf s (List.mem_cons_of_mem a hs))
    simp [List.map_map] at this ⊢

mutual
  /-- Encode a `WellLabelledTree 1` into DFS lists `(Lpos, Lneg)` of positive and negative
  excursions. -/
  def encodePosTree (u : WellLabelledTree 1) : List PosTree × List NegTree :=
    let τ : PosTree := ⟨truncateTree 0 u.1, truncateTree_posExcursion u⟩
    let subs : List (WellLabelledTree (-1)) :=
      (collectAtLabel 0 u.1).attach.map fun ⟨s, hs⟩ ↦
        ⟨shiftTree (-1) s, by
          have hsl := mem_collectAtLabel_wellLabelled ((isWellLabelled_iff 1 u.1).mp u.2).2 s hs
          simpa using isWellLabelled_shiftTree (-1) hsl⟩
    let res := encodeNegForest subs
    (τ :: res.1, res.2)
  termination_by 2 * u.1.nodeCount
  decreasing_by
    have hsum := sum_nodeCount_collectAtLabel_lt (l₀ := 0) (t := u.1)
      (by rw [((isWellLabelled_iff 1 u.1).mp u.2).1]; decide)
    have hmap := sum_nodeCount_attach_shift_neg (-1) (collectAtLabel 0 u.1)
      (fun s hs ↦ ⟨shiftTree (-1) s, by
        have hsl := mem_collectAtLabel_wellLabelled ((isWellLabelled_iff 1 u.1).mp u.2).2 s hs
        simpa using isWellLabelled_shiftTree (-1) hsl⟩) (fun _ _ ↦ rfl)
    simp only [List.map_map, Function.comp_def] at hmap ⊢
    rw [hmap]; omega

  /-- Encode a `WellLabelledTree (-1)` into DFS lists `(Lpos, Lneg)`. -/
  def encodeNegTree (w : WellLabelledTree (-1)) : List PosTree × List NegTree :=
    let τ : NegTree := ⟨truncateTree 0 w.1, truncateTree_negExcursion w⟩
    let subs : List (WellLabelledTree 1) :=
      (collectAtLabel 0 w.1).attach.map fun ⟨s, hs⟩ ↦
        ⟨shiftTree 1 s, by
          have hsl := mem_collectAtLabel_wellLabelled ((isWellLabelled_iff (-1) w.1).mp w.2).2 s hs
          simpa using isWellLabelled_shiftTree 1 hsl⟩
    let res := encodePosForest subs
    (res.1, τ :: res.2)
  termination_by 2 * w.1.nodeCount
  decreasing_by
    have hsum := sum_nodeCount_collectAtLabel_lt (l₀ := 0) (t := w.1)
      (by rw [((isWellLabelled_iff (-1) w.1).mp w.2).1]; decide)
    have hmap := sum_nodeCount_attach_shift 1 (collectAtLabel 0 w.1)
      (fun s hs ↦ ⟨shiftTree 1 s, by
        have hsl := mem_collectAtLabel_wellLabelled ((isWellLabelled_iff (-1) w.1).mp w.2).2 s hs
        simpa using isWellLabelled_shiftTree 1 hsl⟩) (fun _ _ ↦ rfl)
    simp only [List.map_map, Function.comp_def] at hmap ⊢
    rw [hmap]; omega

  /-- Encode a forest of `WellLabelledTree 1` into `(Lpos, Lneg)`. -/
  def encodePosForest : List (WellLabelledTree 1) → List PosTree × List NegTree
    | [] => ([], [])
    | u :: us =>
      let r₁ := encodePosTree u
      let r₂ := encodePosForest us
      (r₁.1 ++ r₂.1, r₁.2 ++ r₂.2)
  termination_by us => 2 * (us.map (fun u ↦ u.1.nodeCount)).sum + 1
  decreasing_by
    · simp only [List.map_cons, List.sum_cons]; omega
    · have h1 := u.1.one_le_nodeCount
      simp only [List.map_cons, List.sum_cons]; omega

  /-- Encode a forest of `WellLabelledTree (-1)` into `(Lpos, Lneg)`. -/
  def encodeNegForest : List (WellLabelledTree (-1)) → List PosTree × List NegTree
    | [] => ([], [])
    | w :: ws =>
      let r₁ := encodeNegTree w
      let r₂ := encodeNegForest ws
      (r₁.1 ++ r₂.1, r₁.2 ++ r₂.2)
  termination_by ws => 2 * (ws.map (fun w ↦ w.1.nodeCount)).sum + 1
  decreasing_by
    · simp only [List.map_cons, List.sum_cons]; omega
    · have h1 := w.1.one_le_nodeCount
      simp only [List.map_cons, List.sum_cons]; omega
end

private theorem encodePosForest_append (us₁ us₂ : List (WellLabelledTree 1)) :
    encodePosForest (us₁ ++ us₂) =
      ((encodePosForest us₁).1 ++ (encodePosForest us₂).1,
       (encodePosForest us₁).2 ++ (encodePosForest us₂).2) := by
  induction us₁ with
  | nil => rw [List.nil_append, encodePosForest.eq_1]; simp
  | cons u us₁ ih =>
    rw [List.cons_append, encodePosForest.eq_2, encodePosForest.eq_2, ih]
    simp [List.append_assoc]

private theorem encodeNegForest_append (ws₁ ws₂ : List (WellLabelledTree (-1))) :
    encodeNegForest (ws₁ ++ ws₂) =
      ((encodeNegForest ws₁).1 ++ (encodeNegForest ws₂).1,
       (encodeNegForest ws₁).2 ++ (encodeNegForest ws₂).2) := by
  induction ws₁ with
  | nil => rw [List.nil_append, encodeNegForest.eq_1]; simp
  | cons w ws₁ ih =>
    rw [List.cons_append, encodeNegForest.eq_2, encodeNegForest.eq_2, ih]
    simp [List.append_assoc]

private theorem encodePosForest_eq_flatten (us : List (WellLabelledTree 1)) :
    encodePosForest us =
      ((us.map (fun u ↦ (encodePosTree u).1)).flatten,
       (us.map (fun u ↦ (encodePosTree u).2)).flatten) := by
  induction us with
  | nil => rw [encodePosForest.eq_1]; simp
  | cons u us ih => rw [encodePosForest.eq_2, ih]; simp

private theorem encodeNegForest_eq_flatten (ws : List (WellLabelledTree (-1))) :
    encodeNegForest ws =
      ((ws.map (fun w ↦ (encodeNegTree w).1)).flatten,
       (ws.map (fun w ↦ (encodeNegTree w).2)).flatten) := by
  induction ws with
  | nil => rw [encodeNegForest.eq_1]; simp
  | cons w ws ih => rw [encodeNegForest.eq_2, ih]; simp

private theorem collectAtLabel_shiftTree (l₀ d : ℤ) (t : OrderedTree ℤ) :
    collectAtLabel (l₀ + d) (shiftTree d t) = (collectAtLabel l₀ t).map (shiftTree d) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, collectAtLabel_node, collectAtLabel_node]
    by_cases h : l = l₀
    · simp [h, shiftTree_node]
    · have h1 : l + d ≠ l₀ + d := by omega
      simp only [h, h1, ↓reduceIte, List.map_flatten, List.map_map, Function.comp_def]
      congr 1; exact List.map_congr_left ih

private theorem encodeTree_eq_excursions_and_weight :
    ∀ (N : ℕ),
      (∀ (u : WellLabelledTree 1), u.1.nodeCount ≤ N →
        (encodePosTree u).1.map Subtype.val = truncateTree 0 u.1 :: posExcursions 1 u.1 ∧
        (encodePosTree u).2.map Subtype.val = negExcursions 1 u.1 ∧
        ∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
          treeWeight ξ η u.1 =
            ((encodePosTree u).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
            ((encodePosTree u).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod) ∧
      (∀ (w : WellLabelledTree (-1)), w.1.nodeCount ≤ N →
        (encodeNegTree w).1.map Subtype.val = posExcursions 1 (shiftTree 1 w.1) ∧
        (encodeNegTree w).2.map Subtype.val =
          truncateTree 0 w.1 :: negExcursions 1 (shiftTree 1 w.1) ∧
        ∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
          treeWeight ξ η w.1 =
            ((encodeNegTree w).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
            ((encodeNegTree w).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    constructor
    · intro u huN
      have hu := (isWellLabelled_iff 1 u.1).mp u.2
      have h1 : 0 < u.1.label := by rw [hu.1]; decide
      have hex := excursions_collect_above hu.2 h1
      have hrt := graftAtLabel_roundtrip 0 u.1
      have hsub_props := graftAtLabel_props 0 (truncateTree 0 u.1)
        (leavesAtLabel_truncateTree 0 u.1) (collectAtLabel 0 u.1)
        (collectAtLabel_length 0 u.1)
        (mem_collectAtLabel_wellLabelled hu.2)
      rw [hrt] at hsub_props
      let subs : List (WellLabelledTree (-1)) :=
        (collectAtLabel 0 u.1).attach.map fun ⟨s, hs⟩ ↦
          ⟨shiftTree (-1) s, by
            have hsl := mem_collectAtLabel_wellLabelled hu.2 s hs
            simpa using isWellLabelled_shiftTree (-1) hsl⟩
      have ih_subs : ∀ w ∈ subs,
          (encodeNegTree w).1.map Subtype.val = posExcursions 1 (shiftTree 1 w.1) ∧
          (encodeNegTree w).2.map Subtype.val =
            truncateTree 0 w.1 :: negExcursions 1 (shiftTree 1 w.1) ∧
          ∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
            treeWeight ξ η w.1 =
              ((encodeNegTree w).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
              ((encodeNegTree w).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod := by
        rintro w hw
        simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw
        rcases hw with ⟨s, hs, rfl⟩
        have hlt := nodeCount_mem_collectAtLabel_lt (by rw [hu.1]; decide) hs
        exact (ih (shiftTree (-1) s).nodeCount
          (by rw [nodeCount_shiftTree]; exact Nat.lt_of_lt_of_le hlt huN)).2
          ⟨shiftTree (-1) s, _⟩ le_rfl
      rw [encodePosTree.eq_1]
      dsimp only
      rw [encodeNegForest_eq_flatten]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_flatten, List.map_map, Function.comp_def]
        congr 1
        rw [hex.1]; congr 1
        refine (List.map_congr_left
          (f := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦
            (encodeNegTree ⟨shiftTree (-1) p.1, by
              have hsl := mem_collectAtLabel_wellLabelled hu.2 p.1 p.2
              simpa using isWellLabelled_shiftTree (-1) hsl⟩).1.map Subtype.val)
          (g := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦ posExcursions 1 p.1)
          fun p _ ↦ by
            have hmem : (⟨shiftTree (-1) p.1, by
                have hsl := mem_collectAtLabel_wellLabelled hu.2 p.1 p.2
                simpa using isWellLabelled_shiftTree (-1) hsl⟩ :
                WellLabelledTree (-1)) ∈ subs := by
              simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
              exact ⟨p.1, p.2, rfl⟩
            simpa [shiftTree_shiftTree] using (ih_subs _ hmem).1).trans ?_
        simp
      · simp only [List.map_flatten, List.map_map, Function.comp_def]
        rw [hex.2]; congr 1
        refine (List.map_congr_left
          (f := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦
            (encodeNegTree ⟨shiftTree (-1) p.1, by
              have hsl := mem_collectAtLabel_wellLabelled hu.2 p.1 p.2
              simpa using isWellLabelled_shiftTree (-1) hsl⟩).2.map Subtype.val)
          (g := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦
            truncateTree 0 (shiftTree (-1) p.1) :: negExcursions 1 p.1)
          fun p _ ↦ by
            have hmem : (⟨shiftTree (-1) p.1, by
                have hsl := mem_collectAtLabel_wellLabelled hu.2 p.1 p.2
                simpa using isWellLabelled_shiftTree (-1) hsl⟩ :
                WellLabelledTree (-1)) ∈ subs := by
              simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
              exact ⟨p.1, p.2, rfl⟩
            simpa [shiftTree_shiftTree] using (ih_subs _ hmem).2.1).trans ?_
        simp
      · intro ξ η
        have hwt := (hsub_props.2.2.2 ξ η).symm
        dsimp only at hwt ⊢
        rw [truncWeight_zero_eq_excTreeWeight ξ η (isWellIncrement_truncateTree 0 hu.2)] at hwt
        rw [← hwt]
        simp only [List.map_cons, List.prod_cons, List.map_flatten, List.prod_flatten,
          List.map_map, Function.comp_def]
        have hprod :
            ((collectAtLabel 0 u.1).map (treeWeight ξ η)).prod =
              ((subs.map fun w ↦
                ((encodeNegTree w).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod).prod) *
              ((subs.map fun w ↦
                ((encodeNegTree w).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod).prod) := by
          rw [← List.prod_map_mul]; congr 1
          dsimp only [subs]; rw [List.map_map]; symm
          refine (List.map_congr_left
            (f := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦
              ((encodeNegTree ⟨shiftTree (-1) p.1, by
                have hsl := mem_collectAtLabel_wellLabelled hu.2 p.1 p.2
                simpa using isWellLabelled_shiftTree (-1) hsl⟩).1.map
                  (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
              ((encodeNegTree ⟨shiftTree (-1) p.1, by
                have hsl := mem_collectAtLabel_wellLabelled hu.2 p.1 p.2
                simpa using isWellLabelled_shiftTree (-1) hsl⟩).2.map
                  (fun τ ↦ excTreeWeight ξ η τ.1)).prod)
            (g := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦ treeWeight ξ η p.1)
            fun p _ ↦ by
              have hmem : (⟨shiftTree (-1) p.1, by
                  have hsl := mem_collectAtLabel_wellLabelled hu.2 p.1 p.2
                  simpa using isWellLabelled_shiftTree (-1) hsl⟩ :
                  WellLabelledTree (-1)) ∈ subs := by
                simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
                exact ⟨p.1, p.2, rfl⟩
              have hres := (ih_subs _ hmem).2.2 ξ η
              rw [treeWeight_shiftTree] at hres
              exact hres.symm).trans ?_
          simp
        rw [hprod]; dsimp only [subs]; simp only [List.map_map, Function.comp_def]; ring
    · intro w hwN
      have hw := (isWellLabelled_iff (-1) w.1).mp w.2
      have hlt1 : (shiftTree 1 w.1).label < (1 : ℤ) := by
        rw [shiftTree_label, hw.1]; omega
      have hex := excursions_collect_below (m := 1) le_rfl
        (isWellIncrement_shiftTree 1 hw.2) hlt1
      have hrt := graftAtLabel_roundtrip 0 w.1
      have hsub_props := graftAtLabel_props 0 (truncateTree 0 w.1)
        (leavesAtLabel_truncateTree 0 w.1) (collectAtLabel 0 w.1)
        (collectAtLabel_length 0 w.1)
        (mem_collectAtLabel_wellLabelled hw.2)
      rw [hrt] at hsub_props
      let subs : List (WellLabelledTree 1) :=
        (collectAtLabel 0 w.1).attach.map fun ⟨s, hs⟩ ↦
          ⟨shiftTree 1 s, by
            have hsl := mem_collectAtLabel_wellLabelled hw.2 s hs
            simpa using isWellLabelled_shiftTree 1 hsl⟩
      have ih_subs : ∀ u ∈ subs,
          (encodePosTree u).1.map Subtype.val = truncateTree 0 u.1 :: posExcursions 1 u.1 ∧
          (encodePosTree u).2.map Subtype.val = negExcursions 1 u.1 ∧
          ∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
            treeWeight ξ η u.1 =
              ((encodePosTree u).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
              ((encodePosTree u).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod := by
        rintro u hu
        simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hu
        rcases hu with ⟨s, hs, rfl⟩
        have hlt := nodeCount_mem_collectAtLabel_lt (by rw [hw.1]; decide) hs
        exact (ih (shiftTree 1 s).nodeCount
          (by rw [nodeCount_shiftTree]; exact Nat.lt_of_lt_of_le hlt hwN)).1
          ⟨shiftTree 1 s, _⟩ le_rfl
      rw [encodeNegTree.eq_1]
      dsimp only
      rw [encodePosForest_eq_flatten]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_flatten, List.map_map, Function.comp_def]
        rw [hex.1]; congr 1
        rw [show ((1 : ℕ) : ℤ) = 0 + 1 by rfl, collectAtLabel_shiftTree 0 1 w.1]
        simp only [List.map_map, Function.comp_def]
        refine (List.map_congr_left
          (f := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦
            (encodePosTree ⟨shiftTree 1 p.1, by
              have hsl := mem_collectAtLabel_wellLabelled hw.2 p.1 p.2
              simpa using isWellLabelled_shiftTree 1 hsl⟩).1.map Subtype.val)
          (g := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦
            truncateTree 0 (shiftTree (-(0 + 1 - 1)) (shiftTree 1 p.1)) ::
              posExcursions 1 (shiftTree (-(0 + 1 - 1)) (shiftTree 1 p.1)))
          fun p _ ↦ by
            have hmem : (⟨shiftTree 1 p.1, by
              have hsl := mem_collectAtLabel_wellLabelled hw.2 p.1 p.2
              simpa using isWellLabelled_shiftTree 1 hsl⟩ : WellLabelledTree 1) ∈ subs := by
              simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
              exact ⟨p.1, p.2, rfl⟩
            simpa [show -(0 + 1 - 1 : ℤ) = 0 by norm_num, shiftTree_zero] using
              (ih_subs _ hmem).1).trans ?_
        simp
      · simp only [List.map_cons, List.map_flatten, List.map_map, Function.comp_def]
        congr 1
        rw [hex.2]; congr 1
        rw [show ((1 : ℕ) : ℤ) = 0 + 1 by rfl, collectAtLabel_shiftTree 0 1 w.1]
        simp only [List.map_map, Function.comp_def]
        refine (List.map_congr_left
          (f := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦
            (encodePosTree ⟨shiftTree 1 p.1, by
              have hsl := mem_collectAtLabel_wellLabelled hw.2 p.1 p.2
              simpa using isWellLabelled_shiftTree 1 hsl⟩).2.map Subtype.val)
          (g := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦
            negExcursions 1 (shiftTree (-(0 + 1 - 1)) (shiftTree 1 p.1)))
          fun p _ ↦ by
            have hmem : (⟨shiftTree 1 p.1, by
              have hsl := mem_collectAtLabel_wellLabelled hw.2 p.1 p.2
              simpa using isWellLabelled_shiftTree 1 hsl⟩ : WellLabelledTree 1) ∈ subs := by
              simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
              exact ⟨p.1, p.2, rfl⟩
            simpa [show -(0 + 1 - 1 : ℤ) = 0 by norm_num, shiftTree_zero] using
              (ih_subs _ hmem).2.1).trans ?_
        simp
      · intro ξ η
        have hwt := (hsub_props.2.2.2 ξ η).symm
        dsimp only at hwt ⊢
        rw [truncWeight_zero_eq_excTreeWeight ξ η (isWellIncrement_truncateTree 0 hw.2)] at hwt
        rw [← hwt]
        simp only [List.map_cons, List.prod_cons, List.map_flatten, List.prod_flatten,
          List.map_map, Function.comp_def]
        have hprod :
            ((collectAtLabel 0 w.1).map (treeWeight ξ η)).prod =
              ((subs.map fun u ↦
                ((encodePosTree u).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod).prod) *
              ((subs.map fun u ↦
                ((encodePosTree u).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod).prod) := by
          rw [← List.prod_map_mul]; congr 1
          dsimp only [subs]; rw [List.map_map]; symm
          refine (List.map_congr_left
            (f := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦
              ((encodePosTree ⟨shiftTree 1 p.1, by
                have hsl := mem_collectAtLabel_wellLabelled hw.2 p.1 p.2
                simpa using isWellLabelled_shiftTree 1 hsl⟩).1.map
                  (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
              ((encodePosTree ⟨shiftTree 1 p.1, by
                have hsl := mem_collectAtLabel_wellLabelled hw.2 p.1 p.2
                simpa using isWellLabelled_shiftTree 1 hsl⟩).2.map
                  (fun τ ↦ excTreeWeight ξ η τ.1)).prod)
            (g := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦ treeWeight ξ η p.1)
            fun p _ ↦ by
              have hmem : (⟨shiftTree 1 p.1, by
                have hsl := mem_collectAtLabel_wellLabelled hw.2 p.1 p.2
                simpa using isWellLabelled_shiftTree 1 hsl⟩ : WellLabelledTree 1) ∈ subs := by
                simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
                exact ⟨p.1, p.2, rfl⟩
              have hres := (ih_subs _ hmem).2.2 ξ η
              rw [treeWeight_shiftTree] at hres
              exact hres.symm).trans ?_
          simp
        rw [hprod]; dsimp only [subs]; simp only [List.map_map, Function.comp_def]; ring

theorem encodePosForest_eq_excursions {m : ℕ} (hm : 1 ≤ m) (t : WellLabelledTree 0) :
    let subs : List (WellLabelledTree 1) :=
      (collectAtLabel (m : ℤ) t.1).attach.map fun ⟨s, hs⟩ ↦
        ⟨shiftTree (-((m : ℤ) - 1)) s, by
          have hsl := mem_collectAtLabel_wellLabelled
            ((isWellLabelled_iff 0 t.1).mp t.2).2 s hs
          simpa using isWellLabelled_shiftTree (-((m : ℤ) - 1)) hsl⟩
    (encodePosForest subs).1.map Subtype.val = posExcursions m t.1 ∧
      (encodePosForest subs).2.map Subtype.val = negExcursions m t.1 ∧
      ∀ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)),
        treeWeight ξ η t.1 =
          truncWeight (m : ℤ) ξ η (truncateTree (m : ℤ) t.1) *
            ((encodePosForest subs).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
            ((encodePosForest subs).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod := by
  intro subs
  have ht := (isWellLabelled_iff 0 t.1).mp t.2
  have hltm : t.1.label < (m : ℤ) := by rw [ht.1]; omega
  have hex := excursions_collect_below hm ht.2 hltm
  have hrt := graftAtLabel_roundtrip (m : ℤ) t.1
  have hsub_props := graftAtLabel_props (m : ℤ) (truncateTree (m : ℤ) t.1)
    (leavesAtLabel_truncateTree (m : ℤ) t.1) (collectAtLabel (m : ℤ) t.1)
    (collectAtLabel_length (m : ℤ) t.1)
    (mem_collectAtLabel_wellLabelled ht.2)
  rw [hrt] at hsub_props
  rw [encodePosForest_eq_flatten]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_flatten, List.map_map, Function.comp_def]
    rw [hex.1]; congr 1
    dsimp only [subs]; rw [List.map_map]
    refine (List.map_congr_left
      (f := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1} ↦
        (encodePosTree ⟨shiftTree (-((m : ℤ) - 1)) p.1, _⟩).1.map Subtype.val)
      (g := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1} ↦
        truncateTree 0 (shiftTree (-((m : ℤ) - 1)) p.1) ::
          posExcursions 1 (shiftTree (-((m : ℤ) - 1)) p.1))
      fun ⟨s, hs⟩ _ ↦ (encodeTree_eq_excursions_and_weight
        (shiftTree (-((m : ℤ) - 1)) s).nodeCount).1 _ le_rfl |>.1).trans ?_
    simp
  · simp only [List.map_flatten, List.map_map, Function.comp_def]
    rw [hex.2]; congr 1
    dsimp only [subs]; rw [List.map_map]
    refine (List.map_congr_left
      (f := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1} ↦
        (encodePosTree ⟨shiftTree (-((m : ℤ) - 1)) p.1, _⟩).2.map Subtype.val)
      (g := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1} ↦
        negExcursions 1 (shiftTree (-((m : ℤ) - 1)) p.1))
      fun ⟨s, hs⟩ _ ↦ (encodeTree_eq_excursions_and_weight
        (shiftTree (-((m : ℤ) - 1)) s).nodeCount).1 _ le_rfl |>.2.1).trans ?_
    simp
  · intro ξ η
    have hwt := (hsub_props.2.2.2 ξ η).symm
    dsimp only at hwt ⊢
    rw [← hwt]
    simp only [List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]
    have hprod :
        ((collectAtLabel (m : ℤ) t.1).map (treeWeight ξ η)).prod =
          ((subs.map fun u ↦
            ((encodePosTree u).1.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod).prod) *
          ((subs.map fun u ↦
            ((encodePosTree u).2.map (fun τ ↦ excTreeWeight ξ η τ.1)).prod).prod) := by
      rw [← List.prod_map_mul]; congr 1
      dsimp only [subs]; rw [List.map_map]; symm
      refine (List.map_congr_left
        (f := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1} ↦
          ((encodePosTree ⟨shiftTree (-((m : ℤ) - 1)) p.1, _⟩).1.map
            (fun τ ↦ excTreeWeight ξ η τ.1)).prod *
          ((encodePosTree ⟨shiftTree (-((m : ℤ) - 1)) p.1, _⟩).2.map
            (fun τ ↦ excTreeWeight ξ η τ.1)).prod)
        (g := fun p : {s // s ∈ collectAtLabel (m : ℤ) t.1} ↦ treeWeight ξ η p.1)
        fun ⟨s, hs⟩ _ ↦ by
          have hsl := mem_collectAtLabel_wellLabelled ht.2 s hs
          let u : WellLabelledTree 1 := ⟨shiftTree (-((m : ℤ) - 1)) s, by
            simpa using isWellLabelled_shiftTree (-((m : ℤ) - 1)) hsl⟩
          have hres := ((encodeTree_eq_excursions_and_weight u.1.nodeCount).1 u le_rfl).2.2 ξ η
          simpa [u, treeWeight_shiftTree] using hres.symm).trans ?_
      simp
    rw [hprod]; ring

/-! ### 2. Mutual DFS decoder and exact correspondence with `blockSums` -/

mutual
  /-- Decode one `WellLabelledTree 1` from `(Lpos, Lneg)`, returning the remaining suffix whose
  total length is strictly smaller. -/
  def decodePosTree : ∀ (Lpos : List PosTree) (Lneg : List NegTree),
      Option { p : WellLabelledTree 1 × List PosTree × List NegTree //
        p.2.1.length + p.2.2.length < Lpos.length + Lneg.length }
    | [], _ => none
    | τ :: Lpos', Lneg =>
      match decodeNegForest (zeroLabelCount τ.1) Lpos' Lneg with
      | none => none
      | some ⟨(subs, Lpos'', Lneg''), hlen_subs, hlen⟩ =>
        let grafted := (graftAtLabel 0 τ.1 (subs.map (fun w ↦ shiftTree 1 w.1))).1
        have hwl : IsWellLabelled 1 grafted := by
          have hτ := (isPosExcursion_def τ.1).mp τ.2
          have hτwl := (isWellLabelled_iff 1 τ.1).mp hτ.1
          have hp := graftAtLabel_props 0 τ.1 hτ.2.2 (subs.map (fun w ↦ shiftTree 1 w.1))
            (by simpa [zeroLabelCount_def] using hlen_subs)
            (fun s hs ↦ by
              simp only [List.mem_map] at hs
              rcases hs with ⟨w, _, rfl⟩
              simpa using isWellLabelled_shiftTree 1 w.2)
          rw [isWellLabelled_iff]
          refine ⟨?_, hp.2.2.1 hτwl.2⟩
          rw [← truncateTree_label 0 grafted, hp.1]; exact hτwl.1
        some ⟨(⟨grafted, hwl⟩, Lpos'', Lneg''), by
          have hle : Lpos''.length + Lneg''.length ≤ Lpos'.length + Lneg.length := hlen
          simp only [List.length_cons]; omega⟩
  termination_by Lpos Lneg => (Lpos.length + Lneg.length, 0)

  /-- Decode one `WellLabelledTree (-1)` from `(Lpos, Lneg)`. -/
  def decodeNegTree : ∀ (Lpos : List PosTree) (Lneg : List NegTree),
      Option { p : WellLabelledTree (-1) × List PosTree × List NegTree //
        p.2.1.length + p.2.2.length < Lpos.length + Lneg.length }
    | _, [] => none
    | Lpos, τ :: Lneg' =>
      match decodePosForest (zeroLabelCount τ.1) Lpos Lneg' with
      | none => none
      | some ⟨(subs, Lpos'', Lneg''), hlen_subs, hlen⟩ =>
        let grafted := (graftAtLabel 0 τ.1 (subs.map (fun u ↦ shiftTree (-1) u.1))).1
        have hwl : IsWellLabelled (-1) grafted := by
          have hτ := (isNegExcursion_def τ.1).mp τ.2
          have hτwl := (isWellLabelled_iff (-1) τ.1).mp hτ.1
          have hp := graftAtLabel_props 0 τ.1 hτ.2.2 (subs.map (fun u ↦ shiftTree (-1) u.1))
            (by simpa [zeroLabelCount_def] using hlen_subs)
            (fun s hs ↦ by
              simp only [List.mem_map] at hs
              rcases hs with ⟨u, _, rfl⟩
              simpa using isWellLabelled_shiftTree (-1) u.2)
          rw [isWellLabelled_iff]
          refine ⟨?_, hp.2.2.1 hτwl.2⟩
          rw [← truncateTree_label 0 grafted, hp.1]; exact hτwl.1
        some ⟨(⟨grafted, hwl⟩, Lpos'', Lneg''), by
          have hle : Lpos''.length + Lneg''.length ≤ Lpos.length + Lneg'.length := hlen
          simp only [List.length_cons]; omega⟩
  termination_by Lpos Lneg => (Lpos.length + Lneg.length, 0)

  /-- Decode `n` trees of type `WellLabelledTree 1` from `(Lpos, Lneg)`. -/
  def decodePosForest : ∀ (n : ℕ) (Lpos : List PosTree) (Lneg : List NegTree),
      Option { p : List (WellLabelledTree 1) × List PosTree × List NegTree //
        p.1.length = n ∧ p.2.1.length + p.2.2.length ≤ Lpos.length + Lneg.length }
    | 0, Lpos, Lneg => some ⟨([], Lpos, Lneg), rfl, le_rfl⟩
    | n + 1, Lpos, Lneg =>
      match decodePosTree Lpos Lneg with
      | none => none
      | some ⟨(u, rpos, rneg), hlen₁⟩ =>
        match decodePosForest n rpos rneg with
        | none => none
        | some ⟨(us, rpos', rneg'), hlen₂, hle₂⟩ =>
          some ⟨(u :: us, rpos', rneg'), by simp [hlen₂], by
            have h1 : rpos.length + rneg.length < Lpos.length + Lneg.length := hlen₁
            have h2 : rpos'.length + rneg'.length ≤ rpos.length + rneg.length := hle₂
            change rpos'.length + rneg'.length ≤ Lpos.length + Lneg.length
            omega⟩
  termination_by n Lpos Lneg => (Lpos.length + Lneg.length, n + 1)

  /-- Decode `n` trees of type `WellLabelledTree (-1)` from `(Lpos, Lneg)`. -/
  def decodeNegForest : ∀ (n : ℕ) (Lpos : List PosTree) (Lneg : List NegTree),
      Option { p : List (WellLabelledTree (-1)) × List PosTree × List NegTree //
        p.1.length = n ∧ p.2.1.length + p.2.2.length ≤ Lpos.length + Lneg.length }
    | 0, Lpos, Lneg => some ⟨([], Lpos, Lneg), rfl, le_rfl⟩
    | n + 1, Lpos, Lneg =>
      match decodeNegTree Lpos Lneg with
      | none => none
      | some ⟨(w, rpos, rneg), hlen₁⟩ =>
        match decodeNegForest n rpos rneg with
        | none => none
        | some ⟨(ws, rpos', rneg'), hlen₂, hle₂⟩ =>
          some ⟨(w :: ws, rpos', rneg'), by simp [hlen₂], by
            have h1 : rpos.length + rneg.length < Lpos.length + Lneg.length := hlen₁
            have h2 : rpos'.length + rneg'.length ≤ rpos.length + rneg.length := hle₂
            change rpos'.length + rneg'.length ≤ Lpos.length + Lneg.length
            omega⟩
  termination_by n Lpos Lneg => (Lpos.length + Lneg.length, n + 1)
end

theorem decodePosTree_nil_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (Lneg : List NegTree) :
    (decodePosTree [] Lneg).map (fun p ↦ f p.1.2) = none := by rw [decodePosTree.eq_1]; rfl

theorem decodePosTree_cons_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (τ : PosTree) (Lpos' : List PosTree) (Lneg : List NegTree) :
    (decodePosTree (τ :: Lpos') Lneg).map (fun p ↦ f p.1.2) =
      (decodeNegForest (zeroLabelCount τ.1) Lpos' Lneg).map (fun q ↦ f q.1.2) := by
  rw [decodePosTree.eq_2]; cases decodeNegForest (zeroLabelCount τ.1) Lpos' Lneg <;> rfl

theorem decodeNegTree_nil_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (Lpos : List PosTree) :
    (decodeNegTree Lpos []).map (fun p ↦ f p.1.2) = none := by rw [decodeNegTree.eq_1]; rfl

theorem decodeNegTree_cons_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (Lpos : List PosTree) (τ : NegTree) (Lneg' : List NegTree) :
    (decodeNegTree Lpos (τ :: Lneg')).map (fun p ↦ f p.1.2) =
      (decodePosForest (zeroLabelCount τ.1) Lpos Lneg').map (fun q ↦ f q.1.2) := by
  rw [decodeNegTree.eq_2]; cases decodePosForest (zeroLabelCount τ.1) Lpos Lneg' <;> rfl

theorem decodePosForest_zero_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (Lpos : List PosTree) (Lneg : List NegTree) :
    (decodePosForest 0 Lpos Lneg).map (fun p ↦ f p.1.2) = some (f (Lpos, Lneg)) := by
  rw [decodePosForest.eq_1]; rfl

theorem decodePosForest_succ_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (n : ℕ) (Lpos : List PosTree) (Lneg : List NegTree) :
    (decodePosForest (n + 1) Lpos Lneg).map (fun p ↦ f p.1.2) =
      match decodePosTree Lpos Lneg with
      | none => none
      | some q₁ => (decodePosForest n q₁.1.2.1 q₁.1.2.2).map (fun q₂ ↦ f q₂.1.2) := by
  rw [decodePosForest.eq_2]
  cases decodePosTree Lpos Lneg with
  | none => rfl
  | some q₁ =>
    rcases q₁ with ⟨⟨_, rp, rn⟩, _⟩; cases h₂ : decodePosForest n rp rn <;> simp [h₂]

theorem decodeNegForest_zero_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (Lpos : List PosTree) (Lneg : List NegTree) :
    (decodeNegForest 0 Lpos Lneg).map (fun p ↦ f p.1.2) = some (f (Lpos, Lneg)) := by
  rw [decodeNegForest.eq_1]; rfl

theorem decodeNegForest_succ_map {α : Type*} (f : (List PosTree × List NegTree) → α)
    (n : ℕ) (Lpos : List PosTree) (Lneg : List NegTree) :
    (decodeNegForest (n + 1) Lpos Lneg).map (fun p ↦ f p.1.2) =
      match decodeNegTree Lpos Lneg with
      | none => none
      | some q₁ => (decodeNegForest n q₁.1.2.1 q₁.1.2.2).map (fun q₂ ↦ f q₂.1.2) := by
  rw [decodeNegForest.eq_2]
  cases decodeNegTree Lpos Lneg with
  | none => rfl
  | some q₁ =>
    rcases q₁ with ⟨⟨_, rp, rn⟩, _⟩; cases h₂ : decodeNegForest n rp rn <;> simp [h₂]

private theorem attach_map_shift_neg (ws : List (WellLabelledTree (-1)))
    (f : ∀ s, s ∈ ws.map (fun w ↦ shiftTree 1 w.1) → WellLabelledTree (-1))
    (hf : ∀ s h, (f s h).1 = shiftTree (-1) s) :
    (ws.map (fun w ↦ shiftTree 1 w.1)).attach.map (fun p ↦ f p.1 p.2) = ws := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_attach]
  exact Subtype.ext (by
    rw [hf, shiftTree_shiftTree, neg_add_cancel, shiftTree_zero])

private theorem attach_map_shift_pos (us : List (WellLabelledTree 1))
    (f : ∀ s, s ∈ us.map (fun u ↦ shiftTree (-1) u.1) → WellLabelledTree 1)
    (hf : ∀ s h, (f s h).1 = shiftTree 1 s) :
    (us.map (fun u ↦ shiftTree (-1) u.1)).attach.map (fun p ↦ f p.1 p.2) = us := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_attach]
  exact Subtype.ext (by
    rw [hf, shiftTree_shiftTree, add_neg_cancel, shiftTree_zero])

private theorem decode_sound_aux :
    ∀ (N : ℕ) (Lpos : List PosTree) (Lneg : List NegTree),
      Lpos.length + Lneg.length ≤ N →
      (∀ p, decodePosTree Lpos Lneg = some p →
        Lpos = (encodePosTree p.1.1).1 ++ p.1.2.1 ∧
        Lneg = (encodePosTree p.1.1).2 ++ p.1.2.2) ∧
      (∀ p, decodeNegTree Lpos Lneg = some p →
        Lpos = (encodeNegTree p.1.1).1 ++ p.1.2.1 ∧
        Lneg = (encodeNegTree p.1.1).2 ++ p.1.2.2) ∧
      (∀ (n : ℕ) p, decodePosForest n Lpos Lneg = some p →
        Lpos = (encodePosForest p.1.1).1 ++ p.1.2.1 ∧
        Lneg = (encodePosForest p.1.1).2 ++ p.1.2.2) ∧
      (∀ (n : ℕ) p, decodeNegForest n Lpos Lneg = some p →
        Lpos = (encodeNegForest p.1.1).1 ++ p.1.2.1 ∧
        Lneg = (encodeNegForest p.1.1).2 ++ p.1.2.2) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro Lpos Lneg hlenN
    have hpos : ∀ p, decodePosTree Lpos Lneg = some p →
        Lpos = (encodePosTree p.1.1).1 ++ p.1.2.1 ∧
        Lneg = (encodePosTree p.1.1).2 ++ p.1.2.2 := by
      intro p hp
      cases Lpos with
      | nil => simp [decodePosTree.eq_1] at hp
      | cons τ Lpos' =>
        rw [decodePosTree.eq_2] at hp
        cases hsub : decodeNegForest (zeroLabelCount τ.1) Lpos' Lneg with
        | none => simp [hsub] at hp
        | some q =>
          rcases q with ⟨⟨subs, Lpos'', Lneg''⟩, hlen_subs, hle⟩
          rw [hsub] at hp; simp only [Option.some.injEq] at hp; subst hp
          have ihq := (ih (Lpos'.length + Lneg.length)
            (by simp only [List.length_cons] at hlenN; omega) Lpos' Lneg le_rfl).2.2.2
            (zeroLabelCount τ.1) ⟨(subs, Lpos'', Lneg''), hlen_subs, hle⟩ hsub
          have hτ := (isPosExcursion_def τ.1).mp τ.2
          have hp := graftAtLabel_props 0 τ.1 hτ.2.2 (subs.map (fun w ↦ shiftTree 1 w.1))
            (by simpa [zeroLabelCount_def] using hlen_subs)
            (fun s hs ↦ by
              simp only [List.mem_map] at hs
              rcases hs with ⟨w, _, rfl⟩
              simpa using isWellLabelled_shiftTree 1 w.2)
          rw [encodePosTree.eq_1]
          dsimp only
          have hhead : ∀ h, (⟨truncateTree 0 (graftAtLabel 0 τ.1
              (subs.map (fun w ↦ shiftTree 1 w.1))).1, h⟩ : PosTree) = τ :=
            fun _ ↦ Subtype.ext hp.1
          have hsubs : ∀ (pf : ∀ s ∈ collectAtLabel 0 (graftAtLabel 0 τ.1
                (subs.map (fun w ↦ shiftTree 1 w.1))).1,
                IsWellLabelled (-1) (shiftTree (-1) s)),
              ((collectAtLabel 0 (graftAtLabel 0 τ.1
                (subs.map (fun w ↦ shiftTree 1 w.1))).1).attach.map
                fun p ↦ (⟨shiftTree (-1) p.1, pf p.1 p.2⟩ :
                  WellLabelledTree (-1))) = subs := by
            intro pf
            have hcol := hp.2.1
            clear hhead ihq
            revert pf
            rw [hcol]
            intro pf
            exact attach_map_shift_neg subs (fun s hs ↦ ⟨shiftTree (-1) s, pf s hs⟩)
              (fun _ _ ↦ rfl)
          rw [hhead _, hsubs _]
          exact ⟨by rw [List.cons_append, ihq.1], ihq.2⟩
    have hneg : ∀ p, decodeNegTree Lpos Lneg = some p →
        Lpos = (encodeNegTree p.1.1).1 ++ p.1.2.1 ∧
        Lneg = (encodeNegTree p.1.1).2 ++ p.1.2.2 := by
      intro p hp
      cases Lneg with
      | nil => simp [decodeNegTree.eq_1] at hp
      | cons τ Lneg' =>
        rw [decodeNegTree.eq_2] at hp
        cases hsub : decodePosForest (zeroLabelCount τ.1) Lpos Lneg' with
        | none => simp [hsub] at hp
        | some q =>
          rcases q with ⟨⟨subs, Lpos'', Lneg''⟩, hlen_subs, hle⟩
          rw [hsub] at hp; simp only [Option.some.injEq] at hp; subst hp
          have ihq := (ih (Lpos.length + Lneg'.length)
            (by simp only [List.length_cons] at hlenN; omega) Lpos Lneg' le_rfl).2.2.1
            (zeroLabelCount τ.1) ⟨(subs, Lpos'', Lneg''), hlen_subs, hle⟩ hsub
          have hτ := (isNegExcursion_def τ.1).mp τ.2
          have hp := graftAtLabel_props 0 τ.1 hτ.2.2 (subs.map (fun u ↦ shiftTree (-1) u.1))
            (by simpa [zeroLabelCount_def] using hlen_subs)
            (fun s hs ↦ by
              simp only [List.mem_map] at hs
              rcases hs with ⟨u, _, rfl⟩
              simpa using isWellLabelled_shiftTree (-1) u.2)
          rw [encodeNegTree.eq_1]
          dsimp only
          have hhead : ∀ h, (⟨truncateTree 0 (graftAtLabel 0 τ.1
              (subs.map (fun u ↦ shiftTree (-1) u.1))).1, h⟩ : NegTree) = τ :=
            fun _ ↦ Subtype.ext hp.1
          have hsubs : ∀ (pf : ∀ s ∈ collectAtLabel 0 (graftAtLabel 0 τ.1
                (subs.map (fun u ↦ shiftTree (-1) u.1))).1,
                IsWellLabelled 1 (shiftTree 1 s)),
              ((collectAtLabel 0 (graftAtLabel 0 τ.1
                (subs.map (fun u ↦ shiftTree (-1) u.1))).1).attach.map
                fun p ↦ (⟨shiftTree 1 p.1, pf p.1 p.2⟩ : WellLabelledTree 1)) = subs := by
            intro pf
            have hcol := hp.2.1
            clear hhead ihq
            revert pf
            rw [hcol]
            intro pf
            exact attach_map_shift_pos subs (fun s hs ↦ ⟨shiftTree 1 s, pf s hs⟩)
              (fun _ _ ↦ rfl)
          rw [hhead _, hsubs _]
          exact ⟨ihq.1, by rw [List.cons_append, ihq.2]⟩
    refine ⟨hpos, hneg, ?_, ?_⟩
    · intro n
      induction n generalizing Lpos Lneg with
      | zero =>
        intro p hp; rw [decodePosForest.eq_1] at hp
        simp only [Option.some.injEq] at hp; subst hp
        rw [encodePosForest.eq_1]; simp
      | succ n ihn =>
        intro p hp; rw [decodePosForest.eq_2] at hp
        cases h₁ : decodePosTree Lpos Lneg with
        | none => simp [h₁] at hp
        | some q₁ =>
          rcases q₁ with ⟨⟨u, rpos, rneg⟩, hlen₁⟩
          rw [h₁] at hp; dsimp only at hp
          cases h₂ : decodePosForest n rpos rneg with
          | none => simp [h₂] at hp
          | some q₂ =>
            rcases q₂ with ⟨⟨us, rpos', rneg'⟩, hlen₂, hle₂⟩
            rw [h₂] at hp; simp only [Option.some.injEq] at hp; subst hp
            have h1 := hpos _ h₁
            have h2 := (ih (rpos.length + rneg.length)
              (Nat.lt_of_lt_of_le hlen₁ hlenN) rpos rneg le_rfl).2.2.1 n _ h₂
            dsimp only at h1 h2
            rw [encodePosForest.eq_2]; dsimp only
            exact ⟨by rw [h1.1, h2.1, List.append_assoc],
              by rw [h1.2, h2.2, List.append_assoc]⟩
    · intro n
      induction n generalizing Lpos Lneg with
      | zero =>
        intro p hp; rw [decodeNegForest.eq_1] at hp
        simp only [Option.some.injEq] at hp; subst hp
        rw [encodeNegForest.eq_1]; simp
      | succ n ihn =>
        intro p hp; rw [decodeNegForest.eq_2] at hp
        cases h₁ : decodeNegTree Lpos Lneg with
        | none => simp [h₁] at hp
        | some q₁ =>
          rcases q₁ with ⟨⟨w, rpos, rneg⟩, hlen₁⟩
          rw [h₁] at hp; dsimp only at hp
          cases h₂ : decodeNegForest n rpos rneg with
          | none => simp [h₂] at hp
          | some q₂ =>
            rcases q₂ with ⟨⟨ws, rpos', rneg'⟩, hlen₂, hle₂⟩
            rw [h₂] at hp; simp only [Option.some.injEq] at hp; subst hp
            have h1 := hneg _ h₁
            have h2 := (ih (rpos.length + rneg.length)
              (Nat.lt_of_lt_of_le hlen₁ hlenN) rpos rneg le_rfl).2.2.2 n _ h₂
            dsimp only at h1 h2
            rw [encodeNegForest.eq_2]; dsimp only
            exact ⟨by rw [h1.1, h2.1, List.append_assoc],
              by rw [h1.2, h2.2, List.append_assoc]⟩

theorem decodePosForest_sound {n : ℕ} {Lpos : List PosTree} {Lneg : List NegTree} {p}
    (hp : decodePosForest n Lpos Lneg = some p) :
    p.1.1.length = n ∧ Lpos = (encodePosForest p.1.1).1 ++ p.1.2.1 ∧
      Lneg = (encodePosForest p.1.1).2 ++ p.1.2.2 :=
  ⟨p.2.1, (decode_sound_aux (Lpos.length + Lneg.length) Lpos Lneg le_rfl).2.2.1 n p hp⟩

private theorem decode_encode_aux :
    ∀ (N : ℕ),
      (∀ (u : WellLabelledTree 1), u.1.nodeCount ≤ N →
        ∀ (rpos : List PosTree) (rneg : List NegTree),
          (decodePosTree ((encodePosTree u).1 ++ rpos) ((encodePosTree u).2 ++ rneg)).map
            Subtype.val = some (u, rpos, rneg)) ∧
      (∀ (w : WellLabelledTree (-1)), w.1.nodeCount ≤ N →
        ∀ (rpos : List PosTree) (rneg : List NegTree),
          (decodeNegTree ((encodeNegTree w).1 ++ rpos) ((encodeNegTree w).2 ++ rneg)).map
            Subtype.val = some (w, rpos, rneg)) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    constructor
    · intro u huN rpos rneg
      have hu := (isWellLabelled_iff 1 u.1).mp u.2
      rw [encodePosTree.eq_1]
      dsimp only
      rw [List.cons_append, decodePosTree.eq_2]
      let subs : List (WellLabelledTree (-1)) :=
        (collectAtLabel 0 u.1).attach.map fun ⟨s, hs⟩ ↦
          ⟨shiftTree (-1) s, by
            have hsl := mem_collectAtLabel_wellLabelled hu.2 s hs
            simpa using isWellLabelled_shiftTree (-1) hsl⟩
      have ih_neg : ∀ (ws : List (WellLabelledTree (-1))),
          (∀ w ∈ ws, w.1.nodeCount < N) →
          ∀ (rp : List PosTree) (rn : List NegTree),
            (decodeNegForest ws.length ((encodeNegForest ws).1 ++ rp)
              ((encodeNegForest ws).2 ++ rn)).map Subtype.val = some (ws, rp, rn) := by
        intro ws hws rp rn
        induction ws generalizing rp rn with
        | nil => simp [encodeNegForest.eq_1, decodeNegForest.eq_1]
        | cons w ws ihws =>
          rw [List.length_cons, encodeNegForest.eq_2, List.append_assoc, List.append_assoc,
            decodeNegForest.eq_2]
          have hw := (ih w.1.nodeCount (hws w List.mem_cons_self)).2 w le_rfl
            ((encodeNegForest ws).1 ++ rp) ((encodeNegForest ws).2 ++ rn)
          rw [← List.append_assoc, ← List.append_assoc] at hw ⊢
          cases hdec : decodeNegTree ((encodeNegTree w).1 ++ (encodeNegForest ws).1 ++ rp)
              ((encodeNegTree w).2 ++ (encodeNegForest ws).2 ++ rn) with
          | none => rw [hdec] at hw; simp at hw
          | some q₁ =>
            rw [hdec, Option.map_some, Option.some.injEq] at hw
            rcases q₁ with ⟨⟨w', rp', rn'⟩, hlen₁⟩
            dsimp only at hw
            rw [Prod.mk.injEq] at hw
            obtain ⟨rfl, hrest1⟩ := hw
            rw [Prod.mk.injEq] at hrest1
            obtain ⟨rfl, rfl⟩ := hrest1
            have ihrest := ihws (fun x hx ↦ hws x (List.mem_cons_of_mem _ hx)) rp rn
            cases hdec2 : decodeNegForest ws.length ((encodeNegForest ws).1 ++ rp)
                ((encodeNegForest ws).2 ++ rn) with
            | none => rw [hdec2] at ihrest; simp at ihrest
            | some q₂ =>
              rw [hdec2, Option.map_some, Option.some.injEq] at ihrest
              rcases q₂ with ⟨⟨ws', rp'', rn''⟩, hlen₂, hle₂⟩
              dsimp only at ihrest
              rw [Prod.mk.injEq] at ihrest
              obtain ⟨rfl, hrest⟩ := ihrest
              rw [Prod.mk.injEq] at hrest
              obtain ⟨rfl, rfl⟩ := hrest
              simp [hdec2]
      have hsubs_lt : ∀ w ∈ subs, w.1.nodeCount < N := by
        rintro w hw
        simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw
        rcases hw with ⟨s, hs, rfl⟩
        have hlt := nodeCount_mem_collectAtLabel_lt (by rw [hu.1]; decide) hs
        rw [nodeCount_shiftTree]
        exact Nat.lt_of_lt_of_le hlt huN
      have hzero : zeroLabelCount (truncateTree 0 u.1) = subs.length := by
        rw [zeroLabelCount_def, ← collectAtLabel_length]
        dsimp only [subs]; rw [List.length_map, List.length_attach]
      have hdec_subs := ih_neg subs hsubs_lt rpos rneg
      rw [← hzero] at hdec_subs
      cases hdec : decodeNegForest (zeroLabelCount (truncateTree 0 u.1))
          ((encodeNegForest subs).1 ++ rpos) ((encodeNegForest subs).2 ++ rneg) with
      | none => rw [hdec] at hdec_subs; simp at hdec_subs
      | some q =>
        rw [hdec, Option.map_some, Option.some.injEq] at hdec_subs
        rcases q with ⟨⟨subs', rpos', rneg'⟩, hlen_subs, hle⟩
        dsimp only at hdec_subs
        rw [Prod.mk.injEq] at hdec_subs
        obtain ⟨rfl, hrest⟩ := hdec_subs
        rw [Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        have hcol : subs.map (fun w ↦ shiftTree 1 w.1) = collectAtLabel 0 u.1 := by
          dsimp only [subs]; rw [List.map_map]
          refine (List.map_congr_left
            (f := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦ shiftTree 1 (shiftTree (-1) p.1))
            (g := fun p : {s // s ∈ collectAtLabel 0 u.1} ↦ p.1)
            fun p _ ↦ by simp [shiftTree_shiftTree, shiftTree_zero]).trans ?_
          induction (collectAtLabel 0 u.1) <;> simp [*]
        exact Subtype.ext (by dsimp only; rw [hcol, graftAtLabel_roundtrip])
    · intro w hwN rpos rneg
      have hw := (isWellLabelled_iff (-1) w.1).mp w.2
      rw [encodeNegTree.eq_1]
      dsimp only
      rw [List.cons_append, decodeNegTree.eq_2]
      let subs : List (WellLabelledTree 1) :=
        (collectAtLabel 0 w.1).attach.map fun ⟨s, hs⟩ ↦
          ⟨shiftTree 1 s, by
            have hsl := mem_collectAtLabel_wellLabelled hw.2 s hs
            simpa using isWellLabelled_shiftTree 1 hsl⟩
      have ih_pos : ∀ (us : List (WellLabelledTree 1)),
          (∀ u ∈ us, u.1.nodeCount < N) →
          ∀ (rp : List PosTree) (rn : List NegTree),
            (decodePosForest us.length ((encodePosForest us).1 ++ rp)
              ((encodePosForest us).2 ++ rn)).map Subtype.val = some (us, rp, rn) := by
        intro us hus rp rn
        induction us generalizing rp rn with
        | nil => simp [encodePosForest.eq_1, decodePosForest.eq_1]
        | cons u us ihus =>
          rw [List.length_cons, encodePosForest.eq_2, List.append_assoc, List.append_assoc,
            decodePosForest.eq_2]
          have hu := (ih u.1.nodeCount (hus u List.mem_cons_self)).1 u le_rfl
            ((encodePosForest us).1 ++ rp) ((encodePosForest us).2 ++ rn)
          rw [← List.append_assoc, ← List.append_assoc] at hu ⊢
          cases hdec : decodePosTree ((encodePosTree u).1 ++ (encodePosForest us).1 ++ rp)
              ((encodePosTree u).2 ++ (encodePosForest us).2 ++ rn) with
          | none => rw [hdec] at hu; simp at hu
          | some q₁ =>
            rw [hdec, Option.map_some, Option.some.injEq] at hu
            rcases q₁ with ⟨⟨u', rp', rn'⟩, hlen₁⟩
            dsimp only at hu
            rw [Prod.mk.injEq] at hu
            obtain ⟨rfl, hrest1⟩ := hu
            rw [Prod.mk.injEq] at hrest1
            obtain ⟨rfl, rfl⟩ := hrest1
            have ihrest := ihus (fun x hx ↦ hus x (List.mem_cons_of_mem _ hx)) rp rn
            cases hdec2 : decodePosForest us.length ((encodePosForest us).1 ++ rp)
                ((encodePosForest us).2 ++ rn) with
            | none => rw [hdec2] at ihrest; simp at ihrest
            | some q₂ =>
              rw [hdec2, Option.map_some, Option.some.injEq] at ihrest
              rcases q₂ with ⟨⟨us', rp'', rn''⟩, hlen₂, hle₂⟩
              dsimp only at ihrest
              rw [Prod.mk.injEq] at ihrest
              obtain ⟨rfl, hrest⟩ := ihrest
              rw [Prod.mk.injEq] at hrest
              obtain ⟨rfl, rfl⟩ := hrest
              simp [hdec2]
      have hsubs_lt : ∀ u ∈ subs, u.1.nodeCount < N := by
        rintro u hu
        simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hu
        rcases hu with ⟨s, hs, rfl⟩
        have hlt := nodeCount_mem_collectAtLabel_lt (by rw [hw.1]; decide) hs
        rw [nodeCount_shiftTree]
        exact Nat.lt_of_lt_of_le hlt hwN
      have hzero : zeroLabelCount (truncateTree 0 w.1) = subs.length := by
        rw [zeroLabelCount_def, ← collectAtLabel_length]
        dsimp only [subs]; rw [List.length_map, List.length_attach]
      have hdec_subs := ih_pos subs hsubs_lt rpos rneg
      rw [← hzero] at hdec_subs
      cases hdec : decodePosForest (zeroLabelCount (truncateTree 0 w.1))
          ((encodePosForest subs).1 ++ rpos) ((encodePosForest subs).2 ++ rneg) with
      | none => rw [hdec] at hdec_subs; simp at hdec_subs
      | some q =>
        rw [hdec, Option.map_some, Option.some.injEq] at hdec_subs
        rcases q with ⟨⟨subs', rpos', rneg'⟩, hlen_subs, hle⟩
        dsimp only at hdec_subs
        rw [Prod.mk.injEq] at hdec_subs
        obtain ⟨rfl, hrest⟩ := hdec_subs
        rw [Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        have hcol : subs.map (fun u ↦ shiftTree (-1) u.1) = collectAtLabel 0 w.1 := by
          dsimp only [subs]; rw [List.map_map]
          refine (List.map_congr_left
            (f := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦ shiftTree (-1) (shiftTree 1 p.1))
            (g := fun p : {s // s ∈ collectAtLabel 0 w.1} ↦ p.1)
            fun p _ ↦ by simp [shiftTree_shiftTree, shiftTree_zero]).trans ?_
          induction (collectAtLabel 0 w.1) <;> simp [*]
        exact Subtype.ext (by dsimp only; rw [hcol, graftAtLabel_roundtrip])

theorem decodePosForest_encode (us : List (WellLabelledTree 1))
    (rpos : List PosTree) (rneg : List NegTree) :
    (decodePosForest us.length ((encodePosForest us).1 ++ rpos)
      ((encodePosForest us).2 ++ rneg)).map Subtype.val = some (us, rpos, rneg) := by
  induction us generalizing rpos rneg with
  | nil => simp [encodePosForest.eq_1, decodePosForest.eq_1]
  | cons u us ih =>
    rw [List.length_cons, encodePosForest.eq_2, List.append_assoc, List.append_assoc,
      decodePosForest.eq_2]
    have hu := (decode_encode_aux u.1.nodeCount).1 u le_rfl
      ((encodePosForest us).1 ++ rpos) ((encodePosForest us).2 ++ rneg)
    rw [← List.append_assoc, ← List.append_assoc] at hu ⊢
    cases hdec : decodePosTree ((encodePosTree u).1 ++ (encodePosForest us).1 ++ rpos)
        ((encodePosTree u).2 ++ (encodePosForest us).2 ++ rneg) with
    | none => rw [hdec] at hu; simp at hu
    | some q₁ =>
      rw [hdec, Option.map_some, Option.some.injEq] at hu
      rcases q₁ with ⟨⟨u', rp', rn'⟩, hlen₁⟩
      dsimp only at hu
      rw [Prod.mk.injEq] at hu
      obtain ⟨rfl, hrest1⟩ := hu
      rw [Prod.mk.injEq] at hrest1
      obtain ⟨rfl, rfl⟩ := hrest1
      have ihrest := ih rpos rneg
      cases hdec2 : decodePosForest us.length ((encodePosForest us).1 ++ rpos)
          ((encodePosForest us).2 ++ rneg) with
      | none => rw [hdec2] at ihrest; simp at ihrest
      | some q₂ =>
        rw [hdec2, Option.map_some, Option.some.injEq] at ihrest
        rcases q₂ with ⟨⟨us', rp'', rn''⟩, hlen₂, hle₂⟩
        dsimp only at ihrest
        rw [Prod.mk.injEq] at ihrest
        obtain ⟨rfl, hrest⟩ := ihrest
        rw [Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        simp [hdec2]

theorem decodePosForest_eq_some_iff {n : ℕ} {Lpos : List PosTree} {Lneg : List NegTree} :
    (∃ p, decodePosForest n Lpos Lneg = some p ∧ p.1.2.1 = [] ∧ p.1.2.2 = []) ↔
      ∃ us : List (WellLabelledTree 1),
        us.length = n ∧ encodePosForest us = (Lpos, Lneg) := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    have hs := decodePosForest_sound hp
    rw [h1, h2, List.append_nil, List.append_nil] at hs
    exact ⟨p.1.1, hs.1, Prod.ext hs.2.1.symm hs.2.2.symm⟩
  · rintro ⟨us, rfl, henc⟩
    have h := decodePosForest_encode us [] []
    rw [henc, List.append_nil, List.append_nil] at h
    cases hdec : decodePosForest us.length Lpos Lneg with
    | none => rw [hdec] at h; simp at h
    | some q =>
      rw [hdec, Option.map_some, Option.some.injEq] at h
      exact ⟨q, rfl, congrArg (fun x ↦ x.2.1) h, congrArg (fun x ↦ x.2.2) h⟩

private theorem encodePosTree_zeroCount_aux :
    ∀ (N : ℕ),
      (∀ u : WellLabelledTree 1, u.1.nodeCount ≤ N →
        ((encodePosTree u).1.map (fun τ ↦ zeroLabelCount τ.1)).sum =
          (encodePosTree u).2.length ∧
        ((encodePosTree u).2.map (fun τ ↦ zeroLabelCount τ.1)).sum + 1 =
          (encodePosTree u).1.length) ∧
      (∀ w : WellLabelledTree (-1), w.1.nodeCount ≤ N →
        ((encodeNegTree w).1.map (fun τ ↦ zeroLabelCount τ.1)).sum + 1 =
          (encodeNegTree w).2.length ∧
        ((encodeNegTree w).2.map (fun τ ↦ zeroLabelCount τ.1)).sum =
          (encodeNegTree w).1.length) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    constructor
    · intro u huN
      have hu := (isWellLabelled_iff 1 u.1).mp u.2
      rw [encodePosTree.eq_1]; dsimp only
      have ih_neg : ∀ (ws : List (WellLabelledTree (-1))),
          (∀ w ∈ ws, w.1.nodeCount < N) →
          ((encodeNegForest ws).1.map (fun τ ↦ zeroLabelCount τ.1)).sum + ws.length =
            (encodeNegForest ws).2.length ∧
          ((encodeNegForest ws).2.map (fun τ ↦ zeroLabelCount τ.1)).sum =
            (encodeNegForest ws).1.length := by
        intro ws hws
        induction ws with
        | nil => simp [encodeNegForest.eq_1]
        | cons w ws ihws =>
          have hw := (ih w.1.nodeCount (hws w List.mem_cons_self)).2 w le_rfl
          have hrest := ihws (fun x hx ↦ hws x (List.mem_cons_of_mem _ hx))
          rw [encodeNegForest.eq_2, List.length_cons]
          simp only [List.map_append, List.sum_append, List.length_append]
          omega
      let subs : List (WellLabelledTree (-1)) :=
        (collectAtLabel 0 u.1).attach.map fun x ↦
          ⟨shiftTree (-1) x.1, by
            simpa using isWellLabelled_shiftTree (-1)
              (mem_collectAtLabel_wellLabelled hu.2 x.1 x.2)⟩
      have hsub := ih_neg subs fun w hw ↦ by
        simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hw
        rcases hw with ⟨s, hs, rfl⟩
        rw [nodeCount_shiftTree]
        exact Nat.lt_of_lt_of_le (nodeCount_mem_collectAtLabel_lt (by rw [hu.1]; decide) hs) huN
      have hzero : zeroLabelCount (truncateTree 0 u.1) = subs.length := by
        rw [zeroLabelCount_def, ← collectAtLabel_length]; simp [subs]
      have heq_map : ((collectAtLabel 0 u.1).attach.map fun ⟨s, hs⟩ ↦
          (⟨shiftTree (-1) s, by
            simpa using isWellLabelled_shiftTree (-1)
              (mem_collectAtLabel_wellLabelled hu.2 s hs)⟩ : WellLabelledTree (-1))) = subs :=
        List.map_congr_left fun _ _ ↦ Subtype.ext rfl
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [heq_map]; omega
    · intro w hwN
      have hw := (isWellLabelled_iff (-1) w.1).mp w.2
      rw [encodeNegTree.eq_1]; dsimp only
      have ih_pos : ∀ (us : List (WellLabelledTree 1)),
          (∀ u ∈ us, u.1.nodeCount < N) →
          ((encodePosForest us).1.map (fun τ ↦ zeroLabelCount τ.1)).sum =
            (encodePosForest us).2.length ∧
          ((encodePosForest us).2.map (fun τ ↦ zeroLabelCount τ.1)).sum + us.length =
            (encodePosForest us).1.length := by
        intro us hus
        induction us with
        | nil => simp [encodePosForest.eq_1]
        | cons u us ihus =>
          have hu := (ih u.1.nodeCount (hus u List.mem_cons_self)).1 u le_rfl
          have hrest := ihus (fun x hx ↦ hus x (List.mem_cons_of_mem _ hx))
          rw [encodePosForest.eq_2, List.length_cons]
          simp only [List.map_append, List.sum_append, List.length_append]; omega
      let subs : List (WellLabelledTree 1) :=
        (collectAtLabel 0 w.1).attach.map fun x ↦
          ⟨shiftTree 1 x.1, by
            simpa using isWellLabelled_shiftTree 1
              (mem_collectAtLabel_wellLabelled hw.2 x.1 x.2)⟩
      have hsub := ih_pos subs fun u hu ↦ by
        simp only [subs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hu
        rcases hu with ⟨s, hs, rfl⟩
        rw [nodeCount_shiftTree]
        exact Nat.lt_of_lt_of_le (nodeCount_mem_collectAtLabel_lt (by rw [hw.1]; decide) hs) hwN
      have hzero : zeroLabelCount (truncateTree 0 w.1) = subs.length := by
        rw [zeroLabelCount_def, ← collectAtLabel_length]; simp [subs]
      have heq_map : ((collectAtLabel 0 w.1).attach.map fun ⟨s, hs⟩ ↦
          (⟨shiftTree 1 s, by
            simpa using isWellLabelled_shiftTree 1
              (mem_collectAtLabel_wellLabelled hw.2 s hs)⟩ : WellLabelledTree 1)) = subs :=
        List.map_congr_left fun _ _ ↦ Subtype.ext rfl
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [heq_map]; omega

theorem encodePosForest_zeroCount (us : List (WellLabelledTree 1)) :
    ((encodePosForest us).1.map (fun τ ↦ zeroLabelCount τ.1)).sum =
      (encodePosForest us).2.length ∧
    ((encodePosForest us).2.map (fun τ ↦ zeroLabelCount τ.1)).sum + us.length =
      (encodePosForest us).1.length := by
  induction us with
  | nil => simp [encodePosForest.eq_1]
  | cons u us ih =>
    have hu := (encodePosTree_zeroCount_aux u.1.nodeCount).1 u le_rfl
    rw [encodePosForest.eq_2, List.length_cons]
    simp only [List.map_append, List.sum_append, List.length_append]
    omega

end Papers.arxiv_2611_12525
