module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Skums, "Phylogenetic Inference under the
   Balanced Minimum Evolution Criterion via Semidefinite Programming", arXiv:2604.12164 (v1),
   https://arxiv.org/abs/2604.12164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12164.TreeMatrix
public import Papers.arxiv_2604_12164.UnrootedBME

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauplin Cherry Agglomeration and Dissimilarity Matrix Reduction

This module formalizes the Pauplin cherry agglomeration step in Section 2.3 ("Rounding the
relaxation") of Skums (2026, `arXiv:2604.12164v1`, `main.tex:391-393`):

1. **Canonical taxon contraction and matrix update**:
   - Order-preserving reindexing `restOrderEmb` of the remaining `m` taxa after removing a cherry
     `(a, b) : Fin (m + 2)` (`sum_fin_eq_add_add_sum_restOrderEmb`).
   - Dissimilarity matrix update `agglomerateMatrix D a b hab diagVal` replacing rows and columns
     `a, b` with their arithmetic average for the merged parent `p_{ab}`.
2. **Rooted cherry contraction on `BinaryTreeShape`**:
   - Contraction `contractCherry a b p t` preserving duplicate-freeness
     (`nodup_leafLabels_contractCherry`) and reducing leaf depths and distances by `1` toward the
     merged parent (`leafDist_contractCherry_parent_left`).
   - Exact rooted BME objective identity `bmeObjRooted_contractCherry` (with zero-diagonal and
     exact-match corollaries) and a 3-to-2 `PhylogeneticTree` witness.
3. **Unrooted cherry contraction on `IsFullBinaryTree`**:
   - Induced subgraph contraction `contractCherryGraph T a b` proving preservation of tree
     structure (`isTree_contractCherryGraph`), full-binary degrees
     (`isFullBinaryTree_contractCherryGraph`), and distances (`dist_contractCherryGraph`).
   - Exact unrooted BME objective identity `bmeObjUnrooted_contractCherryGraph` and a 4-to-3
     `SimpleGraph.quartetTree` witness.

## Main declarations

- `Papers.arxiv_2604_12164.restFinset`, `Papers.arxiv_2604_12164.restOrderEmb`,
  `Papers.arxiv_2604_12164.agglomerateMatrix`.
- `Papers.arxiv_2604_12164.contractCherry`,
  `Papers.arxiv_2604_12164.nodup_leafLabels_contractCherry`,
  `Papers.arxiv_2604_12164.bmeObjRooted_contractCherry`,
  `Papers.arxiv_2604_12164.agglomerate_three_to_two_witness`.
- `Papers.arxiv_2604_12164.contractCherryGraph`,
  `Papers.arxiv_2604_12164.isTree_contractCherryGraph`,
  `Papers.arxiv_2604_12164.isFullBinaryTree_contractCherryGraph`,
  `Papers.arxiv_2604_12164.bmeObjUnrooted_contractCherryGraph`,
  `Papers.arxiv_2604_12164.agglomerate_quartet_witness`.

## Source correspondence

- `main.tex` (`arXiv:2604.12164v1`):
  - Section 2.3 (L391–393): `restOrderEmb`, `agglomerateMatrix`, `contractCherry`,
    `bmeObjRooted_contractCherry`, `contractCherryGraph`, `isFullBinaryTree_contractCherryGraph`,
    `bmeObjUnrooted_contractCherryGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_12164

open scoped Matrix

/-! ### 1. Taxon Contraction Indexing and Dissimilarity Matrix Update -/

section MatrixUpdate

/-- Remaining indices after removing `a` and `b` from `Fin (m + 2)`. -/
@[expose] def restFinset {m : ℕ} (a b : Fin (m + 2)) : Finset (Fin (m + 2)) :=
  (Finset.univ.erase a).erase b

lemma card_restFinset {m : ℕ} {a b : Fin (m + 2)} (hab : a ≠ b) :
    (restFinset a b).card = m := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [restFinset, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_fin]
  omega

/-- Canonical order-preserving embedding `Fin m ↪o Fin (m + 2)` onto the remaining taxa after
removing distinct `a, b : Fin (m + 2)`. -/
@[expose] noncomputable def restOrderEmb {m : ℕ} (a b : Fin (m + 2)) (hab : a ≠ b) :
    Fin m ↪o Fin (m + 2) :=
  (restFinset a b).orderEmbOfFin (card_restFinset hab)

lemma restOrderEmb_mem {m : ℕ} {a b : Fin (m + 2)} (hab : a ≠ b) (k : Fin m) :
    restOrderEmb a b hab k ∈ restFinset a b :=
  Finset.orderEmbOfFin_mem (restFinset a b) (card_restFinset hab) k

theorem restOrderEmb_ne_left {m : ℕ} {a b : Fin (m + 2)} (hab : a ≠ b) (k : Fin m) :
    restOrderEmb a b hab k ≠ a := by
  have h := restOrderEmb_mem hab k
  simp only [restFinset, Finset.mem_erase] at h
  exact h.2.1

theorem restOrderEmb_ne_right {m : ℕ} {a b : Fin (m + 2)} (hab : a ≠ b) (k : Fin m) :
    restOrderEmb a b hab k ≠ b := by
  have h := restOrderEmb_mem hab k
  simp only [restFinset, Finset.mem_erase] at h
  exact h.1

theorem restOrderEmb_injective {m : ℕ} {a b : Fin (m + 2)} (hab : a ≠ b) :
    Function.Injective (restOrderEmb a b hab) :=
  (restOrderEmb a b hab).injective

/-- Splitting a finite sum over `Fin (m + 2)` into indices `a`, `b`, and the remaining `m` taxa
indexed by `restOrderEmb a b hab`. -/
theorem sum_fin_eq_add_add_sum_restOrderEmb {M : Type*} [AddCommMonoid M] {m : ℕ}
    {a b : Fin (m + 2)} (hab : a ≠ b) (f : Fin (m + 2) → M) :
    ∑ i : Fin (m + 2), f i = f a + f b + ∑ k : Fin m, f (restOrderEmb a b hab k) := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ a), ← Finset.add_sum_erase _ f hb, ← add_assoc]
  congr 1
  change ∑ i ∈ restFinset a b, f i = ∑ k : Fin m, f (restOrderEmb a b hab k)
  have hrange : Set.range (restOrderEmb a b hab) = (restFinset a b : Set (Fin (m + 2))) :=
    Finset.range_orderEmbOfFin (restFinset a b) (card_restFinset hab)
  refine (Finset.sum_bij (fun k _ ↦ restOrderEmb a b hab k)
    (fun k _ ↦ restOrderEmb_mem hab k) (fun _ _ _ _ h ↦ (restOrderEmb_injective hab) h)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)).symm
  have hy' : y ∈ Set.range (restOrderEmb a b hab) := hrange ▸ Finset.mem_coe.mpr hy
  obtain ⟨k, hk⟩ := hy'
  exact ⟨k, Finset.mem_univ k, hk⟩

/-- Pauplin dissimilarity matrix update (`main.tex:391-393`): index `0` represents the merged parent
`p_{ab}` with self-entry `diagVal`, row/column entries given by the averages of rows/columns `a`
and `b`, and remaining entries `(k.succ, l.succ)` inherited from `(rest k, rest l)`. -/
@[expose] noncomputable def agglomerateMatrix {m : ℕ} (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (a b : Fin (m + 2)) (hab : a ≠ b) (diagVal : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases diagVal (fun k ↦ (D a (restOrderEmb a b hab k) +
        D b (restOrderEmb a b hab k)) / 2) c)
      (fun k ↦ Fin.cases
        ((D (restOrderEmb a b hab k) a + D (restOrderEmb a b hab k) b) / 2)
        (fun l ↦ D (restOrderEmb a b hab k) (restOrderEmb a b hab l)) c)
      r

@[simp]
lemma agglomerateMatrix_zero_zero {m : ℕ} (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (a b : Fin (m + 2)) (hab : a ≠ b) (diagVal : ℝ) :
    agglomerateMatrix D a b hab diagVal 0 0 = diagVal := by
  simp [agglomerateMatrix]

@[simp]
lemma agglomerateMatrix_zero_succ {m : ℕ} (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (a b : Fin (m + 2)) (hab : a ≠ b) (diagVal : ℝ) (k : Fin m) :
    agglomerateMatrix D a b hab diagVal 0 k.succ =
      (D a (restOrderEmb a b hab k) + D b (restOrderEmb a b hab k)) / 2 := by
  simp [agglomerateMatrix]

@[simp]
lemma agglomerateMatrix_succ_zero {m : ℕ} (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (a b : Fin (m + 2)) (hab : a ≠ b) (diagVal : ℝ) (k : Fin m) :
    agglomerateMatrix D a b hab diagVal k.succ 0 =
      (D (restOrderEmb a b hab k) a + D (restOrderEmb a b hab k) b) / 2 := by
  simp [agglomerateMatrix]

@[simp]
lemma agglomerateMatrix_succ_succ {m : ℕ} (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (a b : Fin (m + 2)) (hab : a ≠ b) (diagVal : ℝ) (k l : Fin m) :
    agglomerateMatrix D a b hab diagVal k.succ l.succ =
      D (restOrderEmb a b hab k) (restOrderEmb a b hab l) := by
  simp [agglomerateMatrix]

theorem agglomerateMatrix_isSymm {m : ℕ} {D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hD : D.IsSymm) (a b : Fin (m + 2)) (hab : a ≠ b) (diagVal : ℝ) :
    (agglomerateMatrix D a b hab diagVal).IsSymm := by
  ext r c
  rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) r <;> refine Fin.cases ?_ (fun l ↦ ?_) c
  · simp
  · simp [hD.apply (restOrderEmb a b hab l) a, hD.apply (restOrderEmb a b hab l) b]
  · simp [hD.apply a (restOrderEmb a b hab k), hD.apply b (restOrderEmb a b hab k)]
  · simp [hD.apply (restOrderEmb a b hab l) (restOrderEmb a b hab k)]

private lemma sum_agglomerate_dyadic_eq {m : ℕ} (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (a b : Fin (m + 2)) (hab : a ≠ b) (diagVal : ℝ)
    (d₀ : Fin (m + 2) → Fin (m + 2) → ℕ) (d₁ : Fin (m + 1) → Fin (m + 1) → ℕ)
    (haa : d₀ a a = 0) (hbb : d₀ b b = 0) (hab2 : d₀ a b = 2) (hba2 : d₀ b a = 2)
    (h00 : d₁ 0 0 = 0)
    (hrow : ∀ k : Fin m, d₀ a (restOrderEmb a b hab k) = d₁ 0 k.succ + 1 ∧
      d₀ b (restOrderEmb a b hab k) = d₁ 0 k.succ + 1)
    (hcol : ∀ k : Fin m, d₀ (restOrderEmb a b hab k) a = d₁ k.succ 0 + 1 ∧
      d₀ (restOrderEmb a b hab k) b = d₁ k.succ 0 + 1)
    (hrest : ∀ k l : Fin m,
      d₀ (restOrderEmb a b hab k) (restOrderEmb a b hab l) = d₁ k.succ l.succ) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), D i j * (2 : ℝ) ^ (-(d₀ i j : ℤ))) =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        agglomerateMatrix D a b hab diagVal i j * (2 : ℝ) ^ (-(d₁ i j : ℤ))) -
      diagVal + D a a + D b b + (D a b + D b a) / 4 := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hL : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), D i j * (2 : ℝ) ^ (-(d₀ i j : ℤ))) =
      D a a + D b b + (D a b + D b a) / 4 +
      (∑ k : Fin m, (D a (restOrderEmb a b hab k) + D b (restOrderEmb a b hab k)) / 2 *
        (2 : ℝ) ^ (-(d₁ 0 k.succ : ℤ))) +
      (∑ k : Fin m, (D (restOrderEmb a b hab k) a + D (restOrderEmb a b hab k) b) / 2 *
        (2 : ℝ) ^ (-(d₁ k.succ 0 : ℤ))) +
      ∑ k : Fin m, ∑ l : Fin m,
        D (restOrderEmb a b hab k) (restOrderEmb a b hab l) *
          (2 : ℝ) ^ (-(d₁ k.succ l.succ : ℤ)) := by
    rw [sum_fin_eq_add_add_sum_restOrderEmb hab]
    simp_rw [sum_fin_eq_add_add_sum_restOrderEmb hab]
    have haa_term : D a a * (2 : ℝ) ^ (-(d₀ a a : ℤ)) = D a a := by simp [haa]
    have hbb_term : D b b * (2 : ℝ) ^ (-(d₀ b b : ℤ)) = D b b := by simp [hbb]
    have hab_term : D a b * (2 : ℝ) ^ (-(d₀ a b : ℤ)) = D a b / 4 := by
      rw [hab2]; norm_num; ring
    have hba_term : D b a * (2 : ℝ) ^ (-(d₀ b a : ℤ)) = D b a / 4 := by
      rw [hba2]; norm_num; ring
    have hrow_sum : (∑ k : Fin m, D a (restOrderEmb a b hab k) *
          (2 : ℝ) ^ (-(d₀ a (restOrderEmb a b hab k) : ℤ))) +
        (∑ k : Fin m, D b (restOrderEmb a b hab k) *
          (2 : ℝ) ^ (-(d₀ b (restOrderEmb a b hab k) : ℤ))) =
        ∑ k : Fin m, (D a (restOrderEmb a b hab k) + D b (restOrderEmb a b hab k)) / 2 *
          (2 : ℝ) ^ (-(d₁ 0 k.succ : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hrow k).1, (hrow k).2, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h2ne]
      norm_num
      ring
    have hcol_sum : (∑ k : Fin m, D (restOrderEmb a b hab k) a *
          (2 : ℝ) ^ (-(d₀ (restOrderEmb a b hab k) a : ℤ))) +
        (∑ k : Fin m, D (restOrderEmb a b hab k) b *
          (2 : ℝ) ^ (-(d₀ (restOrderEmb a b hab k) b : ℤ))) =
        ∑ k : Fin m, (D (restOrderEmb a b hab k) a + D (restOrderEmb a b hab k) b) / 2 *
          (2 : ℝ) ^ (-(d₁ k.succ 0 : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hcol k).1, (hcol k).2, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h2ne]
      norm_num
      ring
    have hrest_sum : (∑ k : Fin m, ∑ l : Fin m,
          D (restOrderEmb a b hab k) (restOrderEmb a b hab l) *
            (2 : ℝ) ^ (-(d₀ (restOrderEmb a b hab k) (restOrderEmb a b hab l) : ℤ))) =
        ∑ k : Fin m, ∑ l : Fin m,
          D (restOrderEmb a b hab k) (restOrderEmb a b hab l) *
            (2 : ℝ) ^ (-(d₁ k.succ l.succ : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hrest k l]
    simp_rw [Finset.sum_add_distrib]
    rw [haa_term, hbb_term, hab_term, hba_term]
    linarith [hrow_sum, hcol_sum, hrest_sum]
  have hR : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        agglomerateMatrix D a b hab diagVal i j * (2 : ℝ) ^ (-(d₁ i j : ℤ))) =
      diagVal +
      (∑ k : Fin m, (D a (restOrderEmb a b hab k) + D b (restOrderEmb a b hab k)) / 2 *
        (2 : ℝ) ^ (-(d₁ 0 k.succ : ℤ))) +
      (∑ k : Fin m, (D (restOrderEmb a b hab k) a + D (restOrderEmb a b hab k) b) / 2 *
        (2 : ℝ) ^ (-(d₁ k.succ 0 : ℤ))) +
      ∑ k : Fin m, ∑ l : Fin m,
        D (restOrderEmb a b hab k) (restOrderEmb a b hab l) *
          (2 : ℝ) ^ (-(d₁ k.succ l.succ : ℤ)) := by
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ, agglomerateMatrix_zero_zero, agglomerateMatrix_zero_succ,
      agglomerateMatrix_succ_zero, agglomerateMatrix_succ_succ, h00, Nat.cast_zero, neg_zero,
      zpow_zero, mul_one, Finset.sum_add_distrib]
    ring
  linarith

end MatrixUpdate

/-! ### 2. Rooted Cherry Contraction and Exact BME Update -/

section RootedAgglomeration

/-- Contract a cherry `{a, b}` in a rooted `BinaryTreeShape α` into a single leaf `.leaf p`. -/
@[expose] def contractCherry {α : Type*} [DecidableEq α] (a b p : α) :
    BinaryTreeShape α → BinaryTreeShape α
  | .leaf c => .leaf c
  | .branch (.leaf x) (.leaf y) =>
      if ({x, y} : Finset α) = ({a, b} : Finset α) then .leaf p else .branch (.leaf x) (.leaf y)
  | .branch l r => .branch (contractCherry a b p l) (contractCherry a b p r)

private lemma contractCherry_branch_of_not_leaves {α : Type*} [DecidableEq α] (a b p : α)
    {l r : BinaryTreeShape α} (h : ¬ ∃ x y, l = .leaf x ∧ r = .leaf y) :
    contractCherry a b p (.branch l r) =
      .branch (contractCherry a b p l) (contractCherry a b p r) := by
  cases l with
  | leaf x =>
    cases r with
    | leaf y => exact absurd ⟨x, y, rfl, rfl⟩ h
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- If `{a, b}` is not a cherry of `t`, `contractCherry a b p t` leaves `t` unchanged. -/
theorem contractCherry_eq_self_of_not_mem {α : Type*} [DecidableEq α] {a b p : α}
    {t : BinaryTreeShape α} (hnc : ({a, b} : Finset α) ∉ t.cherries) :
    contractCherry a b p t = t := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hnc
      simp [contractCherry, Ne.symm hnc]
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union, not_or] at hnc
      rw [contractCherry_branch_of_not_leaves a b p hch, ihl hnc.1, ihr hnc.2]

private lemma pair_eq_pair_cases {α : Type*} [DecidableEq α] {x y a b : α}
    (hab : a ≠ b) (h : ({x, y} : Finset α) = {a, b}) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have ha_mem : a ∈ ({x, y} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({x, y} : Finset α) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

private lemma cherry_left_branch_facts {α : Type*} [DecidableEq α] {l r : BinaryTreeShape α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) {a b : α}
    (hcl : ({a, b} : Finset α) ∈ l.cherries) :
    a ∈ l.leafLabels ∧ b ∈ l.leafLabels ∧ ({a, b} : Finset α) ∉ r.cherries := by
  rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
  have hmem := BinaryTreeShape.subset_leafLabels_of_mem_cherries hcl
  have hal : a ∈ l.leafLabels := List.mem_toFinset.mp (hmem (Finset.mem_insert_self a {b}))
  have hbl : b ∈ l.leafLabels :=
    List.mem_toFinset.mp (hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  refine ⟨hal, hbl, fun hcr' ↦ ?_⟩
  have har := List.mem_toFinset.mp
    (BinaryTreeShape.subset_leafLabels_of_mem_cherries hcr' (Finset.mem_insert_self a {b}))
  exact hd.2.2 a hal a har rfl

private lemma cherry_right_branch_facts {α : Type*} [DecidableEq α] {l r : BinaryTreeShape α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) {a b : α}
    (hcr : ({a, b} : Finset α) ∈ r.cherries) :
    a ∈ r.leafLabels ∧ b ∈ r.leafLabels ∧ ({a, b} : Finset α) ∉ l.cherries := by
  rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
  have hmem := BinaryTreeShape.subset_leafLabels_of_mem_cherries hcr
  have har : a ∈ r.leafLabels := List.mem_toFinset.mp (hmem (Finset.mem_insert_self a {b}))
  have hbr : b ∈ r.leafLabels :=
    List.mem_toFinset.mp (hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  refine ⟨har, hbr, fun hcl' ↦ ?_⟩
  have hal := List.mem_toFinset.mp
    (BinaryTreeShape.subset_leafLabels_of_mem_cherries hcl' (Finset.mem_insert_self a {b}))
  exact hd.2.2 a hal a har rfl

/-- Membership characterization for leaf labels of `contractCherry a b p t`. -/
theorem mem_leafLabels_contractCherry_iff {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b p : α} (hab : a ≠ b)
    (hc : ({a, b} : Finset α) ∈ t.cherries) {z : α} :
    z ∈ (contractCherry a b p t).leafLabels ↔ z = p ∨ (z ∈ t.leafLabels ∧ z ≠ a ∧ z ≠ b) := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hc
      rcases pair_eq_pair_cases hab hc.symm with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
      · subst hxa; subst hyb
        simp only [contractCherry, ↓reduceIte, BinaryTreeShape.leafLabels_leaf,
          BinaryTreeShape.leafLabels_branch, List.singleton_append, List.mem_cons]
        tauto
      · subst hxb; subst hya
        simp only [contractCherry, Finset.pair_comm, ↓reduceIte,
          BinaryTreeShape.leafLabels_leaf, BinaryTreeShape.leafLabels_branch,
          List.singleton_append, List.mem_cons]
        tauto
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rw [contractCherry_branch_of_not_leaves a b p hch, BinaryTreeShape.leafLabels_branch,
        BinaryTreeShape.leafLabels_branch, List.mem_append, List.mem_append]
      rcases hc with hcl | hcr
      · obtain ⟨hal, hbl, hnc_r⟩ := cherry_left_branch_facts hd hcl
        rw [contractCherry_eq_self_of_not_mem hnc_r, ihl hd'.1 hcl]
        constructor
        · rintro ((rfl | ⟨hzl, hza, hzb⟩) | hzr)
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inl hzl, hza, hzb⟩
          · exact Or.inr ⟨Or.inr hzr,
              fun h ↦ hd'.2.2 a hal z hzr h.symm,
              fun h ↦ hd'.2.2 b hbl z hzr h.symm⟩
        · rintro (rfl | ⟨hzl | hzr, hza, hzb⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨hzl, hza, hzb⟩)
          · exact Or.inr hzr
      · obtain ⟨har, hbr, hnc_l⟩ := cherry_right_branch_facts hd hcr
        rw [contractCherry_eq_self_of_not_mem hnc_l, ihr hd'.2.1 hcr]
        constructor
        · rintro (hzl | (rfl | ⟨hzr, hza, hzb⟩))
          · exact Or.inr ⟨Or.inl hzl,
              fun h ↦ hd'.2.2 z hzl a har h,
              fun h ↦ hd'.2.2 z hzl b hbr h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inr hzr, hza, hzb⟩
        · rintro (rfl | ⟨hzl | hzr, hza, hzb⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hzl
          · exact Or.inr (Or.inr ⟨hzr, hza, hzb⟩)

/-- `contractCherry a b p t` retains duplicate-free leaf labels whenever `p` does not collide with
any leaf of `t` outside `{a, b}`. -/
theorem nodup_leafLabels_contractCherry {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b p : α} (hab : a ≠ b) (hc : ({a, b} : Finset α) ∈ t.cherries)
    (hp : p ∈ t.leafLabels → p = a ∨ p = b) :
    (contractCherry a b p t).leafLabels.Nodup := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hc
      simp [contractCherry, hc.symm]
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rw [contractCherry_branch_of_not_leaves a b p hch, BinaryTreeShape.leafLabels_branch,
        List.nodup_append]
      rcases hc with hcl | hcr
      · obtain ⟨hal, hbl, hnc_r⟩ := cherry_left_branch_facts hd hcl
        rw [contractCherry_eq_self_of_not_mem hnc_r]
        have hp_l : p ∈ l.leafLabels → p = a ∨ p = b := fun hpl ↦
          hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hpl)
        refine ⟨ihl hd'.1 hcl hp_l, hd'.2.1, fun z hzl z' hzr heq ↦ ?_⟩
        subst heq
        rw [mem_leafLabels_contractCherry_iff hd'.1 hab hcl] at hzl
        rcases hzl with rfl | ⟨hzl', _, _⟩
        · rcases hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hzr) with
            hpa | hpb
          · exact hd'.2.2 a hal z hzr hpa.symm
          · exact hd'.2.2 b hbl z hzr hpb.symm
        · exact hd'.2.2 z hzl' z hzr rfl
      · obtain ⟨har, hbr, hnc_l⟩ := cherry_right_branch_facts hd hcr
        rw [contractCherry_eq_self_of_not_mem hnc_l]
        have hp_r : p ∈ r.leafLabels → p = a ∨ p = b := fun hpr ↦
          hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hpr)
        refine ⟨hd'.1, ihr hd'.2.1 hcr hp_r, fun z hzl z' hzr heq ↦ ?_⟩
        subst heq
        rw [mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr] at hzr
        rcases hzr with rfl | ⟨hzr', _, _⟩
        · rcases hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hzl) with
            hpa | hpb
          · exact hd'.2.2 z hzl a har hpa
          · exact hd'.2.2 z hzl b hbr hpb
        · exact hd'.2.2 z hzl z hzr' rfl

private lemma leafDepth_contractCherry {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b p : α} (hab : a ≠ b) (hc : ({a, b} : Finset α) ∈ t.cherries)
    (hp : p ∈ t.leafLabels → p = a ∨ p = b) :
    t.leafDepth a = (contractCherry a b p t).leafDepth p + 1 ∧
      t.leafDepth b = (contractCherry a b p t).leafDepth p + 1 ∧
      ∀ x ∈ t.leafLabels, x ≠ a → x ≠ b → (contractCherry a b p t).leafDepth x = t.leafDepth x := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    have hd' := hd
    have hd_c := nodup_leafLabels_contractCherry hd hab hc hp
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hc
      have hcon : contractCherry a b p (.branch (.leaf x) (.leaf y)) = .leaf p := by
        simp [contractCherry, hc.symm]
      rw [hcon, BinaryTreeShape.leafDepth_leaf]
      rcases pair_eq_pair_cases hab hc.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, ?_, fun z hz hza hzb ↦ ?_⟩
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_left (by simp)]; simp
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd (by simp)]; simp
        · simp at hz; tauto
      · refine ⟨?_, ?_, fun z hz hza hzb ↦ ?_⟩
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd (by simp)]; simp
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_left (by simp)]; simp
        · simp at hz; tauto
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rw [contractCherry_branch_of_not_leaves a b p hch] at hd_c ⊢
      rcases hc with hcl | hcr
      · obtain ⟨hal, hbl, hnc_r⟩ := cherry_left_branch_facts hd hcl
        rw [contractCherry_eq_self_of_not_mem hnc_r] at hd_c ⊢
        have hp_l : p ∈ l.leafLabels → p = a ∨ p = b := fun hpl ↦
          hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hpl)
        obtain ⟨ih_a, ih_b, ih_x⟩ := ihl hd'.1 hcl hp_l
        have hp_mem : p ∈ (contractCherry a b p l).leafLabels :=
          (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inl rfl)
        refine ⟨?_, ?_, fun x hx hxa hxb ↦ ?_⟩
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_left hal,
            BinaryTreeShape.leafDepth_branch_of_mem_left hp_mem, ih_a]
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_left hbl,
            BinaryTreeShape.leafDepth_branch_of_mem_left hp_mem, ih_b]
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
          rcases hx with hxl | hxr
          · have hxl' : x ∈ (contractCherry a b p l).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inr ⟨hxl, hxa, hxb⟩)
            rw [BinaryTreeShape.leafDepth_branch_of_mem_left hxl,
              BinaryTreeShape.leafDepth_branch_of_mem_left hxl', ih_x x hxl hxa hxb]
          · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd hxr,
              BinaryTreeShape.leafDepth_branch_of_mem_right hd_c hxr]
      · obtain ⟨har, hbr, hnc_l⟩ := cherry_right_branch_facts hd hcr
        rw [contractCherry_eq_self_of_not_mem hnc_l] at hd_c ⊢
        have hp_r : p ∈ r.leafLabels → p = a ∨ p = b := fun hpr ↦
          hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hpr)
        obtain ⟨ih_a, ih_b, ih_x⟩ := ihr hd'.2.1 hcr hp_r
        have hp_mem : p ∈ (contractCherry a b p r).leafLabels :=
          (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inl rfl)
        refine ⟨?_, ?_, fun x hx hxa hxb ↦ ?_⟩
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd har,
            BinaryTreeShape.leafDepth_branch_of_mem_right hd_c hp_mem, ih_a]
        · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd hbr,
            BinaryTreeShape.leafDepth_branch_of_mem_right hd_c hp_mem, ih_b]
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
          rcases hx with hxl | hxr
          · rw [BinaryTreeShape.leafDepth_branch_of_mem_left hxl,
              BinaryTreeShape.leafDepth_branch_of_mem_left hxl]
          · have hxr' : x ∈ (contractCherry a b p r).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inr ⟨hxr, hxa, hxb⟩)
            rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd hxr,
              BinaryTreeShape.leafDepth_branch_of_mem_right hd_c hxr', ih_x x hxr hxa hxb]

private lemma leafDist_contractCherry {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b p : α} (hab : a ≠ b) (hc : ({a, b} : Finset α) ∈ t.cherries)
    (hp : p ∈ t.leafLabels → p = a ∨ p = b) :
    t.leafDist a b = 2 ∧
      (∀ x ∈ t.leafLabels, x ≠ a → x ≠ b →
        t.leafDist a x = (contractCherry a b p t).leafDist p x + 1 ∧
        t.leafDist b x = (contractCherry a b p t).leafDist p x + 1) ∧
      (∀ x ∈ t.leafLabels, ∀ y ∈ t.leafLabels, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
        (contractCherry a b p t).leafDist x y = t.leafDist x y) := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    have hd' := hd
    have hd_c := nodup_leafLabels_contractCherry hd hab hc hp
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hc
      have hcon : contractCherry a b p (.branch (.leaf x) (.leaf y)) = .leaf p := by
        simp [contractCherry, hc.symm]
      rcases pair_eq_pair_cases hab hc.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, fun z hz hza hzb ↦ ?_, fun z hz w _ hza hzb _ _ ↦ ?_⟩
        · rw [BinaryTreeShape.leafDist_branch_left_right hd (by simp) (by simp)]; simp
        · simp at hz; tauto
        · simp at hz; tauto
      · refine ⟨?_, fun z hz hza hzb ↦ ?_, fun z hz w _ hza hzb _ _ ↦ ?_⟩
        · rw [BinaryTreeShape.leafDist_branch_right_left hd (by simp) (by simp)]; simp
        · simp at hz; tauto
        · simp at hz; tauto
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rw [contractCherry_branch_of_not_leaves a b p hch] at hd_c ⊢
      rcases hc with hcl | hcr
      · obtain ⟨hal, hbl, hnc_r⟩ := cherry_left_branch_facts hd hcl
        rw [contractCherry_eq_self_of_not_mem hnc_r] at hd_c ⊢
        have hp_l : p ∈ l.leafLabels → p = a ∨ p = b := fun hpl ↦
          hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hpl)
        obtain ⟨ih2, ih_p, ih_xy⟩ := ihl hd'.1 hcl hp_l
        obtain ⟨hd_a, hd_b, hd_x⟩ := leafDepth_contractCherry hd'.1 hab hcl hp_l
        have hp_mem : p ∈ (contractCherry a b p l).leafLabels :=
          (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inl rfl)
        refine ⟨by rw [BinaryTreeShape.leafDist_branch_left_left hal hbl, ih2],
          fun x hx hxa hxb ↦ ?_, fun x hx y hy hxa hxb hya hyb ↦ ?_⟩
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
          rcases hx with hxl | hxr
          · have hxl' : x ∈ (contractCherry a b p l).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inr ⟨hxl, hxa, hxb⟩)
            rw [BinaryTreeShape.leafDist_branch_left_left hal hxl,
              BinaryTreeShape.leafDist_branch_left_left hbl hxl,
              BinaryTreeShape.leafDist_branch_left_left hp_mem hxl']
            exact ih_p x hxl hxa hxb
          · rw [BinaryTreeShape.leafDist_branch_left_right hd hal hxr,
              BinaryTreeShape.leafDist_branch_left_right hd hbl hxr,
              BinaryTreeShape.leafDist_branch_left_right hd_c hp_mem hxr, hd_a, hd_b]
            omega
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx hy
          rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
          · have hxl' : x ∈ (contractCherry a b p l).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inr ⟨hxl, hxa, hxb⟩)
            have hyl' : y ∈ (contractCherry a b p l).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inr ⟨hyl, hya, hyb⟩)
            rw [BinaryTreeShape.leafDist_branch_left_left hxl hyl,
              BinaryTreeShape.leafDist_branch_left_left hxl' hyl',
              ih_xy x hxl y hyl hxa hxb hya hyb]
          · have hxl' : x ∈ (contractCherry a b p l).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inr ⟨hxl, hxa, hxb⟩)
            rw [BinaryTreeShape.leafDist_branch_left_right hd hxl hyr,
              BinaryTreeShape.leafDist_branch_left_right hd_c hxl' hyr, hd_x x hxl hxa hxb]
          · have hyl' : y ∈ (contractCherry a b p l).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.1 hab hcl).mpr (Or.inr ⟨hyl, hya, hyb⟩)
            rw [BinaryTreeShape.leafDist_branch_right_left hd hxr hyl,
              BinaryTreeShape.leafDist_branch_right_left hd_c hxr hyl', hd_x y hyl hya hyb]
          · rw [BinaryTreeShape.leafDist_branch_right_right hd hxr hyr,
              BinaryTreeShape.leafDist_branch_right_right hd_c hxr hyr]
      · obtain ⟨har, hbr, hnc_l⟩ := cherry_right_branch_facts hd hcr
        rw [contractCherry_eq_self_of_not_mem hnc_l] at hd_c ⊢
        have hp_r : p ∈ r.leafLabels → p = a ∨ p = b := fun hpr ↦
          hp (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hpr)
        obtain ⟨ih2, ih_p, ih_xy⟩ := ihr hd'.2.1 hcr hp_r
        obtain ⟨hd_a, hd_b, hd_x⟩ := leafDepth_contractCherry hd'.2.1 hab hcr hp_r
        have hp_mem : p ∈ (contractCherry a b p r).leafLabels :=
          (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inl rfl)
        refine ⟨by rw [BinaryTreeShape.leafDist_branch_right_right hd har hbr, ih2],
          fun x hx hxa hxb ↦ ?_, fun x hx y hy hxa hxb hya hyb ↦ ?_⟩
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
          rcases hx with hxl | hxr
          · rw [BinaryTreeShape.leafDist_branch_right_left hd har hxl,
              BinaryTreeShape.leafDist_branch_right_left hd hbr hxl,
              BinaryTreeShape.leafDist_branch_right_left hd_c hp_mem hxl, hd_a, hd_b]
            omega
          · have hxr' : x ∈ (contractCherry a b p r).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inr ⟨hxr, hxa, hxb⟩)
            rw [BinaryTreeShape.leafDist_branch_right_right hd har hxr,
              BinaryTreeShape.leafDist_branch_right_right hd hbr hxr,
              BinaryTreeShape.leafDist_branch_right_right hd_c hp_mem hxr']
            exact ih_p x hxr hxa hxb
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx hy
          rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
          · rw [BinaryTreeShape.leafDist_branch_left_left hxl hyl,
              BinaryTreeShape.leafDist_branch_left_left hxl hyl]
          · have hyl' : y ∈ (contractCherry a b p r).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inr ⟨hyr, hya, hyb⟩)
            rw [BinaryTreeShape.leafDist_branch_left_right hd hxl hyr,
              BinaryTreeShape.leafDist_branch_left_right hd_c hxl hyl', hd_x y hyr hya hyb]
          · have hxr' : x ∈ (contractCherry a b p r).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inr ⟨hxr, hxa, hxb⟩)
            rw [BinaryTreeShape.leafDist_branch_right_left hd hxr hyl,
              BinaryTreeShape.leafDist_branch_right_left hd_c hxr' hyl, hd_x x hxr hxa hxb]
          · have hxr' : x ∈ (contractCherry a b p r).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inr ⟨hxr, hxa, hxb⟩)
            have hyr' : y ∈ (contractCherry a b p r).leafLabels :=
              (mem_leafLabels_contractCherry_iff hd'.2.1 hab hcr).mpr (Or.inr ⟨hyr, hya, hyb⟩)
            rw [BinaryTreeShape.leafDist_branch_right_right hd hxr hyr,
              BinaryTreeShape.leafDist_branch_right_right hd_c hxr' hyr',
              ih_xy x hxr y hyr hxa hxb hya hyb]

/-- **Pauplin cherry agglomeration for rooted BME (`main.tex:391-393`)**: contracting cherry
`{leaf a, leaf b}` into parent `p` while updating `D` via `agglomerateMatrix D a b hab diagVal`
relates the original and contracted rooted BME objectives by an additive constant independent of
the remaining tree topology. -/
theorem bmeObjRooted_contractCherry {α : Type*} [DecidableEq α] {m : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {leaf : Fin (m + 2) → α}
    (hleaf : ∀ i, leaf i ∈ t.leafLabels) (hinj : Function.Injective leaf)
    {a b : Fin (m + 2)} (hab : a ≠ b) (p : α)
    (hcherry : ({leaf a, leaf b} : Finset α) ∈ t.cherries)
    (hp : p ∈ t.leafLabels → p = leaf a ∨ p = leaf b)
    (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (diagVal : ℝ) :
    let t' := contractCherry (leaf a) (leaf b) p t
    let leaf' : Fin (m + 1) → α := Fin.cases p (fun k ↦ leaf (restOrderEmb a b hab k))
    bmeObjRooted t leaf D =
      bmeObjRooted t' leaf' (agglomerateMatrix D a b hab diagVal) -
        diagVal + D a a + D b b + (D a b + D b a) / 4 := by
  intro t' leaf'
  have hab_val : leaf a ≠ leaf b := hinj.ne hab
  have hd' := nodup_leafLabels_contractCherry hd hab_val hcherry hp
  obtain ⟨h2, hp_dist, hxy_dist⟩ := leafDist_contractCherry hd hab_val hcherry hp
  have hp_mem : p ∈ t'.leafLabels :=
    (mem_leafLabels_contractCherry_iff hd hab_val hcherry).mpr (Or.inl rfl)
  have hleaf'_mem : ∀ k : Fin m, leaf' k.succ ∈ t'.leafLabels := by
    intro k
    simp only [leaf', Fin.cases_succ]
    rw [mem_leafLabels_contractCherry_iff hd hab_val hcherry]
    exact Or.inr ⟨hleaf _, hinj.ne (restOrderEmb_ne_left hab k),
      hinj.ne (restOrderEmb_ne_right hab k)⟩
  rw [bmeObjRooted_def, bmeObjRooted_def]
  refine sum_agglomerate_dyadic_eq D a b hab diagVal
    (fun i j ↦ t.leafDist (leaf i) (leaf j)) (fun i j ↦ t'.leafDist (leaf' i) (leaf' j))
    (BinaryTreeShape.leafDist_self (hleaf a)) (BinaryTreeShape.leafDist_self (hleaf b)) h2
    (by rw [BinaryTreeShape.leafDist_comm hd (hleaf b) (hleaf a), h2])
    (BinaryTreeShape.leafDist_self hp_mem) ?_ ?_ ?_
  · intro k
    simp only [leaf', Fin.cases_succ, Fin.cases_zero]
    exact hp_dist _ (hleaf _) (hinj.ne (restOrderEmb_ne_left hab k))
      (hinj.ne (restOrderEmb_ne_right hab k))
  · intro k
    simp only [leaf', Fin.cases_succ, Fin.cases_zero]
    have hcomm := BinaryTreeShape.leafDist_comm hd' (hleaf'_mem k) hp_mem
    simp only [leaf', Fin.cases_succ] at hcomm
    rw [BinaryTreeShape.leafDist_comm hd (hleaf _) (hleaf a),
      BinaryTreeShape.leafDist_comm hd (hleaf _) (hleaf b), hcomm]
    exact hp_dist _ (hleaf _) (hinj.ne (restOrderEmb_ne_left hab k))
      (hinj.ne (restOrderEmb_ne_right hab k))
  · intro k l
    simp only [leaf', Fin.cases_succ]
    exact (hxy_dist _ (hleaf _) _ (hleaf _) (hinj.ne (restOrderEmb_ne_left hab k))
      (hinj.ne (restOrderEmb_ne_right hab k)) (hinj.ne (restOrderEmb_ne_left hab l))
      (hinj.ne (restOrderEmb_ne_right hab l))).symm

/-- When the merged diagonal entry `diagVal` is set to `0` and `D a a = D b b = 0`, Pauplin
cherry agglomeration changes the rooted BME objective by the topology-independent constant
`(D a b + D b a) / 4`. -/
theorem bmeObjRooted_contractCherry_zero_diag {α : Type*} [DecidableEq α] {m : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {leaf : Fin (m + 2) → α}
    (hleaf : ∀ i, leaf i ∈ t.leafLabels) (hinj : Function.Injective leaf)
    {a b : Fin (m + 2)} (hab : a ≠ b) (p : α)
    (hcherry : ({leaf a, leaf b} : Finset α) ∈ t.cherries)
    (hp : p ∈ t.leafLabels → p = leaf a ∨ p = leaf b)
    (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (haa : D a a = 0) (hbb : D b b = 0) :
    let t' := contractCherry (leaf a) (leaf b) p t
    let leaf' : Fin (m + 1) → α := Fin.cases p (fun k ↦ leaf (restOrderEmb a b hab k))
    bmeObjRooted t leaf D =
      bmeObjRooted t' leaf' (agglomerateMatrix D a b hab 0) + (D a b + D b a) / 4 := by
  have h := bmeObjRooted_contractCherry hd hleaf hinj hab p hcherry hp D 0
  linarith

/-- Concrete 3-to-2 rooted agglomeration witness on `((1), (2, 3))` contracting `{2, 3}` into
parent `4`. -/
theorem agglomerate_three_to_two_witness (D : Matrix (Fin 3) (Fin 3) ℝ) :
    let T : PhylogeneticTree 2 := ⟨.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3)), by decide⟩
    let t' := contractCherry (stdLeaf 2 1) (stdLeaf 2 2) 4 T.val
    let leaf' : Fin 2 → ℕ := Fin.cases 4 (fun k ↦ stdLeaf 2 (restOrderEmb 1 2 (by decide) k))
    bmeObjRooted T.val (stdLeaf 2) D =
      bmeObjRooted t' leaf' (agglomerateMatrix D 1 2 (by decide) 0) - 0 +
        D 1 1 + D 2 2 + (D 1 2 + D 2 1) / 4 := by
  intro T t' leaf'
  have hinj : Function.Injective (stdLeaf 2) := fun i j h ↦ by
    ext; simp only [stdLeaf_apply] at h; omega
  have hcher : ({stdLeaf 2 1, stdLeaf 2 2} : Finset ℕ) ∈ T.val.cherries := by decide
  have hp : (4 : ℕ) ∈ T.val.leafLabels → (4 : ℕ) = stdLeaf 2 1 ∨ (4 : ℕ) = stdLeaf 2 2 := by
    intro h; simp [T] at h
  exact bmeObjRooted_contractCherry T.nodup_leafLabels (stdLeaf_mem_leafLabels T) hinj
    (by decide : (1 : Fin 3) ≠ 2) 4 hcher hp D 0

end RootedAgglomeration

/-! ### 3. Unrooted Cherry Contraction and Exact BME Update -/

section UnrootedAgglomeration

/-- Contract a cherry `{a, b}` of an unrooted tree `T` by deleting `a` and `b` and leaving their
common degree-3 neighbor as a new leaf in the induced subgraph `T.induce {v | v ≠ a ∧ v ≠ b}`. -/
abbrev contractCherryGraph {V : Type*} (T : SimpleGraph V) (a b : V) :
    SimpleGraph {v : V // v ≠ a ∧ v ≠ b} :=
  T.induce {v : V | v ≠ a ∧ v ≠ b}

private lemma eq_of_deg_one_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {a p q : V} (ha : T.degree a = 1) (hp : T.Adj a p) (hq : T.Adj a q) :
    q = p := by
  have hp_mem : p ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset T a p).mpr hp
  have hq_mem : q ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset T a q).mpr hq
  rw [← T.card_neighborFinset_eq_degree] at ha
  exact Finset.card_le_one.mp (by omega) q hq_mem p hp_mem

private lemma exists_common_neighbor_of_dist2 {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hdist2 : T.dist a b = 2) :
    ∃ p : V, T.Adj a p ∧ T.Adj b p ∧ p ≠ a ∧ p ≠ b := by
  let q := hT.uniquePath a b
  have hlen : q.length = 2 := (hT.uniquePath_length_eq_dist a b).trans hdist2
  cases hq : q with
  | nil => simp [hq] at hlen
  | cons h1 q1 =>
    cases q1 with
    | nil => simp [hq] at hlen
    | cons h2 q2 =>
      cases q2 with
      | nil => exact ⟨_, h1, h2.symm, h1.ne.symm, h2.ne⟩
      | cons _ _ => simp [hq] at hlen

private lemma notMem_uniquePath_of_degree_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {l x y : V} (hl : T.degree l = 1)
    (hx : x ≠ l) (hy : y ≠ l) : l ∉ (hT.uniquePath x y).support := by
  classical
  intro hmem
  let q := hT.uniquePath x y
  let q₁ := q.takeUntil l hmem
  let q₂ := q.dropUntil l hmem
  have hq₁_ne : ¬q₁.Nil := SimpleGraph.Walk.not_nil_of_ne hx
  have hq₂_ne : ¬q₂.Nil := SimpleGraph.Walk.not_nil_of_ne hy.symm
  have hadj₁ : T.Adj l q₁.penultimate := (q₁.adj_penultimate hq₁_ne).symm
  have hadj₂ : T.Adj l q₂.snd := q₂.adj_snd hq₂_ne
  have heq : q₁.penultimate = q₂.snd := eq_of_deg_one_adj hl hadj₂ hadj₁
  have htake_drop : q₁.append q₂ = q := q.take_spec hmem
  have hp_path : q.IsPath := hT.uniquePath_isPath x y
  have hdisj : q₁.support.dropLast.Disjoint q₂.support := by
    rw [← htake_drop] at hp_path
    exact (SimpleGraph.Walk.isPath_append' q₁ q₂).mp hp_path |>.2.2
  have hconc : q₁.support.dropLast ++ [l] = q₁.support := by
    have hlast : q₁.support.getLast (SimpleGraph.Walk.support_ne_nil q₁) = l :=
      SimpleGraph.Walk.getLast_support q₁
    have happ := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q₁)
    rwa [hlast] at happ
  have hpen_supp : q₁.penultimate ∈ q₁.support :=
    q₁.getVert_mem_support (q₁.length - 1)
  rw [← hconc, List.mem_append, List.mem_singleton] at hpen_supp
  rcases hpen_supp with hpen_dl | hpen_eq
  · have hsnd_supp : q₂.snd ∈ q₂.support := q₂.getVert_mem_support 1
    rw [← heq] at hsnd_supp
    exact List.disjoint_left.mp hdisj hpen_dl hsnd_supp
  · exact hadj₁.ne hpen_eq.symm

/-- Contracting a cherry `{a, b}` of an unrooted full binary tree `T` produces a tree. -/
theorem isTree_contractCherryGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hfull : IsFullBinaryTree T) {a b : V}
    (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (hdist2 : T.dist a b = 2) :
    (contractCherryGraph T a b).IsTree := by
  obtain ⟨p, _, _, hpa, hpb⟩ := exists_common_neighbor_of_dist2 hfull.isTree hdist2
  have ha_deg : T.degree a = 1 := SimpleGraph.mem_leaves_iff.mp ha
  have hb_deg : T.degree b = 1 := SimpleGraph.mem_leaves_iff.mp hb
  let p' : {v : V // v ≠ a ∧ v ≠ b} := ⟨p, hpa, hpb⟩
  have hconn : (contractCherryGraph T a b).Connected := by
    refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨p'⟩⟩
    have hreach : ∀ x : {v : V // v ≠ a ∧ v ≠ b},
        (contractCherryGraph T a b).Reachable p' x := fun x ↦ by
      refine ⟨(hfull.isTree.uniquePath p x.1).induce {v : V | v ≠ a ∧ v ≠ b} fun z hz ↦ ?_⟩
      exact ⟨fun hza ↦ notMem_uniquePath_of_degree_one hfull.isTree ha_deg hpa x.2.1 (hza ▸ hz),
        fun hzb ↦ notMem_uniquePath_of_degree_one hfull.isTree hb_deg hpb x.2.2 (hzb ▸ hz)⟩
    exact fun x y ↦ (hreach x).symm.trans (hreach y)
  exact ⟨hconn, hfull.isTree.isAcyclic.induce _⟩

/-- Graph distances in `contractCherryGraph T a b` coincide with those in `T`. -/
theorem dist_contractCherryGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hfull : IsFullBinaryTree T) {a b : V}
    (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (hdist2 : T.dist a b = 2)
    (x y : {v : V // v ≠ a ∧ v ≠ b}) :
    (contractCherryGraph T a b).dist x y = T.dist x.1 y.1 := by
  have hT' := isTree_contractCherryGraph hfull ha hb hdist2
  have ha_deg : T.degree a = 1 := SimpleGraph.mem_leaves_iff.mp ha
  have hb_deg : T.degree b = 1 := SimpleGraph.mem_leaves_iff.mp hb
  let q : (contractCherryGraph T a b).Walk x y :=
    (hfull.isTree.uniquePath x.1 y.1).induce {v : V | v ≠ a ∧ v ≠ b} fun z hz ↦
      ⟨fun hza ↦ notMem_uniquePath_of_degree_one hfull.isTree ha_deg x.2.1 y.2.1 (hza ▸ hz),
       fun hzb ↦ notMem_uniquePath_of_degree_one hfull.isTree hb_deg x.2.2 y.2.2 (hzb ▸ hz)⟩
  have hsupp : q.support.map Subtype.val = (hfull.isTree.uniquePath x.1 y.1).support := by
    dsimp only [q]
    rw [SimpleGraph.Walk.support_induce]
    exact List.unattach_attachWith
  have hpath : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, ← List.nodup_map_iff Subtype.val_injective, hsupp]
    exact (hfull.isTree.uniquePath_isPath x.1 y.1).support_nodup
  have hlen : q.length = (hfull.isTree.uniquePath x.1 y.1).length := by
    have h1 := congrArg List.length hsupp
    simp only [List.length_map, SimpleGraph.Walk.length_support] at h1
    omega
  rw [← hT'.uniquePath_length_eq_dist x y, ← hT'.uniquePath_eq_of_isPath hpath, hlen,
    hfull.isTree.uniquePath_length_eq_dist]

private lemma degree_contractCherryGraph_parent {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T) {a b p : V}
    (hab : a ≠ b) (hap : T.Adj a p) (hbp : T.Adj b p) (hpa : p ≠ a) (hpb : p ≠ b) :
    (contractCherryGraph T a b).degree ⟨p, hpa, hpb⟩ = 1 := by
  have h2 : 2 ≤ T.degree p := by
    rw [← T.card_neighborFinset_eq_degree]
    have hsub : ({a, b} : Finset V) ⊆ T.neighborFinset p := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl <;> [exact hap.symm; exact hbp.symm]
    calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
      _ ≤ (T.neighborFinset p).card := Finset.card_le_card hsub
  have hp3 : T.degree p = 3 := (hfull.degree_eq p).resolve_left (by omega)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : ((contractCherryGraph T a b).neighborFinset ⟨p, hpa, hpb⟩).card =
      (((T.neighborFinset p).erase a).erase b).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1,
        (SimpleGraph.mem_neighborFinset T p x.1).mpr hx⟩⟩
    · simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2.1, hw.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2.2, rfl⟩
  rw [hbij]
  have ha_mem : a ∈ T.neighborFinset p := (SimpleGraph.mem_neighborFinset T p a).mpr hap.symm
  have hb_mem : b ∈ (T.neighborFinset p).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (SimpleGraph.mem_neighborFinset T p b).mpr hbp.symm⟩
  rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
    T.card_neighborFinset_eq_degree, hp3]

private lemma degree_contractCherryGraph_other {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {a b p : V}
    (ha_deg : T.degree a = 1) (hb_deg : T.degree b = 1) (hap : T.Adj a p) (hbp : T.Adj b p)
    (w : {v : V // v ≠ a ∧ v ≠ b}) (hwp : w.1 ≠ p) :
    (contractCherryGraph T a b).degree w = T.degree w.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · rw [SimpleGraph.mem_neighborFinset] at hz
    have hza : z ≠ a := fun h ↦ hwp (eq_of_deg_one_adj ha_deg hap (h ▸ hz.symm))
    have hzb : z ≠ b := fun h ↦ hwp (eq_of_deg_one_adj hb_deg hbp (h ▸ hz.symm))
    exact ⟨⟨z, hza, hzb⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz, rfl⟩

/-- `contractCherryGraph T a b` remains a full binary tree (`IsFullBinaryTree`) and its leaves are
the remaining leaves of `T` together with the merged parent `p`. -/
theorem isFullBinaryTree_contractCherryGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T) {a b : V}
    (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (hab : a ≠ b) (hdist2 : T.dist a b = 2) :
    IsFullBinaryTree (contractCherryGraph T a b) ∧
      ∃ (p : V) (hp : p ≠ a ∧ p ≠ b),
        (∀ z : {v : V // v ≠ a ∧ v ≠ b},
          z ∈ (contractCherryGraph T a b).leaves ↔ z.1 = p ∨ z.1 ∈ T.leaves) ∧
        (∀ z : {v : V // v ≠ a ∧ v ≠ b},
          T.dist a z.1 = (contractCherryGraph T a b).dist ⟨p, hp⟩ z + 1 ∧
          T.dist b z.1 = (contractCherryGraph T a b).dist ⟨p, hp⟩ z + 1) := by
  obtain ⟨p, hap, hbp, hpa, hpb⟩ := exists_common_neighbor_of_dist2 hfull.isTree hdist2
  have ha_deg : T.degree a = 1 := SimpleGraph.mem_leaves_iff.mp ha
  have hb_deg : T.degree b = 1 := SimpleGraph.mem_leaves_iff.mp hb
  have hp_deg1 : (contractCherryGraph T a b).degree ⟨p, hpa, hpb⟩ = 1 :=
    degree_contractCherryGraph_parent hfull hab hap hbp hpa hpb
  have hfull' : IsFullBinaryTree (contractCherryGraph T a b) := by
    refine ⟨isTree_contractCherryGraph hfull ha hb hdist2, fun w ↦ ?_⟩
    by_cases hwp : w.1 = p
    · have hw_eq : w = ⟨p, hpa, hpb⟩ := Subtype.ext hwp
      exact Or.inl (hw_eq ▸ hp_deg1)
    · rw [degree_contractCherryGraph_other ha_deg hb_deg hap hbp w hwp]
      exact hfull.degree_eq w.1
  refine ⟨hfull', p, ⟨hpa, hpb⟩, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hzp : z.1 = p
    · have hz_eq : z = ⟨p, hpa, hpb⟩ := Subtype.ext hzp
      rw [SimpleGraph.mem_leaves_iff, hz_eq, hp_deg1]
      simp
    · rw [SimpleGraph.mem_leaves_iff,
        degree_contractCherryGraph_other ha_deg hb_deg hap hbp z hzp, SimpleGraph.mem_leaves_iff]
      simp [hzp]
  · have hqa_ne : ¬(hfull.isTree.uniquePath a z.1).Nil :=
      SimpleGraph.Walk.not_nil_of_ne z.2.1.symm
    have hqb_ne : ¬(hfull.isTree.uniquePath b z.1).Nil :=
      SimpleGraph.Walk.not_nil_of_ne z.2.2.symm
    have ha_snd : (hfull.isTree.uniquePath a z.1).snd = p :=
      eq_of_deg_one_adj ha_deg hap ((hfull.isTree.uniquePath a z.1).adj_snd hqa_ne)
    have hb_snd : (hfull.isTree.uniquePath b z.1).snd = p :=
      eq_of_deg_one_adj hb_deg hbp ((hfull.isTree.uniquePath b z.1).adj_snd hqb_ne)
    have hpa_mem : p ∈ (hfull.isTree.uniquePath a z.1).support := by
      rw [← ha_snd]
      exact (hfull.isTree.uniquePath a z.1).getVert_mem_support 1
    have hpb_mem : p ∈ (hfull.isTree.uniquePath b z.1).support := by
      rw [← hb_snd]
      exact (hfull.isTree.uniquePath b z.1).getVert_mem_support 1
    have hda := hfull.isTree.dist_add_dist_eq_of_mem_uniquePath_support hpa_mem
    have hdb := hfull.isTree.dist_add_dist_eq_of_mem_uniquePath_support hpb_mem
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hap,
      ← dist_contractCherryGraph hfull ha hb hdist2 ⟨p, hpa, hpb⟩ z] at hda
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hbp,
      ← dist_contractCherryGraph hfull ha hb hdist2 ⟨p, hpa, hpb⟩ z] at hdb
    omega

/-- **Pauplin cherry agglomeration for unrooted BME (`main.tex:391-393`)**: contracting a cherry
`{leaf a, leaf b}` (with `T.dist (leaf a) (leaf b) = 2`) into its common internal neighbor `p`
while updating `D` via `agglomerateMatrix D a b hab diagVal` relates the original and contracted
unrooted BME objectives by `-diagVal + D a a + D b b + (D a b + D b a) / 4`. -/
theorem bmeObjUnrooted_contractCherryGraph {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {leaf : Fin (m + 2) → V} (hleaf : ∀ i, leaf i ∈ T.leaves) (hinj : Function.Injective leaf)
    {a b : Fin (m + 2)} (hab : a ≠ b) (hdist2 : T.dist (leaf a) (leaf b) = 2)
    (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (diagVal : ℝ) :
    let T' := contractCherryGraph T (leaf a) (leaf b)
    ∃ (p : {v : V // v ≠ leaf a ∧ v ≠ leaf b}),
      p ∈ T'.leaves ∧
      IsFullBinaryTree T' ∧
      let leaf' : Fin (m + 1) → {v : V // v ≠ leaf a ∧ v ≠ leaf b} :=
        Fin.cases p (fun k ↦ ⟨leaf (restOrderEmb a b hab k),
          hinj.ne (restOrderEmb_ne_left hab k), hinj.ne (restOrderEmb_ne_right hab k)⟩)
      (∀ i, leaf' i ∈ T'.leaves) ∧
      bmeObjUnrooted T leaf D =
        bmeObjUnrooted T' leaf' (agglomerateMatrix D a b hab diagVal) -
          diagVal + D a a + D b b + (D a b + D b a) / 4 := by
  obtain ⟨hfull', p, hp, hleaves', hpdist⟩ :=
    isFullBinaryTree_contractCherryGraph hfull (hleaf a) (hleaf b) (hinj.ne hab) hdist2
  let T' := contractCherryGraph T (leaf a) (leaf b)
  let p' : {v : V // v ≠ leaf a ∧ v ≠ leaf b} := ⟨p, hp⟩
  let leaf' : Fin (m + 1) → {v : V // v ≠ leaf a ∧ v ≠ leaf b} :=
    Fin.cases p' (fun k ↦ ⟨leaf (restOrderEmb a b hab k),
      hinj.ne (restOrderEmb_ne_left hab k), hinj.ne (restOrderEmb_ne_right hab k)⟩)
  have hp'_leaf : p' ∈ T'.leaves := (hleaves' p').mpr (Or.inl rfl)
  have hleaf'_mem : ∀ i, leaf' i ∈ T'.leaves := by
    intro i
    refine Fin.cases hp'_leaf (fun k ↦ ?_) i
    exact (hleaves' _).mpr (Or.inr (hleaf _))
  refine ⟨p', hp'_leaf, hfull', hleaf'_mem, ?_⟩
  rw [bmeObjUnrooted_def, bmeObjUnrooted_def]
  refine sum_agglomerate_dyadic_eq D a b hab diagVal
    (fun i j ↦ T.dist (leaf i) (leaf j)) (fun i j ↦ T'.dist (leaf' i) (leaf' j))
    SimpleGraph.dist_self SimpleGraph.dist_self hdist2
    (by rw [T.dist_comm (u := leaf b) (v := leaf a), hdist2])
    SimpleGraph.dist_self ?_ ?_ ?_
  · intro k
    simp only [leaf', Fin.cases_succ, Fin.cases_zero]
    exact hpdist ⟨leaf (restOrderEmb a b hab k),
      hinj.ne (restOrderEmb_ne_left hab k), hinj.ne (restOrderEmb_ne_right hab k)⟩
  · intro k
    simp only [leaf', Fin.cases_succ, Fin.cases_zero]
    let z : {v : V // v ≠ leaf a ∧ v ≠ leaf b} :=
      ⟨leaf (restOrderEmb a b hab k),
        hinj.ne (restOrderEmb_ne_left hab k), hinj.ne (restOrderEmb_ne_right hab k)⟩
    rw [T.dist_comm (u := leaf (restOrderEmb a b hab k)) (v := leaf a),
      T.dist_comm (u := leaf (restOrderEmb a b hab k)) (v := leaf b),
      T'.dist_comm (u := z) (v := p')]
    exact hpdist z
  · intro k l
    simp only [leaf', Fin.cases_succ]
    exact (dist_contractCherryGraph hfull (hleaf a) (hleaf b) hdist2
      ⟨leaf (restOrderEmb a b hab k),
        hinj.ne (restOrderEmb_ne_left hab k), hinj.ne (restOrderEmb_ne_right hab k)⟩
      ⟨leaf (restOrderEmb a b hab l),
        hinj.ne (restOrderEmb_ne_left hab l), hinj.ne (restOrderEmb_ne_right hab l)⟩).symm

/-- Injectivity of the canonical 4-leaf embedding `quartetLeaf : Fin 4 → Fin 6`. -/
theorem quartetLeaf_injective : Function.Injective quartetLeaf := fun i j h ↦ by
  ext
  have h' := congrArg Fin.val h
  simp only [quartetLeaf_val] at h'
  omega

/-- Concrete 4-to-3 unrooted agglomeration witness on `SimpleGraph.quartetTree`: contracting
cherry `{2, 3}` (at distance `2`) reduces the 4-taxon unrooted BME objective to the 3-leaf tree
`contractCherryGraph quartetTree 2 3`. -/
theorem agglomerate_quartet_witness (D : Matrix (Fin 4) (Fin 4) ℝ) :
    let T' := contractCherryGraph SimpleGraph.quartetTree (quartetLeaf 0) (quartetLeaf 1)
    ∃ (p : {v : Fin 6 // v ≠ quartetLeaf 0 ∧ v ≠ quartetLeaf 1}),
      IsFullBinaryTree T' ∧
      let leaf' : Fin 3 → {v : Fin 6 // v ≠ quartetLeaf 0 ∧ v ≠ quartetLeaf 1} :=
        Fin.cases p (fun k ↦ ⟨quartetLeaf (restOrderEmb 0 1 (by decide) k),
          fun h ↦ restOrderEmb_ne_left (by decide : (0 : Fin 4) ≠ 1) k (quartetLeaf_injective h),
          fun h ↦ restOrderEmb_ne_right (by decide : (0 : Fin 4) ≠ 1) k
            (quartetLeaf_injective h)⟩)
      bmeObjUnrooted SimpleGraph.quartetTree quartetLeaf D =
        bmeObjUnrooted T' leaf' (agglomerateMatrix D 0 1 (by decide) 0) - 0 +
          D 0 0 + D 1 1 + (D 0 1 + D 1 0) / 4 := by
  have hdist2 : SimpleGraph.quartetTree.dist (quartetLeaf 0) (quartetLeaf 1) = 2 := by
    have hT := SimpleGraph.isTree_quartetTree
    have h02 : SimpleGraph.quartetTree.Adj (quartetLeaf 0) 0 := by decide
    have h03 : SimpleGraph.quartetTree.Adj 0 (quartetLeaf 1) := by decide
    have hp : (SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h03 .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      decide
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp]
    rfl
  obtain ⟨p, _, hfull', _, heq⟩ := bmeObjUnrooted_contractCherryGraph
    quartetTree_isFullBinaryTree quartetLeaf_mem_leaves quartetLeaf_injective
    (by decide : (0 : Fin 4) ≠ 1) hdist2 D 0
  exact ⟨p, hfull', heq⟩

end UnrootedAgglomeration

end Papers.arxiv_2604_12164
