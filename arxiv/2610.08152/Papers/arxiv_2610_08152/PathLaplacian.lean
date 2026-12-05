module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.List.SignVariations
public import Papers.arxiv_2610_08152.LaplacianDefs

import TauCeti.Data.List.SignVariations

/-!
# Weighted Path Graph Distances, Path Laplacians, and Zero-Skipping Sign Variations

Formalizes the path-graph foundations needed for Lemma 4.4 (`\label{lem:sturm}`) and Theorem 4.5
(`\label{thm:impossibility}`): exact unweighted path metric `pathGraph_dist`, tridiagonal weighted
path Laplacian `pathLaplacian`, simplicity of eigenvalues
(`pathLaplacian_eigenvaluesInc_strictMono`) with `λ_1 = 0`, and zero-skipping sign variations
`signChangesAfterZeroRemoval`.

## Main declarations

- `pathGraph_dist`, `pathGraph_dist_zero_last`: exact distance `|i - j|` on
  `SimpleGraph.pathGraph n`.
- `pathAdjWeight`, `pathLaplacian`, `weightedLapMatrix_pathGraph_eq_pathLaplacian`,
  `pathLaplacian_isSymm`, `pathLaplacian_posSemidef`, `pathLaplacian_mulVec_ones`,
  `pathLaplacian_mulVec_apply`: weighted path Laplacian and tridiagonal action.
- `signChangesAfterZeroRemoval`, `signChangesAfterZeroRemoval_eq_one_of_strictAnti`:
  zero-skipping sign-change count.
- `pathLaplacian_eigenvector_eq_zero_of_zero_head`, `pathLaplacian_eigenvaluesInc_strictMono`,
  `pathLaplacian_eigenvaluesInc_zero_eq`: simplicity of all eigenvalues and `λ_1 = 0`.

## Source correspondence

`ArXivPaper1_Final.tex`, Section 4.2 (L647–658):
- Simplicity of eigenvalues and `λ_1 = 0` in Lemma 4.4 (`\label{lem:sturm}`):
  `pathLaplacian_eigenvaluesInc_strictMono`, `pathLaplacian_eigenvaluesInc_zero_eq`.
-/

public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2610_08152

section PathGraphAndLaplacian

/-- Every walk in `SimpleGraph.pathGraph n` has length at least `|u - v|`. -/
theorem pathGraph_walk_abs_sub_le {n : ℕ} {u v : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk u v) :
    Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Upper bound `(SimpleGraph.pathGraph n).dist i j ≤ j - i` for `i ≤ j`. -/
private theorem pathGraph_dist_le_of_le {n : ℕ} :
    ∀ (d : ℕ) {i j : Fin n}, i ≤ j → j.1 - i.1 = d → (SimpleGraph.pathGraph n).dist i j ≤ d
  | 0, i, j, hij, hd => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | d + 1, i, j, hij, hd => by
    let i' : Fin n := ⟨i.1 + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj i i' :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have hle' : i' ≤ j := Fin.le_def.mpr (by simp [i']; omega)
    have hd' : j.1 - i'.1 = d := by simp [i']; omega
    have h1 : (SimpleGraph.pathGraph n).dist i i' ≤ 1 :=
      (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
    have hreach : (SimpleGraph.pathGraph n).Reachable i i' :=
      SimpleGraph.preconnected_pathGraph n i i'
    exact (hreach.dist_triangle_left j).trans
      ((Nat.add_le_add h1 (pathGraph_dist_le_of_le d hle' hd')).trans_eq (Nat.add_comm 1 d))

/-- Exact graph distance `(SimpleGraph.pathGraph n).dist i j = |i - j|` on the unweighted path
graph. -/
theorem pathGraph_dist {n : ℕ} (i j : Fin n) :
    (SimpleGraph.pathGraph n).dist i j = Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  refine le_antisymm ?_ ?_
  · rcases le_total i j with hij | hji
    · have h1 := pathGraph_dist_le_of_le (j.1 - i.1) hij rfl
      omega
    · rw [(SimpleGraph.pathGraph n).dist_comm]
      have h1 := pathGraph_dist_le_of_le (i.1 - j.1) hji rfl
      omega
  · obtain ⟨w, hw⟩ := (SimpleGraph.preconnected_pathGraph n i j).exists_walk_length_eq_dist
    rw [← hw]
    exact pathGraph_walk_abs_sub_le w

/-- Endpoints `0` and `n - 1` have distance `n - 1` in `SimpleGraph.pathGraph n` (`1 ≤ n`). -/
theorem pathGraph_dist_zero_last {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).dist ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = n - 1 := by
  rw [pathGraph_dist]
  have h1 : (⟨0, hn⟩ : Fin n).1 = 0 := rfl
  have h2 : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).1 = n - 1 := rfl
  rw [h1, h2]
  omega

/-- Symmetric adjacency weight function on `Fin n` induced by edge weights `w : Fin (n - 1) → ℝ`.
-/
def pathAdjWeight {n : ℕ} (w : Fin (n - 1) → ℝ) (i j : Fin n) : ℝ :=
  if h1 : i.1 + 1 = j.1 then w ⟨i.1, by omega⟩
  else if h2 : j.1 + 1 = i.1 then w ⟨j.1, by omega⟩
  else 0

theorem pathAdjWeight_def {n : ℕ} (w : Fin (n - 1) → ℝ) (i j : Fin n) :
    pathAdjWeight w i j =
      if h1 : i.1 + 1 = j.1 then w ⟨i.1, by omega⟩
      else if h2 : j.1 + 1 = i.1 then w ⟨j.1, by omega⟩
      else 0 := by
  unfold pathAdjWeight; rfl

theorem pathAdjWeight_symm {n : ℕ} (w : Fin (n - 1) → ℝ) (i j : Fin n) :
    pathAdjWeight w i j = pathAdjWeight w j i := by
  simp only [pathAdjWeight_def]
  split_ifs <;> first | rfl | omega

theorem pathAdjWeight_pos {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) {i j : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj i j) :
    0 < pathAdjWeight w i j := by
  rw [SimpleGraph.pathGraph_adj] at hadj
  simp only [pathAdjWeight_def]
  rcases hadj with h1 | h2
  · simp [h1, hw _]
  · have h1 : ¬i.1 + 1 = j.1 := by omega
    simp [h1, h2, hw _]

/-- Tridiagonal weighted path Laplacian on `n` vertices with edge weights `w : Fin (n - 1) → ℝ`.
-/
def pathLaplacian {n : ℕ} (w : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then
      (if h1 : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) +
        (if h2 : i.1 + 1 < n then w ⟨i.1, by omega⟩ else 0)
    else if h1 : i.1 + 1 = j.1 then
      -w ⟨i.1, by omega⟩
    else if h2 : j.1 + 1 = i.1 then
      -w ⟨j.1, by omega⟩
    else 0

theorem pathLaplacian_def {n : ℕ} (w : Fin (n - 1) → ℝ) :
    pathLaplacian w =
      Matrix.of fun i j : Fin n ↦
        if i = j then
          (if h1 : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) +
            (if h2 : i.1 + 1 < n then w ⟨i.1, by omega⟩ else 0)
        else if h1 : i.1 + 1 = j.1 then
          -w ⟨i.1, by omega⟩
        else if h2 : j.1 + 1 = i.1 then
          -w ⟨j.1, by omega⟩
        else 0 := by
  unfold pathLaplacian; rfl

@[simp]
theorem pathLaplacian_apply {n : ℕ} (w : Fin (n - 1) → ℝ) (i j : Fin n) :
    pathLaplacian w i j =
      if i = j then
        (if h1 : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) +
          (if h2 : i.1 + 1 < n then w ⟨i.1, by omega⟩ else 0)
      else if h1 : i.1 + 1 = j.1 then
        -w ⟨i.1, by omega⟩
      else if h2 : j.1 + 1 = i.1 then
        -w ⟨j.1, by omega⟩
      else 0 := by
  rw [pathLaplacian_def]; rfl

/-- `SimpleGraph.weightedLapMatrix (SimpleGraph.pathGraph n) (pathAdjWeight w)` agrees with
`pathLaplacian w`. -/
theorem weightedLapMatrix_pathGraph_eq_pathLaplacian {n : ℕ} (w : Fin (n - 1) → ℝ) :
    SimpleGraph.weightedLapMatrix (SimpleGraph.pathGraph n) (pathAdjWeight w) =
      pathLaplacian w := by
  let _ : DecidableRel (SimpleGraph.pathGraph n).Adj := Classical.decRel _
  ext i j
  rw [SimpleGraph.weightedLapMatrix_def, Matrix.of_apply]
  simp only [pathLaplacian_apply, SimpleGraph.pathGraph_adj, pathAdjWeight_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsplit : ∑ k : Fin n,
        (if k.1 + 1 = i.1 ∨ i.1 + 1 = k.1 then
          if h1 : k.1 + 1 = i.1 then w ⟨k.1, by omega⟩
          else if h2 : i.1 + 1 = k.1 then w ⟨i.1, by omega⟩
          else 0
        else 0) =
        (∑ k : Fin n, if h1 : k.1 + 1 = i.1 then w ⟨k.1, by omega⟩ else 0) +
          (∑ k : Fin n, if h2 : i.1 + 1 = k.1 then w ⟨i.1, by omega⟩ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : k.1 + 1 = i.1 <;> by_cases h2 : i.1 + 1 = k.1
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hsplit]
    congr 1
    · by_cases h1 : 0 < i.1
      · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · have heq : (i.1 - 1) + 1 = i.1 := by omega
          simp [h1, heq]
        · intro k _ hk
          have hne : ¬k.1 + 1 = i.1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hzero : ∀ k : Fin n,
            (if h2 : k.1 + 1 = i.1 then w ⟨k.1, by omega⟩ else 0) = 0 := fun k ↦ by
          have hne : ¬k.1 + 1 = i.1 := by omega
          simp [hne]
        simp [h1, hzero]
    · by_cases h2 : i.1 + 1 < n
      · rw [Finset.sum_eq_single ⟨i.1 + 1, h2⟩]
        · simp [h2]
        · intro k _ hk
          have hne : ¬i.1 + 1 = k.1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hzero : ∀ k : Fin n,
            (if h1 : i.1 + 1 = k.1 then w ⟨i.1, by omega⟩ else 0) = 0 := fun k ↦ by
          have hne : ¬i.1 + 1 = k.1 := by omega
          simp [hne]
        simp [h2, hzero]
  · simp only [hij, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-- `pathLaplacian w` is symmetric. -/
theorem pathLaplacian_isSymm {n : ℕ} (w : Fin (n - 1) → ℝ) : (pathLaplacian w).IsSymm := by
  rw [← weightedLapMatrix_pathGraph_eq_pathLaplacian]
  exact SimpleGraph.isSymm_weightedLapMatrix _ (pathAdjWeight_symm w)

/-- `pathLaplacian w` is positive semidefinite for nonnegative edge weights `w`. -/
theorem pathLaplacian_posSemidef {n : ℕ} {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (pathLaplacian w).PosSemidef := by
  rw [← weightedLapMatrix_pathGraph_eq_pathLaplacian]
  refine weightedLapMatrix_posSemidef _ (pathAdjWeight_symm w) fun i j hadj ↦ ?_
  rw [SimpleGraph.pathGraph_adj] at hadj
  simp only [pathAdjWeight_def]
  split_ifs
  · exact hw _
  · exact hw _
  · exact le_rfl

/-- Constant vectors lie in the kernel of `pathLaplacian w`: `L *ᵥ 1 = 0`. -/
theorem pathLaplacian_mulVec_ones {n : ℕ} (w : Fin (n - 1) → ℝ) :
    pathLaplacian w *ᵥ (1 : Fin n → ℝ) = 0 := by
  let _ : DecidableRel (SimpleGraph.pathGraph n).Adj := Classical.decRel _
  ext i
  rw [← weightedLapMatrix_pathGraph_eq_pathLaplacian,
    weightedLapMatrix_mulVec_apply _ (pathAdjWeight_symm w)]
  simp

/-- Coordinate-wise tridiagonal action `(pathLaplacian w *ᵥ x) i`. -/
theorem pathLaplacian_mulVec_apply {n : ℕ} (w : Fin (n - 1) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (pathLaplacian w *ᵥ x) i =
      (if h1 : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ * (x i - x ⟨i.1 - 1, by omega⟩) else 0) +
        (if h2 : i.1 + 1 < n then w ⟨i.1, by omega⟩ * (x i - x ⟨i.1 + 1, by omega⟩) else 0) := by
  let _ : DecidableRel (SimpleGraph.pathGraph n).Adj := Classical.decRel _
  rw [← weightedLapMatrix_pathGraph_eq_pathLaplacian,
    weightedLapMatrix_mulVec_apply _ (pathAdjWeight_symm w)]
  have hsplit : ∑ j : Fin n,
      (if (SimpleGraph.pathGraph n).Adj i j then pathAdjWeight w i j * (x i - x j) else 0) =
      (∑ j : Fin n, if h1 : j.1 + 1 = i.1 then w ⟨j.1, by omega⟩ * (x i - x j) else 0) +
        (∑ j : Fin n, if h2 : i.1 + 1 = j.1 then w ⟨i.1, by omega⟩ * (x i - x j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.1 + 1 = i.1 <;> by_cases h2 : i.1 + 1 = j.1
    · omega
    · have hadj : (SimpleGraph.pathGraph n).Adj i j := SimpleGraph.pathGraph_adj.mpr (Or.inr h1)
      simp [hadj, pathAdjWeight_def, h1, h2]
    · have hadj : (SimpleGraph.pathGraph n).Adj i j := SimpleGraph.pathGraph_adj.mpr (Or.inl h2)
      simp [hadj, pathAdjWeight_def, h1, h2]
    · have hadj : ¬(SimpleGraph.pathGraph n).Adj i j := by
        rw [SimpleGraph.pathGraph_adj]; tauto
      simp [hadj, h1, h2]
  rw [hsplit]
  congr 1
  · by_cases h1 : 0 < i.1
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have heq : (i.1 - 1) + 1 = i.1 := by omega
        simp [h1, heq]
      · intro j _ hj
        have hne : ¬j.1 + 1 = i.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hzero : ∀ j : Fin n,
          (if h2 : j.1 + 1 = i.1 then w ⟨j.1, by omega⟩ * (x i - x j) else 0) = 0 := fun j ↦ by
        have hne : ¬j.1 + 1 = i.1 := by omega
        simp [hne]
      simp [h1, hzero]
  · by_cases h2 : i.1 + 1 < n
    · rw [Finset.sum_eq_single ⟨i.1 + 1, h2⟩]
      · simp [h2]
      · intro j _ hj
        have hne : ¬i.1 + 1 = j.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hzero : ∀ j : Fin n,
          (if h1 : i.1 + 1 = j.1 then w ⟨i.1, by omega⟩ * (x i - x j) else 0) = 0 := fun j ↦ by
        have hne : ¬i.1 + 1 = j.1 := by omega
        simp [hne]
      simp [h2, hzero]

/-- Number of strict sign changes of `v : Fin n → ℝ` after deleting zero coordinates. -/
def signChangesAfterZeroRemoval {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  List.signVariations (List.ofFn v)

theorem signChangesAfterZeroRemoval_def {n : ℕ} (v : Fin n → ℝ) :
    signChangesAfterZeroRemoval v = List.signVariations (List.ofFn v) := by
  unfold signChangesAfterZeroRemoval; rfl

/-- Explicit agreement with `List.signVariations` on the zero-filtered coordinate list. -/
theorem signChangesAfterZeroRemoval_eq_filter {n : ℕ} (v : Fin n → ℝ) :
    signChangesAfterZeroRemoval v =
      List.signVariations ((List.ofFn v).filter (fun x ↦ !decide (x = 0))) := by
  rw [signChangesAfterZeroRemoval_def]
  exact (List.signVariations_filter_ne_zero (List.ofFn v)).symm

private theorem list_signVariations_eq_zero_of_all_nonpos :
    ∀ {l : List ℝ}, (∀ x ∈ l, x ≤ 0) → List.signVariations l = 0
  | [], _ => List.signVariations_nil
  | a :: l, hall => by
    have ha : a ≤ 0 := hall a List.mem_cons_self
    have hl : ∀ x ∈ l, x ≤ 0 := fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
    rcases lt_or_eq_of_le ha with ha_neg | rfl
    · rw [List.signVariations_cons]
      have hih := list_signVariations_eq_zero_of_all_nonpos hl
      rw [hih, add_zero]
      have hfs : ∀ m : List ℝ, (∀ x ∈ m, x ≤ 0) → m.firstSign = 0 ∨ m.firstSign = -1 := by
        intro m
        induction m with
        | nil => intro _; exact Or.inl List.firstSign_nil
        | cons b rest ihr =>
          intro hm
          have hb : b ≤ 0 := hm b List.mem_cons_self
          rcases lt_or_eq_of_le hb with hb_neg | rfl
          · right
            rw [List.firstSign_cons_of_ne_zero _ hb_neg.ne, sign_neg hb_neg]
          · rw [List.firstSign_zero_cons]
            exact ihr (fun x hx ↦ hm x (List.mem_cons_of_mem 0 hx))
      have hsa : SignType.sign a = -1 := sign_neg ha_neg
      rw [hsa]
      rcases hfs l hl with h0 | hm1
      · simp [h0]
      · simp [hm1]
    · rw [List.signVariations_zero_cons]
      exact list_signVariations_eq_zero_of_all_nonpos hl

private theorem list_signVariations_eq_one_of_strictAnti :
    ∀ {l : List ℝ}, l.Pairwise (· > ·) → (∃ a ∈ l, 0 < a) → (∃ b ∈ l, b < 0) →
      List.signVariations l = 1
  | [], _, ⟨_, h, _⟩, _ => by simp at h
  | [a], _, ⟨_, ha, hpos⟩, ⟨_, hb, hneg⟩ => by
    simp only [List.mem_singleton] at ha hb
    subst ha hb
    linarith
  | a :: b :: rest, hpair, hpos, hneg => by
    have hab : a > b := (List.pairwise_cons.mp hpair).1 b List.mem_cons_self
    have hpair' : (b :: rest).Pairwise (· > ·) := (List.pairwise_cons.mp hpair).2
    have ha_pos : 0 < a := by
      rcases hpos with ⟨x, hx, hx_pos⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hx_pos
      · have hax : a > x := (List.pairwise_cons.mp hpair).1 x hx'
        linarith
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hall_neg : ∀ x ∈ b :: rest, x ≤ 0 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hb_neg.le
        · have hbx : b > x := (List.pairwise_cons.mp hpair').1 x hx'
          linarith
      rw [List.signVariations_cons_cons_of_ne_zero rest ha_pos.ne' hb_neg.ne,
        list_signVariations_eq_zero_of_all_nonpos hall_neg,
        sign_pos ha_pos, sign_neg hb_neg]
      decide
    · rw [List.signVariations_cons_zero_cons]
      have hpair0 : (a :: rest).Pairwise (· > ·) := by
        rw [List.pairwise_cons] at hpair ⊢
        refine ⟨fun x hx ↦ hpair.1 x (List.mem_cons_of_mem 0 hx), ?_⟩
        exact (List.pairwise_cons.mp hpair.2).2
      have hneg0 : ∃ c ∈ a :: rest, c < 0 := by
        rcases hneg with ⟨c, hc, hc_neg⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · linarith
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · linarith
          · exact ⟨c, List.mem_cons_of_mem a hc'', hc_neg⟩
      exact list_signVariations_eq_one_of_strictAnti hpair0 ⟨a, List.mem_cons_self, ha_pos⟩ hneg0
    · rw [List.signVariations_cons_cons_of_ne_zero rest ha_pos.ne' hb_pos.ne',
        sign_pos ha_pos, sign_pos hb_pos]
      simp only [↓reduceIte, add_zero]
      have hneg' : ∃ c ∈ b :: rest, c < 0 := by
        rcases hneg with ⟨c, hc, hc_neg⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · linarith
        · exact ⟨c, hc', hc_neg⟩
      exact list_signVariations_eq_one_of_strictAnti hpair' ⟨b, List.mem_cons_self, hb_pos⟩ hneg'

/-- Any strictly decreasing vector `v : Fin n → ℝ` with `v 0 > 0` and `v (n - 1) < 0` has exactly
one sign change after zero removal. -/
theorem signChangesAfterZeroRemoval_eq_one_of_strictAnti {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℝ}
    (hanti : StrictAnti v) (hfirst : 0 < v ⟨0, hn⟩)
    (hlast : v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < 0) :
    signChangesAfterZeroRemoval v = 1 := by
  rw [signChangesAfterZeroRemoval_def]
  refine list_signVariations_eq_one_of_strictAnti ?_ ?_ ?_
  · exact List.pairwise_ofFn.mpr fun _ _ hij ↦ hanti hij
  · exact ⟨v ⟨0, hn⟩, List.mem_ofFn.mpr ⟨⟨0, hn⟩, rfl⟩, hfirst⟩
  · exact ⟨v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
      List.mem_ofFn.mpr ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, rfl⟩, hlast⟩

end PathGraphAndLaplacian

section PathSpectralSimplicity

/-- Any eigenvector `v` of a positively weighted path Laplacian vanishing at vertex `0` is
identically zero. -/
theorem pathLaplacian_eigenvector_eq_zero_of_zero_head {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (n - 1) → ℝ} (hw : ∀ i, 0 < w i) {μ : ℝ} {v : Fin n → ℝ}
    (heig : pathLaplacian w *ᵥ v = μ • v) (hv0 : v ⟨0, hn⟩ = 0) :
    v = 0 := by
  ext ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact hv0
    · have hrow := congrFun heig ⟨0, hn⟩
      rw [pathLaplacian_mulVec_apply] at hrow
      simp only [lt_irrefl, ↓reduceDIte, zero_add, hk, Pi.smul_apply, smul_eq_mul, hv0,
        zero_sub, mul_neg, mul_zero] at hrow
      have hrow' : -w ⟨0, by omega⟩ * v ⟨1, hk⟩ = 0 := by linarith
      have hw0 : w ⟨0, by omega⟩ ≠ 0 := (hw _).ne'
      exact (mul_eq_zero.mp hrow').resolve_left (neg_ne_zero.mpr hw0)
    · have hk1 : k + 1 < n := by omega
      have hvk : v ⟨k, by omega⟩ = 0 := ih k (by omega) (by omega)
      have hvk1 : v ⟨k + 1, hk1⟩ = 0 := ih (k + 1) (by omega) hk1
      have hrow := congrFun heig ⟨k + 1, hk1⟩
      rw [pathLaplacian_mulVec_apply] at hrow
      have hpos1 : 0 < k + 1 := by omega
      simp only [hpos1, ↓reduceDIte, Nat.add_sub_cancel, hk, Pi.smul_apply, smul_eq_mul,
        hvk1, hvk, sub_self, mul_zero, zero_add, zero_sub, mul_neg] at hrow
      have hrow' : -w ⟨k + 1, by omega⟩ * v ⟨k + 2, hk⟩ = 0 := by linarith
      have hwk : w ⟨k + 1, by omega⟩ ≠ 0 := (hw _).ne'
      exact (mul_eq_zero.mp hrow').resolve_left (neg_ne_zero.mpr hwk)

/-- All eigenvalues of a positively weighted path Laplacian are simple, so `hL.eigenvaluesInc`
is strictly increasing. -/
theorem pathLaplacian_eigenvaluesInc_strictMono {n : ℕ} {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hL : (pathLaplacian w).IsHermitian) :
    StrictMono hL.eigenvaluesInc := by
  intro i j hij
  refine lt_of_le_of_ne (hL.eigenvaluesInc_mono hij.le) fun heq ↦ ?_
  have hn : 1 ≤ n := by
    have hi := i.2
    simp only [Fintype.card_fin] at hi
    omega
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let b := hL.eigenvectorBasis
  let idxi : Fin n := e i.rev
  let idxj : Fin n := e j.rev
  let bi := b idxi
  let bj := b idxj
  have hbi_eig : pathLaplacian w *ᵥ bi.ofLp = hL.eigenvaluesInc i • bi.ofLp := by
    have heig : hL.eigenvalues idxi = hL.eigenvaluesInc i := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def,
        ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL]
    rw [← heig]
    exact hL.mulVec_eigenvectorBasis idxi
  have hbj_eig : pathLaplacian w *ᵥ bj.ofLp = hL.eigenvaluesInc j • bj.ofLp := by
    have heig : hL.eigenvalues idxj = hL.eigenvaluesInc j := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def,
        ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL]
    rw [← heig]
    exact hL.mulVec_eigenvectorBasis idxj
  let u : Fin n → ℝ := bj.ofLp ⟨0, hn⟩ • bi.ofLp - bi.ofLp ⟨0, hn⟩ • bj.ofLp
  have hu_eig : pathLaplacian w *ᵥ u = hL.eigenvaluesInc i • u := by
    simp only [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hbi_eig, hbj_eig, ← heq]
    module
  have hu0 : u ⟨0, hn⟩ = 0 := by simp [u]; ring
  have hu_zero : u = 0 := pathLaplacian_eigenvector_eq_zero_of_zero_head hn hw hu_eig hu0
  have hidx_ne : idxi ≠ idxj := by
    intro h
    apply hij.ne
    exact Fin.rev_inj.mp (e.injective h)
  have horth : inner ℝ bi bj = 0 := b.orthonormal.2 hidx_ne
  have hnorm_i : inner ℝ bi bi = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  have hdot0 : dotProduct u bi.ofLp = 0 := by rw [hu_zero, zero_dotProduct]
  have horth_dot : dotProduct bj.ofLp bi.ofLp = 0 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
  have hnorm_dot : dotProduct bi.ofLp bi.ofLp = 1 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hnorm_i
  have hcomb : dotProduct u bi.ofLp =
      bj.ofLp ⟨0, hn⟩ * dotProduct bi.ofLp bi.ofLp -
        bi.ofLp ⟨0, hn⟩ * dotProduct bj.ofLp bi.ofLp := by
    simp [u, sub_dotProduct, smul_dotProduct]
  rw [hdot0, hnorm_dot, horth_dot, mul_one, mul_zero, sub_zero] at hcomb
  have hbj_zero : bj.ofLp = 0 :=
    pathLaplacian_eigenvector_eq_zero_of_zero_head hn hw hbj_eig hcomb.symm
  have hnorm_j : inner ℝ bj bj = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  have hnorm_j_dot : dotProduct bj.ofLp bj.ofLp = 1 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hnorm_j
  rw [hbj_zero, zero_dotProduct] at hnorm_j_dot
  norm_num at hnorm_j_dot

/-- The smallest eigenvalue of a positively weighted path Laplacian (`1 ≤ n`) is `0`. -/
theorem pathLaplacian_eigenvaluesInc_zero_eq {n : ℕ} (hn : 1 ≤ n) {w : Fin (n - 1) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hL : (pathLaplacian w).IsHermitian) :
    hL.eigenvaluesInc ⟨0, by simp only [Fintype.card_fin]; omega⟩ = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnonneg : 0 ≤ hL.eigenvaluesInc ⟨0, by simp only [Fintype.card_fin]; omega⟩ :=
    (pathLaplacian_posSemidef hw).eigenvaluesInc_nonneg _
  have h1ne : (1 : Fin n → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  have hle := hL.eigenvaluesInc_zero_le_rayleighQuotient h1ne
  have hrq : Matrix.rayleighQuotient (pathLaplacian w) (1 : Fin n → ℝ) = 0 := by
    rw [Matrix.rayleighQuotient_def, pathLaplacian_mulVec_ones, dotProduct_zero, zero_div]
  have hcard : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))) =
      ⟨0, by simp only [Fintype.card_fin]; omega⟩ := Fin.ext rfl
  rw [hcard, hrq] at hle
  exact le_antisymm hle hnonneg

end PathSpectralSimplicity

end Papers.arxiv_2610_08152
