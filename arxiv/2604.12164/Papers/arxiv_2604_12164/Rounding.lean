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
public import Papers.arxiv_2604_12164.SDPRelaxation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SDP Rounding Heuristics (`s`-rounding and `p`-rounding)

This module formalizes the `s`-rounding and `p`-rounding schemes in Section 2.3 ("Rounding the
relaxation") of Skums (2026, `arXiv:2604.12164v1`):

1. **Separability rounding (`s`-rounding, `main.tex:369-375`)**:
   - Cluster recovery $B^{(k)}_{ij} = Y^{(k)}_{ij} / \sqrt{Z_{ii} Z_{jj}}$
     (`recoverClusterMatrix`), proved positive semidefinite (`recoverClusterMatrix_posSemidef`),
     bounded in `[0, 1]` on every feasible SDP solution (`recoverClusterMatrix_mem_Icc`), and
     exact on tree solutions (`recoverClusterMatrix_tree_eq`).
   - Level-inseparability count $C_{ij} = \lvert\{k : B^{(k)}_{ij} = \max_{u \ne v} B^{(k)}_{uv}\}
     \rvert$ (`inseparabilityCount`), symmetry (`inseparabilityCount_symm`), exact affine relation
     to LCA depth on trees (`inseparabilityCount_tree_eq`), proof that maximizing $C_{ij}$ on any
     tree recovers a genuine cherry (`sRounding_cherry_of_max_inseparabilityCount`), and a concrete
     3-taxon witness (`sRounding_three_witness`).
2. **Profile rounding (`p`-rounding, `main.tex:376-390`)**:
   - Profile matrix $\Delta = \sum_{k=0}^K \beta_k Y^{(k)}$ (`profileDelta`), proved PSD and
     entrywise nonnegative on SDP feasible points, and exact $\Delta_{ij} = 2^{-\delta_{ij}}$ on
     both rooted and unrooted binary trees (`profileDelta_tree_rooted_eq`,
     `profileDelta_tree_unrooted_eq`).
   - Profile edge weight $w_{ij} = \lVert \Delta_{i,:} - \Delta_{j,:} \rVert_1$
     (`profileDistWeight`), metric properties, strict cherry separation ($w_{ab} = 3/2 < 7/4
     \le w_{ac}$ whenever $(a, b)$ is a cherry and $(a, c)$ is not, for both rooted and unrooted
     trees), and minimum-weight `L`-matching optimality (`pRounding_matching_cherries_of_min`,
     `exists_cherry_matching_of_card_le`).

## Main declarations

- `Papers.arxiv_2604_12164.recoverClusterMatrix`,
  `Papers.arxiv_2604_12164.recoverClusterMatrix_posSemidef`,
  `Papers.arxiv_2604_12164.recoverClusterMatrix_mem_Icc`,
  `Papers.arxiv_2604_12164.recoverClusterMatrix_tree_eq`,
  `Papers.arxiv_2604_12164.inseparabilityCount`,
  `Papers.arxiv_2604_12164.inseparabilityCount_tree_eq`,
  `Papers.arxiv_2604_12164.sRounding_cherry_of_max_inseparabilityCount`,
  `Papers.arxiv_2604_12164.sRounding_cherry_of_max_inseparabilityCount_unrooted`,
  `Papers.arxiv_2604_12164.sRounding_three_witness`.
- `Papers.arxiv_2604_12164.profileDelta`, `Papers.arxiv_2604_12164.profileDelta_posSemidef`,
  `Papers.arxiv_2604_12164.profileDelta_tree_rooted_eq`,
  `Papers.arxiv_2604_12164.profileDelta_tree_unrooted_eq`,
  `Papers.arxiv_2604_12164.profileDistWeight`,
  `Papers.arxiv_2604_12164.profileDistWeight_cherry_rooted_eq`,
  `Papers.arxiv_2604_12164.profileDistWeight_noncherry_rooted_ge`,
  `Papers.arxiv_2604_12164.profileDistWeight_cherry_lt_noncherry_rooted`,
  `Papers.arxiv_2604_12164.profileDistWeight_cherry_unrooted_eq`,
  `Papers.arxiv_2604_12164.profileDistWeight_noncherry_unrooted_ge`,
  `Papers.arxiv_2604_12164.profileDistWeight_cherry_lt_noncherry_unrooted`,
  `Papers.arxiv_2604_12164.IsMatching`,
  `Papers.arxiv_2604_12164.pRounding_matching_cherries_of_min`,
  `Papers.arxiv_2604_12164.pRounding_matching_cherries_of_min_unrooted`,
  `Papers.arxiv_2604_12164.exists_cherry_matching_of_card_le`,
  `Papers.arxiv_2604_12164.exists_cherry_matching_of_card_le_unrooted`.

## Source correspondence

- `main.tex` (`arXiv:2604.12164v1`):
  - Section 2.3 (L369–375): `recoverClusterMatrix`, `inseparabilityCount`,
    `sRounding_cherry_of_max_inseparabilityCount`.
  - Section 2.3 (L376–390): `profileDelta`, `profileDistWeight`,
    `profileDelta_tree_rooted_eq`, `profileDelta_tree_unrooted_eq`,
    `profileDistWeight_cherry_rooted_eq`, `profileDistWeight_noncherry_rooted_ge`,
    `pRounding_matching_cherries_of_min`, `exists_cherry_matching_of_card_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_12164

open scoped Matrix

/-! ### 1. Separability Rounding (`s`-rounding, `main.tex:369-375`) -/

section SRounding

/-- Recovered level-`k` clade co-membership matrix $B^{(k)}_{ij} = Y^{(k)}_{ij} /
\sqrt{Z_{ii} Z_{jj}}$. -/
@[expose] noncomputable def recoverClusterMatrix {n : ℕ} (Z Yk : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Yk i j / Real.sqrt (Z i i * Z j j)

lemma recoverClusterMatrix_def {n : ℕ} (Z Yk : Matrix (Fin n) (Fin n) ℝ) :
    recoverClusterMatrix Z Yk = Matrix.of fun i j ↦ Yk i j / Real.sqrt (Z i i * Z j j) := rfl

@[simp]
lemma recoverClusterMatrix_apply {n : ℕ} (Z Yk : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    recoverClusterMatrix Z Yk i j = Yk i j / Real.sqrt (Z i i * Z j j) := rfl

/-- The recovered cluster matrix is positive semidefinite whenever `Z` and `Yk` are PSD, since it
is the symmetric congruence `Sᴴ * Yk * S` with `S = diag((√(Z_{ii}))⁻¹)`. -/
theorem recoverClusterMatrix_posSemidef {n : ℕ} {Z Yk : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.PosSemidef) (hY : Yk.PosSemidef) :
    (recoverClusterMatrix Z Yk).PosSemidef := by
  let d : Fin n → ℝ := fun i ↦ (Real.sqrt (Z i i))⁻¹
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hdiag : ∀ i, 0 ≤ Z i i := fun i ↦ hZ.diag_nonneg
  have hcong : recoverClusterMatrix Z Yk = Sᴴ * Yk * S := by
    ext i j
    have hS : Sᴴ = S := by
      ext r c
      by_cases hrc : r = c <;> simp [S, hrc, eq_comm]
    rw [recoverClusterMatrix_apply, Matrix.mul_assoc, hS]
    simp only [S, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [Real.sqrt_mul (hdiag i), div_eq_mul_inv, mul_inv]
    ring
  rw [hcong]
  exact hY.conjTranspose_mul_mul_same S

/-- On every feasible solution of `IsBMEFeasible n K`, all recovered cluster entries lie in
`[0, 1]`. -/
theorem recoverClusterMatrix_mem_Icc {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hfeas : IsBMEFeasible n K P Z Y) (k : Fin (K + 1)) (i j : Fin n) :
    recoverClusterMatrix Z (Y k) i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos := (isBMEFeasible_isMcCormickEnv hfeas).1
  have hZpsd := hfeas.Z_posSemidef
  have hZnn := hfeas.Z_nonneg
  have hYnn := hfeas.Y_nonneg
  have hleZ := hfeas.Y_le_Z
  have hden_pos : 0 < Real.sqrt (Z i i * Z j j) :=
    Real.sqrt_pos.mpr (mul_pos (hpos i).2 (hpos j).2)
  rw [recoverClusterMatrix_apply]
  refine ⟨div_nonneg (hYnn k i j) hden_pos.le, ?_⟩
  rw [div_le_one hden_pos]
  have hsq : (Z i j) ^ 2 ≤ Z i i * Z j j := posSemidef_sq_entry_le hZpsd i j
  have hZ_sqrt : Z i j ≤ Real.sqrt (Z i i * Z j j) := by
    calc Z i j = Real.sqrt ((Z i j) ^ 2) := (Real.sqrt_sq (hZnn i j)).symm
      _ ≤ Real.sqrt (Z i i * Z j j) := Real.sqrt_le_sqrt hsq
  exact (hleZ k i j).trans hZ_sqrt

/-- On exact tree solutions `(treeZ t leaf, treeY t K leaf)`, `recoverClusterMatrix` recovers
`clusterMatrix t k.1 leaf` verbatim. -/
theorem recoverClusterMatrix_tree_eq {α : Type*} [DecidableEq α] {n K : ℕ}
    (t : BinaryTreeShape α) (leaf : Fin n → α) (k : Fin (K + 1)) :
    recoverClusterMatrix (treeZ t leaf) (treeY t K leaf k) = clusterMatrix t k.1 leaf := by
  ext i j
  have hi := dyadicWeight_pos t leaf i
  have hj := dyadicWeight_pos t leaf j
  rw [recoverClusterMatrix_apply]
  simp only [treeY_apply, treeZ_apply]
  have hsqrt : Real.sqrt ((dyadicWeight t leaf i * dyadicWeight t leaf i) *
      (dyadicWeight t leaf j * dyadicWeight t leaf j)) =
      dyadicWeight t leaf i * dyadicWeight t leaf j := by
    rw [show (dyadicWeight t leaf i * dyadicWeight t leaf i) *
        (dyadicWeight t leaf j * dyadicWeight t leaf j) =
        (dyadicWeight t leaf i * dyadicWeight t leaf j) ^ 2 by ring]
    exact Real.sqrt_sq (mul_pos hi hj).le
  rw [hsqrt]
  have hne : dyadicWeight t leaf i * dyadicWeight t leaf j ≠ 0 := (mul_pos hi hj).ne'
  field_simp [hne]

/-- Finset of distinct ordered taxon pairs `(u, v)` with `u ≠ v`. -/
@[expose] def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

lemma nonempty_offDiagPairs {n : ℕ} (hn : 2 ≤ n) : (offDiagPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagPairs, Fin.ext_iff]

/-- Maximum off-diagonal entry $\max_{u \ne v} M_{uv}$ (returning `0` if `n < 2`). -/
@[expose] noncomputable def offDiagMax {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : (offDiagPairs n).Nonempty then (offDiagPairs n).sup' h fun p ↦ M p.1 p.2 else 0

lemma offDiagMax_eq_sup' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : (offDiagPairs n).Nonempty) :
    offDiagMax M = (offDiagPairs n).sup' h fun p ↦ M p.1 p.2 := by
  simp [offDiagMax, h]

lemma le_offDiagMax {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {u v : Fin n} (huv : u ≠ v) :
    M u v ≤ offDiagMax M := by
  have hmem : (u, v) ∈ offDiagPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩
  have hne : (offDiagPairs n).Nonempty := ⟨(u, v), hmem⟩
  rw [offDiagMax_eq_sup' hne]
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) hmem

/-- Separability rounding score $C_{ij} = \lvert\{k : B^{(k)}_{ij} = \max_{u \ne v} B^{(k)}_{uv}\}
\rvert$ (`main.tex:371-374`). -/
@[expose] noncomputable def inseparabilityCount {n K : ℕ}
    (B : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin (K + 1))).filter fun k ↦ B k i j = offDiagMax (B k)).card

lemma inseparabilityCount_def {n K : ℕ}
    (B : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    inseparabilityCount B i j =
      ((Finset.univ : Finset (Fin (K + 1))).filter fun k ↦ B k i j = offDiagMax (B k)).card :=
  rfl

theorem inseparabilityCount_symm {n K : ℕ}
    {B : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hsym : ∀ k i j, B k i j = B k j i) (i j : Fin n) :
    inseparabilityCount B i j = inseparabilityCount B j i := by
  simp only [inseparabilityCount_def, hsym]

/-- On an exact tree solution `(treeZ t leaf, treeY t K leaf)` with `2 ≤ n` and `treeHeight t ≤ K`,
the inseparability count $C_{ij}$ for `i ≠ j` equals $\sigma_{ij} + 1 + (K - \sigma_{\max})$. -/
theorem inseparabilityCount_tree_eq {α : Type*} [DecidableEq α] {n K : ℕ} (hn : 2 ≤ n)
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) {i j : Fin n} (hij : i ≠ j) :
    let B := fun k : Fin (K + 1) ↦ recoverClusterMatrix (treeZ t leaf) (treeY t K leaf k)
    let M : ℕ := (offDiagPairs n).sup' (nonempty_offDiagPairs hn) fun p ↦
      lcaDepth t (leaf p.1) (leaf p.2)
    inseparabilityCount B i j = lcaDepth t (leaf i) (leaf j) + 1 + (K - M) := by
  intro B M
  have hB : ∀ k : Fin (K + 1), B k = clusterMatrix t k.1 leaf := fun k ↦
    recoverClusterMatrix_tree_eq t leaf k
  have hne := nonempty_offDiagPairs hn
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup' hne fun p : Fin n × Fin n ↦
    lcaDepth t (leaf p.1) (leaf p.2)
  have hM_eq : M = lcaDepth t (leaf p₀.1) (leaf p₀.2) := hp₀_eq
  have hij_mem : (i, j) ∈ offDiagPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
  have hle_M : lcaDepth t (leaf i) (leaf j) ≤ M :=
    Finset.le_sup' (fun p : Fin n × Fin n ↦ lcaDepth t (leaf p.1) (leaf p.2)) hij_mem
  have hoffMax : ∀ k : Fin (K + 1), offDiagMax (B k) = if k.1 ≤ M then 1 else 0 := by
    intro k
    rw [offDiagMax_eq_sup' hne]
    by_cases hk : k.1 ≤ M
    · simp only [hk, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ fun p _ ↦ ?_
        rw [hB k, clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf]
        split_ifs <;> norm_num
      · calc (1 : ℝ) = B k p₀.1 p₀.2 := by
              rw [hB k, clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf]
              have hk0 : k.1 ≤ lcaDepth t (leaf p₀.1) (leaf p₀.2) := hM_eq ▸ hk
              simp [hk0]
          _ ≤ (offDiagPairs n).sup' hne fun p ↦ B k p.1 p.2 :=
              Finset.le_sup' (fun p : Fin n × Fin n ↦ B k p.1 p.2) hp₀
    · simp only [hk, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ fun p hp ↦ ?_
        have hle_p : lcaDepth t (leaf p.1) (leaf p.2) ≤ M :=
          Finset.le_sup' (fun q : Fin n × Fin n ↦ lcaDepth t (leaf q.1) (leaf q.2)) hp
        have hnk : ¬ (k.1 ≤ lcaDepth t (leaf p.1) (leaf p.2)) := fun h ↦ hk (h.trans hle_p)
        rw [hB k, clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf, ite_eq_right hnk]
      · calc (0 : ℝ) = B k i j := by
              have hnk : ¬ (k.1 ≤ lcaDepth t (leaf i) (leaf j)) := fun h ↦ hk (h.trans hle_M)
              rw [hB k, clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf, ite_eq_right hnk]
          _ ≤ (offDiagPairs n).sup' hne fun p ↦ B k p.1 p.2 :=
              Finset.le_sup' (fun p : Fin n × Fin n ↦ B k p.1 p.2) hij_mem
  have hfilter : ((Finset.univ : Finset (Fin (K + 1))).filter fun k ↦
      B k i j = offDiagMax (B k)) =
      ((Finset.univ : Finset (Fin (K + 1))).filter fun k ↦
        k.1 ≤ lcaDepth t (leaf i) (leaf j) ∨ M < k.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hoffMax, hB, clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf]
    by_cases h1 : k.1 ≤ lcaDepth t (leaf i) (leaf j) <;> by_cases h2 : k.1 ≤ M
    · simp [h1, h2]
    · omega
    · have hnm : ¬ (M < k.1) := by omega
      simp [h1, h2, hnm]
    · have hgt : M < k.1 := Nat.lt_of_not_ge h2
      simp [h1, h2, hgt]
  rw [inseparabilityCount_def, hfilter]
  have hbij : ((Finset.univ : Finset (Fin (K + 1))).filter fun k ↦
      k.1 ≤ lcaDepth t (leaf i) (leaf j) ∨ M < k.1).card =
      ((Finset.range (K + 1)).filter fun k : ℕ ↦
        k ≤ lcaDepth t (leaf i) (leaf j) ∨ M < k).card := by
    refine Finset.card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_)
      (fun a _ b _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
      exact ⟨k.2, hk⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
  rw [hbij]
  have hMK : M ≤ K := by
    rw [hM_eq]
    exact (lcaDepth_le_leafDepth_left hd (hleaf p₀.1) (hleaf p₀.2)).trans
      ((leafDepth_le_treeHeight hd (hleaf p₀.1)).trans hK)
  have hle_K : lcaDepth t (leaf i) (leaf j) ≤ K := hle_M.trans hMK
  have hsplit : (Finset.range (K + 1)).filter
      (fun k : ℕ ↦ k ≤ lcaDepth t (leaf i) (leaf j) ∨ M < k) =
      Finset.range (lcaDepth t (leaf i) (leaf j) + 1) ∪ Finset.Ico (M + 1) (K + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (lcaDepth t (leaf i) (leaf j) + 1))
      (Finset.Ico (M + 1) (K + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
  omega

private lemma one_le_length_leafLabels {α : Type*} (t : BinaryTreeShape α) :
    1 ≤ t.leafLabels.length := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rw [BinaryTreeShape.leafLabels_branch, List.length_append]
    omega

private lemma exists_distinct_leaves_of_branch {α : Type*} (l r : BinaryTreeShape α)
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) :
    ∃ x ∈ (.branch l r : BinaryTreeShape α).leafLabels,
      ∃ y ∈ (.branch l r : BinaryTreeShape α).leafLabels, x ≠ y := by
  have hlpos : 0 < l.leafLabels.length := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (one_le_length_leafLabels l)
  have hrpos : 0 < r.leafLabels.length := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (one_le_length_leafLabels r)
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlpos
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hrpos
  rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
  have hne : x ≠ y := fun h ↦ hd.2.2 x hx y hy h
  exact ⟨x, BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hx,
    y, BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hy, hne⟩

/-- On any duplicate-free binary tree shape, any pair of distinct leaves maximizing `lcaDepth`
forms a cherry of `t`. -/
theorem mem_cherries_of_max_lcaDepth {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels)
    (hab : a ≠ b) (hmax : ∀ x ∈ t.leafLabels, ∀ y ∈ t.leafLabels, x ≠ y →
      lcaDepth t x y ≤ lcaDepth t a b) :
    ({a, b} : Finset α) ∈ t.cherries := by
  induction t with
  | leaf c =>
    rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
        BinaryTreeShape.leafLabels_leaf, List.singleton_append, List.mem_cons,
        List.mem_singleton] at ha hb
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact Finset.pair_comm a b
      · exact absurd rfl hab
    · have hl_or_hr : (∃ x₁ x₂, l = .branch x₁ x₂) ∨ (∃ y₁ y₂, r = .branch y₁ y₂) := by
        cases l with
        | leaf x =>
          cases r with
          | leaf y => exact absurd ⟨x, y, rfl, rfl⟩ hch
          | branch y₁ y₂ => exact Or.inr ⟨y₁, y₂, rfl⟩
        | branch x₁ x₂ => exact Or.inl ⟨x₁, x₂, rfl⟩
      have h1 : 1 ≤ lcaDepth (.branch l r) a b := by
        rcases hl_or_hr with ⟨x₁, x₂, rfl⟩ | ⟨y₁, y₂, rfl⟩
        · obtain ⟨u, hu, v, hv, huv⟩ := exists_distinct_leaves_of_branch x₁ x₂ hd'.1
          have hle := hmax u (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hu)
            v (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hv) huv
          rw [lcaDepth_branch_left hu hv] at hle
          omega
        · obtain ⟨u, hu, v, hv, huv⟩ := exists_distinct_leaves_of_branch y₁ y₂ hd'.2.1
          have hle := hmax u (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hu)
            v (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hv) huv
          rw [lcaDepth_branch_right hd hu hv] at hle
          omega
      rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha hb
      rcases ha with hal | har <;> rcases hb with hbl | hbr
      · refine BinaryTreeShape.cherries_left_subset l r (ihl hd'.1 hal hbl fun x hx y hy hxy ↦ ?_)
        have hle := hmax x (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hx)
          y (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_left _ hy) hxy
        rw [lcaDepth_branch_left hx hy, lcaDepth_branch_left hal hbl] at hle
        omega
      · rw [lcaDepth_branch_left_right hd hal hbr] at h1
        omega
      · rw [lcaDepth_branch_right_left hd har hbl] at h1
        omega
      · refine BinaryTreeShape.cherries_right_subset l r
          (ihr hd'.2.1 har hbr fun x hx y hy hxy ↦ ?_)
        have hle := hmax x (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hx)
          y (BinaryTreeShape.leafLabels_branch _ _ ▸ List.mem_append_right _ hy) hxy
        rw [lcaDepth_branch_right hd hx hy, lcaDepth_branch_right hd har hbr] at hle
        omega

/-- On an exact tree SDP solution with bijective leaf map `leaf : Fin n → α`, every distinct pair
`(i, j)` maximizing the $s$-rounding score $C_{ij}$ (`inseparabilityCount`) corresponds to an
actual cherry `{leaf i, leaf j} ∈ t.cherries`. -/
theorem sRounding_cherry_of_max_inseparabilityCount {α : Type*} [DecidableEq α] {n K : ℕ}
    (hn : 2 ≤ n) {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (hinj : Function.Injective leaf) (hsurj : ∀ a ∈ t.leafLabels, ∃ i, leaf i = a)
    {i j : Fin n} (hij : i ≠ j)
    (hmax : ∀ u v : Fin n, u ≠ v →
      inseparabilityCount (fun k : Fin (K + 1) ↦
        recoverClusterMatrix (treeZ t leaf) (treeY t K leaf k)) u v ≤
      inseparabilityCount (fun k : Fin (K + 1) ↦
        recoverClusterMatrix (treeZ t leaf) (treeY t K leaf k)) i j) :
    ({leaf i, leaf j} : Finset α) ∈ t.cherries := by
  refine mem_cherries_of_max_lcaDepth hd (hleaf i) (hleaf j) (hinj.ne hij)
    fun x hx y hy hxy ↦ ?_
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  have huv : u ≠ v := fun h ↦ hxy (congrArg leaf h)
  have h1 := inseparabilityCount_tree_eq hn hd hK hleaf huv
  have h2 := inseparabilityCount_tree_eq hn hd hK hleaf hij
  have hle := hmax u v huv
  dsimp only at h1 h2
  omega

/-- Concrete `n = 3`, `K = 2` witness: on `((1), (2, 3))`, $s$-rounding gives $C_{1,2} = 3 > 2 =
C_{0,1} = C_{0,2}$, uniquely selecting the cherry `{2, 3}`. -/
theorem sRounding_three_witness :
    let T : PhylogeneticTree 2 := ⟨.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3)), by decide⟩
    let B := fun k : Fin 3 ↦ recoverClusterMatrix (treeZ T.val (stdLeaf 2))
      (treeY T.val 2 (stdLeaf 2) k)
    inseparabilityCount B 1 2 = 3 ∧
      inseparabilityCount B 0 1 = 2 ∧
      inseparabilityCount B 0 2 = 2 := by
  intro T B
  have hK : treeHeight T.val ≤ 2 := (treeHeight_le_numBranches T.val).trans_eq T.numBranches_eq
  have h12 := inseparabilityCount_tree_eq (by omega : 2 ≤ 3) T.nodup_leafLabels hK
    (stdLeaf_mem_leafLabels T) (by decide : (1 : Fin 3) ≠ 2)
  have h01 := inseparabilityCount_tree_eq (by omega : 2 ≤ 3) T.nodup_leafLabels hK
    (stdLeaf_mem_leafLabels T) (by decide : (0 : Fin 3) ≠ 1)
  have h02 := inseparabilityCount_tree_eq (by omega : 2 ≤ 3) T.nodup_leafLabels hK
    (stdLeaf_mem_leafLabels T) (by decide : (0 : Fin 3) ≠ 2)
  dsimp only at h12 h01 h02
  have hlca12 : lcaDepth T.val (stdLeaf 2 1) (stdLeaf 2 2) = 1 := by decide
  have hlca01 : lcaDepth T.val (stdLeaf 2 0) (stdLeaf 2 1) = 0 := by decide
  have hlca02 : lcaDepth T.val (stdLeaf 2 0) (stdLeaf 2 2) = 0 := by decide
  have hM : (offDiagPairs 3).sup' (nonempty_offDiagPairs (by omega : 2 ≤ 3))
      (fun p ↦ lcaDepth T.val (stdLeaf 2 p.1) (stdLeaf 2 p.2)) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (nonempty_offDiagPairs (by omega : 2 ≤ 3)) _ fun p hp ↦ ?_
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> first | (exfalso; revert hp; decide) | decide
    · calc (1 : ℕ) = lcaDepth T.val (stdLeaf 2 1) (stdLeaf 2 2) := hlca12.symm
        _ ≤ _ := Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦
              lcaDepth T.val (stdLeaf 2 p.1) (stdLeaf 2 p.2))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ ((1 : Fin 3), (2 : Fin 3)), by decide⟩)
  rw [hM, hlca12] at h12
  rw [hM, hlca01] at h01
  rw [hM, hlca02] at h02
  exact ⟨h12, h01, h02⟩

/-- Unrooted $s$-rounding cherry guarantee: on any full binary unrooted tree `T` with at least
three vertices rooted along an internal edge `u ~ v` (`T.degree u = 3`, `T.degree v = 3`), any
distinct pair `(i, j)` maximizing the level-inseparability count $C_{ij}$ forms a cherry
(`T.dist (leaf i) (leaf j) = 2`). -/
theorem sRounding_cherry_of_max_inseparabilityCount_unrooted {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    (hcard : 3 ≤ Fintype.card V) {u v : V} (hadj : T.Adj u v) (hu3 : T.degree u = 3)
    (hv3 : T.degree v = 3) {n K : ℕ} (hn : 2 ≤ n)
    (hK : treeHeight (rootShape hfull hadj) ≤ K) {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (hinj : Function.Injective leaf)
    (hsurj : ∀ a ∈ T.leaves, ∃ i, leaf i = a) {i j : Fin n} (hij : i ≠ j)
    (hmax : ∀ u' v' : Fin n, u' ≠ v' →
      inseparabilityCount (fun k : Fin (K + 1) ↦
        recoverClusterMatrix (treeZ (rootShape hfull hadj) leaf)
          (treeY (rootShape hfull hadj) K leaf k)) u' v' ≤
      inseparabilityCount (fun k : Fin (K + 1) ↦
        recoverClusterMatrix (treeZ (rootShape hfull hadj) leaf)
          (treeY (rootShape hfull hadj) K leaf k)) i j) :
    T.dist (leaf i) (leaf j) = 2 := by
  have hcher : ({leaf i, leaf j} : Finset V) ∈ (rootShape hfull hadj).cherries :=
    sRounding_cherry_of_max_inseparabilityCount hn (nodup_leafLabels_rootShape hfull hadj) hK
      (fun r ↦ (mem_leafLabels_rootShape_iff hfull hadj).mpr (hleaf r)) hinj
      (fun a ha ↦ hsurj a ((mem_leafLabels_rootShape_iff hfull hadj).mp ha)) hij hmax
  exact ((mem_cherries_rootShape_iff hfull hcard hadj hu3 hv3).mp hcher).2.2.2

end SRounding

/-! ### 2. Profile Rounding (`p`-rounding, `main.tex:376-390`) -/

section PRounding

/-- Profile matrix $\Delta = \sum_{k=0}^K \beta_k Y^{(k)}$ (`main.tex:377`). -/
@[expose] def profileDelta {n K : ℕ} (beta : ℕ → ℝ)
    (Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin (K + 1), beta k.1 • Y k

lemma profileDelta_def {n K : ℕ} (beta : ℕ → ℝ)
    (Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) :
    profileDelta beta Y = ∑ k : Fin (K + 1), beta k.1 • Y k := rfl

lemma profileDelta_apply {n K : ℕ} (beta : ℕ → ℝ)
    (Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    profileDelta beta Y i j = ∑ k : Fin (K + 1), beta k.1 * Y k i j := by
  simp [profileDelta_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The profile matrix $\Delta$ is positive semidefinite whenever $\beta_k \ge 0$ and each
$Y^{(k)} \succeq 0$. -/
theorem profileDelta_posSemidef {n K : ℕ} {beta : ℕ → ℝ} (hbeta : ∀ k, 0 ≤ beta k)
    {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ} (hY : ∀ k, (Y k).PosSemidef) :
    (profileDelta beta Y).PosSemidef := by
  rw [profileDelta_def]
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ (hY k).smul (hbeta k.1)

/-- The profile matrix $\Delta$ has nonnegative entries on every feasible SDP solution when
`∀ k, 0 ≤ beta k`. -/
theorem profileDelta_nonneg {n K : ℕ} {beta : ℕ → ℝ} (hbeta : ∀ k, 0 ≤ beta k)
    {P : Matrix (Fin n) (Fin K) ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ} (hfeas : IsBMEFeasible n K P Z Y)
    (i j : Fin n) : 0 ≤ profileDelta beta Y i j := by
  have hYnn := hfeas.Y_nonneg
  rw [profileDelta_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hbeta k.1) (hYnn k i j)

/-- Exact binary-solution identity (`main.tex:379-384`): on a rooted tree `t` of height `≤ K`,
$\Delta_{ij} = \zeta_i \zeta_j \Sigma_{ij} = 2^{-\delta_{ij}}$. -/
theorem profileDelta_tree_rooted_eq {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {leaf : Fin n → α}
    (hleaf : ∀ i, leaf i ∈ t.leafLabels) (hK : treeHeight t ≤ K) (i j : Fin n) :
    profileDelta rootedBeta (treeY t K leaf) i j =
      (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf j) : ℤ)) := by
  rw [profileDelta_apply]
  have hsig := congrFun (congrFun (sigmaMatrix_eq_sum_clusterMatrix hd hleaf hK) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hsig
  calc ∑ k : Fin (K + 1), rootedBeta k.1 * treeY t K leaf k i j
      = ∑ k : Fin (K + 1),
          (dyadicWeight t leaf i * dyadicWeight t leaf j) *
            (rootedBeta k.1 * clusterMatrix t k.1 leaf i j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [treeY_apply]
          ring
    _ = (dyadicWeight t leaf i * dyadicWeight t leaf j) *
          ∑ k : Fin (K + 1), rootedBeta k.1 * clusterMatrix t k.1 leaf i j := by
          rw [← Finset.mul_sum]
    _ = dyadicWeight t leaf i * dyadicWeight t leaf j * sigmaMatrix t leaf i j := by rw [← hsig]
    _ = (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf j) : ℤ)) :=
          dyadicWeight_mul_sigmaMatrix_eq hd hleaf i j

/-- Exact unrooted identity: for any full binary unrooted tree `T` rooted along edge `u ~ v`,
$\Delta_{ij} = 2^{-\delta_T(i, j)}$. -/
theorem profileDelta_tree_unrooted_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {u v : V} (hadj : T.Adj u v) {n K : ℕ} {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (hK : treeHeight (rootShape hfull hadj) ≤ K)
    (i j : Fin n) :
    profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf) i j =
      (2 : ℝ) ^ (-(T.dist (leaf i) (leaf j) : ℤ)) := by
  let e_ij : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0
  have h := sdpBmeObj_tree_eq_unrooted hfull hadj hleaf e_ij hK
  have hL : sdpBmeObj e_ij unrootedBeta (treeY (rootShape hfull hadj) K leaf) =
      profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf) i j := by
    rw [sdpBmeObj_def, profileDelta_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sdpObj_eq_sum]
    have hsum : ∑ r : Fin n, ∑ c : Fin n, e_ij r c * treeY (rootShape hfull hadj) K leaf k r c =
        treeY (rootShape hfull hadj) K leaf k i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [e_ij]
        · intro c _ hcj; simp [e_ij, hcj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      · intro r _ hri
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp [e_ij, hri]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hsum]
  have hR : bmeObjUnrooted T leaf e_ij = (2 : ℝ) ^ (-(T.dist (leaf i) (leaf j) : ℤ)) := by
    rw [bmeObjUnrooted_def]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [e_ij]
      · intro c _ hcj; simp [e_ij, hcj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · intro r _ hri
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [e_ij, hri]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  linarith

/-- Edge weight $w_{ij} = \lVert \Delta_{i,:} - \Delta_{j,:} \rVert_1 = \sum_{u=1}^n \lvert
\Delta_{iu} - \Delta_{ju} \rvert$ in the profile-rounding graph $G_\Delta$ (`main.tex:388`). -/
@[expose] def profileDistWeight {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ u : Fin n, |Δ i u - Δ j u|

lemma profileDistWeight_def {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    profileDistWeight Δ i j = ∑ u : Fin n, |Δ i u - Δ j u| := rfl

theorem profileDistWeight_nonneg {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ profileDistWeight Δ i j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem profileDistWeight_self {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    profileDistWeight Δ i i = 0 := by
  simp [profileDistWeight_def]

theorem profileDistWeight_comm {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    profileDistWeight Δ i j = profileDistWeight Δ j i := by
  refine Finset.sum_congr rfl fun u _ ↦ abs_sub_comm _ _

theorem profileDistWeight_triangle {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n) :
    profileDistWeight Δ i k ≤ profileDistWeight Δ i j + profileDistWeight Δ j k := by
  rw [profileDistWeight_def, profileDistWeight_def, profileDistWeight_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ ↦ abs_sub_le (Δ i u) (Δ j u) (Δ k u)

private lemma pair_eq_pair_iff_cases {α : Type*} [DecidableEq α] {x y a b : α}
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

private lemma leafDepth_eq_of_mem_cherries {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b : α} (hab : a ≠ b) (hc : ({a, b} : Finset α) ∈ t.cherries) :
    t.leafDepth a = t.leafDepth b := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hc
      rcases pair_eq_pair_iff_cases hab hc.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [BinaryTreeShape.leafDepth_branch_of_mem_left (by simp),
          BinaryTreeShape.leafDepth_branch_of_mem_right hd (by simp)]
        simp
      · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd (by simp),
          BinaryTreeShape.leafDepth_branch_of_mem_left (by simp)]
        simp
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rcases hc with hcl | hcr
      · have hmem := BinaryTreeShape.subset_leafLabels_of_mem_cherries hcl
        have hal : a ∈ l.leafLabels := List.mem_toFinset.mp (hmem (Finset.mem_insert_self a {b}))
        have hbl : b ∈ l.leafLabels :=
          List.mem_toFinset.mp (hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        rw [BinaryTreeShape.leafDepth_branch_of_mem_left hal,
          BinaryTreeShape.leafDepth_branch_of_mem_left hbl, ihl hd'.1 hcl]
      · have hmem := BinaryTreeShape.subset_leafLabels_of_mem_cherries hcr
        have har : a ∈ r.leafLabels := List.mem_toFinset.mp (hmem (Finset.mem_insert_self a {b}))
        have hbr : b ∈ r.leafLabels :=
          List.mem_toFinset.mp (hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd har,
          BinaryTreeShape.leafDepth_branch_of_mem_right hd hbr, ihr hd'.2.1 hcr]

private lemma leafDist_cherry_eq {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b : α} (hab : a ≠ b) (hc : ({a, b} : Finset α) ∈ t.cherries) :
    t.leafDist a b = 2 ∧
      ∀ x ∈ t.leafLabels, x ≠ a → x ≠ b → t.leafDist a x = t.leafDist b x := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hc
      have hset := pair_eq_pair_iff_cases hab hc.symm
      refine ⟨?_, fun u hu hua hub ↦ ?_⟩
      · rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [BinaryTreeShape.leafDist_branch_left_right hd (by simp) (by simp)]; simp
        · rw [BinaryTreeShape.leafDist_branch_right_left hd (by simp) (by simp)]; simp
      · rw [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
          BinaryTreeShape.leafLabels_leaf] at hu
        rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hu <;> tauto
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rcases hc with hcl | hcr
      · have hmem := BinaryTreeShape.subset_leafLabels_of_mem_cherries hcl
        have hal : a ∈ l.leafLabels := List.mem_toFinset.mp (hmem (Finset.mem_insert_self a {b}))
        have hbl : b ∈ l.leafLabels :=
          List.mem_toFinset.mp (hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        obtain ⟨h2, heq⟩ := ihl hd'.1 hcl
        refine ⟨by rw [BinaryTreeShape.leafDist_branch_left_left hal hbl, h2],
          fun x hx hxa hxb ↦ ?_⟩
        rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
        rcases hx with hxl | hxr
        · rw [BinaryTreeShape.leafDist_branch_left_left hal hxl,
            BinaryTreeShape.leafDist_branch_left_left hbl hxl, heq x hxl hxa hxb]
        · rw [BinaryTreeShape.leafDist_branch_left_right hd hal hxr,
            BinaryTreeShape.leafDist_branch_left_right hd hbl hxr,
            leafDepth_eq_of_mem_cherries hd'.1 hab hcl]
      · have hmem := BinaryTreeShape.subset_leafLabels_of_mem_cherries hcr
        have har : a ∈ r.leafLabels := List.mem_toFinset.mp (hmem (Finset.mem_insert_self a {b}))
        have hbr : b ∈ r.leafLabels :=
          List.mem_toFinset.mp (hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        obtain ⟨h2, heq⟩ := ihr hd'.2.1 hcr
        refine ⟨by rw [BinaryTreeShape.leafDist_branch_right_right hd har hbr, h2],
          fun x hx hxa hxb ↦ ?_⟩
        rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
        rcases hx with hxl | hxr
        · rw [BinaryTreeShape.leafDist_branch_right_left hd har hxl,
            BinaryTreeShape.leafDist_branch_right_left hd hbr hxl,
            leafDepth_eq_of_mem_cherries hd'.2.1 hab hcr]
        · rw [BinaryTreeShape.leafDist_branch_right_right hd har hxr,
            BinaryTreeShape.leafDist_branch_right_right hd hbr hxr, heq x hxr hxa hxb]

private lemma three_le_leafDist_of_not_mem_cherries {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {a c : α} (ha : a ∈ t.leafLabels)
    (hc : c ∈ t.leafLabels) (hac : a ≠ c) (hnc : ({a, c} : Finset α) ∉ t.cherries) :
    3 ≤ t.leafDist a c := by
  induction t with
  | leaf b =>
    rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha hc
    exact absurd (ha.trans hc.symm) hac
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
        BinaryTreeShape.leafLabels_leaf, List.singleton_append, List.mem_cons,
        List.mem_singleton] at ha hc
      exfalso
      apply hnc
      rw [BinaryTreeShape.cherries_cherry, Finset.mem_singleton]
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exact absurd rfl hac
      · rfl
      · exact Finset.pair_comm a c
      · exact absurd rfl hac
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union, not_or] at hnc
      rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha hc
      rcases ha with hal | har <;> rcases hc with hcl | hcr
      · rw [BinaryTreeShape.leafDist_branch_left_left hal hcl]
        exact ihl hd'.1 hal hcl hnc.1
      · rw [BinaryTreeShape.leafDist_branch_left_right hd hal hcr]
        cases l with
        | leaf x =>
          cases r with
          | leaf y => exact absurd ⟨x, y, rfl, rfl⟩ hch
          | branch y₁ y₂ =>
            have hr1 := one_le_leafDepth_of_one_le_numBranches (t := .branch y₁ y₂)
              (by rw [BinaryTreeShape.numBranches_branch]; omega) c
            omega
        | branch x₁ x₂ =>
          have hl1 := one_le_leafDepth_of_one_le_numBranches (t := .branch x₁ x₂)
            (by rw [BinaryTreeShape.numBranches_branch]; omega) a
          omega
      · rw [BinaryTreeShape.leafDist_branch_right_left hd har hcl]
        cases l with
        | leaf x =>
          cases r with
          | leaf y => exact absurd ⟨x, y, rfl, rfl⟩ hch
          | branch y₁ y₂ =>
            have hr1 := one_le_leafDepth_of_one_le_numBranches (t := .branch y₁ y₂)
              (by rw [BinaryTreeShape.numBranches_branch]; omega) a
            omega
        | branch x₁ x₂ =>
          have hl1 := one_le_leafDepth_of_one_le_numBranches (t := .branch x₁ x₂)
            (by rw [BinaryTreeShape.numBranches_branch]; omega) c
          omega
      · rw [BinaryTreeShape.leafDist_branch_right_right hd har hcr]
        exact ihr hd'.2.1 har hcr hnc.2

/-- Exact profile-rounding edge weight for a rooted cherry: `w_{ij} = 3 / 2` whenever
`{leaf i, leaf j} ∈ t.cherries`. -/
theorem profileDistWeight_cherry_rooted_eq {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (hinj : Function.Injective leaf) {i j : Fin n} (hij : i ≠ j)
    (hcherry : ({leaf i, leaf j} : Finset α) ∈ t.cherries) :
    profileDistWeight (profileDelta rootedBeta (treeY t K leaf)) i j = (3 / 2 : ℝ) := by
  let Δ := profileDelta rootedBeta (treeY t K leaf)
  have hΔ : ∀ u v, Δ u v = (2 : ℝ) ^ (-(t.leafDist (leaf u) (leaf v) : ℤ)) :=
    profileDelta_tree_rooted_eq hd hleaf hK
  obtain ⟨hdist2, heq⟩ := leafDist_cherry_eq hd (hinj.ne hij) hcherry
  change profileDistWeight Δ i j = (3 / 2 : ℝ)
  rw [profileDistWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, |Δ i u - Δ j u| = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huj : u ≠ j := (Finset.mem_erase.mp hu).1
    have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    rw [hΔ i u, hΔ j u, heq (leaf u) (hleaf u) (hinj.ne hui) (hinj.ne huj), sub_self, abs_zero]
  rw [hrest, add_zero, hΔ i i, hΔ j i, hΔ i j, hΔ j j]
  rw [BinaryTreeShape.leafDist_self (hleaf i), BinaryTreeShape.leafDist_self (hleaf j),
    BinaryTreeShape.leafDist_comm hd (hleaf j) (hleaf i), hdist2]
  norm_num

/-- Non-cherry lower bound in profile rounding (`main.tex:388-389`): `7 / 4 ≤ w_{ik}` whenever
`{leaf i, leaf k} ∉ t.cherries`. -/
theorem profileDistWeight_noncherry_rooted_ge {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) {i k : Fin n} (hik : i ≠ k)
    (hne : leaf i ≠ leaf k) (hnc : ({leaf i, leaf k} : Finset α) ∉ t.cherries) :
    (7 / 4 : ℝ) ≤ profileDistWeight (profileDelta rootedBeta (treeY t K leaf)) i k := by
  let Δ := profileDelta rootedBeta (treeY t K leaf)
  have hΔ : ∀ u v, Δ u v = (2 : ℝ) ^ (-(t.leafDist (leaf u) (leaf v) : ℤ)) :=
    profileDelta_tree_rooted_eq hd hleaf hK
  have h3 : 3 ≤ t.leafDist (leaf i) (leaf k) :=
    three_le_leafDist_of_not_mem_cherries hd (hleaf i) (hleaf k) hne hnc
  have hle : (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf k) : ℤ)) ≤ (1 / 8 : ℝ) := by
    have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
    rw [h8]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  change (7 / 4 : ℝ) ≤ profileDistWeight Δ i k
  rw [profileDistWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase _ _ hk_mem]
  have hrest_nn : 0 ≤ ∑ u ∈ (Finset.univ.erase i).erase k, |Δ i u - Δ k u| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : (7 / 8 : ℝ) ≤ |Δ i i - Δ k i| := by
    rw [hΔ i i, hΔ k i, BinaryTreeShape.leafDist_self (hleaf i),
      BinaryTreeShape.leafDist_comm hd (hleaf k) (hleaf i)]
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    exact (by linarith : (7 / 8 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf k) : ℤ))).trans
      (le_abs_self _)
  have h2 : (7 / 8 : ℝ) ≤ |Δ i k - Δ k k| := by
    rw [hΔ i k, hΔ k k, BinaryTreeShape.leafDist_self (hleaf k)]
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    exact (by linarith : (7 / 8 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf k) : ℤ))).trans
      (by simpa using neg_le_abs ((2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf k) : ℤ)) - 1))
  linarith

/-- Strict cherry separation under $p$-rounding on rooted binary trees: any cherry edge has
strictly smaller profile-graph weight (`3 / 2`) than every non-cherry pair (`≥ 7 / 4`). -/
theorem profileDistWeight_cherry_lt_noncherry_rooted {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (hinj : Function.Injective leaf) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hcherry : ({leaf i, leaf j} : Finset α) ∈ t.cherries)
    (hnc : ({leaf i, leaf k} : Finset α) ∉ t.cherries) :
    profileDistWeight (profileDelta rootedBeta (treeY t K leaf)) i j <
      profileDistWeight (profileDelta rootedBeta (treeY t K leaf)) i k := by
  have hL := profileDistWeight_cherry_rooted_eq hd hK hleaf hinj hij hcherry
  have hR := profileDistWeight_noncherry_rooted_ge hd hK hleaf hik (hinj.ne hik) hnc
  linarith

private lemma eq_of_degree_one_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {a p q : V} (ha : T.degree a = 1) (hp : T.Adj a p) (hq : T.Adj a q) :
    q = p := by
  have hp_mem : p ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset T a p).mpr hp
  have hq_mem : q ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset T a q).mpr hq
  rw [← T.card_neighborFinset_eq_degree] at ha
  exact Finset.card_le_one.mp (by omega) q hq_mem p hp_mem

private lemma unrooted_cherry_dist_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {a b : V} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hdist2 : T.dist a b = 2) :
    (∃ p : V, T.Adj a p ∧ T.Adj b p ∧ p ≠ a ∧ p ≠ b) ∧
      ∀ x : V, x ≠ a → x ≠ b → T.dist a x = T.dist b x := by
  let q := hT.uniquePath a b
  have hlen : q.length = 2 := (hT.uniquePath_length_eq_dist a b).trans hdist2
  have hp : ∃ p : V, T.Adj a p ∧ T.Adj b p ∧ p ≠ a ∧ p ≠ b := by
    cases hq : q with
    | nil => simp [hq] at hlen
    | cons h1 q1 =>
      cases q1 with
      | nil => simp [hq] at hlen
      | cons h2 q2 =>
        cases q2 with
        | nil => exact ⟨_, h1, h2.symm, h1.ne.symm, h2.ne⟩
        | cons _ _ => simp [hq] at hlen
  rcases hp with ⟨p, hap, hbp, hpa, hpb⟩
  refine ⟨⟨p, hap, hbp, hpa, hpb⟩, fun x hxa hxb ↦ ?_⟩
  have qa := hT.uniquePath a x
  have qb := hT.uniquePath b x
  have hqa_ne : ¬(hT.uniquePath a x).Nil := SimpleGraph.Walk.not_nil_of_ne hxa.symm
  have hqb_ne : ¬(hT.uniquePath b x).Nil := SimpleGraph.Walk.not_nil_of_ne hxb.symm
  have ha_snd : (hT.uniquePath a x).snd = p :=
    eq_of_degree_one_adj ha hap ((hT.uniquePath a x).adj_snd hqa_ne)
  have hb_snd : (hT.uniquePath b x).snd = p :=
    eq_of_degree_one_adj hb hbp ((hT.uniquePath b x).adj_snd hqb_ne)
  have hpa_mem : p ∈ (hT.uniquePath a x).support := by
    rw [← ha_snd]
    exact (hT.uniquePath a x).getVert_mem_support 1
  have hpb_mem : p ∈ (hT.uniquePath b x).support := by
    rw [← hb_snd]
    exact (hT.uniquePath b x).getVert_mem_support 1
  have hda := hT.dist_add_dist_eq_of_mem_uniquePath_support hpa_mem
  have hdb := hT.dist_add_dist_eq_of_mem_uniquePath_support hpb_mem
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hap] at hda
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hbp] at hdb
  omega

/-- Unrooted cherry characterization (`three_le_dist_of_leaves_of_dist_ne_two`): in any tree
with `3 ≤ Fintype.card V`, distinct leaves not at distance `2` satisfy `3 ≤ T.dist a b`. -/
theorem three_le_dist_of_leaves_of_dist_ne_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {a b : V}
    (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (hab : a ≠ b) (hne2 : T.dist a b ≠ 2) :
    3 ≤ T.dist a b := by
  classical
  have hpos : 0 < T.dist a b := hT.connected.pos_dist_of_ne hab
  by_contra hlt
  have h1 : T.dist a b = 1 := by omega
  have hadj : T.Adj a b := SimpleGraph.dist_eq_one_iff_adj.mp h1
  have hall : ∀ z : V, z = a ∨ z = b := by
    intro z
    by_cases hza : z = a
    · exact Or.inl hza
    · let q := hT.uniquePath a z
      have hq_ne : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hza)
      have ha_deg : T.degree a = 1 := SimpleGraph.mem_leaves_iff.mp ha
      have hsnd : q.snd = b := eq_of_degree_one_adj ha_deg hadj (q.adj_snd hq_ne)
      by_cases hzb : z = b
      · exact Or.inr hzb
      · have hqtail_ne : ¬q.tail.Nil := SimpleGraph.Walk.not_nil_of_ne (hsnd ▸ Ne.symm hzb)
        have hb_deg : T.degree b = 1 := SimpleGraph.mem_leaves_iff.mp hb
        have ht_snd : q.tail.snd = a :=
          eq_of_degree_one_adj hb_deg hadj.symm (hsnd ▸ q.tail.adj_snd hqtail_ne)
        have hnodup : q.support.Nodup := (hT.uniquePath_isPath a z).support_nodup
        rw [← SimpleGraph.Walk.cons_tail_eq q hq_ne, SimpleGraph.Walk.support_cons,
          List.nodup_cons] at hnodup
        have hmem : q.tail.snd ∈ q.tail.support := q.tail.getVert_mem_support 1
        rw [ht_snd] at hmem
        exact absurd hmem hnodup.1
  have hsub : (Finset.univ : Finset V) ⊆ {a, b} := fun z _ ↦ by
    rcases hall z with rfl | rfl <;> simp
  have hle := Finset.card_le_card hsub
  have hpair : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ] at hle
  omega

/-- Exact unrooted profile-rounding edge weight for a cherry (`T.dist (leaf i) (leaf j) = 2`):
`w_{ij} = 3 / 2`. -/
theorem profileDistWeight_cherry_unrooted_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {u v : V} (hadj : T.Adj u v) {n K : ℕ} {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (hinj : Function.Injective leaf)
    (hK : treeHeight (rootShape hfull hadj) ≤ K) {i j : Fin n} (hij : i ≠ j)
    (hdist2 : T.dist (leaf i) (leaf j) = 2) :
    profileDistWeight (profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)) i j =
      (3 / 2 : ℝ) := by
  let Δ := profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)
  have hΔ : ∀ r c, Δ r c = (2 : ℝ) ^ (-(T.dist (leaf r) (leaf c) : ℤ)) :=
    profileDelta_tree_unrooted_eq hfull hadj hleaf hK
  have ha_deg : T.degree (leaf i) = 1 := SimpleGraph.mem_leaves_iff.mp (hleaf i)
  have hb_deg : T.degree (leaf j) = 1 := SimpleGraph.mem_leaves_iff.mp (hleaf j)
  obtain ⟨_, heq⟩ := unrooted_cherry_dist_eq hfull.isTree ha_deg hb_deg hdist2
  change profileDistWeight Δ i j = (3 / 2 : ℝ)
  rw [profileDistWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, |Δ i r - Δ j r| = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [hΔ i r, hΔ j r, heq (leaf r) (hinj.ne hri) (hinj.ne hrj), sub_self, abs_zero]
  rw [hrest, add_zero, hΔ i i, hΔ j i, hΔ i j, hΔ j j]
  rw [SimpleGraph.dist_self, SimpleGraph.dist_self,
    T.dist_comm (u := leaf j) (v := leaf i), hdist2]
  norm_num

/-- Non-cherry lower bound for unrooted trees (`3 ≤ T.dist (leaf i) (leaf k)`): `7 / 4 ≤ w_{ik}`. -/
theorem profileDistWeight_noncherry_unrooted_ge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {u v : V} (hadj : T.Adj u v) {n K : ℕ} {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (hK : treeHeight (rootShape hfull hadj) ≤ K)
    {i k : Fin n} (hik : i ≠ k) (hdist3 : 3 ≤ T.dist (leaf i) (leaf k)) :
    (7 / 4 : ℝ) ≤
      profileDistWeight (profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)) i k := by
  let Δ := profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)
  have hΔ : ∀ r c, Δ r c = (2 : ℝ) ^ (-(T.dist (leaf r) (leaf c) : ℤ)) :=
    profileDelta_tree_unrooted_eq hfull hadj hleaf hK
  have hle : (2 : ℝ) ^ (-(T.dist (leaf i) (leaf k) : ℤ)) ≤ (1 / 8 : ℝ) := by
    have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
    rw [h8]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  change (7 / 4 : ℝ) ≤ profileDistWeight Δ i k
  rw [profileDistWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase _ _ hk_mem]
  have hrest_nn : 0 ≤ ∑ r ∈ (Finset.univ.erase i).erase k, |Δ i r - Δ k r| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : (7 / 8 : ℝ) ≤ |Δ i i - Δ k i| := by
    rw [hΔ i i, hΔ k i, SimpleGraph.dist_self, T.dist_comm (u := leaf k) (v := leaf i)]
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    exact (by linarith : (7 / 8 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(T.dist (leaf i) (leaf k) : ℤ))).trans
      (le_abs_self _)
  have h2 : (7 / 8 : ℝ) ≤ |Δ i k - Δ k k| := by
    rw [hΔ i k, hΔ k k, SimpleGraph.dist_self]
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    exact (by linarith : (7 / 8 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(T.dist (leaf i) (leaf k) : ℤ))).trans
      (by simpa using neg_le_abs ((2 : ℝ) ^ (-(T.dist (leaf i) (leaf k) : ℤ)) - 1))
  linarith

/-- Strict cherry separation under $p$-rounding on unrooted binary trees: any cherry pair `(i, j)`
(`T.dist (leaf i) (leaf j) = 2`) has strictly smaller profile weight (`3 / 2`) than every
non-cherry pair `(i, k)` (`3 ≤ T.dist (leaf i) (leaf k)`, weight `≥ 7 / 4`). -/
theorem profileDistWeight_cherry_lt_noncherry_unrooted {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {u v : V} (hadj : T.Adj u v) {n K : ℕ} {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (hinj : Function.Injective leaf)
    (hK : treeHeight (rootShape hfull hadj) ≤ K) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hdist2 : T.dist (leaf i) (leaf j) = 2) (hdist3 : 3 ≤ T.dist (leaf i) (leaf k)) :
    profileDistWeight (profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)) i j <
      profileDistWeight (profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)) i k := by
  have hL := profileDistWeight_cherry_unrooted_eq hfull hadj hleaf hinj hK hij hdist2
  have hR := profileDistWeight_noncherry_unrooted_ge hfull hadj hleaf hK hik hdist3
  linarith

/-- Predicate asserting that `M : List (Fin n × Fin n)` is a valid graph matching of vertex-disjoint
distinct pairs `(i, j)` with `i ≠ j`. -/
@[expose] def IsMatching {n : ℕ} (M : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2) ∧ (M.flatMap fun p ↦ [p.1, p.2]).Nodup

lemma isMatching_iff {n : ℕ} (M : List (Fin n × Fin n)) :
    IsMatching M ↔ (∀ p ∈ M, p.1 ≠ p.2) ∧ (M.flatMap fun p ↦ [p.1, p.2]).Nodup := Iff.rfl

private lemma cherries_card_and_disjoint {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) :
    (∀ c ∈ t.cherries, c.card = 2) ∧
      ∀ c₁ ∈ t.cherries, ∀ c₂ ∈ t.cherries, c₁ ≠ c₂ → Disjoint c₁ c₂ := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      rw [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
        BinaryTreeShape.leafLabels_leaf, List.singleton_append, List.nodup_cons] at hd
      have hxy : x ≠ y := fun h ↦ hd.1 (h ▸ List.mem_singleton.mpr rfl)
      simp [BinaryTreeShape.cherries_cherry, Finset.card_pair hxy]
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch]
      obtain ⟨hlc, hld⟩ := ihl hd'.1
      obtain ⟨hrc, hrd⟩ := ihr hd'.2.1
      refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
      · rcases Finset.mem_union.mp hc with h | h
        · exact hlc c h
        · exact hrc c h
      · rcases Finset.mem_union.mp hc₁ with h1 | h1 <;> rcases Finset.mem_union.mp hc₂ with h2 | h2
        · exact hld c₁ h1 c₂ h2 hne
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hzl := List.mem_toFinset.mp
            (BinaryTreeShape.subset_leafLabels_of_mem_cherries h1 hz1)
          have hzr := List.mem_toFinset.mp
            (BinaryTreeShape.subset_leafLabels_of_mem_cherries h2 hz2)
          exact hd'.2.2 z hzl z hzr rfl
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hzr := List.mem_toFinset.mp
            (BinaryTreeShape.subset_leafLabels_of_mem_cherries h1 hz1)
          have hzl := List.mem_toFinset.mp
            (BinaryTreeShape.subset_leafLabels_of_mem_cherries h2 hz2)
          exact hd'.2.2 z hzl z hzr rfl
        · exact hrd c₁ h1 c₂ h2 hne

/-- Total $p$-rounding matching lower bound (`main.tex:388-389`): every matching `M` has total
weight at least `(3 / 2) * M.length`, and achieves `≤ (3 / 2) * M.length` iff every pair in `M`
is a genuine cherry of `t`. -/
theorem pRounding_matching_cherries_of_min {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) (hinj : Function.Injective leaf)
    (M : List (Fin n × Fin n)) (hM : IsMatching M) :
    let Δ := profileDelta rootedBeta (treeY t K leaf)
    (3 / 2 : ℝ) * M.length ≤ (M.map fun p ↦ profileDistWeight Δ p.1 p.2).sum ∧
      ((M.map fun p ↦ profileDistWeight Δ p.1 p.2).sum ≤ (3 / 2 : ℝ) * M.length →
        ∀ p ∈ M, ({leaf p.1, leaf p.2} : Finset α) ∈ t.cherries) := by
  intro Δ
  have hedge : ∀ p ∈ M, (3 / 2 : ℝ) ≤ profileDistWeight Δ p.1 p.2 ∧
      ((profileDistWeight Δ p.1 p.2 ≤ (3 / 2 : ℝ)) →
        ({leaf p.1, leaf p.2} : Finset α) ∈ t.cherries) := by
    intro p hp
    have hpne : p.1 ≠ p.2 := hM.1 p hp
    by_cases hc : ({leaf p.1, leaf p.2} : Finset α) ∈ t.cherries
    · exact ⟨(profileDistWeight_cherry_rooted_eq hd hK hleaf hinj hpne hc).ge, fun _ ↦ hc⟩
    · have hge := profileDistWeight_noncherry_rooted_ge hd hK hleaf hpne (hinj.ne hpne) hc
      exact ⟨by linarith, fun hle ↦ by linarith⟩
  have hsum_ge : ∀ (L : List (Fin n × Fin n)),
      (∀ p ∈ L, (3 / 2 : ℝ) ≤ profileDistWeight Δ p.1 p.2) →
      (3 / 2 : ℝ) * L.length ≤ (L.map fun p ↦ profileDistWeight Δ p.1 p.2).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hhead := hL p List.mem_cons_self
      have htail := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      linarith
  have hge := hsum_ge M fun p hp ↦ (hedge p hp).1
  refine ⟨hge, fun hle p hp ↦ ?_⟩
  apply (hedge p hp).2
  by_contra hgt
  push Not at hgt
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hp
  have hM1 : ∀ q ∈ L₁, (3 / 2 : ℝ) ≤ profileDistWeight Δ q.1 q.2 := fun q hq ↦
    (hedge q (hsplit ▸ List.mem_append_left _ hq)).1
  have hM2 : ∀ q ∈ L₂, (3 / 2 : ℝ) ≤ profileDistWeight Δ q.1 q.2 := fun q hq ↦
    (hedge q (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))).1
  have hs1 := hsum_ge L₁ hM1
  have hs2 := hsum_ge L₂ hM2
  have hlen : (M.length : ℝ) = L₁.length + 1 + L₂.length := by
    rw [hsplit, List.length_append, List.length_cons]
    push_cast
    ring
  have hsum_eq : (M.map fun q ↦ profileDistWeight Δ q.1 q.2).sum =
      (L₁.map fun q ↦ profileDistWeight Δ q.1 q.2).sum + profileDistWeight Δ p.1 p.2 +
        (L₂.map fun q ↦ profileDistWeight Δ q.1 q.2).sum := by
    rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  linarith

/-- Existence of a cherry matching of any size `L ≤ t.cherries.card` attaining the exact minimum
weight `(3 / 2) * L` in the profile-rounding graph $G_\Delta$. -/
theorem exists_cherry_matching_of_card_le {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) (hinj : Function.Injective leaf)
    (hsurj : ∀ a ∈ t.leafLabels, ∃ i, leaf i = a) {L : ℕ} (hL : L ≤ t.cherries.card) :
    ∃ M : List (Fin n × Fin n), IsMatching M ∧ M.length = L ∧
      (∀ p ∈ M, ({leaf p.1, leaf p.2} : Finset α) ∈ t.cherries) ∧
      (M.map fun p ↦ profileDistWeight (profileDelta rootedBeta (treeY t K leaf)) p.1 p.2).sum =
        (3 / 2 : ℝ) * L := by
  classical
  obtain ⟨hcard2, hdisj⟩ := cherries_card_and_disjoint hd
  have hpick : ∀ c ∈ t.cherries, ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧
      ({leaf p.1, leaf p.2} : Finset α) = c := by
    intro c hc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard2 c hc)
    have hsub := BinaryTreeShape.subset_leafLabels_of_mem_cherries hc
    obtain ⟨i, hi⟩ := hsurj a (List.mem_toFinset.mp (hsub (Finset.mem_insert_self a {b})))
    obtain ⟨j, hj⟩ := hsurj b (List.mem_toFinset.mp
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))))
    refine ⟨(i, j), fun hij ↦ hab (hi ▸ hj ▸ congrArg leaf hij), ?_⟩
    rw [hi, hj]
  let cs : List {c : Finset α // c ∈ t.cherries} := (t.cherries.attach.toList).take L
  let f : {c : Finset α // c ∈ t.cherries} → Fin n × Fin n :=
    fun c ↦ Classical.choose (hpick c.1 c.2)
  let M : List (Fin n × Fin n) := cs.map f
  have hcs_nodup : cs.Nodup := (Finset.nodup_toList _).take
  have hlen : M.length = L := by
    simp only [M, cs, List.length_map, List.length_take, Finset.length_toList,
      Finset.card_attach]
    exact min_eq_left hL
  have hM_cher : ∀ p ∈ M, p.1 ≠ p.2 ∧ ({leaf p.1, leaf p.2} : Finset α) ∈ t.cherries := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨c, _, rfl⟩
    have hsp := Classical.choose_spec (hpick c.1 c.2)
    exact ⟨hsp.1, hsp.2.symm ▸ c.2⟩
  have hmatch : IsMatching M := by
    rw [isMatching_iff]
    refine ⟨fun p hp ↦ (hM_cher p hp).1, ?_⟩
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun c _ ↦ ?_, ?_⟩
    · have hsp := Classical.choose_spec (hpick c.1 c.2)
      simp [f, hsp.1]
    · refine List.Pairwise.imp ?_ hcs_nodup
      intro c₁ c₂ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx1 hx2
      have h1 := (Classical.choose_spec (hpick c₁.1 c₁.2)).2
      have h2 := (Classical.choose_spec (hpick c₂.1 c₂.2)).2
      have hne_val : c₁.1 ≠ c₂.1 := fun h ↦ hne (Subtype.ext h)
      have hx1' : leaf x ∈ c₁.1 := by
        rw [← h1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        rcases hx1 with rfl | rfl <;> simp [f]
      have hx2' : leaf x ∈ c₂.1 := by
        rw [← h2]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
        rcases hx2 with rfl | rfl <;> simp [f]
      exact Finset.disjoint_left.mp (hdisj c₁.1 c₁.2 c₂.1 c₂.2 hne_val) hx1' hx2'
  have hsum : (M.map fun p ↦ profileDistWeight (profileDelta rootedBeta (treeY t K leaf))
      p.1 p.2).sum = (3 / 2 : ℝ) * L := by
    have hmap : (M.map fun p ↦ profileDistWeight (profileDelta rootedBeta (treeY t K leaf))
        p.1 p.2) = M.map (fun _ ↦ (3 / 2 : ℝ)) := by
      refine List.map_congr_left fun p hp ↦ ?_
      exact profileDistWeight_cherry_rooted_eq hd hK hleaf hinj (hM_cher p hp).1 (hM_cher p hp).2
    rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul, hlen, mul_comm]
  exact ⟨M, hmatch, hlen, fun p hp ↦ (hM_cher p hp).2, hsum⟩

/-- Total $p$-rounding matching lower bound for unrooted full binary trees (`3 ≤ Fintype.card V`):
every matching `M` has total weight at least `(3 / 2) * M.length`, and achieves
`≤ (3 / 2) * M.length` iff every pair in `M` is an unrooted cherry (`T.dist = 2`). -/
theorem pRounding_matching_cherries_of_min_unrooted {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    (hcard : 3 ≤ Fintype.card V) {u v : V} (hadj : T.Adj u v) {n K : ℕ} {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (hinj : Function.Injective leaf)
    (hK : treeHeight (rootShape hfull hadj) ≤ K) (M : List (Fin n × Fin n)) (hM : IsMatching M) :
    let Δ := profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)
    (3 / 2 : ℝ) * M.length ≤ (M.map fun p ↦ profileDistWeight Δ p.1 p.2).sum ∧
      ((M.map fun p ↦ profileDistWeight Δ p.1 p.2).sum ≤ (3 / 2 : ℝ) * M.length →
        ∀ p ∈ M, T.dist (leaf p.1) (leaf p.2) = 2) := by
  intro Δ
  have hedge : ∀ p ∈ M, (3 / 2 : ℝ) ≤ profileDistWeight Δ p.1 p.2 ∧
      ((profileDistWeight Δ p.1 p.2 ≤ (3 / 2 : ℝ)) → T.dist (leaf p.1) (leaf p.2) = 2) := by
    intro p hp
    have hpne : p.1 ≠ p.2 := hM.1 p hp
    by_cases h2 : T.dist (leaf p.1) (leaf p.2) = 2
    · exact ⟨(profileDistWeight_cherry_unrooted_eq hfull hadj hleaf hinj hK hpne h2).ge,
        fun _ ↦ h2⟩
    · have hdist3 : 3 ≤ T.dist (leaf p.1) (leaf p.2) :=
        three_le_dist_of_leaves_of_dist_ne_two hfull.isTree hcard (hleaf p.1) (hleaf p.2)
          (hinj.ne hpne) h2
      have hge := profileDistWeight_noncherry_unrooted_ge hfull hadj hleaf hK hpne hdist3
      exact ⟨by linarith, fun hle ↦ by linarith⟩
  have hsum_ge : ∀ (L : List (Fin n × Fin n)),
      (∀ p ∈ L, (3 / 2 : ℝ) ≤ profileDistWeight Δ p.1 p.2) →
      (3 / 2 : ℝ) * L.length ≤ (L.map fun p ↦ profileDistWeight Δ p.1 p.2).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hhead := hL p List.mem_cons_self
      have htail := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      linarith
  have hge := hsum_ge M fun p hp ↦ (hedge p hp).1
  refine ⟨hge, fun hle p hp ↦ ?_⟩
  apply (hedge p hp).2
  by_contra hgt
  push Not at hgt
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hp
  have hM1 : ∀ q ∈ L₁, (3 / 2 : ℝ) ≤ profileDistWeight Δ q.1 q.2 := fun q hq ↦
    (hedge q (hsplit ▸ List.mem_append_left _ hq)).1
  have hM2 : ∀ q ∈ L₂, (3 / 2 : ℝ) ≤ profileDistWeight Δ q.1 q.2 := fun q hq ↦
    (hedge q (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))).1
  have hs1 := hsum_ge L₁ hM1
  have hs2 := hsum_ge L₂ hM2
  have hlen : (M.length : ℝ) = L₁.length + 1 + L₂.length := by
    rw [hsplit, List.length_append, List.length_cons]
    push_cast
    ring
  have hsum_eq : (M.map fun q ↦ profileDistWeight Δ q.1 q.2).sum =
      (L₁.map fun q ↦ profileDistWeight Δ q.1 q.2).sum + profileDistWeight Δ p.1 p.2 +
        (L₂.map fun q ↦ profileDistWeight Δ q.1 q.2).sum := by
    rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  linarith

/-- Existence of an unrooted cherry matching of any size `L ≤ (rootShape hfull hadj).cherries.card`
attaining the exact minimum weight `(3 / 2) * L` in the unrooted profile-rounding graph $G_\Delta$.
-/
theorem exists_cherry_matching_of_card_le_unrooted {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    (hcard : 3 ≤ Fintype.card V) {u v : V} (hadj : T.Adj u v) (hu3 : T.degree u = 3)
    (hv3 : T.degree v = 3) {n K : ℕ} (hK : treeHeight (rootShape hfull hadj) ≤ K)
    {leaf : Fin n → V} (hleaf : ∀ i, leaf i ∈ T.leaves) (hinj : Function.Injective leaf)
    (hsurj : ∀ a ∈ T.leaves, ∃ i, leaf i = a) {L : ℕ}
    (hL : L ≤ (rootShape hfull hadj).cherries.card) :
    ∃ M : List (Fin n × Fin n), IsMatching M ∧ M.length = L ∧
      (∀ p ∈ M, T.dist (leaf p.1) (leaf p.2) = 2) ∧
      (M.map fun p ↦ profileDistWeight
        (profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)) p.1 p.2).sum =
        (3 / 2 : ℝ) * L := by
  obtain ⟨M, hmatch, hlen, hcher, _⟩ :=
    exists_cherry_matching_of_card_le (nodup_leafLabels_rootShape hfull hadj) hK
      (fun r ↦ (mem_leafLabels_rootShape_iff hfull hadj).mpr (hleaf r)) hinj
      (fun a ha ↦ hsurj a ((mem_leafLabels_rootShape_iff hfull hadj).mp ha)) hL
  have hdist : ∀ p ∈ M, T.dist (leaf p.1) (leaf p.2) = 2 := fun p hp ↦
    ((mem_cherries_rootShape_iff hfull hcard hadj hu3 hv3).mp (hcher p hp)).2.2.2
  have hsum : (M.map fun p ↦ profileDistWeight
      (profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)) p.1 p.2).sum =
      (3 / 2 : ℝ) * L := by
    have hmap : (M.map fun p ↦ profileDistWeight
        (profileDelta unrootedBeta (treeY (rootShape hfull hadj) K leaf)) p.1 p.2) =
        M.map (fun _ ↦ (3 / 2 : ℝ)) := by
      refine List.map_congr_left fun p hp ↦ ?_
      exact profileDistWeight_cherry_unrooted_eq hfull hadj hleaf hinj hK (hmatch.1 p hp)
        (hdist p hp)
    rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul, hlen, mul_comm]
  exact ⟨M, hmatch, hlen, hdist, hsum⟩

end PRounding

end Papers.arxiv_2604_12164
