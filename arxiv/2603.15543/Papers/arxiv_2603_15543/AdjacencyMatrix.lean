module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Mendes Araújo, Faustino Maciala, Pedro
   Patrício, "Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs",
   arXiv:2603.15543v1, https://arxiv.org/abs/2603.15543v1, DOI:
   https://doi.org/10.1515/ms-2025-1060. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_15543.WalksSubOne
public import Papers.arxiv_2603_15543.Walks

/-!
# Adjacency Matrices of Oriented Dutch Windmill Digraphs: Rank, Invertibility, and Powers

This module establishes the matrix-theoretic properties of the adjacency matrix $M$ of the
oriented Dutch windmill digraph `Papers.arxiv_2603_15543.orientedDutchWindmill m n`, formalizing
the isomorphism-invariance remarks of Section 2 (`lines 361--363`) and the rank, invertibility,
and matrix-power theorems of Section 3 (`lines 556--596`) of C. Mendes Araújo, Faustino Maciala,
and Pedro Patrício, *Drazin inverses and walk structure of oriented Dutch windmill graphs*,
`arXiv:2603.15543v1` (`Oriented_Duch_Windmill.tex`).

## Main declarations

- **Boundary degeneracies**:
  `Papers.arxiv_2603_15543.orientedDutchWindmill_zero_eq_bot`,
  `Papers.arxiv_2603_15543.orientedDutchWindmill_one_one_eq_bot`.
- **Matrix rank**:
  `Papers.arxiv_2603_15543.rank_adjMatrix_orientedDutchWindmill_field`,
  `Papers.arxiv_2603_15543.rank_adjMatrix_orientedDutchWindmill`,
  `Papers.arxiv_2603_15543.rank_adjMatrix_orientedDutchWindmill_zero`.
- **Invertibility & orthogonal inverse at $m = 1$**:
  `Papers.arxiv_2603_15543.adjMatrix_mul_transpose_of_one`,
  `Papers.arxiv_2603_15543.transpose_mul_adjMatrix_of_one`,
  `Papers.arxiv_2603_15543.adjMatrix_inv_eq_transpose_of_one`,
  `Papers.arxiv_2603_15543.isUnit_adjMatrix_orientedDutchWindmill_iff`,
  `Papers.arxiv_2603_15543.isUnit_det_adjMatrix_orientedDutchWindmill_iff`,
  `Papers.arxiv_2603_15543.not_isUnit_adjMatrix_one_one`.
- **Diagonal entries, trace & matrix powers**:
  `Papers.arxiv_2603_15543.adjMatrix_pow_apply_self_of_ne_center`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_apply_center_self`,
  `Papers.arxiv_2603_15543.trace_adjMatrix_pow_self`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_two_mul_sub_one`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_sub_one_ne_zero`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_two_mul_sub_two_ne_smul`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_ne_smul_one`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_sq_sub_one`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_properties`,
  `Papers.arxiv_2603_15543.adjMatrix_pow_sub_one_zero`.
- **Isomorphism transport**:
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.rank_adjMatrix_field`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.rank_adjMatrix`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.isUnit_adjMatrix_iff`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.isUnit_det_adjMatrix_iff`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.adjMatrix_inv_eq_transpose_of_one`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.adjMatrix_pow_properties`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 2 (`lines 361--363`): permutation similarity and isomorphism invariance of adjacency
    matrix invariants (`Papers.arxiv_2603_15543.IsOrientedDutchWindmill.rank_adjMatrix`,
    `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.isUnit_adjMatrix_iff`,
    `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.isUnit_det_adjMatrix_iff`,
    `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.adjMatrix_inv_eq_transpose_of_one`,
    `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.adjMatrix_pow_properties`).
  - Section 3 intro (`lines 556--560`): exact rank $\mathrm{rank}(M) = m(n - 2) + 2$,
    invertibility iff $m = 1$, and $M^{-1} = M^{\mathsf{T}}$ when $m = 1$
    (`Papers.arxiv_2603_15543.rank_adjMatrix_orientedDutchWindmill_field`,
    `Papers.arxiv_2603_15543.rank_adjMatrix_orientedDutchWindmill`,
    `Papers.arxiv_2603_15543.adjMatrix_mul_transpose_of_one`,
    `Papers.arxiv_2603_15543.transpose_mul_adjMatrix_of_one`,
    `Papers.arxiv_2603_15543.adjMatrix_inv_eq_transpose_of_one`,
    `Papers.arxiv_2603_15543.isUnit_adjMatrix_orientedDutchWindmill_iff`,
    `Papers.arxiv_2603_15543.isUnit_det_adjMatrix_orientedDutchWindmill_iff`).
  - Section 3 (`lines 567--595`): the five adjacency matrix power identities
    and non-equalities (`Papers.arxiv_2603_15543.adjMatrix_pow_two_mul_sub_one`,
    `Papers.arxiv_2603_15543.adjMatrix_pow_sub_one_ne_zero`,
    `Papers.arxiv_2603_15543.adjMatrix_pow_two_mul_sub_two_ne_smul`,
    `Papers.arxiv_2603_15543.adjMatrix_pow_ne_smul_one`,
    `Papers.arxiv_2603_15543.adjMatrix_pow_sq_sub_one`,
    `Papers.arxiv_2603_15543.adjMatrix_pow_properties`, together with diagonal/trace lemmas
    `Papers.arxiv_2603_15543.adjMatrix_pow_apply_self_of_ne_center`,
    `Papers.arxiv_2603_15543.adjMatrix_pow_apply_center_self`,
    `Papers.arxiv_2603_15543.trace_adjMatrix_pow_self`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function
open scoped Matrix

/-! ### Degenerate Boundary Windmills -/

section Boundary

/-- With `m = 0` petals, `Papers.arxiv_2603_15543.orientedDutchWindmill 0 n` has no directed
arcs. -/
@[simp] theorem orientedDutchWindmill_zero_eq_bot (n : ℕ) :
    orientedDutchWindmill 0 n = ⊥ := by
  ext u v
  rw [orientedDutchWindmill_adj, bot_adj, iff_false]
  rintro (⟨_, k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩) <;> exact Fin.elim0 k

/-- With `n = 1` cycle length, `Papers.arxiv_2603_15543.orientedDutchWindmill 1 1` has no directed
arcs. -/
@[simp] theorem orientedDutchWindmill_one_one_eq_bot :
    orientedDutchWindmill 1 1 = ⊥ := by
  ext u v
  rw [orientedDutchWindmill_adj, bot_adj, iff_false]
  rintro (⟨_, _, hn, _⟩ | ⟨_, j, hj₁, hj₂, _⟩ | ⟨_, hn, _⟩) <;> omega

end Boundary

/-! ### Rank of the Adjacency Matrix -/

section Rank

private def windmillRowBasis (K : Type*) [AddCommMonoidWithOne K] (m n : ℕ) (hn : 2 ≤ n) :
    Fin 1 ⊕ Fin 1 ⊕ (Fin m × Fin (n - 2)) → Fin (m * (n - 1) + 1) → K
  | .inl _ => Pi.single (windmillCenter m n) 1
  | .inr (.inl _) => ∑ k : Fin m, Pi.single (petalStart m n hn k) 1
  | .inr (.inr (k, r)) =>
      Pi.single (windmillPetalVertex m n k ⟨r.1 + 1, by have := r.isLt; omega⟩) 1

private lemma windmillRowBasis_apply_center (K : Type*) [AddCommMonoidWithOne K] (m n : ℕ)
    (hn : 2 ≤ n) (x : Fin 1 ⊕ Fin 1 ⊕ (Fin m × Fin (n - 2))) :
    windmillRowBasis K m n hn x (windmillCenter m n) =
      match x with
      | .inl _ => 1
      | .inr (.inl _) => 0
      | .inr (.inr _) => 0 := by
  rcases x with _ | _ | ⟨k, r⟩
  · simp [windmillRowBasis]
  · simp only [windmillRowBasis, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Pi.single_eq_of_ne (center_ne_petalStart m n hn k)]
  · simp only [windmillRowBasis]
    rw [Pi.single_eq_of_ne (center_ne_windmillPetalVertex m n k _)]

private lemma windmillRowBasis_apply_petalStart (K : Type*) [AddCommMonoidWithOne K] (m n : ℕ)
    (hn : 2 ≤ n) (k₀ : Fin m) (x : Fin 1 ⊕ Fin 1 ⊕ (Fin m × Fin (n - 2))) :
    windmillRowBasis K m n hn x (petalStart m n hn k₀) =
      match x with
      | .inl _ => 0
      | .inr (.inl _) => 1
      | .inr (.inr _) => 0 := by
  rcases x with _ | _ | ⟨k, r⟩
  · simp only [windmillRowBasis]
    rw [Pi.single_eq_of_ne (petalStart_ne_center m n hn k₀)]
  · simp only [windmillRowBasis, Finset.sum_apply]
    rw [Finset.sum_eq_single k₀ _ (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀), Pi.single_eq_same]
    intro k _ hk
    rw [Pi.single_eq_of_ne (petalStart_inj.ne.mpr hk.symm)]
  · simp only [windmillRowBasis]
    rw [Pi.single_eq_of_ne]
    intro heq
    rw [petalStart_eq_windmillPetalVertex_iff] at heq
    exact Nat.succ_ne_zero r.1 heq.2

private lemma windmillRowBasis_apply_petalSucc (K : Type*) [AddCommMonoidWithOne K] (m n : ℕ)
    (hn : 2 ≤ n) (k : Fin m) (r : Fin (n - 2))
    (x : Fin 1 ⊕ Fin 1 ⊕ (Fin m × Fin (n - 2))) :
    windmillRowBasis K m n hn x
        (windmillPetalVertex m n k ⟨r.1 + 1, by have := r.isLt; omega⟩) =
      match x with
      | .inl _ => 0
      | .inr (.inl _) => 0
      | .inr (.inr (k', r')) => if (k', r') = (k, r) then 1 else 0 := by
  rcases x with _ | _ | ⟨k', r'⟩
  · simp only [windmillRowBasis]
    rw [Pi.single_eq_of_ne (windmillPetalVertex_ne_center m n k _)]
  · simp only [windmillRowBasis, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    rw [Pi.single_eq_of_ne]
    intro heq
    rw [windmillPetalVertex_eq_petalStart_iff] at heq
    exact Nat.succ_ne_zero r.1 heq.2
  · simp only [windmillRowBasis]
    by_cases hkr : (k', r') = (k, r)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hkr
      simp only [ite_true, Pi.single_eq_same]
    · simp only [hkr, ite_false]
      rw [Pi.single_eq_of_ne]
      intro heq
      apply hkr
      obtain ⟨hk, hr⟩ := windmillPetalVertex_inj.mp heq
      exact Prod.ext hk.symm (Fin.ext (Nat.succ.inj (congrArg Fin.val hr).symm))

private lemma linearIndependent_windmillRowBasis (K : Type*) [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) :
    LinearIndependent K (windmillRowBasis K m n hn) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  have heval : ∀ v, (∑ y, f y • windmillRowBasis K m n hn y) v = 0 := fun v ↦ congrFun hf v
  have h_inl : f (.inl 0) = 0 := by
    have h0 := heval (windmillCenter m n)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fin.sum_univ_one, windmillRowBasis_apply_center, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero] at h0
    exact h0
  have h_inr_inl : f (.inr (.inl 0)) = 0 := by
    have h0 := heval (petalStart m n hn ⟨0, hm⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fin.sum_univ_one, windmillRowBasis_apply_petalStart, mul_zero, zero_add, mul_one,
      Finset.sum_const_zero, add_zero] at h0
    exact h0
  have h_inr_inr : ∀ k r, f (.inr (.inr (k, r))) = 0 := fun k r ↦ by
    have h0 := heval (windmillPetalVertex m n k ⟨r.1 + 1, by have := r.isLt; omega⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fin.sum_univ_one, windmillRowBasis_apply_petalSucc, mul_zero, zero_add] at h0
    rw [Finset.sum_eq_single (k, r) _ (fun hm' ↦ absurd (Finset.mem_univ _) hm')] at h0
    · simpa using h0
    · intro p _ hp
      simp [hp]
  rcases x with i | (i | ⟨k, r⟩)
  · rw [Fin.eq_zero i]; exact h_inl
  · rw [Fin.eq_zero i]; exact h_inr_inl
  · exact h_inr_inr k r

private lemma row_center_eq_windmillRowBasis (K : Type*) [Field K] (m n : ℕ) (hn : 2 ≤ n) :
    ((orientedDutchWindmill m n).adjMatrix K).row (windmillCenter m n) =
      windmillRowBasis K m n hn (.inr (.inl 0)) := by
  funext v
  rw [Matrix.row_apply, adjMatrix_apply]
  dsimp only [windmillRowBasis]
  rw [Finset.sum_apply]
  split_ifs with hadj
  · obtain ⟨hn', k₀, rfl⟩ := orientedDutchWindmill_adj_center_left_iff.mp hadj
    rw [Finset.sum_eq_single k₀ _ (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀),
      Pi.single_eq_same]
    intro k _ hk
    rw [Pi.single_eq_of_ne (petalStart_inj.ne.mpr hk.symm)]
  · symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Pi.single_eq_of_ne]
    intro hv
    apply hadj
    rw [hv]
    exact orientedDutchWindmill_adj_center_petalStart m n hn k

private lemma row_petalEnd_eq_windmillRowBasis (K : Type*) [Field K] (m n : ℕ) (hn : 2 ≤ n)
    (k : Fin m) :
    ((orientedDutchWindmill m n).adjMatrix K).row (petalEnd m n hn k) =
      windmillRowBasis K m n hn (.inl 0) := by
  funext v
  rw [Matrix.row_apply, adjMatrix_apply]
  dsimp only [windmillRowBasis]
  split_ifs with hadj
  · rw [petalEnd_def, orientedDutchWindmill_adj_petalVertex_left_iff] at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨j', hj', _⟩
    · rw [Pi.single_eq_same]
    · have := j'.isLt; dsimp only at hj'; omega
  · symm
    rw [Pi.single_eq_of_ne]
    intro hv
    apply hadj
    rw [hv]
    exact orientedDutchWindmill_adj_petalEnd_center m n hn k

private lemma row_petalSucc_eq_windmillRowBasis (K : Type*) [Field K] (m n : ℕ) (hn : 2 ≤ n)
    (k : Fin m) (r : Fin (n - 2)) :
    ((orientedDutchWindmill m n).adjMatrix K).row
        (windmillPetalVertex m n k ⟨r.1, by have := r.isLt; omega⟩) =
      windmillRowBasis K m n hn (.inr (.inr (k, r))) := by
  funext v
  rw [Matrix.row_apply, adjMatrix_apply]
  dsimp only [windmillRowBasis]
  have hrlt := r.isLt
  split_ifs with hadj
  · rw [orientedDutchWindmill_adj_petalVertex_left_iff] at hadj
    rcases hadj with ⟨hbad, _⟩ | ⟨j', hj', rfl⟩
    · dsimp only at hbad; omega
    · have hj'_eq : j' = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp only at hj' ⊢; exact hj')
      rw [hj'_eq, Pi.single_eq_same]
  · symm
    rw [Pi.single_eq_of_ne]
    intro hv
    apply hadj
    rw [hv, orientedDutchWindmill_adj_petalVertex_iff]
    exact ⟨rfl, rfl⟩

private lemma range_row_eq_range_windmillRowBasis (K : Type*) [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) :
    Set.range ((orientedDutchWindmill m n).adjMatrix K).row =
      Set.range (windmillRowBasis K m n hn) := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    rcases eq_windmillCenter_or_exists_windmillPetalVertex m n u with rfl | ⟨k, j, rfl⟩
    · exact ⟨.inr (.inl 0), (row_center_eq_windmillRowBasis K m n hn).symm⟩
    · by_cases hj : j.1 + 1 = n - 1
      · have hpe : windmillPetalVertex m n k j = petalEnd m n hn k := by
          rw [petalEnd_def, windmillPetalVertex_inj]
          exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
        rw [hpe]
        exact ⟨.inl 0, (row_petalEnd_eq_windmillRowBasis K m n hn k).symm⟩
      · have hjlt : j.1 < n - 2 := by have := j.isLt; omega
        let r : Fin (n - 2) := ⟨j.1, hjlt⟩
        have hveq : windmillPetalVertex m n k j =
            windmillPetalVertex m n k ⟨r.1, by omega⟩ := rfl
        rw [hveq]
        exact ⟨.inr (.inr (k, r)), (row_petalSucc_eq_windmillRowBasis K m n hn k r).symm⟩
  · rintro ⟨x, rfl⟩
    rcases x with _ | (_ | ⟨k, r⟩)
    · exact ⟨petalEnd m n hn ⟨0, hm⟩, row_petalEnd_eq_windmillRowBasis K m n hn ⟨0, hm⟩⟩
    · exact ⟨windmillCenter m n, row_center_eq_windmillRowBasis K m n hn⟩
    · exact ⟨windmillPetalVertex m n k ⟨r.1, by have := r.isLt; omega⟩,
        row_petalSucc_eq_windmillRowBasis K m n hn k r⟩

/-- Over any field `K`, the adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill m n` (`1 ≤ m`, `2 ≤ n`) has rank
`m * (n - 2) + 2`. -/
theorem rank_adjMatrix_orientedDutchWindmill_field (K : Type*) [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ((orientedDutchWindmill m n).adjMatrix K).rank = m * (n - 2) + 2 := by
  rw [Matrix.rank_eq_finrank_span_row, range_row_eq_range_windmillRowBasis K hm hn,
    finrank_span_eq_card (linearIndependent_windmillRowBasis K hm hn)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  omega

/-- Over `ℝ`, the adjacency matrix of `Papers.arxiv_2603_15543.orientedDutchWindmill m n`
(`1 ≤ m`, `2 ≤ n`) has rank `m * (n - 2) + 2`. -/
theorem rank_adjMatrix_orientedDutchWindmill {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ((orientedDutchWindmill m n).adjMatrix ℝ).rank = m * (n - 2) + 2 :=
  rank_adjMatrix_orientedDutchWindmill_field ℝ hm hn

/-- Sharpness witness at `m = 0`: the `1 × 1` adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill 0 n` has rank `0`
(whereas `0 * (n - 2) + 2 = 2`). -/
theorem rank_adjMatrix_orientedDutchWindmill_zero (n : ℕ) :
    ((orientedDutchWindmill 0 n).adjMatrix ℝ).rank = 0 := by
  rw [orientedDutchWindmill_zero_eq_bot, adjMatrix_bot, Matrix.rank_zero]

end Rank

/-! ### Invertibility and Orthogonal Inverse at $m = 1$ -/

section Invertibility

private lemma adj_left_unique_of_one {n : ℕ} {u v w : Fin (1 * (n - 1) + 1)}
    (huw : (orientedDutchWindmill 1 n).Adj u w)
    (hvw : (orientedDutchWindmill 1 n).Adj v w) : u = v := by
  by_cases hw : w = windmillCenter 1 n
  · subst hw
    obtain ⟨hn₁, k₁, rfl⟩ := orientedDutchWindmill_adj_center_right_iff.mp huw
    obtain ⟨hn₂, k₂, rfl⟩ := orientedDutchWindmill_adj_center_right_iff.mp hvw
    rw [Subsingleton.elim k₁ k₂]
  · exact (existsUnique_adj_to_ne_center hw).unique huw hvw

private lemma adj_right_unique_of_one {n : ℕ} {u v w : Fin (1 * (n - 1) + 1)}
    (hwu : (orientedDutchWindmill 1 n).Adj w u)
    (hwv : (orientedDutchWindmill 1 n).Adj w v) : u = v := by
  by_cases hw : w = windmillCenter 1 n
  · subst hw
    obtain ⟨hn₁, k₁, rfl⟩ := orientedDutchWindmill_adj_center_left_iff.mp hwu
    obtain ⟨hn₂, k₂, rfl⟩ := orientedDutchWindmill_adj_center_left_iff.mp hwv
    rw [Subsingleton.elim k₁ k₂]
  · exact (existsUnique_adj_of_ne_center hw).unique hwu hwv

/-- When `m = 1` and `2 ≤ n`, the adjacency matrix `M` of
`Papers.arxiv_2603_15543.orientedDutchWindmill 1 n` over any semiring `R` satisfies
`M * Mᵀ = 1`. -/
theorem adjMatrix_mul_transpose_of_one (R : Type*) [Semiring R] {n : ℕ} (hn : 2 ≤ n) :
    (orientedDutchWindmill 1 n).adjMatrix R *
      ((orientedDutchWindmill 1 n).adjMatrix R)ᵀ = 1 := by
  ext u v
  rw [adjMatrix_mul_transpose_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, Set.inter_self, ← outDegree_eq_ncard]
    rcases eq_windmillCenter_or_exists_windmillPetalVertex 1 n u with rfl | ⟨k, j, rfl⟩
    · rw [outDegree_windmillCenter 1 n hn, Nat.cast_one]
    · rw [outDegree_windmillPetalVertex, Nat.cast_one]
  · simp only [huv, ite_false]
    have hdisj : (orientedDutchWindmill 1 n).outNeighborSet u ∩
        (orientedDutchWindmill 1 n).outNeighborSet v = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro huw hvw
      exact huv (adj_left_unique_of_one huw hvw)
    rw [hdisj, Set.ncard_empty, Nat.cast_zero]

/-- When `m = 1` and `2 ≤ n`, the adjacency matrix `M` of
`Papers.arxiv_2603_15543.orientedDutchWindmill 1 n` over any semiring `R` satisfies
`Mᵀ * M = 1`. -/
theorem transpose_mul_adjMatrix_of_one (R : Type*) [Semiring R] {n : ℕ} (hn : 2 ≤ n) :
    ((orientedDutchWindmill 1 n).adjMatrix R)ᵀ *
      (orientedDutchWindmill 1 n).adjMatrix R = 1 := by
  ext u v
  rw [transpose_mul_adjMatrix_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, Set.inter_self, ← inDegree_eq_ncard]
    rcases eq_windmillCenter_or_exists_windmillPetalVertex 1 n u with rfl | ⟨k, j, rfl⟩
    · rw [inDegree_windmillCenter 1 n hn, Nat.cast_one]
    · rw [inDegree_windmillPetalVertex, Nat.cast_one]
  · simp only [huv, ite_false]
    have hdisj : (orientedDutchWindmill 1 n).inNeighborSet u ∩
        (orientedDutchWindmill 1 n).inNeighborSet v = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hwu hwv
      exact huv (adj_right_unique_of_one hwu hwv)
    rw [hdisj, Set.ncard_empty, Nat.cast_zero]

/-- When `m = 1` and `2 ≤ n`, the real adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill 1 n` has inverse equal to its transpose. -/
theorem adjMatrix_inv_eq_transpose_of_one {n : ℕ} (hn : 2 ≤ n) :
    ((orientedDutchWindmill 1 n).adjMatrix ℝ)⁻¹ =
      ((orientedDutchWindmill 1 n).adjMatrix ℝ)ᵀ :=
  Matrix.inv_eq_right_inv (adjMatrix_mul_transpose_of_one ℝ hn)

/-- For `2 ≤ n`, the real adjacency matrix of `Papers.arxiv_2603_15543.orientedDutchWindmill m n`
is invertible if and only if `m = 1`. -/
theorem isUnit_adjMatrix_orientedDutchWindmill_iff (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    IsUnit ((orientedDutchWindmill m n).adjMatrix ℝ) ↔ m = 1 := by
  constructor
  · intro hunit
    have hrank := Matrix.rank_of_isUnit _ hunit
    rw [Fintype.card_fin] at hrank
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [rank_adjMatrix_orientedDutchWindmill_zero] at hrank
      omega
    · rw [rank_adjMatrix_orientedDutchWindmill hm hn] at hrank
      have hmul : m * (n - 1) = m * (n - 2) + m := by
        rw [show n - 1 = (n - 2) + 1 by omega, mul_add, mul_one]
      omega
  · rintro rfl
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (adjMatrix_mul_transpose_of_one ℝ hn))

/-- For `2 ≤ n`, the determinant of the real adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill m n` is a unit if and only if `m = 1`. -/
theorem isUnit_det_adjMatrix_orientedDutchWindmill_iff (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    IsUnit ((orientedDutchWindmill m n).adjMatrix ℝ).det ↔ m = 1 :=
  (Matrix.isUnit_iff_isUnit_det _).symm.trans (isUnit_adjMatrix_orientedDutchWindmill_iff m hn)

/-- Sharpness witness for `2 ≤ n`: at `m = 1, n = 1`, the adjacency matrix of
`Papers.arxiv_2603_15543.orientedDutchWindmill 1 1` is `0` and hence not invertible. -/
theorem not_isUnit_adjMatrix_one_one :
    ¬ IsUnit ((orientedDutchWindmill 1 1).adjMatrix ℝ) := by
  rw [orientedDutchWindmill_one_one_eq_bot, adjMatrix_bot]
  exact not_isUnit_zero

end Invertibility

/-! ### Matrix Power Identities and Diagonal Traces -/

section MatrixPowers

/-- For `3 ≤ n` and any semiring `R`, every diagonal entry `(M ^ n) u u` at a non-center vertex
`u` equals `1`. -/
theorem adjMatrix_pow_apply_self_of_ne_center (R : Type*) [Semiring R] {m n : ℕ} (hn : 3 ≤ n)
    {u : Fin (m * (n - 1) + 1)} (hu : u ≠ windmillCenter m n) :
    ((orientedDutchWindmill m n).adjMatrix R ^ n) u u = 1 := by
  rw [adjMatrix_pow_apply_eq_card_finsetWalkLength,
    card_finsetWalkLength_self_of_ne_center hn hu, Nat.cast_one]

/-- For `3 ≤ n` and any semiring `R`, the diagonal entry
`(M ^ n) (windmillCenter m n) (windmillCenter m n)` equals `(m : R)`. -/
theorem adjMatrix_pow_apply_center_self (R : Type*) [Semiring R] (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    ((orientedDutchWindmill m n).adjMatrix R ^ n) (windmillCenter m n) (windmillCenter m n) =
      (m : R) := by
  rw [adjMatrix_pow_apply_eq_card_finsetWalkLength, card_finsetWalkLength_center_self m n hn]

/-- For `3 ≤ n` and any semiring `R`, the trace of `(orientedDutchWindmill m n).adjMatrix R ^ n`
equals `(m : R) * (n : R)`. -/
theorem trace_adjMatrix_pow_self (R : Type*) [Semiring R] (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    Matrix.trace ((orientedDutchWindmill m n).adjMatrix R ^ n) = (m : R) * (n : R) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_windmillVertices, adjMatrix_pow_apply_center_self R m hn]
  have hpet : ∀ k : Fin m, ∀ j : Fin (n - 1),
      ((orientedDutchWindmill m n).adjMatrix R ^ n)
        (windmillPetalVertex m n k j) (windmillPetalVertex m n k j) = 1 :=
    fun k j ↦ adjMatrix_pow_apply_self_of_ne_center R hn (windmillPetalVertex_ne_center m n k j)
  simp_rw [hpet, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  calc (m : R) + (m : R) * ((n - 1 : ℕ) : R)
      = (m : R) * (1 + ((n - 1 : ℕ) : R)) := by rw [mul_add, mul_one]
    _ = (m : R) * (n : R) := by
      congr 1
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]

/-- For `3 ≤ n`, the real adjacency matrix `M` satisfies `M ^ (2 * n - 1) = m • M ^ (n - 1)`. -/
theorem adjMatrix_pow_two_mul_sub_one (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (2 * n - 1) =
      (m : ℝ) • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, adjMatrix_pow_apply_eq_card_finsetWalkLength,
    adjMatrix_pow_apply_eq_card_finsetWalkLength,
    card_finsetWalkLength_two_mul_sub_one hn i j, Nat.cast_mul]

/-- For `1 ≤ m` and `3 ≤ n`, the power `M ^ (n - 1)` is nonzero. -/
theorem adjMatrix_pow_sub_one_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) ≠ 0 := by
  intro hzero
  have hex : ∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
      (windmillCenter m n) (petalEnd m n (by omega) ⟨0, hm⟩), p.length = n - 1 :=
    (exists_arrowWalk_length_sub_one_iff hn _ _).mpr (Or.inl ⟨rfl, ⟨0, hm⟩, rfl⟩)
  have hne := (adjMatrix_pow_apply_ne_zero_iff_exists_arrowWalk
    (orientedDutchWindmill m n) ℝ (n - 1)
    (windmillCenter m n) (petalEnd m n (by omega) ⟨0, hm⟩)).mpr hex
  rw [hzero, Matrix.zero_apply] at hne
  exact hne rfl

/-- For `2 ≤ m` and `3 ≤ n`, the real adjacency matrix `M` satisfies
`M ^ (2 * n - 2) ≠ m • M ^ (n - 2)`. -/
theorem adjMatrix_pow_two_mul_sub_two_ne_smul {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (2 * n - 2) ≠
      (m : ℝ) • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 2) := by
  intro heq
  let k₀ : Fin m := ⟨0, by omega⟩
  have hentry := congrArg
    (fun A : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ ↦
      A (petalStart m n (by omega) k₀) (petalEnd m n (by omega) k₀)) heq
  rw [Matrix.smul_apply, smul_eq_mul, adjMatrix_pow_apply_eq_card_finsetWalkLength,
    adjMatrix_pow_apply_eq_card_finsetWalkLength,
    card_finsetWalkLength_two_mul_sub_two_petalStart_petalEnd hn k₀,
    card_finsetWalkLength_sub_two_petalStart_petalEnd hn k₀, Nat.cast_one, mul_one] at hentry
  have hm_eq : (m : ℝ) = 1 := hentry.symm
  have hm_nat : m = 1 := by exact_mod_cast hm_eq
  omega

/-- For `2 ≤ m` and `3 ≤ n`, the real adjacency matrix `M` satisfies `M ^ n ≠ m • 1`. -/
theorem adjMatrix_pow_ne_smul_one {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).adjMatrix ℝ ^ n ≠ (m : ℝ) • 1 := by
  intro heq
  let u := petalStart m n (by omega) ⟨0, by omega⟩
  have hentry := congrArg
    (fun A : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ ↦ A u u) heq
  rw [adjMatrix_pow_apply_self_of_ne_center ℝ hn (petalStart_ne_center m n (by omega) _),
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  have hm_eq : (m : ℝ) = 1 := hentry.symm
  have hm_nat : m = 1 := by exact_mod_cast hm_eq
  omega

/-- For `3 ≤ n`, the real adjacency matrix `M` satisfies
`M ^ (n ^ 2 - 1) = m ^ (n - 1) • M ^ (n - 1)`. -/
theorem adjMatrix_pow_sq_sub_one (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (n ^ 2 - 1) =
      (m : ℝ) ^ (n - 1) • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) := by
  ext i j
  rw [sq n, Matrix.smul_apply, smul_eq_mul, adjMatrix_pow_apply_eq_card_finsetWalkLength,
    adjMatrix_pow_apply_eq_card_finsetWalkLength,
    card_finsetWalkLength_mul_sub_one hn (p := n) (by omega) i j, Nat.cast_mul, Nat.cast_pow]

/-- Five fundamental power identities and non-equalities for the adjacency matrix `M` of
`Papers.arxiv_2603_15543.orientedDutchWindmill m n` (`2 ≤ m`, `3 ≤ n`). -/
theorem adjMatrix_pow_properties {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (2 * n - 1) =
      (m : ℝ) • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) ∧
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) ≠ 0 ∧
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (2 * n - 2) ≠
      (m : ℝ) • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 2) ∧
    (orientedDutchWindmill m n).adjMatrix ℝ ^ n ≠ (m : ℝ) • 1 ∧
    (orientedDutchWindmill m n).adjMatrix ℝ ^ (n ^ 2 - 1) =
      (m : ℝ) ^ (n - 1) • (orientedDutchWindmill m n).adjMatrix ℝ ^ (n - 1) :=
  ⟨adjMatrix_pow_two_mul_sub_one m hn,
    adjMatrix_pow_sub_one_ne_zero (by omega) hn,
    adjMatrix_pow_two_mul_sub_two_ne_smul hm hn,
    adjMatrix_pow_ne_smul_one hm hn,
    adjMatrix_pow_sq_sub_one m hn⟩

/-- Sharpness witness at `m = 0` (`3 ≤ n`): `M ^ (n - 1) = 0` when there are zero petals. -/
theorem adjMatrix_pow_sub_one_zero {n : ℕ} (hn : 3 ≤ n) :
    (orientedDutchWindmill 0 n).adjMatrix ℝ ^ (n - 1) = 0 := by
  rw [orientedDutchWindmill_zero_eq_bot, adjMatrix_bot, zero_pow (by omega)]

end MatrixPowers

/-! ### Transport to Arbitrary Isomorphic Realizations -/

section IsomorphicTransport

/-- Rank over any field `K` of the adjacency matrix of an arbitrary finite isomorphic realization
of $D_n^m$ (`1 ≤ m`, `2 ≤ n`). -/
theorem IsOrientedDutchWindmill.rank_adjMatrix_field {W : Type*} [Fintype W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n) (K : Type*) [Field K]
    (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (E.adjMatrix K).rank = m * (n - 2) + 2 := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  rw [← φ.reindex_adjMatrix K, Matrix.rank_reindex,
    rank_adjMatrix_orientedDutchWindmill_field K hm hn]

/-- Rank over `ℝ` of the adjacency matrix of an arbitrary finite isomorphic realization of $D_n^m$
(`1 ≤ m`, `2 ≤ n`). -/
theorem IsOrientedDutchWindmill.rank_adjMatrix {W : Type*} [Fintype W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n)
    (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (E.adjMatrix ℝ).rank = m * (n - 2) + 2 :=
  h.rank_adjMatrix_field ℝ hm hn

/-- An arbitrary finite isomorphic realization of $D_n^m$ (`2 ≤ n`) has an invertible real
adjacency matrix if and only if `m = 1`. -/
theorem IsOrientedDutchWindmill.isUnit_adjMatrix_iff {W : Type*} [Fintype W] [DecidableEq W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n) (hn : 2 ≤ n) :
    IsUnit (E.adjMatrix ℝ) ↔ m = 1 := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  rw [← φ.reindex_adjMatrix ℝ]
  change IsUnit (Matrix.reindexRingEquiv ℝ φ.toEquiv ((orientedDutchWindmill m n).adjMatrix ℝ)) ↔
    m = 1
  rw [MulEquiv.isUnit_map, isUnit_adjMatrix_orientedDutchWindmill_iff m hn]

/-- An arbitrary finite isomorphic realization of $D_n^m$ (`2 ≤ n`) has unit real adjacency
determinant if and only if `m = 1`. -/
theorem IsOrientedDutchWindmill.isUnit_det_adjMatrix_iff {W : Type*} [Fintype W] [DecidableEq W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n) (hn : 2 ≤ n) :
    IsUnit (E.adjMatrix ℝ).det ↔ m = 1 := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  rw [← φ.reindex_adjMatrix ℝ, Matrix.det_reindex_self,
    isUnit_det_adjMatrix_orientedDutchWindmill_iff m hn]

/-- For `m = 1` and `2 ≤ n`, the real adjacency matrix of any finite isomorphic realization of
$D_n^1$ has inverse equal to its transpose. -/
theorem IsOrientedDutchWindmill.adjMatrix_inv_eq_transpose_of_one {W : Type*} [Fintype W]
    [DecidableEq W] {E : Digraph W} {n : ℕ} (h : IsOrientedDutchWindmill E 1 n) (hn : 2 ≤ n) :
    (E.adjMatrix ℝ)⁻¹ = (E.adjMatrix ℝ)ᵀ := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  rw [← φ.reindex_adjMatrix ℝ, Matrix.inv_reindex,
    Papers.arxiv_2603_15543.adjMatrix_inv_eq_transpose_of_one hn, Matrix.transpose_reindex]

/-- Transport of all five adjacency matrix power identities and non-equalities (`2 ≤ m`, `3 ≤ n`)
to an arbitrary finite isomorphic realization of $D_n^m$. -/
theorem IsOrientedDutchWindmill.adjMatrix_pow_properties {W : Type*} [Fintype W] [DecidableEq W]
    {E : Digraph W} {m n : ℕ} (h : IsOrientedDutchWindmill E m n) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    E.adjMatrix ℝ ^ (2 * n - 1) = (m : ℝ) • E.adjMatrix ℝ ^ (n - 1) ∧
    E.adjMatrix ℝ ^ (n - 1) ≠ 0 ∧
    E.adjMatrix ℝ ^ (2 * n - 2) ≠ (m : ℝ) • E.adjMatrix ℝ ^ (n - 2) ∧
    E.adjMatrix ℝ ^ n ≠ (m : ℝ) • 1 ∧
    E.adjMatrix ℝ ^ (n ^ 2 - 1) = (m : ℝ) ^ (n - 1) • E.adjMatrix ℝ ^ (n - 1) := by
  obtain ⟨φ⟩ := isOrientedDutchWindmill_iff.mp h
  obtain ⟨h1, h2, h3, h4, h5⟩ := Papers.arxiv_2603_15543.adjMatrix_pow_properties hm hn
  let e : Matrix (Fin (m * (n - 1) + 1)) (Fin (m * (n - 1) + 1)) ℝ ≃ₐ[ℝ] Matrix W W ℝ :=
    Matrix.reindexAlgEquiv ℝ ℝ φ.toEquiv
  have hpow : ∀ k : ℕ,
      e ((orientedDutchWindmill m n).adjMatrix ℝ ^ k) = E.adjMatrix ℝ ^ k := fun k ↦
    φ.reindex_adjMatrix_pow ℝ k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg e h1
    rwa [map_smul, hpow, hpow] at this
  · intro hzero
    apply h2
    apply e.injective
    rwa [map_zero, hpow]
  · intro heq
    apply h3
    apply e.injective
    rwa [map_smul, hpow, hpow]
  · intro heq
    apply h4
    apply e.injective
    rwa [map_smul, map_one, hpow]
  · have := congrArg e h5
    rwa [map_smul, hpow, hpow] at this

end IsomorphicTransport

end Papers.arxiv_2603_15543
