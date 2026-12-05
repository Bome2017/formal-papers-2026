module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant,
   "Characteristic adjacency matrix associated with a hypergraph", arXiv:2608.18747,
   https://arxiv.org/abs/2608.18747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18747.Defs
public import Papers.arxiv_2608_18747.SpectralBounds

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Interlacing Properties of the Characteristic Adjacency Matrix $A_H$

This module formalizes Section 4.2 (*Interlacing properties of matrix $A_H$*) of Alain Bretto and
Alain Faisant, *Characteristic adjacency matrix associated with a hypergraph*
(`arXiv:2608.18747`), under standard Lean axioms.

## Main declarations

- **Principal-submatrix Cauchy interlacing for $A_H$**: `card_le_card_flags_of_embedding`,
  `eigenvalues₀_submatrix_adjMatrix_le`, `charEigenvalues₀_le_eigenvalues₀_submatrix_adjMatrix`,
  `charEigenvalues₀_interlacing_submatrix_adjMatrix`.
- **Exact spectrum of the hyperedge $1$-block $M_r$ and rank interlacing**:
  `onesBlockEigenvalues₀`, `onesBlockEigenvalues₀_antitone`, `sum_onesBlockEigenvalues₀`,
  `onesBlockEigenvalues₀_zero`, `onesBlockEigenvalues₀_of_pos`, `edgeBlockEmb`,
  `submatrix_adjMatrix_edgeBlockEmb`, `card_inc_le_card_flags`, `rank_le_card_flags`,
  `charEigenvalues₀_card_inc_zero_interlacing`, `charEigenvalues₀_card_inc_neg_one_interlacing`,
  `charEigenvalues₀_rank_zero_interlacing`, `charEigenvalues₀_rank_neg_one_interlacing`,
  `lambdaMin_le_neg_one_and_neg_one_le_charEigenvalues₀_rank_sub_one`.
- **Spectral theory, determinant, and inertia of the tournament block $N_n$**:
  `tournamentEigenvalues₀`, `tournamentEigenvalues₀_antitone`,
  `submatrix_tournamentHermitian_revPerm`, `tournamentEigenvalues₀_rev`,
  `sum_tournamentEigenvalues₀`, `sum_sq_tournamentEigenvalues₀`,
  `sqrt_sub_one_le_tournamentEigenvalues₀_zero`, `det_tournamentHermitian_add_two`,
  `det_tournamentHermitian_two_mul`, `det_tournamentHermitian_two_mul_add_one`,
  `tournamentEigenvalues₀_pos_of_lt_div_two`, `tournamentEigenvalues₀_two_mul_add_one_middle`,
  `tournamentEigenvalues₀_neg_of_le`, `tournamentEigenvalues₀_pos_iff`,
  `tournamentEigenvalues₀_neg_iff`, `tournamentEigenvalues₀_eq_zero_iff`,
  `tournamentEigenvalues₀_nonneg_iff`, `tournamentEigenvalues₀_nonpos_iff`,
  `sqrt_le_tournamentEigenvalues₀_zero_of_odd`, `tournamentEigenvalues₀_one_zero`,
  `tournamentEigenvalues₀_one_lt_sqrt_one`.
- **Vertex-block interlacing, maximum-degree spectral bounds, and inertia bounds**:
  `degree_le_card_flags`, `maxDegree_le_card_flags`,
  `charEigenvalues₀_interlacing_tournament_degree`,
  `charEigenvalues₀_interlacing_tournament_maxDegree`, `sqrt_maxDegree_sub_one_le_lambdaMax`,
  `sqrt_maxDegree_le_lambdaMax_of_odd_of_three_le`,
  `sqrt_maxDegree_le_lambdaMax_of_odd_of_isLoopless`,
  `singleLoopHypergraph`, `isWellFormed_singleLoopHypergraph`, `maxDegree_singleLoopHypergraph`,
  `lambdaMax_singleLoopHypergraph`, `lambdaMax_lt_sqrt_maxDegree_singleLoopHypergraph`,
  `le_ncard_nonneg_charEigenvalues₀`, `le_ncard_nonpos_charEigenvalues₀`,
  `div_two_maxDegree_le_ncard_nonpos_charEigenvalues₀`,
  `div_two_maxDegree_le_ncard_pos_charEigenvalues₀`,
  `div_two_maxDegree_le_ncard_neg_charEigenvalues₀`,
  `le_ncard_pos_charEigenvalues₀_of_isLoopless`, `le_ncard_neg_charEigenvalues₀_of_isLoopless`,
  `inertia_bounds_charEigenvalues₀_of_isLoopless`, `threeLoopsHypergraph`,
  `isWellFormed_threeLoopsHypergraph`, `maxDegree_threeLoopsHypergraph`,
  `ncard_pos_charEigenvalues₀_threeLoopsHypergraph`,
  `ncard_neg_charEigenvalues₀_threeLoopsHypergraph`,
  `ncard_pos_charEigenvalues₀_lt_threeLoopsHypergraph`.

## Source correspondence

- `articleJLAAA2026.tex`:
  - Section 4.2 Cauchy interlacing recall (lines 643–649): `eigenvalues₀_submatrix_adjMatrix_le`,
    `charEigenvalues₀_le_eigenvalues₀_submatrix_adjMatrix`,
    `charEigenvalues₀_interlacing_submatrix_adjMatrix`.
  - Section 4.2 Application 1 (lines 652–657): `onesBlockEigenvalues₀`,
    `onesBlockEigenvalues₀_zero`, `onesBlockEigenvalues₀_of_pos`,
    `submatrix_adjMatrix_edgeBlockEmb`, `charEigenvalues₀_card_inc_zero_interlacing`,
    `charEigenvalues₀_card_inc_neg_one_interlacing`, `charEigenvalues₀_rank_zero_interlacing`,
    `charEigenvalues₀_rank_neg_one_interlacing`,
    `lambdaMin_le_neg_one_and_neg_one_le_charEigenvalues₀_rank_sub_one`.
  - Section 4.2 Lemma 4.6 (`\label{lemPropertSpec}`, lines 666–690): `tournamentEigenvalues₀_rev`,
    `sum_tournamentEigenvalues₀`, `sum_sq_tournamentEigenvalues₀`,
    `sqrt_sub_one_le_tournamentEigenvalues₀_zero`, `sqrt_le_tournamentEigenvalues₀_zero_of_odd`.
  - Section 4.2 Application 2 / Proposition 4.7 (lines 692–715):
    `sqrt_maxDegree_sub_one_le_lambdaMax`, `sqrt_maxDegree_le_lambdaMax_of_odd_of_three_le`,
    `sqrt_maxDegree_le_lambdaMax_of_odd_of_isLoopless`, `le_ncard_nonneg_charEigenvalues₀`,
    `div_two_maxDegree_le_ncard_nonpos_charEigenvalues₀`,
    `div_two_maxDegree_le_ncard_pos_charEigenvalues₀`,
    `div_two_maxDegree_le_ncard_neg_charEigenvalues₀`,
    `le_ncard_pos_charEigenvalues₀_of_isLoopless`, `le_ncard_neg_charEigenvalues₀_of_isLoopless`,
    `inertia_bounds_charEigenvalues₀_of_isLoopless`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2608_18747

/-! ### 1. Principal-Submatrix Cauchy Interlacing for $A_H$ -/

section PrincipalInterlacing

variable {V E : Type*}

private lemma charEigenvalues₀_eq_of_decidable (H : MultiHypergraph V E) [LinearOrder E]
    [DecidableEq H.flags] (i : Fin #H.flags) :
    charEigenvalues₀ H i =
      (isHermitian_adjMatrix H).eigenvalues₀ (finCongr (Fintype.card_coe H.flags).symm i) := by
  rw [charEigenvalues₀_def, Subsingleton.elim (Classical.decEq H.flags) inferInstance]; rfl
private lemma eigenvalues₀_eq_of_charpoly {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly)
    (hcard : Fintype.card m = Fintype.card n) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ (finCongr hcard.symm i) = hB.eigenvalues₀ i := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hi : (i : ℕ) < Fintype.card m := by rw [hcard]; exact i.2
  have hval : hA.eigenvalues₀ ⟨i.1, hi⟩ = hB.eigenvalues₀ i := by
    simpa [List.getElem?_ofFn, hi, i.2] using congrArg (fun l : List ℝ ↦ l[i.1]?) hlist
  exact (congrArg hA.eigenvalues₀ rfl).trans hval
/-- Any finite type `m` embedding into `H.flags` has cardinality at most `#H.flags`. -/
theorem card_le_card_flags_of_embedding {H : MultiHypergraph V E} {m : Type*} [Fintype m]
    (f : m ↪ H.flags) : Fintype.card m ≤ #H.flags := by
  simpa [Fintype.card_coe] using Fintype.card_le_of_embedding f
/-- **Cauchy interlacing upper bound for principal submatrices of $A_H$.** For any embedding
`f : m ↪ H.flags`, the `s`-th decreasingly sorted eigenvalue of `(adjMatrix H).submatrix f f` is
at most `charEigenvalues₀ H ⟨s.1, _⟩`. -/
theorem eigenvalues₀_submatrix_adjMatrix_le (H : MultiHypergraph V E) [LinearOrder E]
    {m : Type*} [Fintype m] [DecidableEq m] (f : m ↪ H.flags) (s : Fin (Fintype.card m)) :
    ((isHermitian_adjMatrix H).submatrix f).eigenvalues₀ s ≤
      charEigenvalues₀ H ⟨s.1, Nat.lt_of_lt_of_le s.2 (card_le_card_flags_of_embedding f)⟩ := by
  let _ := Classical.decEq H.flags
  rw [charEigenvalues₀_eq_of_decidable]
  exact (isHermitian_adjMatrix H).eigenvalues₀_submatrix_le f s
/-- **Cauchy interlacing lower bound for principal submatrices of $A_H$.** For any embedding
`f : m ↪ H.flags`, `charEigenvalues₀ H` at index `s.1 + (#H.flags - Fintype.card m)` is at most
the `s`-th decreasingly sorted eigenvalue of `(adjMatrix H).submatrix f f`. -/
theorem charEigenvalues₀_le_eigenvalues₀_submatrix_adjMatrix (H : MultiHypergraph V E)
    [LinearOrder E] {m : Type*} [Fintype m] [DecidableEq m] (f : m ↪ H.flags)
    (s : Fin (Fintype.card m)) :
    charEigenvalues₀ H ⟨s.1 + (#H.flags - Fintype.card m), by
        have := card_le_card_flags_of_embedding f; omega⟩ ≤
      ((isHermitian_adjMatrix H).submatrix f).eigenvalues₀ s := by
  let _ := Classical.decEq H.flags
  rw [charEigenvalues₀_eq_of_decidable]
  exact (le_of_eq (by congr 1; ext; simp [Fintype.card_coe])).trans
    ((isHermitian_adjMatrix H).eigenvalues₀_le_eigenvalues₀_submatrix f s)
/-- **Two-sided Cauchy interlacing for principal submatrices of $A_H$:**
$\lambda_{s + |VE| - |m|}(A_H) \le \mu_s(B) \le \lambda_s(A_H)$. -/
theorem charEigenvalues₀_interlacing_submatrix_adjMatrix (H : MultiHypergraph V E)
    [LinearOrder E] {m : Type*} [Fintype m] [DecidableEq m] (f : m ↪ H.flags)
    (s : Fin (Fintype.card m)) :
    charEigenvalues₀ H ⟨s.1 + (#H.flags - Fintype.card m), by
        have := card_le_card_flags_of_embedding f; omega⟩ ≤
        ((isHermitian_adjMatrix H).submatrix f).eigenvalues₀ s ∧
      ((isHermitian_adjMatrix H).submatrix f).eigenvalues₀ s ≤
        charEigenvalues₀ H ⟨s.1, Nat.lt_of_lt_of_le s.2 (card_le_card_flags_of_embedding f)⟩ :=
  ⟨charEigenvalues₀_le_eigenvalues₀_submatrix_adjMatrix H f s,
   eigenvalues₀_submatrix_adjMatrix_le H f s⟩
private lemma charEigenvalues₀_interlacing_fin_submatrix {H : MultiHypergraph V E} [LinearOrder E]
    {t : ℕ} (f : Fin t ↪ H.flags) {B : Matrix (Fin t) (Fin t) ℂ} (hB : B.IsHermitian)
    (hf : (adjMatrix H).submatrix f f = B) (hle : t ≤ #H.flags) (s : Fin t) :
    charEigenvalues₀ H ⟨s.1 + (#H.flags - t), by omega⟩ ≤
        hB.eigenvalues₀ (finCongr (Fintype.card_fin t).symm s) ∧
      hB.eigenvalues₀ (finCongr (Fintype.card_fin t).symm s) ≤
        charEigenvalues₀ H ⟨s.1, Nat.lt_of_lt_of_le s.2 hle⟩ := by
  let s' : Fin (Fintype.card (Fin t)) := finCongr (Fintype.card_fin t).symm s
  have heig : ((isHermitian_adjMatrix H).submatrix f).eigenvalues₀ s' = hB.eigenvalues₀ s' :=
    eigenvalues₀_eq_of_charpoly ((isHermitian_adjMatrix H).submatrix f) hB
      (congrArg Matrix.charpoly hf) rfl s'
  have h1 := charEigenvalues₀_le_eigenvalues₀_submatrix_adjMatrix H f s'
  have h2 := eigenvalues₀_submatrix_adjMatrix_le H f s'
  rw [heig] at h1 h2
  exact ⟨(le_of_eq (by congr 1; ext; simp [s'])).trans h1, h2.trans (le_of_eq (by congr 1))⟩

end PrincipalInterlacing

/-! ### 2. Exact Spectrum of `onesBlock r` ($M_r$) and Rank Interlacing -/

section OnesBlockAndRankInterlacing

variable {V E : Type*}

/-- Decreasingly sorted real eigenvalues $\mu_1 \ge \mu_2 \ge \dots \ge \mu_r$ of the $r \times r$
all-ones-off-diagonal Hermitian block `onesBlock r` ($M_r$), indexed by `Fin r`. -/
noncomputable def onesBlockEigenvalues₀ (r : ℕ) : Fin r → ℝ :=
  (isHermitian_onesBlock r).eigenvalues₀ ∘ finCongr (Fintype.card_fin r).symm
/-- Definitional unfolding of `onesBlockEigenvalues₀`. -/
lemma onesBlockEigenvalues₀_def (r : ℕ) :
    onesBlockEigenvalues₀ r =
      (isHermitian_onesBlock r).eigenvalues₀ ∘ finCongr (Fintype.card_fin r).symm := rfl
/-- `onesBlockEigenvalues₀ r` is antitone (decreasingly sorted). -/
theorem onesBlockEigenvalues₀_antitone (r : ℕ) : Antitone (onesBlockEigenvalues₀ r) :=
  fun _ _ hij ↦ (isHermitian_onesBlock r).eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)
private lemma sum_fin_eigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (g : ℝ → ℝ) :
    ∑ j : Fin n, g (hA.eigenvalues j) =
      ∑ i : Fin n, g (hA.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)) := by
  let e : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n))
  exact Equiv.sum_comp e fun i ↦ g (hA.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i))
/-- The sum of the eigenvalues of `onesBlock r` vanishes: $\sum_{i=1}^r \mu_i = 0$. -/
@[simp] theorem sum_onesBlockEigenvalues₀ (r : ℕ) :
    ∑ i : Fin r, onesBlockEigenvalues₀ r i = 0 := by
  have htr := (isHermitian_onesBlock r).trace_eq_sum_eigenvalues
  have h0 : (onesBlock r).trace = 0 := by simp [Matrix.trace]
  rw [h0] at htr
  simpa [onesBlockEigenvalues₀_def] using
    (sum_fin_eigenvalues_eq (isHermitian_onesBlock r) id).symm.trans
      (Complex.ofReal_injective (by simpa using htr.symm))
private lemma onesBlockEigenvalues₀_dichotomy (r : ℕ) (i : Fin r) :
    onesBlockEigenvalues₀ r i = -1 ∨ onesBlockEigenvalues₀ r i = (r : ℝ) - 1 := by
  let hM := isHermitian_onesBlock r
  let j : Fin r :=
    Fintype.equivOfCardEq (Fintype.card_fin _) (finCongr (Fintype.card_fin r).symm i)
  have hj_eq : hM.eigenvalues j = onesBlockEigenvalues₀ r i := by
    simp [Matrix.IsHermitian.eigenvalues, j, onesBlockEigenvalues₀_def]
  rw [← hj_eq]
  let v : Fin r → ℂ := ⇑(hM.eigenvectorBasis j)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp
    ((WithLp.ofLp_eq_zero 2).ne.2 (hM.eigenvectorBasis.orthonormal.ne_zero j) : v ≠ 0)
  have hmul : ∀ k : Fin r, ((hM.eigenvalues j : ℂ) + 1) * v k = ∑ l : Fin r, v l := fun k ↦ by
    have h1 := congrFun (hM.mulVec_eigenvectorBasis j) k
    have h2 : (onesBlock r *ᵥ v) k + v k = ∑ l : Fin r, v l := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have her : ∑ l ∈ Finset.univ.erase k, onesBlock r k l * v l =
          ∑ l ∈ Finset.univ.erase k, v l :=
        Finset.sum_congr rfl fun l hl ↦ by simp [onesBlock_apply, (Finset.ne_of_mem_erase hl).symm]
      rw [onesBlock_apply, ite_eq_left rfl, zero_mul, zero_add, her,
        Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    calc ((hM.eigenvalues j : ℂ) + 1) * v k
        = (hM.eigenvalues j : ℂ) * v k + v k := by ring
      _ = (onesBlock r *ᵥ v) k + v k := by
          simpa [v, Complex.real_smul] using congrArg (· + v k) h1.symm
      _ = ∑ l : Fin r, v l := h2
  by_cases hsum : ∑ l : Fin r, v l = 0
  · left
    have heig : (hM.eigenvalues j : ℂ) + 1 = 0 :=
      (mul_eq_zero.mp ((hmul i₀).trans hsum)).resolve_right hi₀
    have hre := congrArg Complex.re heig; simp at hre; linarith
  · right
    have htot : ∑ k : Fin r, ((hM.eigenvalues j : ℂ) + 1) * v k =
        ∑ _k : Fin r, ∑ l : Fin r, v l := Finset.sum_congr rfl fun k _ ↦ hmul k
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at htot
    have hre := congrArg Complex.re (mul_right_cancel₀ hsum htot); simp at hre; linarith
/-- **Top eigenvalue of $M_r$:** for `0 < r`, $\mu_1 = r - 1$. -/
@[simp] theorem onesBlockEigenvalues₀_zero {r : ℕ} (hr : 0 < r) :
    onesBlockEigenvalues₀ r ⟨0, hr⟩ = (r : ℝ) - 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
  · have hsum := sum_onesBlockEigenvalues₀ 1; rw [Fin.sum_univ_one] at hsum; simpa using hsum
  · rcases onesBlockEigenvalues₀_dichotomy r ⟨0, hr⟩ with hneg | htop
    · exfalso
      have hle : ∀ i : Fin r, onesBlockEigenvalues₀ r i ≤ -1 := fun i ↦
        (onesBlockEigenvalues₀_antitone r (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))).trans_eq hneg
      have hsum : ∑ i : Fin r, onesBlockEigenvalues₀ r i ≤ ∑ _i : Fin r, (-1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hle i
      rw [sum_onesBlockEigenvalues₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    · exact htop
/-- **Remaining eigenvalues of $M_r$:** for `0 < i.1`, `onesBlockEigenvalues₀ r i = -1`. -/
theorem onesBlockEigenvalues₀_of_pos {r : ℕ} (i : Fin r) (hi : 0 < i.1) :
    onesBlockEigenvalues₀ r i = -1 := by
  have hr2 : 2 ≤ r := by omega
  have hr : 0 < r := by omega
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  rcases onesBlockEigenvalues₀_dichotomy r i with hneg | htop
  · exact hneg
  · exfalso
    let i₀ : Fin r := ⟨0, hr⟩
    have hii₀ : i ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
    have hge : ∀ k : Fin r, (-1 : ℝ) ≤ onesBlockEigenvalues₀ r k := fun k ↦ by
      rcases onesBlockEigenvalues₀_dichotomy r k with hk | hk <;> linarith
    let S : Finset (Fin r) := (Finset.univ.erase i₀).erase i
    have hi_mem : i ∈ (Finset.univ : Finset (Fin r)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩
    have hcard_S : #S = r - 2 := by
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]; omega
    have hsplit : ∑ k : Fin r, onesBlockEigenvalues₀ r k =
        onesBlockEigenvalues₀ r i₀ + (onesBlockEigenvalues₀ r i +
          ∑ k ∈ S, onesBlockEigenvalues₀ r k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hi_mem]
    have hlow : ((r - 2 : ℕ) : ℝ) * (-1) ≤ ∑ k ∈ S, onesBlockEigenvalues₀ r k := by
      calc ((r - 2 : ℕ) : ℝ) * (-1)
          = ∑ _k ∈ S, (-1 : ℝ) := by rw [Finset.sum_const, hcard_S, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, onesBlockEigenvalues₀ r k := Finset.sum_le_sum fun k _ ↦ hge k
    rw [sum_onesBlockEigenvalues₀, onesBlockEigenvalues₀_zero hr, htop] at hsplit
    rw [Nat.cast_sub hr2, Nat.cast_ofNat] at hlow; linarith
/-- Order-free flag embedding `Fin #(H.inc e) ↪ H.flags` of the hyperedge fiber over `e : E`,
requiring neither `[LinearOrder V]` nor `[DecidableEq V]`. -/
noncomputable def edgeBlockEmb (H : MultiHypergraph V E) (e : E) : Fin #(H.inc e) ↪ H.flags :=
  let φ : Fin #(H.inc e) ≃ H.inc e :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin])).symm
  { toFun := fun i ↦ ⟨((φ i).1, e),
      MultiHypergraph.mem_flags_iff.mpr ⟨H.mem_edges_of_mem_inc (φ i).2, (φ i).2⟩⟩
    inj' := fun _ _ h ↦ φ.injective (Subtype.ext (congrArg (fun p : H.flags ↦ p.1.1) h)) }
/-- Restricting `adjMatrix H` along `edgeBlockEmb H e` yields `onesBlock #(H.inc e)` without any
order assumption on `V`. -/
@[simp] theorem submatrix_adjMatrix_edgeBlockEmb (H : MultiHypergraph V E) [LinearOrder E]
    (e : E) :
    (adjMatrix H).submatrix (edgeBlockEmb H e) (edgeBlockEmb H e) = onesBlock #(H.inc e) := by
  ext i j; simp only [Matrix.submatrix_apply, onesBlock_apply]; split_ifs with hij
  · subst hij; exact adjMatrix_apply_self H _
  · exact adjMatrix_apply_same_edge
      (fun hv ↦ hij ((edgeBlockEmb H e).injective (Subtype.ext (Prod.ext hv rfl)))) rfl
/-- Every hyperedge cardinality `#(H.inc e)` is bounded above by `#H.flags`. -/
theorem card_inc_le_card_flags (H : MultiHypergraph V E) (e : E) : #(H.inc e) ≤ #H.flags := by
  have := card_le_card_flags_of_embedding (edgeBlockEmb H e); rwa [Fintype.card_fin] at this
/-- The rank `rank H` never exceeds the total number of flags `#H.flags`. -/
theorem rank_le_card_flags (H : MultiHypergraph V E) : rank H ≤ #H.flags :=
  Finset.sup_le fun e _ ↦ card_inc_le_card_flags H e
/-- **Hyperedge $1$-block top-eigenvalue interlacing:** for `0 < #(H.inc e)`,
$\lambda_{|VE| - |\varepsilon(e)| + 1} \le |\varepsilon(e)| - 1 \le \lambda_{\max}(H)$. -/
theorem charEigenvalues₀_card_inc_zero_interlacing (H : MultiHypergraph V E) [LinearOrder E]
    {e : E} (hr : 0 < #(H.inc e)) :
    charEigenvalues₀ H ⟨#H.flags - #(H.inc e),
        by have := card_inc_le_card_flags H e; omega⟩ ≤ (#(H.inc e) : ℝ) - 1 ∧
      (#(H.inc e) : ℝ) - 1 ≤ lambdaMax H := by
  have hle := card_inc_le_card_flags H e
  have hpos : 0 < #H.flags := Nat.lt_of_lt_of_le hr hle
  obtain ⟨hlow, hhigh⟩ := charEigenvalues₀_interlacing_fin_submatrix (edgeBlockEmb H e)
    (isHermitian_onesBlock #(H.inc e)) (submatrix_adjMatrix_edgeBlockEmb H e) hle ⟨0, hr⟩
  have hμ : (isHermitian_onesBlock #(H.inc e)).eigenvalues₀
      (finCongr (Fintype.card_fin #(H.inc e)).symm ⟨0, hr⟩) = (#(H.inc e) : ℝ) - 1 :=
    onesBlockEigenvalues₀_zero hr
  rw [hμ] at hlow hhigh
  refine ⟨(le_of_eq (by congr 1; simp)).trans hlow, hhigh.trans_eq ?_⟩
  rw [lambdaMax_eq_of_nonempty (Finset.card_pos.mp hpos)]
/-- **Hyperedge $1$-block `-1`-eigenvalue interlacing:** for `s : Fin #(H.inc e)` with `0 < s.1`,
$\lambda_{|VE| - |\varepsilon(e)| + s + 1} \le -1 \le \lambda_{s + 1}$. -/
theorem charEigenvalues₀_card_inc_neg_one_interlacing (H : MultiHypergraph V E) [LinearOrder E]
    {e : E} (s : Fin #(H.inc e)) (hs : 0 < s.1) :
    charEigenvalues₀ H ⟨#H.flags - #(H.inc e) + s.1,
        by have := card_inc_le_card_flags H e; omega⟩ ≤ -1 ∧
      (-1 : ℝ) ≤ charEigenvalues₀ H ⟨s.1,
        Nat.lt_of_lt_of_le s.2 (card_inc_le_card_flags H e)⟩ := by
  obtain ⟨hlow, hhigh⟩ := charEigenvalues₀_interlacing_fin_submatrix (edgeBlockEmb H e)
    (isHermitian_onesBlock #(H.inc e)) (submatrix_adjMatrix_edgeBlockEmb H e)
    (card_inc_le_card_flags H e) s
  have hμ : (isHermitian_onesBlock #(H.inc e)).eigenvalues₀
      (finCongr (Fintype.card_fin #(H.inc e)).symm s) = -1 := onesBlockEigenvalues₀_of_pos s hs
  rw [hμ] at hlow hhigh
  exact ⟨(le_of_eq (by congr 1; ext; simp [Nat.add_comm])).trans hlow, hhigh⟩
private lemma exists_edge_card_inc_eq_rank_of_pos {H : MultiHypergraph V E} (hr : 0 < rank H) :
    ∃ e ∈ H.edges, #(H.inc e) = rank H := by
  refine exists_eq_rank ?_
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [rank_def, hemp] at hr
/-- **Rank $1$-block top-eigenvalue interlacing:** when `0 < rank H`,
$\lambda_{|VE| - r(H) + 1} \le r(H) - 1 \le \lambda_{\max}(H)$. -/
theorem charEigenvalues₀_rank_zero_interlacing (H : MultiHypergraph V E) [LinearOrder E]
    (hr : 0 < rank H) :
    charEigenvalues₀ H ⟨#H.flags - rank H,
        by have := rank_le_card_flags H; omega⟩ ≤ (rank H : ℝ) - 1 ∧
      (rank H : ℝ) - 1 ≤ lambdaMax H := by
  obtain ⟨e, -, he⟩ := exists_edge_card_inc_eq_rank_of_pos hr
  obtain ⟨hlow, hhigh⟩ :=
    charEigenvalues₀_card_inc_zero_interlacing H (e := e) (by rw [he]; exact hr)
  rw [he] at hhigh
  exact ⟨(le_of_eq (by congr 1; ext; simp [he])).trans (hlow.trans_eq (by rw [he])), hhigh⟩
/-- **Rank $1$-block `-1`-eigenvalue interlacing:** for `s : Fin (rank H)` with `0 < s.1`,
$\lambda_{|VE| - r(H) + s + 1} \le -1 \le \lambda_{s + 1}$. -/
theorem charEigenvalues₀_rank_neg_one_interlacing (H : MultiHypergraph V E) [LinearOrder E]
    (s : Fin (rank H)) (hs : 0 < s.1) :
    charEigenvalues₀ H ⟨#H.flags - rank H + s.1,
        by have := rank_le_card_flags H; omega⟩ ≤ -1 ∧
      (-1 : ℝ) ≤ charEigenvalues₀ H ⟨s.1, Nat.lt_of_lt_of_le s.2 (rank_le_card_flags H)⟩ := by
  obtain ⟨e, -, he⟩ := exists_edge_card_inc_eq_rank_of_pos (Nat.zero_lt_of_lt s.2)
  let s' : Fin #(H.inc e) := ⟨s.1, by rw [he]; exact s.2⟩
  obtain ⟨hlow, hhigh⟩ := charEigenvalues₀_card_inc_neg_one_interlacing H s' hs
  exact ⟨(le_of_eq (by congr 1; ext; simp [s', he])).trans hlow, hhigh.trans_eq (by congr 1)⟩
/-- **Endpoint `-1`-interlacing at index `rank H - 1`:** when `2 ≤ rank H`,
$\lambda_{\min}(H) \le -1 \le \lambda_{r(H)}$. -/
theorem lambdaMin_le_neg_one_and_neg_one_le_charEigenvalues₀_rank_sub_one
    (H : MultiHypergraph V E) [LinearOrder E] (hr : 2 ≤ rank H) :
    lambdaMin H ≤ -1 ∧
      (-1 : ℝ) ≤ charEigenvalues₀ H ⟨rank H - 1, by have := rank_le_card_flags H; omega⟩ := by
  have hle := rank_le_card_flags H
  have hpos : 0 < #H.flags := by omega
  let s : Fin (rank H) := ⟨rank H - 1, by omega⟩
  obtain ⟨hlow, hhigh⟩ := charEigenvalues₀_rank_neg_one_interlacing H s (by simp [s]; omega)
  rw [lambdaMin_eq_of_nonempty (Finset.card_pos.mp hpos)]
  exact ⟨(le_of_eq (by congr 1; ext; simp [s]; omega)).trans hlow, hhigh⟩

end OnesBlockAndRankInterlacing

/-! ### 3. Tournament Hermitian Matrix $N_n$: Symmetry, Moments, Determinant, and Inertia -/

section TournamentSpectrum

/-- Decreasingly sorted real eigenvalues $\nu_1 \ge \nu_2 \ge \dots \ge \nu_n$ of the $n \times n$
tournament Hermitian matrix `tournamentHermitian n` ($N_n$), indexed by `Fin n`. -/
noncomputable def tournamentEigenvalues₀ (n : ℕ) : Fin n → ℝ :=
  (isHermitian_tournamentHermitian n).eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm
/-- Definitional unfolding of `tournamentEigenvalues₀`. -/
lemma tournamentEigenvalues₀_def (n : ℕ) :
    tournamentEigenvalues₀ n =
      (isHermitian_tournamentHermitian n).eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm := rfl
/-- `tournamentEigenvalues₀ n` is antitone (decreasingly sorted). -/
theorem tournamentEigenvalues₀_antitone (n : ℕ) : Antitone (tournamentEigenvalues₀ n) :=
  fun _ _ hij ↦
    (isHermitian_tournamentHermitian n).eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)
/-- Reversing the index order via `Fin.revPerm` negates `tournamentHermitian n`. -/
@[simp] theorem submatrix_tournamentHermitian_revPerm (n : ℕ) :
    (tournamentHermitian n).submatrix Fin.revPerm Fin.revPerm = -tournamentHermitian n := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.revPerm_apply, tournamentHermitian_apply,
    Matrix.neg_apply, Fin.rev_lt_rev]
  rcases lt_trichotomy i j with hlt | rfl | hgt <;> simp [*, not_lt_of_gt]
private lemma eigenvalues₀_neg_eq_neg_rev {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin m))) :
    hA.neg.eigenvalues₀ k = -hA.eigenvalues₀ k.rev := by
  have hchar_neg : (-A).charpoly =
      ∏ j : Fin m, (Polynomial.X - Polynomial.C (-(hA.eigenvalues j : ℂ))) := by
    let U : Matrix (Fin m) (Fin m) ℂ := hA.eigenvectorUnitary
    let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
    have hspec : A = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hneg : -A = U * Matrix.diagonal (fun j ↦ -(hA.eigenvalues j : ℂ)) * star U := by
      have hd : Matrix.diagonal (fun j ↦ -(hA.eigenvalues j : ℂ)) = -D := by
        ext a b; by_cases hab : a = b <;> simp [D, hab]
      rw [hd, hspec, Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.one_mul, Matrix.charpoly_diagonal]
  have hroots : (-A).charpoly.roots =
      Multiset.map (fun j : Fin (Fintype.card (Fin m)) ↦ ((-hA.eigenvalues₀ j.rev : ℝ) : ℂ))
        Finset.univ.val := by
    rw [hchar_neg, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton,
        Matrix.IsHermitian.eigenvalues, ← Complex.ofReal_neg]
      let e₁ : Fin m ≃ Fin (Fintype.card (Fin m)) :=
        (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      let e₂ : Fin m ≃ Fin (Fintype.card (Fin m)) := e₁.trans Fin.revPerm
      have huniv : Finset.univ.val.map e₂ =
          (Finset.univ : Finset (Fin (Fintype.card (Fin m)))).val :=
        congrArg Finset.val (Finset.map_univ_equiv e₂)
      calc Multiset.map (fun j : Fin m ↦ ((-hA.eigenvalues₀ (e₁ j) : ℝ) : ℂ)) Finset.univ.val
          = Multiset.map
              (fun x : Fin (Fintype.card (Fin m)) ↦ ((-hA.eigenvalues₀ x.rev : ℝ) : ℂ))
              (Finset.univ.val.map e₂) := by
            rw [Multiset.map_map]; simp [e₂, Function.comp_def]
        _ = _ := by rw [huniv]
    · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
  have hant : Antitone (fun j : Fin (Fintype.card (Fin m)) ↦ -hA.eigenvalues₀ j.rev) :=
    fun a b hab ↦ neg_le_neg (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab))
  have hsort : ((-A).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn (fun j : Fin (Fintype.card (Fin m)) ↦ -hA.eigenvalues₀ j.rev) := by
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn]
    simp_rw [Function.comp_def, RCLike.re_eq_complex_re, Complex.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hant.sortedGE_ofFn
  exact congrFun (List.ofFn_inj.mp (hA.neg.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)) k
/-- **Spectral symmetry of $N_n$ about `0`.** Reversing the index `i ↦ i.rev` negates
`tournamentEigenvalues₀ n`: $\nu_{n + 1 - i} = -\nu_i$. -/
theorem tournamentEigenvalues₀_rev (n : ℕ) (i : Fin n) :
    tournamentEigenvalues₀ n i.rev = -tournamentEigenvalues₀ n i := by
  let hN := isHermitian_tournamentHermitian n
  have hchar : (-tournamentHermitian n).charpoly = (tournamentHermitian n).charpoly := by
    rw [← submatrix_tournamentHermitian_revPerm]
    exact Matrix.charpoly_reindex Fin.revPerm.symm (tournamentHermitian n)
  let k : Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm i.rev
  have heq1 : hN.neg.eigenvalues₀ k = hN.eigenvalues₀ k :=
    eigenvalues₀_eq_of_charpoly hN.neg hN hchar rfl k
  have heq2 : hN.neg.eigenvalues₀ k = -hN.eigenvalues₀ k.rev :=
    eigenvalues₀_neg_eq_neg_rev hN k
  have hkrev : k.rev = finCongr (Fintype.card_fin n).symm i := by ext; simp [k, Fin.rev]; omega
  simp only [tournamentEigenvalues₀_def, Function.comp_apply]
  change hN.eigenvalues₀ k = -hN.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)
  rw [← heq1, heq2, hkrev]
/-- **First spectral moment of $N_n$.** The eigenvalues of `tournamentHermitian n` sum to `0`. -/
@[simp] theorem sum_tournamentEigenvalues₀ (n : ℕ) :
    ∑ i : Fin n, tournamentEigenvalues₀ n i = 0 := by
  have h := (Equiv.sum_comp Fin.revPerm (tournamentEigenvalues₀ n)).symm
  simp only [Fin.revPerm_apply, tournamentEigenvalues₀_rev, Finset.sum_neg_distrib] at h; linarith
/-- **Second spectral moment of $N_n$:** $\sum_{i=1}^n \nu_i^2 = n(n - 1)$. -/
theorem sum_sq_tournamentEigenvalues₀ (n : ℕ) :
    ∑ i : Fin n, (tournamentEigenvalues₀ n i) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  let hN := isHermitian_tournamentHermitian n
  let U : Matrix (Fin n) (Fin n) ℂ := hN.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hN.eigenvalues)
  have hspec : tournamentHermitian n = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hN.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hN.eigenvectorUnitary
  have hsq : tournamentHermitian n * tournamentHermitian n = U * (D * D) * star U := by
    calc tournamentHermitian n * tournamentHermitian n
        = (U * D * star U) * (U * D * star U) := by rw [← hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_eig : (tournamentHermitian n * tournamentHermitian n).trace =
      ∑ j : Fin n, ((hN.eigenvalues j : ℂ) ^ 2) := by
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ← sq,
      Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl
  have htr_mat : (tournamentHermitian n * tournamentHermitian n).trace =
      (n : ℂ) * ((n : ℂ) - 1) := by
    rcases eq_zero_or_pos n with rfl | hn
    · simp [Matrix.trace]
    · have hdiag : ∀ i : Fin n, (tournamentHermitian n * tournamentHermitian n) i i =
          (n : ℂ) - 1 := fun i ↦ by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hself : tournamentHermitian n i i * tournamentHermitian n i i = 0 := by simp
        have hoff : ∀ j ∈ Finset.univ.erase i,
            tournamentHermitian n i j * tournamentHermitian n j i = 1 := fun j hj ↦ by
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
          · simp [tournamentHermitian_apply, hlt, not_lt_of_gt hlt]
          · simp [tournamentHermitian_apply, hgt, not_lt_of_gt hgt]
        rw [hself, zero_add, Finset.sum_congr rfl hoff, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
      simp [Matrix.trace, hdiag]; ring
  have hsum_real : ∑ j : Fin n, (hN.eigenvalues j) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_pow]; push_cast
    exact htr_eig.symm.trans htr_mat
  exact (sum_fin_eigenvalues_eq hN (fun x ↦ x ^ 2)).symm.trans hsum_real
private lemma tournamentEigenvalues₀_zero_nonneg {n : ℕ} (hn : 0 < n) :
    0 ≤ tournamentEigenvalues₀ n ⟨0, hn⟩ := by
  let i₀ : Fin n := ⟨0, hn⟩
  have h0le : i₀ ≤ i₀.rev := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  have hle := tournamentEigenvalues₀_antitone n h0le
  rw [tournamentEigenvalues₀_rev] at hle; linarith
private lemma sq_tournamentEigenvalues₀_le_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (tournamentEigenvalues₀ n i) ^ 2 ≤ (tournamentEigenvalues₀ n ⟨0, hn⟩) ^ 2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine sq_le_sq.mpr ?_
  rw [abs_of_nonneg (tournamentEigenvalues₀_zero_nonneg hn), abs_le]
  have hi0 : i₀ ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  have hrev0 : i₀ ≤ i.rev := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  refine ⟨?_, tournamentEigenvalues₀_antitone n hi0⟩
  have hrev := tournamentEigenvalues₀_antitone n hrev0
  rw [tournamentEigenvalues₀_rev] at hrev; linarith
/-- **General top-eigenvalue lower bound for $N_n$:** for `n > 0`, $\sqrt{n - 1} \le \nu_1(N_n)$. -/
theorem sqrt_sub_one_le_tournamentEigenvalues₀_zero {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((n : ℝ) - 1) ≤ tournamentEigenvalues₀ n ⟨0, hn⟩ := by
  rw [Real.sqrt_le_left (tournamentEigenvalues₀_zero_nonneg hn)]
  have hsum : (n : ℝ) * ((n : ℝ) - 1) ≤
      ∑ _i : Fin n, (tournamentEigenvalues₀ n ⟨0, hn⟩) ^ 2 := by
    rw [← sum_sq_tournamentEigenvalues₀ n]
    exact Finset.sum_le_sum fun i _ ↦ sq_tournamentEigenvalues₀_le_zero hn i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast hn)
private lemma det_of_row_zero_col_zero {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (hr : ∀ j : Fin (n + 2), j ≠ 1 → M 0 j = 0)
    (hc : ∀ k : Fin n, M k.succ.succ 0 = 0) :
    M.det = -M 0 1 * M 1 0 *
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (1 : Fin (n + 2))
    (fun j _ hj ↦ by rw [hr j hj]; ring) (fun h1 ↦ False.elim (h1 (Finset.mem_univ _)))]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove
  change (-1 : ℂ) ^ ((1 : Fin (n + 2)) : ℕ) * M 0 1 * M'.det = _
  have h1val : ((1 : Fin (n + 2)) : ℕ) = 1 := rfl
  rw [h1val, pow_one]
  have hM'_det : M'.det =
      M 1 0 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n + 1))
      (fun i _ hi ↦ by
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        have hm0 : M' k.succ 0 = 0 := hc k
        rw [hm0]; ring)
      (fun h0 ↦ False.elim (h0 (Finset.mem_univ _)))]
    have h00 : M' 0 0 = M 1 0 := rfl
    have hsub : M'.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
        M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
      ext a b
      change M ((0 : Fin (n + 1)).succAbove a).succ ((1 : Fin (n + 2)).succAbove b.succ) =
        M a.succ.succ b.succ.succ
      have ha : (0 : Fin (n + 1)).succAbove a = a.succ := Fin.zero_succAbove a
      have hb : (1 : Fin (n + 2)).succAbove b.succ = b.succ.succ := by
        ext; simp [Fin.succAbove, Fin.lt_def]
      rw [ha, hb]
    rw [Fin.val_zero, pow_zero, one_mul, h00, hsub]
  rw [hM'_det]; ring
/-- **Two-step determinant recurrence for $N_n$:** $\det(N_{n + 2}) = -\det(N_n)$. -/
theorem det_tournamentHermitian_add_two (n : ℕ) :
    (tournamentHermitian (n + 2)).det = -(tournamentHermitian n).det := by
  let N := tournamentHermitian (n + 2)
  have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let M₁ := N.updateRow 0 (N 0 + (-1 : ℂ) • N 1)
  let M₂ := M₁.updateCol 0 (fun r ↦ M₁ r 0 + (-1 : ℂ) • M₁ r 1)
  rw [← Matrix.det_updateRow_add_smul_self N h01 (-1 : ℂ),
    ← Matrix.det_updateCol_add_smul_self M₁ h01 (-1 : ℂ)]
  have hr : ∀ j : Fin (n + 2), j ≠ 1 → M₂ 0 j = 0 := fun j hj ↦ by
    by_cases hj0 : j = 0
    · subst hj0; simp [M₂, M₁, N, tournamentHermitian_apply]
    · have hj_gt1 : (1 : Fin (n + 2)) < j := by
        rw [Fin.lt_def]; change 1 < j.1
        have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h); omega
      have h0lt1 : (0 : Fin (n + 2)) < 1 := by rw [Fin.lt_def]; exact Nat.zero_lt_one
      have hj_gt0 : (0 : Fin (n + 2)) < j := lt_trans h0lt1 hj_gt1
      simp [M₂, M₁, hj0, N, tournamentHermitian_apply, hj_gt0, hj_gt1]
  have hc : ∀ k : Fin n, M₂ k.succ.succ 0 = 0 := fun k ↦ by
    have hk0 : (0 : Fin (n + 2)) < k.succ.succ := Fin.succ_pos _
    have hk1 : (1 : Fin (n + 2)) < k.succ.succ := Fin.succ_lt_succ_iff.mpr (Fin.succ_pos k)
    have hkne : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    simp [M₂, M₁, hkne, N, tournamentHermitian_apply, hk0, hk1, not_lt_of_gt hk0,
      not_lt_of_gt hk1]
  have hm01 : M₂ 0 1 = Complex.I := by simp [M₂, M₁, h01.symm, N, tournamentHermitian_apply]
  have hm10 : M₂ 1 0 = -Complex.I := by simp [M₂, M₁, h01.symm, N, tournamentHermitian_apply]
  have hsub : M₂.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
      tournamentHermitian n := by
    ext a b
    simp [M₂, M₁, Fin.succ_ne_zero, N, tournamentHermitian_apply]
  rw [det_of_row_zero_col_zero M₂ hr hc, hm01, hm10, hsub]; simp
/-- **Even-dimension determinant of $N_{2t}$:** $\det(N_{2t}) = (-1)^t$. -/
@[simp] theorem det_tournamentHermitian_two_mul (t : ℕ) :
    (tournamentHermitian (2 * t)).det = (-1 : ℂ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : 2 * (t + 1) = 2 * t + 2 := by ring
    rw [h2, det_tournamentHermitian_add_two, ih, pow_succ]; ring
/-- **Odd-dimension determinant of $N_{2t+1}$:** $\det(N_{2t+1}) = 0$. -/
@[simp] theorem det_tournamentHermitian_two_mul_add_one (t : ℕ) :
    (tournamentHermitian (2 * t + 1)).det = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by ring
    rw [h2, det_tournamentHermitian_add_two, ih, neg_zero]
private lemma prod_fin_eigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A.det = ((∏ i : Fin n, hA.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i) : ℝ) : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues, Complex.ofReal_prod]
  let e : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n))
  exact Equiv.prod_comp e fun i ↦
    ((hA.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i) : ℝ) : ℂ)
private lemma tournamentEigenvalues₀_two_mul_ne_zero {t : ℕ} (i : Fin (2 * t)) :
    tournamentEigenvalues₀ (2 * t) i ≠ 0 := by
  intro hi0
  have hdet := prod_fin_eigenvalues_eq (isHermitian_tournamentHermitian (2 * t))
  rw [det_tournamentHermitian_two_mul] at hdet
  have hprod : ∏ j : Fin (2 * t), tournamentEigenvalues₀ (2 * t) j = (-1 : ℝ) ^ t :=
    Complex.ofReal_injective (by simpa [tournamentEigenvalues₀_def] using hdet.symm)
  have hzero : ∏ j : Fin (2 * t), tournamentEigenvalues₀ (2 * t) j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi0
  exact pow_ne_zero t (by norm_num : (-1 : ℝ) ≠ 0) (hprod.symm.trans hzero)
private lemma submatrix_tournamentHermitian_castSucc (n : ℕ) :
    (tournamentHermitian (n + 1)).submatrix Fin.castSuccEmb Fin.castSuccEmb =
      tournamentHermitian n := by
  ext i j; simp [tournamentHermitian_apply]
/-- **Strict positivity on the upper half of $\mathrm{Spec}(N_n)$.** Every index `i : Fin n` with
`i.1 < n / 2` satisfies `0 < tournamentEigenvalues₀ n i`. -/
theorem tournamentEigenvalues₀_pos_of_lt_div_two {n : ℕ} {i : Fin n} (hi : i.1 < n / 2) :
    0 < tournamentEigenvalues₀ n i := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have hle : i ≤ i.rev := by rw [Fin.le_iff_val_le_val, Fin.val_rev]; omega
    have hnonneg : 0 ≤ tournamentEigenvalues₀ (2 * t) i := by
      have h := tournamentEigenvalues₀_antitone (2 * t) hle
      rw [tournamentEigenvalues₀_rev] at h; linarith
    exact lt_of_le_of_ne hnonneg (tournamentEigenvalues₀_two_mul_ne_zero i).symm
  · let i' : Fin (2 * t) := ⟨i.1, by omega⟩
    have hi'_pos : 0 < tournamentEigenvalues₀ (2 * t) i' := by
      have hle : i' ≤ i'.rev := by rw [Fin.le_iff_val_le_val, Fin.val_rev]; simp [i']; omega
      have hnonneg : 0 ≤ tournamentEigenvalues₀ (2 * t) i' := by
        have h := tournamentEigenvalues₀_antitone (2 * t) hle
        rw [tournamentEigenvalues₀_rev] at h; linarith
      exact lt_of_le_of_ne hnonneg (tournamentEigenvalues₀_two_mul_ne_zero i').symm
    let hN := isHermitian_tournamentHermitian (2 * t + 1)
    let k : Fin (Fintype.card (Fin (2 * t))) := finCongr (Fintype.card_fin (2 * t)).symm i'
    have hsub := hN.eigenvalues₀_submatrix_le Fin.castSuccEmb k
    have heq_sub : (hN.submatrix Fin.castSuccEmb).eigenvalues₀ k =
        tournamentEigenvalues₀ (2 * t) i' :=
      eigenvalues₀_eq_of_charpoly (hN.submatrix Fin.castSuccEmb)
        (isHermitian_tournamentHermitian (2 * t))
        (congrArg Matrix.charpoly (submatrix_tournamentHermitian_castSucc (2 * t))) rfl k
    have heq_top : hN.eigenvalues₀
        (Fin.castLE (Fintype.card_le_of_embedding Fin.castSuccEmb) k) =
        tournamentEigenvalues₀ (2 * t + 1) i := by
      rw [tournamentEigenvalues₀_def]; congr 1
    rw [heq_sub, heq_top] at hsub
    exact lt_of_lt_of_le hi'_pos hsub
/-- **Middle zero eigenvalue of $N_{2t + 1}$:** `tournamentEigenvalues₀ (2 * t + 1) ⟨t, _⟩ = 0`. -/
@[simp] theorem tournamentEigenvalues₀_two_mul_add_one_middle (t : ℕ) :
    tournamentEigenvalues₀ (2 * t + 1) ⟨t, by omega⟩ = 0 := by
  let m : Fin (2 * t + 1) := ⟨t, by omega⟩
  have hmrev : m.rev = m := by ext; simp [m, Fin.rev]; omega
  have h := tournamentEigenvalues₀_rev (2 * t + 1) m
  rw [hmrev] at h; linarith
/-- **Strict negativity on the lower half of $\mathrm{Spec}(N_n)$.** Every index `i : Fin n` with
`(n + 1) / 2 ≤ i.1` satisfies `tournamentEigenvalues₀ n i < 0`. -/
theorem tournamentEigenvalues₀_neg_of_le {n : ℕ} {i : Fin n} (hi : (n + 1) / 2 ≤ i.1) :
    tournamentEigenvalues₀ n i < 0 := by
  have hrev_lt : (i.rev).1 < n / 2 := by rw [Fin.val_rev]; omega
  have hpos := tournamentEigenvalues₀_pos_of_lt_div_two hrev_lt
  rw [tournamentEigenvalues₀_rev] at hpos; linarith
/-- Exact index characterization of strictly positive eigenvalues of `tournamentHermitian n`. -/
@[simp] theorem tournamentEigenvalues₀_pos_iff {n : ℕ} {i : Fin n} :
    0 < tournamentEigenvalues₀ n i ↔ i.1 < n / 2 := by
  refine ⟨fun hpos ↦ ?_, tournamentEigenvalues₀_pos_of_lt_div_two⟩
  by_contra hnot
  rcases lt_or_ge i.1 ((n + 1) / 2) with hmid | hge
  · rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · omega
    · have hit : i = ⟨t, by omega⟩ := Fin.ext (by change i.1 = t; omega)
      rw [hit, tournamentEigenvalues₀_two_mul_add_one_middle] at hpos
      exact lt_irrefl 0 hpos
  · exact lt_asymm hpos (tournamentEigenvalues₀_neg_of_le hge)
/-- Exact index characterization of strictly negative eigenvalues of `tournamentHermitian n`. -/
@[simp] theorem tournamentEigenvalues₀_neg_iff {n : ℕ} {i : Fin n} :
    tournamentEigenvalues₀ n i < 0 ↔ (n + 1) / 2 ≤ i.1 := by
  refine ⟨fun hneg ↦ ?_, tournamentEigenvalues₀_neg_of_le⟩
  by_contra hnot
  rcases lt_or_ge i.1 (n / 2) with hlt | hmid
  · exact lt_asymm hneg (tournamentEigenvalues₀_pos_of_lt_div_two hlt)
  · rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · omega
    · have hit : i = ⟨t, by omega⟩ := Fin.ext (by change i.1 = t; omega)
      rw [hit, tournamentEigenvalues₀_two_mul_add_one_middle] at hneg
      exact lt_irrefl 0 hneg
/-- Exact index characterization of zero eigenvalues of `tournamentHermitian n`. -/
theorem tournamentEigenvalues₀_eq_zero_iff {n : ℕ} {i : Fin n} :
    tournamentEigenvalues₀ n i = 0 ↔ 2 * i.1 + 1 = n := by
  refine ⟨fun h0 ↦ ?_, fun hmid ↦ ?_⟩
  · have h1 : ¬ i.1 < n / 2 := fun h ↦
      ne_of_gt (tournamentEigenvalues₀_pos_of_lt_div_two h) h0
    have h2 : ¬ (n + 1) / 2 ≤ i.1 := fun h ↦
      ne_of_lt (tournamentEigenvalues₀_neg_of_le h) h0
    omega
  · obtain ⟨t, rfl⟩ : Odd n := ⟨i.1, hmid.symm⟩
    have hit : i = ⟨t, by omega⟩ := Fin.ext (by change i.1 = t; omega)
    rw [hit, tournamentEigenvalues₀_two_mul_add_one_middle]
/-- Nonnegative eigenvalues of `tournamentHermitian n` occupy indices `i.1 < (n + 1) / 2`. -/
theorem tournamentEigenvalues₀_nonneg_iff {n : ℕ} {i : Fin n} :
    0 ≤ tournamentEigenvalues₀ n i ↔ i.1 < (n + 1) / 2 := by
  rw [← not_lt, tournamentEigenvalues₀_neg_iff, not_le]
/-- Nonpositive eigenvalues of `tournamentHermitian n` occupy indices `n / 2 ≤ i.1`. -/
theorem tournamentEigenvalues₀_nonpos_iff {n : ℕ} {i : Fin n} :
    tournamentEigenvalues₀ n i ≤ 0 ↔ n / 2 ≤ i.1 := by
  rw [← not_lt, tournamentEigenvalues₀_pos_iff, not_lt]
/-- **Odd-dimension top-eigenvalue lower bound for $N_n$ (`n ≥ 3`).** When `n` is odd and
`3 ≤ n`, $\sqrt{n} \le \nu_1(N_n)$. -/
theorem sqrt_le_tournamentEigenvalues₀_zero_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    Real.sqrt (n : ℝ) ≤ tournamentEigenvalues₀ n ⟨0, by omega⟩ := by
  obtain ⟨t, rfl⟩ := hodd
  have ht : 1 ≤ t := by omega
  have hpos : 0 < 2 * t + 1 := by omega
  rw [Real.sqrt_le_left (tournamentEigenvalues₀_zero_nonneg hpos)]
  let m : Fin (2 * t + 1) := ⟨t, by omega⟩
  have hsum := sum_sq_tournamentEigenvalues₀ (2 * t + 1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hsum
  have hm0 : (tournamentEigenvalues₀ (2 * t + 1) m) ^ 2 = 0 := by
    rw [tournamentEigenvalues₀_two_mul_add_one_middle, sq, mul_zero]
  rw [hm0, zero_add] at hsum
  have hle : ∑ i ∈ Finset.univ.erase m, (tournamentEigenvalues₀ (2 * t + 1) i) ^ 2 ≤
      ∑ _i ∈ Finset.univ.erase m, (tournamentEigenvalues₀ (2 * t + 1) ⟨0, hpos⟩) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ sq_tournamentEigenvalues₀_le_zero hpos i
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hle
  have h2t : ((2 * t + 1 - 1 : ℕ) : ℝ) = (2 * t : ℝ) := by norm_cast
  have hsub1 : ((2 * t + 1 : ℕ) : ℝ) - 1 = (2 * t : ℝ) := by push_cast; ring
  rw [h2t, hsub1, mul_comm ((2 * t + 1 : ℕ) : ℝ) (2 * t : ℝ)] at hle
  have h2t_pos : (0 : ℝ) < (2 * t : ℝ) := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  exact le_of_mul_le_mul_left hle h2t_pos
/-- At `n = 1`, the unique eigenvalue of `tournamentHermitian 1` vanishes. -/
@[simp] theorem tournamentEigenvalues₀_one_zero :
    tournamentEigenvalues₀ 1 0 = 0 :=
  tournamentEigenvalues₀_two_mul_add_one_middle 0
/-- **Boundary counterexample at odd dimension `n = 1`.** `1` is odd, yet
$\nu_1(N_1) = 0 < 1 = \sqrt{1}$. -/
theorem tournamentEigenvalues₀_one_lt_sqrt_one :
    Odd 1 ∧ tournamentEigenvalues₀ 1 0 < Real.sqrt (1 : ℝ) :=
  ⟨⟨0, rfl⟩, by rw [tournamentEigenvalues₀_one_zero, Real.sqrt_one]; norm_num⟩

end TournamentSpectrum

/-! ### 4. Vertex-Block Interlacing, Maximum-Degree Bounds, Inertia, and Loop Counterexamples -/

section MaxDegreeInterlacingAndInertia

variable {V E : Type*}

/-- Every vertex degree `H.degree x` is bounded above by `#H.flags`. -/
theorem degree_le_card_flags (H : MultiHypergraph V E) (x : V) : H.degree x ≤ #H.flags := by
  rw [MultiHypergraph.degree_def]
  exact Finset.card_le_card_of_injOn (fun e ↦ (x, e))
    (fun _ he ↦ MultiHypergraph.mem_flags_iff.mpr (MultiHypergraph.mem_incEdges_iff.mp he))
    fun _ _ _ _ h ↦ (Prod.mk.inj h).2
/-- The maximum vertex degree `maxDegree H` never exceeds `#H.flags`. -/
theorem maxDegree_le_card_flags (H : MultiHypergraph V E) : maxDegree H ≤ #H.flags :=
  Finset.sup_le fun x _ ↦ degree_le_card_flags H x
/-- **Vertex $I$-block eigenvalue interlacing.** For any vertex `x : V` and
`i : Fin (H.degree x)`, $\lambda_{i + |VE| - d_H(x)} \le \nu_i(N_{d_H(x)}) \le \lambda_i$. -/
theorem charEigenvalues₀_interlacing_tournament_degree (H : MultiHypergraph V E) [LinearOrder E]
    (x : V) (i : Fin (H.degree x)) :
    charEigenvalues₀ H ⟨i.1 + (#H.flags - H.degree x),
        by have := degree_le_card_flags H x; omega⟩ ≤ tournamentEigenvalues₀ (H.degree x) i ∧
      tournamentEigenvalues₀ (H.degree x) i ≤
        charEigenvalues₀ H ⟨i.1, Nat.lt_of_lt_of_le i.2 (degree_le_card_flags H x)⟩ :=
  charEigenvalues₀_interlacing_fin_submatrix (vertFiberEmb H x)
    (isHermitian_tournamentHermitian (H.degree x)) (submatrix_adjMatrix_vertFiberEmb H x)
    (degree_le_card_flags H x) i
private lemma exists_vert_degree_eq_maxDegree_of_pos {H : MultiHypergraph V E}
    (hs : 0 < maxDegree H) : ∃ x ∈ H.verts, H.degree x = maxDegree H := by
  refine exists_eq_maxDegree ?_
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [maxDegree_def, hemp] at hs
/-- **Maximum-degree $I$-block eigenvalue interlacing.** For every `i : Fin (maxDegree H)`,
$\lambda_{i + |VE| - \Delta(H)} \le \nu_i(N_{\Delta(H)}) \le \lambda_i$. -/
theorem charEigenvalues₀_interlacing_tournament_maxDegree (H : MultiHypergraph V E) [LinearOrder E]
    (i : Fin (maxDegree H)) :
    charEigenvalues₀ H ⟨i.1 + (#H.flags - maxDegree H),
        by have := maxDegree_le_card_flags H; omega⟩ ≤ tournamentEigenvalues₀ (maxDegree H) i ∧
      tournamentEigenvalues₀ (maxDegree H) i ≤
        charEigenvalues₀ H ⟨i.1, Nat.lt_of_lt_of_le i.2 (maxDegree_le_card_flags H)⟩ := by
  obtain ⟨x, -, hx⟩ := exists_vert_degree_eq_maxDegree_of_pos (Nat.zero_lt_of_lt i.2)
  let i' : Fin (H.degree x) := ⟨i.1, by rw [hx]; exact i.2⟩
  obtain ⟨hlow, hhigh⟩ := charEigenvalues₀_interlacing_tournament_degree H x i'
  have hν : tournamentEigenvalues₀ (H.degree x) i' = tournamentEigenvalues₀ (maxDegree H) i := by
    change tournamentEigenvalues₀ (H.degree x) ⟨i.1, _⟩ =
      tournamentEigenvalues₀ (maxDegree H) ⟨i.1, i.2⟩
    generalize maxDegree H = s at *; subst hx; rfl
  rw [hν] at hlow hhigh
  exact ⟨(le_of_eq (by congr 1; ext; simp [i', hx])).trans hlow, hhigh.trans_eq (by congr 1)⟩
private lemma tournamentEigenvalues₀_maxDegree_zero_le_lambdaMax {H : MultiHypergraph V E}
    [LinearOrder E] (hs : 0 < maxDegree H) :
    tournamentEigenvalues₀ (maxDegree H) ⟨0, hs⟩ ≤ lambdaMax H := by
  have hpos_flags : 0 < #H.flags := Nat.lt_of_lt_of_le hs (maxDegree_le_card_flags H)
  rw [lambdaMax_eq_of_nonempty (Finset.card_pos.mp hpos_flags)]
  exact (charEigenvalues₀_interlacing_tournament_maxDegree H ⟨0, hs⟩).2
/-- **Unconditional maximum-degree lower bound on $\lambda_{\max}(H)$:**
$\sqrt{\Delta(H) - 1} \le \lambda_{\max}(H)$. -/
theorem sqrt_maxDegree_sub_one_le_lambdaMax (H : MultiHypergraph V E) [LinearOrder E] :
    Real.sqrt ((maxDegree H : ℝ) - 1) ≤ lambdaMax H := by
  rcases eq_zero_or_pos (maxDegree H) with h0 | hs
  · have hflags_empty : H.flags = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have := (two_le_degree_add_card_inc_of_mem_flags hp).1.trans (degree_le_maxDegree H p.1)
      omega
    rw [h0, lambdaMax_of_flags_eq_empty hflags_empty]; simp [Real.sqrt_eq_zero_of_nonpos]
  · exact (sqrt_sub_one_le_tournamentEigenvalues₀_zero hs).trans
      (tournamentEigenvalues₀_maxDegree_zero_le_lambdaMax hs)
/-- **Odd maximum-degree lower bound on $\lambda_{\max}(H)$ (`Δ(H) ≥ 3`):** whenever `maxDegree H`
is odd and `3 ≤ maxDegree H`, $\sqrt{\Delta(H)} \le \lambda_{\max}(H)$. -/
theorem sqrt_maxDegree_le_lambdaMax_of_odd_of_three_le {H : MultiHypergraph V E} [LinearOrder E]
    (hodd : Odd (maxDegree H)) (h3 : 3 ≤ maxDegree H) :
    Real.sqrt (maxDegree H : ℝ) ≤ lambdaMax H :=
  (sqrt_le_tournamentEigenvalues₀_zero_of_odd hodd h3).trans
    (tournamentEigenvalues₀_maxDegree_zero_le_lambdaMax (by omega))
/-- **Odd maximum-degree lower bound on $\lambda_{\max}(H)$ for loopless hypergraphs:** whenever
`maxDegree H` is odd and `IsLoopless H` holds, $\sqrt{\Delta(H)} \le \lambda_{\max}(H)$. -/
theorem sqrt_maxDegree_le_lambdaMax_of_odd_of_isLoopless {H : MultiHypergraph V E} [LinearOrder E]
    (hodd : Odd (maxDegree H)) (hloop : IsLoopless H) :
    Real.sqrt (maxDegree H : ℝ) ≤ lambdaMax H := by
  rcases lt_or_ge (maxDegree H) 3 with hlt | h3
  · have hs1 : maxDegree H = 1 := by obtain ⟨t, ht⟩ := hodd; omega
    obtain ⟨x, -, hx⟩ := exists_vert_degree_eq_maxDegree_of_pos (by rw [hs1]; exact Nat.one_pos)
    obtain ⟨e, he_inc⟩ := Finset.card_pos.mp
      (by rw [← MultiHypergraph.degree_def, hx, hs1]; decide : 0 < #(H.incEdges x))
    have he_edges : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.mp he_inc).1
    simpa [hs1] using
      (lambdaMin_le_neg_one_and_one_le_lambdaMax ⟨e, he_edges, hloop e he_edges⟩).2.2
  · exact sqrt_maxDegree_le_lambdaMax_of_odd_of_three_le hodd h3
/-- Well-formed single-loop hypergraph on `Fin 1` vertex and `Fin 1` hyperedge (`1` flag,
`maxDegree = 1`), witnessing $\lambda_{\max}(H) = 0 < 1 = \sqrt{\Delta(H)}$ when loops are
permitted at $\Delta(H) = 1$. -/
def singleLoopHypergraph : MultiHypergraph (Fin 1) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))
/-- `singleLoopHypergraph` has `1` flag. -/
@[simp] theorem card_flags_singleLoopHypergraph : #singleLoopHypergraph.flags = 1 := by
  rw [← MultiHypergraph.sum_card_inc_eq_card_flags]; decide
/-- `singleLoopHypergraph` is well-formed (no isolated vertices and no empty hyperedges). -/
theorem isWellFormed_singleLoopHypergraph : IsWellFormed singleLoopHypergraph := by
  rw [isWellFormed_iff]; refine ⟨fun x _ ↦ ?_, fun e _ ↦ by fin_cases e; decide⟩
  fin_cases x; change #(singleLoopHypergraph.incEdges 0) ≠ 0
  exact ne_of_gt (Finset.card_pos.mpr
    ⟨0, MultiHypergraph.mem_incEdges_iff.mpr ⟨Finset.mem_univ 0, Finset.mem_univ 0⟩⟩)
/-- `maxDegree singleLoopHypergraph = 1`. -/
@[simp] theorem maxDegree_singleLoopHypergraph : maxDegree singleLoopHypergraph = 1 := by
  have hdeg : singleLoopHypergraph.degree 0 = 1 := by
    rw [MultiHypergraph.degree_def]
    have heq : singleLoopHypergraph.incEdges 0 = {0} := by
      ext e; rw [MultiHypergraph.mem_incEdges_iff]; fin_cases e; decide
    rw [heq]; decide
  refine le_antisymm (Finset.sup_le fun x _ ↦ by fin_cases x; exact le_of_eq hdeg) ?_
  have := degree_le_maxDegree singleLoopHypergraph 0; omega
/-- `maxDegree singleLoopHypergraph` is odd. -/
theorem odd_maxDegree_singleLoopHypergraph : Odd (maxDegree singleLoopHypergraph) := by
  rw [maxDegree_singleLoopHypergraph]; exact ⟨0, rfl⟩
/-- `lambdaMax singleLoopHypergraph = 0`. -/
@[simp] theorem lambdaMax_singleLoopHypergraph : lambdaMax singleLoopHypergraph = 0 := by
  rw [lambdaMax_eq_of_nonempty
    (Finset.card_pos.mp (by rw [card_flags_singleLoopHypergraph]; decide))]
  have hsum := sum_charEigenvalues₀ singleLoopHypergraph
  let e : Fin 1 ≃ Fin #singleLoopHypergraph.flags := finCongr card_flags_singleLoopHypergraph.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_one] at hsum; exact hsum
/-- **Single-loop counterexample at odd `maxDegree = 1`:** `singleLoopHypergraph` is well-formed
with odd `maxDegree = 1`, yet `lambdaMax = 0 < 1 = √(maxDegree)`. -/
theorem lambdaMax_lt_sqrt_maxDegree_singleLoopHypergraph :
    IsWellFormed singleLoopHypergraph ∧ Odd (maxDegree singleLoopHypergraph) ∧
      lambdaMax singleLoopHypergraph < Real.sqrt (maxDegree singleLoopHypergraph : ℝ) := by
  refine ⟨isWellFormed_singleLoopHypergraph, odd_maxDegree_singleLoopHypergraph, ?_⟩
  rw [lambdaMax_singleLoopHypergraph, maxDegree_singleLoopHypergraph, Nat.cast_one, Real.sqrt_one]
  norm_num

private lemma le_ncard_of_antitone_prefix {N k : ℕ} {f : Fin N → ℝ} (hf : Antitone f)
    {P : ℝ → Prop} (hP : ∀ ⦃a b : ℝ⦄, a ≤ b → P a → P b) (hkN : k ≤ N)
    (h : ∀ hk : 0 < k, P (f ⟨k - 1, by omega⟩)) :
    k ≤ {i : Fin N | P (f i)}.ncard := by
  rcases eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · let emb : Fin k ↪ Fin N := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    let T : Finset (Fin N) := Finset.univ.map emb
    have hsub : (T : Set (Fin N)) ⊆ {i : Fin N | P (f i)} := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      have hjle : emb j ≤ ⟨k - 1, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr (by have := j.2; change j.1 ≤ k - 1; omega)
      exact hP (hf hjle) (h hk)
    have hcard : (T : Set (Fin N)).ncard = k := by
      rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← hcard]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
private lemma le_ncard_of_antitone_suffix {N k : ℕ} {f : Fin N → ℝ} (hf : Antitone f)
    {Q : ℝ → Prop} (hQ : ∀ ⦃a b : ℝ⦄, a ≤ b → Q b → Q a) (hkN : k ≤ N)
    (h : ∀ hk : 0 < k, Q (f ⟨N - k, by omega⟩)) :
    k ≤ {i : Fin N | Q (f i)}.ncard := by
  rcases eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · let emb : Fin k ↪ Fin N :=
      ⟨fun j ↦ ⟨N - k + j.1, by omega⟩, fun a b hab ↦ Fin.ext (by have := Fin.mk.inj hab; omega)⟩
    let T : Finset (Fin N) := Finset.univ.map emb
    have hsub : (T : Set (Fin N)) ⊆ {i : Fin N | Q (f i)} := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      have hjge : (⟨N - k, by omega⟩ : Fin N) ≤ emb j :=
        Fin.le_iff_val_le_val.mpr (by change N - k ≤ N - k + j.1; omega)
      exact hQ (hf hjge) (h hk)
    have hcard : (T : Set (Fin N)).ncard = k := by
      rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← hcard]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
/-- **Unconditional nonnegative eigenvalue count:** every hypergraph `H` has at least
`⌈maxDegree H / 2⌉ = (maxDegree H + 1) / 2` nonnegative eigenvalues `0 ≤ charEigenvalues₀ H i`. -/
theorem le_ncard_nonneg_charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E] :
    (maxDegree H + 1) / 2 ≤ {i : Fin #H.flags | 0 ≤ charEigenvalues₀ H i}.ncard := by
  have := maxDegree_le_card_flags H
  refine le_ncard_of_antitone_prefix (charEigenvalues₀_antitone H)
    (fun _ _ hab ha ↦ ha.trans hab) (by omega) fun hk ↦ ?_
  let idx : Fin (maxDegree H) := ⟨(maxDegree H + 1) / 2 - 1, by omega⟩
  exact (tournamentEigenvalues₀_nonneg_iff.mpr (by simp [idx]; omega)).trans
    (charEigenvalues₀_interlacing_tournament_maxDegree H idx).2
/-- **Unconditional nonpositive eigenvalue count (sharp ceiling form):** every hypergraph `H` has
at least `(maxDegree H + 1) / 2` nonpositive eigenvalues `charEigenvalues₀ H i ≤ 0`. -/
theorem le_ncard_nonpos_charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E] :
    (maxDegree H + 1) / 2 ≤ {i : Fin #H.flags | charEigenvalues₀ H i ≤ 0}.ncard := by
  have := maxDegree_le_card_flags H
  refine le_ncard_of_antitone_suffix (charEigenvalues₀_antitone H)
    (fun _ _ hab hb ↦ hab.trans hb) (by omega) fun hk ↦ ?_
  let idx : Fin (maxDegree H) := ⟨maxDegree H / 2, by omega⟩
  exact (le_of_eq (by congr 1; ext; simp [idx]; omega)).trans
    ((charEigenvalues₀_interlacing_tournament_maxDegree H idx).1.trans
      (tournamentEigenvalues₀_nonpos_iff.mpr (le_refl _)))
/-- **Unconditional nonpositive eigenvalue count (floor form):** every hypergraph `H` has at least
`⌊maxDegree H / 2⌋ = maxDegree H / 2` nonpositive eigenvalues `charEigenvalues₀ H i ≤ 0`. -/
theorem div_two_maxDegree_le_ncard_nonpos_charEigenvalues₀ (H : MultiHypergraph V E)
    [LinearOrder E] : maxDegree H / 2 ≤ {i : Fin #H.flags | charEigenvalues₀ H i ≤ 0}.ncard :=
  (Nat.div_le_div_right (Nat.le_succ _)).trans (le_ncard_nonpos_charEigenvalues₀ H)
/-- **Unconditional strictly positive inertia bound:** every hypergraph `H` has at least
`maxDegree H / 2` strictly positive eigenvalues `0 < charEigenvalues₀ H i`. -/
theorem div_two_maxDegree_le_ncard_pos_charEigenvalues₀ (H : MultiHypergraph V E)
    [LinearOrder E] : maxDegree H / 2 ≤ {i : Fin #H.flags | 0 < charEigenvalues₀ H i}.ncard := by
  have := maxDegree_le_card_flags H
  refine le_ncard_of_antitone_prefix (charEigenvalues₀_antitone H)
    (fun _ _ hab ha ↦ lt_of_lt_of_le ha hab) (by omega) fun hk ↦ ?_
  let idx : Fin (maxDegree H) := ⟨maxDegree H / 2 - 1, by omega⟩
  exact lt_of_lt_of_le (tournamentEigenvalues₀_pos_of_lt_div_two (by simp [idx]; omega))
    (charEigenvalues₀_interlacing_tournament_maxDegree H idx).2
/-- **Unconditional strictly negative inertia bound:** every hypergraph `H` has at least
`maxDegree H / 2` strictly negative eigenvalues `charEigenvalues₀ H i < 0`. -/
theorem div_two_maxDegree_le_ncard_neg_charEigenvalues₀ (H : MultiHypergraph V E)
    [LinearOrder E] : maxDegree H / 2 ≤ {i : Fin #H.flags | charEigenvalues₀ H i < 0}.ncard := by
  have := maxDegree_le_card_flags H
  refine le_ncard_of_antitone_suffix (charEigenvalues₀_antitone H)
    (fun _ _ hab hb ↦ lt_of_le_of_lt hab hb) (by omega) fun hk ↦ ?_
  let idx : Fin (maxDegree H) := ⟨(maxDegree H + 1) / 2, by omega⟩
  exact lt_of_le_of_lt ((le_of_eq (by congr 1; ext; simp [idx]; omega)).trans
    (charEigenvalues₀_interlacing_tournament_maxDegree H idx).1)
    (tournamentEigenvalues₀_neg_of_le (le_refl _))
private def borderedTournament (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 1 then 1 else 0)
    else if j.1 = 0 then (if i.1 = 1 then 1 else 0)
    else if i < j then Complex.I else if j < i then -Complex.I else 0
private lemma borderedTournament_isHermitian (s : ℕ) : (borderedTournament s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, borderedTournament, Matrix.of_apply, Complex.star_def]
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · simp [hi0, hj0]
  · by_cases hj1 : j.1 = 1 <;> simp [hi0, hj0, hj1]
  · by_cases hi1 : i.1 = 1 <;> simp [hi0, hj0, hi1]
  · rcases lt_trichotomy i j with hlt | rfl | hgt <;> simp [*, not_lt_of_gt]
private noncomputable def borderedEigenvalues₀ (s : ℕ) : Fin (s + 1) → ℝ :=
  (borderedTournament_isHermitian s).eigenvalues₀ ∘ finCongr (Fintype.card_fin (s + 1)).symm
private lemma submatrix_borderedTournament_succ (s : ℕ) :
    (borderedTournament s).submatrix (Fin.succEmb s) (Fin.succEmb s) = tournamentHermitian s := by
  ext a b; simp [borderedTournament, tournamentHermitian_apply]
private lemma det_borderedTournament_odd (t : ℕ) :
    (borderedTournament (2 * t + 1)).det = (-1 : ℂ) ^ (t + 1) := by
  let B := borderedTournament (2 * t + 1)
  have hr : ∀ j : Fin (2 * t + 2), j ≠ 1 → B 0 j = 0 := fun j hj ↦ by
    have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
    simp [B, borderedTournament, hj1]
  have hc : ∀ k : Fin (2 * t), B k.succ.succ 0 = 0 := fun k ↦ by simp [B, borderedTournament]
  have hsub : B.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
      tournamentHermitian (2 * t) := by
    ext a b; simp [B, borderedTournament, tournamentHermitian_apply]
  have h01 : B 0 1 = 1 := by
    change borderedTournament (2 * t + 1) 0 1 = 1; simp [borderedTournament]
  have h10 : B 1 0 = 1 := by
    change borderedTournament (2 * t + 1) 1 0 = 1; simp [borderedTournament]
  rw [det_of_row_zero_col_zero B hr hc, h01, h10, hsub, det_tournamentHermitian_two_mul, pow_succ]
  ring
private lemma borderedTournament_middle_signs (t : ℕ) :
    0 < borderedEigenvalues₀ (2 * t + 1) ⟨t, by omega⟩ ∧
      borderedEigenvalues₀ (2 * t + 1) ⟨t + 1, by omega⟩ < 0 := by
  let hB := borderedTournament_isHermitian (2 * t + 1)
  let μ := borderedEigenvalues₀ (2 * t + 1)
  change 0 < μ ⟨t, by omega⟩ ∧ μ ⟨t + 1, by omega⟩ < 0
  have hant : Antitone μ := fun _ _ hij ↦
    hB.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)
  have hpos_lt : ∀ k : Fin (2 * t + 1), k.1 < t → 0 < μ ⟨k.1, by omega⟩ := fun k hk ↦ by
    let k' : Fin (Fintype.card (Fin (2 * t + 1))) :=
      finCongr (Fintype.card_fin (2 * t + 1)).symm k
    have hle := hB.eigenvalues₀_submatrix_le (Fin.succEmb (2 * t + 1)) k'
    have hsub : (hB.submatrix (Fin.succEmb (2 * t + 1))).eigenvalues₀ k' =
        tournamentEigenvalues₀ (2 * t + 1) k :=
      eigenvalues₀_eq_of_charpoly (hB.submatrix (Fin.succEmb (2 * t + 1)))
        (isHermitian_tournamentHermitian (2 * t + 1))
        (congrArg Matrix.charpoly (submatrix_borderedTournament_succ (2 * t + 1))) rfl k'
    have htop : hB.eigenvalues₀
        (Fin.castLE (Fintype.card_le_of_embedding (Fin.succEmb (2 * t + 1))) k') =
        μ ⟨k.1, by omega⟩ := by
      simp only [μ, borderedEigenvalues₀, Function.comp_apply]; congr 1
    rw [hsub, htop] at hle
    exact lt_of_lt_of_le (tournamentEigenvalues₀_pos_of_lt_div_two (by omega)) hle
  have hneg_gt : ∀ k : Fin (2 * t + 1), t + 1 ≤ k.1 → μ ⟨k.1 + 1, by omega⟩ < 0 := fun k hk ↦ by
    let k' : Fin (Fintype.card (Fin (2 * t + 1))) :=
      finCongr (Fintype.card_fin (2 * t + 1)).symm k
    have hle := hB.eigenvalues₀_le_eigenvalues₀_submatrix (Fin.succEmb (2 * t + 1)) k'
    have hsub : (hB.submatrix (Fin.succEmb (2 * t + 1))).eigenvalues₀ k' =
        tournamentEigenvalues₀ (2 * t + 1) k :=
      eigenvalues₀_eq_of_charpoly (hB.submatrix (Fin.succEmb (2 * t + 1)))
        (isHermitian_tournamentHermitian (2 * t + 1))
        (congrArg Matrix.charpoly (submatrix_borderedTournament_succ (2 * t + 1))) rfl k'
    have hbot : hB.eigenvalues₀
        (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding (Fin.succEmb (2 * t + 1))))
          (k'.addNat (Fintype.card (Fin (2 * t + 2)) - Fintype.card (Fin (2 * t + 1))))) =
        μ ⟨k.1 + 1, by omega⟩ := by
      simp only [μ, borderedEigenvalues₀, Function.comp_apply]; congr 1; ext; simp [k']
    rw [hsub, hbot] at hle
    exact lt_of_le_of_lt hle (tournamentEigenvalues₀_neg_of_le (by omega))
  have hprod : ∏ j : Fin (2 * t + 2), μ j = (-1 : ℝ) ^ (t + 1) := by
    have hdet := prod_fin_eigenvalues_eq hB
    rw [det_borderedTournament_odd] at hdet
    exact Complex.ofReal_injective (by simpa [μ, borderedEigenvalues₀] using hdet.symm)
  let eqv : Fin (t + 1) ⊕ Fin (t + 1) ≃ Fin (2 * t + 2) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.prod_comp eqv, Fintype.prod_sum_type] at hprod
  have hleft_eq : (∏ a : Fin (t + 1), μ (eqv (Sum.inl a))) =
      μ ⟨t, by omega⟩ * ∏ a ∈ Finset.univ.erase (Fin.last t), μ ⟨a.1, by omega⟩ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last t))]
    refine congrArg₂ (· * ·) (congrArg μ (by ext; simp [eqv])) ?_
    exact Finset.prod_congr rfl fun a _ ↦ congrArg μ (by ext; simp [eqv])
  have hright_eq : (∏ b : Fin (t + 1), μ (eqv (Sum.inr b))) =
      μ ⟨t + 1, by omega⟩ * ((-1 : ℝ) ^ t *
        ∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)), (-μ ⟨t + 1 + b.1, by omega⟩)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (t + 1)))]
    refine congrArg₂ (· * ·) (congrArg μ (by ext; simp [eqv])) ?_
    have hneg_rewrite : ∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)), μ (eqv (Sum.inr b)) =
        ∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)),
          ((-1 : ℝ) * (-μ ⟨t + 1 + b.1, by omega⟩)) :=
      Finset.prod_congr rfl fun b _ ↦ by
        have hb_eq : eqv (Sum.inr b) = ⟨t + 1 + b.1, by omega⟩ := by ext; simp [eqv]; omega
        rw [hb_eq]; ring
    rw [hneg_rewrite, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (t + 1))), Finset.card_univ,
      Fintype.card_fin]; simp
  have hP₁_pos : 0 < ∏ a ∈ Finset.univ.erase (Fin.last t), μ ⟨a.1, by omega⟩ := by
    refine Finset.prod_pos fun a ha ↦ ?_
    have hlt : a.1 < t := by
      have hne : a ≠ Fin.last t := Finset.ne_of_mem_erase ha
      have := a.2; have : a.1 ≠ t := fun h ↦ hne (Fin.ext h); omega
    exact hpos_lt ⟨a.1, by omega⟩ hlt
  have hP₂_pos : 0 < ∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)),
      (-μ ⟨t + 1 + b.1, by omega⟩) := by
    refine Finset.prod_pos fun b hb ↦ ?_
    have hb0 : 0 < b.1 := by
      have hne : b ≠ 0 := Finset.ne_of_mem_erase hb
      have : b.1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega
    have hneg := hneg_gt ⟨t + b.1, by omega⟩ (by change t + 1 ≤ t + b.1; omega)
    have hidx : (⟨t + 1 + b.1, by omega⟩ : Fin (2 * t + 2)) = ⟨(t + b.1) + 1, by omega⟩ := by
      ext; simp; omega
    rw [hidx]; linarith
  rw [hleft_eq, hright_eq] at hprod
  have hsign : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
  have hmid_prod : (μ ⟨t, by omega⟩ * μ ⟨t + 1, by omega⟩) *
      ((∏ a ∈ Finset.univ.erase (Fin.last t), μ ⟨a.1, by omega⟩) *
        (∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)), (-μ ⟨t + 1 + b.1, by omega⟩))) = -1 := by
    calc (μ ⟨t, by omega⟩ * μ ⟨t + 1, by omega⟩) * _
        = (-1 : ℝ) ^ t * ((μ ⟨t, by omega⟩ *
            ∏ a ∈ Finset.univ.erase (Fin.last t), μ ⟨a.1, by omega⟩) *
            (μ ⟨t + 1, by omega⟩ * ((-1 : ℝ) ^ t *
              ∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)), (-μ ⟨t + 1 + b.1, by omega⟩)))) := by
          linear_combination (μ ⟨t, by omega⟩ * μ ⟨t + 1, by omega⟩ *
            (∏ a ∈ Finset.univ.erase (Fin.last t), μ ⟨a.1, by omega⟩) *
            (∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)),
              (-μ ⟨t + 1 + b.1, by omega⟩))) * hsign.symm
      _ = (-1 : ℝ) ^ t * (-1 : ℝ) ^ (t + 1) := by rw [hprod]
      _ = -1 := by rw [pow_succ, ← mul_assoc, hsign, one_mul]
  have hmid_neg : μ ⟨t, by omega⟩ * μ ⟨t + 1, by omega⟩ < 0 := by
    by_contra hnonneg; push Not at hnonneg
    have hge0 : 0 ≤ (μ ⟨t, by omega⟩ * μ ⟨t + 1, by omega⟩) *
        ((∏ a ∈ Finset.univ.erase (Fin.last t), μ ⟨a.1, by omega⟩) *
          (∏ b ∈ Finset.univ.erase (0 : Fin (t + 1)), (-μ ⟨t + 1 + b.1, by omega⟩))) :=
      mul_nonneg hnonneg (le_of_lt (mul_pos hP₁_pos hP₂_pos))
    linarith
  have hle_mid : μ ⟨t + 1, by omega⟩ ≤ μ ⟨t, by omega⟩ :=
    hant (Fin.le_iff_val_le_val.mpr (Nat.le_succ t))
  refine ⟨?_, ?_⟩
  · by_contra hle0; push Not at hle0
    have := mul_nonneg_of_nonpos_of_nonpos hle0 (hle_mid.trans hle0); linarith
  · by_contra hge0; push Not at hge0
    have := mul_nonneg (hge0.trans hle_mid) hge0; linarith
private lemma exists_borderedTournament_submatrix_of_isLoopless {H : MultiHypergraph V E}
    [LinearOrder E] (hloop : IsLoopless H) {s : ℕ} (hs : maxDegree H = s) (hpos : 0 < s) :
    ∃ g : Fin (s + 1) ↪ H.flags, (adjMatrix H).submatrix g g = borderedTournament s := by
  classical
  obtain ⟨x, -, hx⟩ := exists_vert_degree_eq_maxDegree_of_pos (hs ▸ hpos)
  have hxs : H.degree x = s := hx.trans hs
  let fx : Fin s ↪ H.flags := (finCongr hxs.symm).toEmbedding.trans (vertFiberEmb H x)
  have hfx_fst : ∀ k : Fin s, (fx k).1.1 = x := fun _ ↦ rfl
  let p₀ : H.flags := fx ⟨0, hpos⟩
  obtain ⟨he₀, hx_e₀⟩ := MultiHypergraph.mem_flags_iff.mp p₀.2
  have her_pos : 0 < #((H.inc p₀.1.2).erase x) := by
    rw [Finset.card_erase_of_mem (hfx_fst ⟨0, hpos⟩ ▸ hx_e₀)]; have := hloop p₀.1.2 he₀; omega
  obtain ⟨y, hy_er⟩ := Finset.card_pos.mp her_pos
  have hyx : y ≠ x := Finset.ne_of_mem_erase hy_er
  let q : H.flags := ⟨(y, p₀.1.2),
    MultiHypergraph.mem_flags_iff.mpr ⟨he₀, Finset.mem_of_mem_erase hy_er⟩⟩
  let gFun : Fin (s + 1) → H.flags := fun i ↦
    if hi : i.1 = 0 then q else fx ⟨i.1 - 1, by omega⟩
  have hg0 : ∀ k : Fin (s + 1), k.1 = 0 → gFun k = q := fun k hk ↦ dite_eq_left hk
  have hgnz : ∀ (k : Fin (s + 1)) (hk : k.1 ≠ 0), gFun k = fx ⟨k.1 - 1, by omega⟩ :=
    fun k hk ↦ dite_eq_right hk
  have hg_inj : Function.Injective gFun := fun i j hij ↦ by
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [hg0 i hi0, hgnz j hj0] at hij
      exact False.elim (hyx ((congrArg (fun r : H.flags ↦ r.1.1) hij).trans (hfx_fst _)))
    · rw [hgnz i hi0, hg0 j hj0] at hij
      exact False.elim (hyx ((congrArg (fun r : H.flags ↦ r.1.1) hij).symm.trans (hfx_fst _)))
    · rw [hgnz i hi0, hgnz j hj0] at hij
      have hab := Fin.mk.inj (fx.injective hij); exact Fin.ext (by omega)
  refine ⟨⟨gFun, hg_inj⟩, ?_⟩
  ext i j
  change adjMatrix H (gFun i) (gFun j) = borderedTournament s i j
  by_cases hi0 : i.1 = 0
  · rw [hg0 i hi0]
    by_cases hj0 : j.1 = 0
    · have hj1 : j.1 ≠ 1 := by omega
      have hrhs : borderedTournament s i j = 0 := by
        change (if i.1 = 0 then _ else _) = 0; rw [ite_eq_left hi0, ite_eq_right hj1]
      rw [hg0 j hj0, hrhs]; exact adjMatrix_apply_self H q
    · rw [hgnz j hj0]
      by_cases hj1 : j.1 = 1
      · have hj_eq : (⟨j.1 - 1, by omega⟩ : Fin s) = ⟨0, hpos⟩ :=
          Fin.ext (by change j.1 - 1 = 0; omega)
        have hrhs : borderedTournament s i j = 1 := by
          change (if i.1 = 0 then _ else _) = 1; rw [ite_eq_left hi0, ite_eq_left hj1]
        rw [hj_eq, hrhs]
        exact adjMatrix_apply_same_edge (p := q) (q := p₀)
          (fun h ↦ hyx (h.trans (hfx_fst _))) rfl
      · have hrhs : borderedTournament s i j = 0 := by
          change (if i.1 = 0 then _ else _) = 0; rw [ite_eq_left hi0, ite_eq_right hj1]
        rw [hrhs]
        have he_ne : q.1.2 ≠ (fx ⟨j.1 - 1, by omega⟩).1.2 := fun he_eq ↦ by
          have hp_eq : p₀ = fx ⟨j.1 - 1, by omega⟩ :=
            Subtype.ext (Prod.ext ((hfx_fst _).trans (hfx_fst _).symm) he_eq)
          have h0j := Fin.mk.inj (fx.injective hp_eq); omega
        exact adjMatrix_apply_diff_vert_diff_edge (fun h ↦ hyx (h.trans (hfx_fst _))) he_ne
  · rw [hgnz i hi0]
    by_cases hj0 : j.1 = 0
    · rw [hg0 j hj0]
      by_cases hi1 : i.1 = 1
      · have hi_eq : (⟨i.1 - 1, by omega⟩ : Fin s) = ⟨0, hpos⟩ :=
          Fin.ext (by change i.1 - 1 = 0; omega)
        have hrhs : borderedTournament s i j = 1 := by
          change (if i.1 = 0 then _ else _) = 1
          rw [ite_eq_right hi0, ite_eq_left hj0, ite_eq_left hi1]
        rw [hi_eq, hrhs]
        exact adjMatrix_apply_same_edge (p := p₀) (q := q)
          (fun h ↦ hyx ((hfx_fst _).symm.trans h).symm) rfl
      · have hrhs : borderedTournament s i j = 0 := by
          change (if i.1 = 0 then _ else _) = 0
          rw [ite_eq_right hi0, ite_eq_left hj0, ite_eq_right hi1]
        rw [hrhs]
        have he_ne : (fx ⟨i.1 - 1, by omega⟩).1.2 ≠ q.1.2 := fun he_eq ↦ by
          have hp_eq : fx ⟨i.1 - 1, by omega⟩ = p₀ :=
            Subtype.ext (Prod.ext ((hfx_fst _).trans (hfx_fst _).symm) he_eq)
          have hi0' := Fin.mk.inj (fx.injective hp_eq); omega
        exact adjMatrix_apply_diff_vert_diff_edge
          (fun h ↦ hyx ((hfx_fst _).symm.trans h).symm) he_ne
    · rw [hgnz j hj0]
      let a : Fin s := ⟨i.1 - 1, by omega⟩
      let b : Fin s := ⟨j.1 - 1, by omega⟩
      have hsub_fx : adjMatrix H (fx a) (fx b) = tournamentHermitian s a b := by
        subst hxs
        simpa [fx] using congrFun (congrFun (submatrix_adjMatrix_vertFiberEmb H x) a) b
      have hlt_ab : (a < b) ↔ (i < j) := by
        rw [Fin.lt_def, Fin.lt_def]; change i.1 - 1 < j.1 - 1 ↔ i.1 < j.1; omega
      have hlt_ba : (b < a) ↔ (j < i) := by
        rw [Fin.lt_def, Fin.lt_def]; change j.1 - 1 < i.1 - 1 ↔ j.1 < i.1; omega
      have hrhs : borderedTournament s i j =
          if i < j then Complex.I else if j < i then -Complex.I else 0 := by
        change (if i.1 = 0 then _ else _) = _; rw [ite_eq_right hi0, ite_eq_right hj0]
      change adjMatrix H (fx a) (fx b) = borderedTournament s i j
      rw [hsub_fx, hrhs, tournamentHermitian_apply]
      simp only [hlt_ab, hlt_ba]
/-- **Sharp positive inertia bound for loopless hypergraphs:** whenever `IsLoopless H` holds,
`⌈maxDegree H / 2⌉ = (maxDegree H + 1) / 2` is at most
`{i : Fin #H.flags | 0 < charEigenvalues₀ H i}.ncard`. -/
theorem le_ncard_pos_charEigenvalues₀_of_isLoopless {H : MultiHypergraph V E} [LinearOrder E]
    (hloop : IsLoopless H) :
    (maxDegree H + 1) / 2 ≤ {i : Fin #H.flags | 0 < charEigenvalues₀ H i}.ncard := by
  rcases Nat.even_or_odd' (maxDegree H) with ⟨t, heven | hodd⟩
  · rw [show (maxDegree H + 1) / 2 = maxDegree H / 2 by omega]
    exact div_two_maxDegree_le_ncard_pos_charEigenvalues₀ H
  · obtain ⟨g, hg⟩ := exists_borderedTournament_submatrix_of_isLoopless hloop hodd (by omega)
    have hcard : 2 * t + 2 ≤ #H.flags := by
      have := card_le_card_flags_of_embedding g; rwa [Fintype.card_fin] at this
    rw [show (maxDegree H + 1) / 2 = t + 1 by omega]
    refine le_ncard_of_antitone_prefix (charEigenvalues₀_antitone H)
      (fun _ _ hab ha ↦ lt_of_lt_of_le ha hab) (by omega) fun _ ↦ ?_
    obtain ⟨hμ_pos, _⟩ := borderedTournament_middle_signs t
    obtain ⟨_, hhigh⟩ := charEigenvalues₀_interlacing_fin_submatrix g
      (borderedTournament_isHermitian (2 * t + 1)) hg hcard ⟨t, by omega⟩
    exact lt_of_lt_of_le hμ_pos (hhigh.trans_eq (by congr 1))
/-- **Sharp negative inertia bound for loopless hypergraphs:** whenever `IsLoopless H` holds,
`⌈maxDegree H / 2⌉ = (maxDegree H + 1) / 2` is at most
`{i : Fin #H.flags | charEigenvalues₀ H i < 0}.ncard`. -/
theorem le_ncard_neg_charEigenvalues₀_of_isLoopless {H : MultiHypergraph V E} [LinearOrder E]
    (hloop : IsLoopless H) :
    (maxDegree H + 1) / 2 ≤ {i : Fin #H.flags | charEigenvalues₀ H i < 0}.ncard := by
  rcases Nat.even_or_odd' (maxDegree H) with ⟨t, heven | hodd⟩
  · rw [show (maxDegree H + 1) / 2 = maxDegree H / 2 by omega]
    exact div_two_maxDegree_le_ncard_neg_charEigenvalues₀ H
  · obtain ⟨g, hg⟩ := exists_borderedTournament_submatrix_of_isLoopless hloop hodd (by omega)
    have hcard : 2 * t + 2 ≤ #H.flags := by
      have := card_le_card_flags_of_embedding g; rwa [Fintype.card_fin] at this
    rw [show (maxDegree H + 1) / 2 = t + 1 by omega]
    refine le_ncard_of_antitone_suffix (charEigenvalues₀_antitone H)
      (fun _ _ hab hb ↦ lt_of_le_of_lt hab hb) (by omega) fun _ ↦ ?_
    obtain ⟨_, hμ_neg⟩ := borderedTournament_middle_signs t
    obtain ⟨hlow, _⟩ := charEigenvalues₀_interlacing_fin_submatrix g
      (borderedTournament_isHermitian (2 * t + 1)) hg hcard ⟨t + 1, by omega⟩
    exact lt_of_le_of_lt ((le_of_eq (by congr 1; ext; simp; omega)).trans hlow) hμ_neg
/-- **Combined strict inertia bounds for loopless hypergraphs:** whenever `IsLoopless H` holds,
`A_H` has at least `⌈maxDegree H / 2⌉` strictly positive and at least `⌊maxDegree H / 2⌋`
strictly negative eigenvalues. -/
theorem inertia_bounds_charEigenvalues₀_of_isLoopless {H : MultiHypergraph V E} [LinearOrder E]
    (hloop : IsLoopless H) :
    (maxDegree H + 1) / 2 ≤ {i : Fin #H.flags | 0 < charEigenvalues₀ H i}.ncard ∧
      maxDegree H / 2 ≤ {i : Fin #H.flags | charEigenvalues₀ H i < 0}.ncard :=
  ⟨le_ncard_pos_charEigenvalues₀_of_isLoopless hloop,
   div_two_maxDegree_le_ncard_neg_charEigenvalues₀ H⟩
/-- Well-formed $3$-loop hypergraph on `Fin 1` vertex and `Fin 3` loop hyperedges (`3` flags,
`maxDegree = 3`), witnessing `{i | 0 < charEigenvalues₀ H i}.ncard = 1 < 2 = ⌈3 / 2⌉` when loops
are permitted. -/
def threeLoopsHypergraph : MultiHypergraph (Fin 1) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))
/-- `threeLoopsHypergraph` has `3` flags. -/
@[simp] theorem card_flags_threeLoopsHypergraph : #threeLoopsHypergraph.flags = 3 := by
  rw [← MultiHypergraph.sum_card_inc_eq_card_flags]; decide
/-- Vertex `0` of `threeLoopsHypergraph` has degree `3`. -/
@[simp] theorem degree_threeLoopsHypergraph : threeLoopsHypergraph.degree 0 = 3 := by
  rw [MultiHypergraph.degree_def]
  have heq : threeLoopsHypergraph.incEdges 0 = Finset.univ := by
    ext e; rw [MultiHypergraph.mem_incEdges_iff]; simp [threeLoopsHypergraph]
  rw [heq]; decide
/-- `threeLoopsHypergraph` is well-formed (no isolated vertices and no empty hyperedges). -/
theorem isWellFormed_threeLoopsHypergraph : IsWellFormed threeLoopsHypergraph := by
  rw [isWellFormed_iff]; refine ⟨fun x _ ↦ ?_, fun e _ ↦ by fin_cases e <;> decide⟩
  fin_cases x; simp
/-- `maxDegree threeLoopsHypergraph = 3`. -/
@[simp] theorem maxDegree_threeLoopsHypergraph : maxDegree threeLoopsHypergraph = 3 := by
  refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) ?_
  · fin_cases x; simp
  · have := degree_le_maxDegree threeLoopsHypergraph 0; simp at this; omega
/-- `maxDegree threeLoopsHypergraph` is odd. -/
theorem odd_maxDegree_threeLoopsHypergraph : Odd (maxDegree threeLoopsHypergraph) := by
  rw [maxDegree_threeLoopsHypergraph]; exact ⟨1, rfl⟩
/-- Every sorted eigenvalue of `threeLoopsHypergraph` coincides with `tournamentEigenvalues₀ 3`. -/
theorem charEigenvalues₀_threeLoopsHypergraph (i : Fin #threeLoopsHypergraph.flags) :
    charEigenvalues₀ threeLoopsHypergraph i =
      tournamentEigenvalues₀ 3 (finCongr card_flags_threeLoopsHypergraph i) := by
  let emb : Fin 3 ↪ threeLoopsHypergraph.flags :=
    (finCongr degree_threeLoopsHypergraph.symm).toEmbedding.trans
      (vertFiberEmb threeLoopsHypergraph 0)
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr
      ⟨emb.injective, by rw [Fintype.card_fin, Fintype.card_coe, card_flags_threeLoopsHypergraph]⟩
  let φ : Fin 3 ≃ threeLoopsHypergraph.flags := Equiv.ofBijective emb hbij
  have hsub : (adjMatrix threeLoopsHypergraph).submatrix φ φ = tournamentHermitian 3 := by
    ext a b
    have h := congrFun (congrFun (submatrix_adjMatrix_vertFiberEmb threeLoopsHypergraph 0)
      (finCongr degree_threeLoopsHypergraph.symm a))
      (finCongr degree_threeLoopsHypergraph.symm b)
    simpa [φ, emb, tournamentHermitian_apply] using h
  have hchar : (adjMatrix threeLoopsHypergraph).charpoly = (tournamentHermitian 3).charpoly := by
    rw [← hsub]; exact (Matrix.charpoly_reindex φ.symm (adjMatrix threeLoopsHypergraph)).symm
  rw [charEigenvalues₀_eq_of_decidable, tournamentEigenvalues₀_def, Function.comp_apply]
  exact eigenvalues₀_eq_of_charpoly (isHermitian_adjMatrix threeLoopsHypergraph)
    (isHermitian_tournamentHermitian 3) hchar
    (by rw [Fintype.card_coe, card_flags_threeLoopsHypergraph, Fintype.card_fin])
    (finCongr (Fintype.card_fin 3).symm (finCongr card_flags_threeLoopsHypergraph i))
/-- `threeLoopsHypergraph` has `1` strictly positive eigenvalue (`+√3` from $N_3$). -/
@[simp] theorem ncard_pos_charEigenvalues₀_threeLoopsHypergraph :
    {i : Fin #threeLoopsHypergraph.flags |
      0 < charEigenvalues₀ threeLoopsHypergraph i}.ncard = 1 := by
  let i₀ : Fin #threeLoopsHypergraph.flags := ⟨0, by rw [card_flags_threeLoopsHypergraph]; decide⟩
  have hset : {i : Fin #threeLoopsHypergraph.flags |
      0 < charEigenvalues₀ threeLoopsHypergraph i} = {i₀} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      charEigenvalues₀_threeLoopsHypergraph, tournamentEigenvalues₀_pos_iff]
    refine ⟨fun hlt ↦ Fin.ext ?_, fun h ↦ by subst h; simp [i₀]⟩
    have : (finCongr card_flags_threeLoopsHypergraph i).1 = i.1 := rfl
    rw [this] at hlt; change i.1 = 0; omega
  rw [hset, Set.ncard_singleton]
/-- `threeLoopsHypergraph` has `1` strictly negative eigenvalue (`-√3` from $N_3$). -/
@[simp] theorem ncard_neg_charEigenvalues₀_threeLoopsHypergraph :
    {i : Fin #threeLoopsHypergraph.flags |
      charEigenvalues₀ threeLoopsHypergraph i < 0}.ncard = 1 := by
  let i₂ : Fin #threeLoopsHypergraph.flags := ⟨2, by rw [card_flags_threeLoopsHypergraph]; decide⟩
  have hset : {i : Fin #threeLoopsHypergraph.flags |
      charEigenvalues₀ threeLoopsHypergraph i < 0} = {i₂} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      charEigenvalues₀_threeLoopsHypergraph, tournamentEigenvalues₀_neg_iff]
    refine ⟨fun hge ↦ Fin.ext ?_, fun h ↦ by subst h; simp [i₂]⟩
    have hi : i.1 < 3 := lt_of_lt_of_eq i.2 card_flags_threeLoopsHypergraph
    have : (finCongr card_flags_threeLoopsHypergraph i).1 = i.1 := rfl
    rw [this] at hge; change i.1 = 2; omega
  rw [hset, Set.ncard_singleton]
/-- **$3$-loop counterexample for strict positive inertia at odd `maxDegree = 3`.**
`threeLoopsHypergraph` is well-formed with `maxDegree = 3`, yet has `1 < 2 = (3 + 1) / 2`
strictly positive eigenvalues. -/
theorem ncard_pos_charEigenvalues₀_lt_threeLoopsHypergraph :
    IsWellFormed threeLoopsHypergraph ∧ maxDegree threeLoopsHypergraph = 3 ∧
      {i : Fin #threeLoopsHypergraph.flags |
        0 < charEigenvalues₀ threeLoopsHypergraph i}.ncard <
        (maxDegree threeLoopsHypergraph + 1) / 2 :=
  ⟨isWellFormed_threeLoopsHypergraph, maxDegree_threeLoopsHypergraph, by
    rw [ncard_pos_charEigenvalues₀_threeLoopsHypergraph, maxDegree_threeLoopsHypergraph]; decide⟩

end MaxDegreeInterlacingAndInertia

end Papers.arxiv_2608_18747
