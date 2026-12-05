module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13846.UpperBound

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Diagonal Upper Bound for Copulas in the Range of $\Psi$ (Part 2)

This module formalizes the second part of Section 6 (`\label{sec:upper}`,
`Diagonal_sections_of_Markov_products.tex:1023-1207`) of `arXiv:2610.13846` (*On diagonal sections
of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and Nik Stopar):

1. Proposition `\ref{prop:real_zgornja3}` (`exists_psi_upper_linear_left`,
   `exists_psi_upper_linear_right`, and `exists_psi_upper_linear`), constructing copulas `C = Ψ(C₁)`
   and `D = Ψ(D₁)` with `C(u, u) = D(u, u) = w` attaining the Fréchet upper bound `a`
   simultaneously across `[0, u^*]` and `[u^{**}, 1]`, respectively, via Proposition
   `\ref{prop:ordinal}` (`psi_ordinalSumTwo`) and survival duality (`psi_survival`).
2. The main upper bound theorem (`diagSection_le_upperDiagBound`,
   `exists_psi_attains_upperDiagBound`, `main_upper_bound`, and `psi_le_upperDiagBound`),
   combining Propositions `\ref{prop:zgornja1}`, `\ref{prop:zgornja2}`, `\ref{prop:real_zgornja1}`,
   `\ref{prop:real_zgornja2}`, and `\ref{prop:real_zgornja3}`.
3. Example `\ref{ex:upper}` and Figure `\ref{fig:upper}` (`example_upper_bound`,
   `example_upper_copula_left`, and `example_upper_copula_right`) for `u = 2 / 5` and `w = 1 / 5`,
   including the exact algebraic density matrix for `A` (with verification of the 3-decimal
   rounded values printed in `ex:upper`) and exact rational density matrix for `B`.

## Main declarations

* `Papers.arxiv_2610_13846.exists_psi_upper_linear_left_piecewise`,
  `Papers.arxiv_2610_13846.exists_psi_upper_linear_left`,
  `Papers.arxiv_2610_13846.exists_psi_upper_linear_right`,
  `Papers.arxiv_2610_13846.exists_psi_upper_linear`: Proposition `\ref{prop:real_zgornja3}`.
* `Papers.arxiv_2610_13846.diagSection_le_upperDiagBound`,
  `Papers.arxiv_2610_13846.exists_psi_attains_upperDiagBound`,
  `Papers.arxiv_2610_13846.main_upper_bound`,
  `Papers.arxiv_2610_13846.psi_le_upperDiagBound`: main upper bound theorem
  (`Diagonal_sections_of_Markov_products.tex:1076-1089`).
* `Papers.arxiv_2610_13846.example_upper_bound`,
  `Papers.arxiv_2610_13846.example_upper_copula_left`,
  `Papers.arxiv_2610_13846.example_upper_copula_right`: Example `\ref{ex:upper}` and
  Figure `\ref{fig:upper}`.

## Source correspondence

* Proposition `\ref{prop:real_zgornja3}` (`Diagonal_sections_of_Markov_products.tex:1025-1072`):
  `exists_psi_upper_linear_left_piecewise`, `exists_psi_upper_linear_left`,
  `exists_psi_upper_linear_right`, `exists_psi_upper_linear`.
* Main upper bound theorem (`Diagonal_sections_of_Markov_products.tex:1076-1089`):
  `diagSection_le_upperDiagBound`, `exists_psi_attains_upperDiagBound`, `main_upper_bound`,
  `psi_le_upperDiagBound`.
* Example `\ref{ex:upper}` (`Diagonal_sections_of_Markov_products.tex:1093-1113`) and Figure
  `\ref{fig:upper}` (`1115-1207`): `example_upper_bound`, `example_upper_copula_left`,
  `example_upper_copula_right`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2610_13846

/-! ### 1. Linear Tail Realizability (`\ref{prop:real_zgornja3}`) -/

section LinearTailRealizability

private lemma exists_psi_upper_linear_left_piecewise_aux {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 < w) (hw2 : w < u) :
    let uStarVal : ℝ := upperStar (u : ℝ) w
    have hus_pos : 0 < uStarVal := upperStar_pos_of_sq_lt hu1 hw1
    have hus_lt : uStarVal < u := upperStar_lt_of_lt hu1 hw1.le hw2
    let uStar : unitInterval := ⟨uStarVal, hus_pos.le, hus_lt.le.trans hu1.le⟩
    ∃ (A : Copula) (C C₁ : Copula),
      A u u = w ∧ A uStar uStar = uStar ∧ C = C₁.psi ∧ C u u = w ∧
        ∀ x y : unitInterval,
          C x y = if x ≤ uStar ∧ y ≤ uStar then min (x : ℝ) y else A x y := by
  classical
  intro uStarVal hus_pos hus_lt uStar
  have huStar_lt_u : uStar < u := Subtype.coe_lt_coe.mp hus_lt
  let Q : StrictUnitPartition 3 := StrictUnitPartition.three uStar u hus_pos huStar_lt_u hu1
  obtain ⟨m, P, A, A₁, hA, hA₁, hA_psi, hAu, hAuStar⟩ :=
    exists_checkerboard_psi_upperF_three hu0 hu1 hw1.le hw2.le le_rfl hus_pos huStar_lt_u
  change IsCheckerboardOn A Q Q at hA
  change IsCheckerboardOn A₁ P Q at hA₁
  have hAuStar' : A uStar uStar = uStar := by
    rw [hAuStar, upperF_upperStar hu1 hw1.le hw2.le]
  have hQ0 : Q.pts 0 = 0 := Q.pts_zero_eq
  have hQ1 : Q.pts 1 = uStar := by simp [Q]
  have hQ2 : Q.pts 2 = u := by simp [Q]
  have hQ3 : Q.pts (Fin.last 3) = 1 := Q.pts_last_eq
  have hQL0 : Q.pieceLen 0 = uStar := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 1 : ℝ) - Q.pts 0 = uStar
    rw [hQ1, hQ0, Icc.coe_zero, sub_zero]
  have hQL1 : Q.pieceLen 1 = (u : ℝ) - uStar := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 2 : ℝ) - Q.pts 1 = (u : ℝ) - uStar
    rw [hQ2, hQ1]
  have hQL2 : Q.pieceLen 2 = 1 - (u : ℝ) := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts (Fin.last 3) : ℝ) - Q.pts 2 = 1 - (u : ℝ)
    rw [hQ3, hQ2, Icc.coe_one]
  have hA_us_u : A uStar u = uStar :=
    le_antisymm (A.le_left uStar u) (hAuStar'.symm.trans_le (A.mono_right uStar huStar_lt_u.le))
  have hA_u_us : A u uStar = uStar :=
    le_antisymm (A.le_right u uStar) (hAuStar'.symm.trans_le (A.mono_left huStar_lt_u.le uStar))
  have hMA00 : massMatrix A Q Q 0 0 = uStar := by
    rw [massMatrix_apply, Copula.rectVol_def]
    change A (Q.pts 1) (Q.pts 1) - A (Q.pts 1) (Q.pts 0) -
      A (Q.pts 0) (Q.pts 1) + A (Q.pts 0) (Q.pts 0) = uStar
    rw [hQ0, hQ1, A.zero_right, A.zero_left, A.zero_left, hAuStar']; ring
  have hMA01 : massMatrix A Q Q 0 1 = 0 := by
    rw [massMatrix_apply, Copula.rectVol_def]
    change A (Q.pts 1) (Q.pts 2) - A (Q.pts 1) (Q.pts 1) -
      A (Q.pts 0) (Q.pts 2) + A (Q.pts 0) (Q.pts 1) = 0
    rw [hQ0, hQ1, hQ2, A.zero_left, A.zero_left, hA_us_u, hAuStar']; ring
  have hMA02 : massMatrix A Q Q 0 2 = 0 := by
    rw [massMatrix_apply, Copula.rectVol_def]
    change A (Q.pts 1) (Q.pts (Fin.last 3)) - A (Q.pts 1) (Q.pts 2) -
      A (Q.pts 0) (Q.pts (Fin.last 3)) + A (Q.pts 0) (Q.pts 2) = 0
    rw [hQ0, hQ1, hQ2, hQ3, A.one_right, A.zero_left, A.zero_left, hA_us_u]; ring
  have hMA10 : massMatrix A Q Q 1 0 = 0 := by
    rw [massMatrix_apply, Copula.rectVol_def]
    change A (Q.pts 2) (Q.pts 1) - A (Q.pts 2) (Q.pts 0) -
      A (Q.pts 1) (Q.pts 1) + A (Q.pts 1) (Q.pts 0) = 0
    rw [hQ0, hQ1, hQ2, A.zero_right, A.zero_right, hA_u_us, hAuStar']; ring
  have hMA20 : massMatrix A Q Q 2 0 = 0 := by
    rw [massMatrix_apply, Copula.rectVol_def]
    change A (Q.pts (Fin.last 3)) (Q.pts 1) - A (Q.pts (Fin.last 3)) (Q.pts 0) -
      A (Q.pts 2) (Q.pts 1) + A (Q.pts 2) (Q.pts 0) = 0
    rw [hQ0, hQ1, hQ2, hQ3, A.one_left, A.zero_right, A.zero_right, hA_u_us]; ring
  have hGA01 : densityMatrix A Q Q 0 1 = 0 := by
    rw [densityMatrix_apply_of_isCheckerboardOn hA, hMA01, zero_div]
  have hGA02 : densityMatrix A Q Q 0 2 = 0 := by
    rw [densityMatrix_apply_of_isCheckerboardOn hA, hMA02, zero_div]
  let G₁ : Matrix (Fin m) (Fin 3) ℝ := densityMatrix A₁ P Q
  obtain ⟨hG₁_nn, hG₁_row, hG₁_col⟩ := (isDensityMatrix_iff P Q G₁).mp ⟨A₁, hA₁, rfl⟩
  have hGA_psi : densityMatrix A Q Q = G₁ᵀ * diagPieceMat P * G₁ := by
    rw [hA_psi, densityMatrix_psi hA₁]
  have h_orth (j : Fin 2) (k : Fin m) :
      G₁ k 0 * P.pieceLen k * G₁ k j.succ = 0 := by
    have h0j : densityMatrix A Q Q 0 j.succ = 0 := by
      fin_cases j
      · exact hGA01
      · exact hGA02
    have hsum : (∑ r : Fin m, G₁ r 0 * P.pieceLen r * G₁ r j.succ) = 0 := by
      rw [← h0j, hGA_psi, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [diagPieceMat_def, Matrix.mul_diagonal, Matrix.transpose_apply]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (mul_nonneg (hG₁_nn r 0) (P.pieceLen_pos r).le)
        (hG₁_nn r j.succ)).mp hsum k (Finset.mem_univ k)
  let S₀ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ 0 < G₁ k 0
  have hS₀_zero {k : Fin m} (hk : k ∈ S₀) (j : Fin 2) : G₁ k j.succ = 0 := by
    have hk0 : 0 < G₁ k 0 := (Finset.mem_filter.mp hk).2
    have hprod := h_orth j k
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | hp
      · exact absurd h0 hk0.ne'
      · exact absurd hp (P.pieceLen_ne_zero k)
    · exact h2
  have hS₀_val {k : Fin m} (hk : k ∈ S₀) : G₁ k 0 = (uStar : ℝ)⁻¹ := by
    have hr := congrFun hG₁_row k
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply] at hr
    have hS01 : G₁ k 1 = 0 := hS₀_zero hk 0
    have hS02 : G₁ k 2 = 0 := hS₀_zero hk 1
    simp only [pieceVec_apply] at hr
    rw [hQL0, hS01, hS02, zero_mul, zero_mul, add_zero, add_zero] at hr
    exact eq_inv_of_mul_eq_one_left hr
  have hS₀c_zero {k : Fin m} (hk : k ∈ S₀ᶜ) : G₁ k 0 = 0 := by
    have hnot : ¬ 0 < G₁ k 0 := fun h ↦
      (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    exact le_antisymm (not_lt.mp hnot) (hG₁_nn k 0)
  have hsum_S₀ : ∑ k ∈ S₀, P.pieceLen k = uStar := by
    have hc := congrFun hG₁_col 0
    rw [Matrix.mulVec_apply_eq_sum, onesVec_apply, ← Finset.sum_add_sum_compl S₀] at hc
    have h1 : (∑ k ∈ S₀, (G₁ᵀ 0 k * pieceVec P k)) = (uStar : ℝ)⁻¹ * ∑ k ∈ S₀, P.pieceLen k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Matrix.transpose_apply, pieceVec_apply, hS₀_val hk]
    have h2 : (∑ k ∈ S₀ᶜ, (G₁ᵀ 0 k * pieceVec P k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Matrix.transpose_apply, hS₀c_zero hk, zero_mul]
    rw [h1, h2, add_zero] at hc
    exact (inv_mul_eq_iff_eq_mul₀ hus_pos.ne').mp hc |>.trans (mul_one _)
  have h1us_pos : 0 < 1 - (uStar : ℝ) := sub_pos.mpr (hus_lt.trans hu1)
  have hsum_S₀c : ∑ k ∈ S₀ᶜ, P.pieceLen k = 1 - (uStar : ℝ) := by
    have htot := P.sum_pieceLen
    rw [← Finset.sum_add_sum_compl S₀, hsum_S₀] at htot
    linarith
  let m₂ : ℕ := Fintype.card ↥S₀ᶜ
  let e : ↥S₀ᶜ ≃ Fin m₂ := Fintype.equivFin ↥S₀ᶜ
  let vP₂ : Fin m₂ → ℝ := fun r ↦ P.pieceLen (e.symm r).1 / (1 - (uStar : ℝ))
  have hvP₂_pos (r : Fin m₂) : 0 < vP₂ r := div_pos (P.pieceLen_pos _) h1us_pos
  have hvP₂_sum : ∑ r : Fin m₂, vP₂ r = 1 := by
    have heq : (∑ r : Fin m₂, vP₂ r) = (∑ x : ↥S₀ᶜ, P.pieceLen x.1) / (1 - (uStar : ℝ)) := by
      rw [Finset.sum_div]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    have hsub : (∑ x : ↥S₀ᶜ, P.pieceLen x.1) = ∑ k ∈ S₀ᶜ, P.pieceLen k := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach S₀ᶜ (fun k ↦ P.pieceLen k)
    rw [heq, hsub, hsum_S₀c, div_self h1us_pos.ne']
  let P₂ : StrictUnitPartition m₂ := StrictUnitPartition.ofPieceLens vP₂ hvP₂_pos hvP₂_sum
  have hP₂_len (r : Fin m₂) : P₂.pieceLen r = P.pieceLen (e.symm r).1 / (1 - (uStar : ℝ)) :=
    StrictUnitPartition.pieceLen_ofPieceLens vP₂ hvP₂_pos hvP₂_sum r
  have hu₂_pos : 0 < ((u : ℝ) - uStar) / (1 - uStar) := div_pos (sub_pos.mpr hus_lt) h1us_pos
  have hu₂_lt : ((u : ℝ) - uStar) / (1 - uStar) < 1 :=
    (div_lt_one h1us_pos).mpr (by linarith [hu1])
  let u₂ : unitInterval := ⟨((u : ℝ) - uStar) / (1 - uStar), hu₂_pos.le, hu₂_lt.le⟩
  let Q₂ : StrictUnitPartition 2 := StrictUnitPartition.two u₂ hu₂_pos hu₂_lt
  have hQ₂_pts1 : (Q₂.pts 1 : ℝ) = u₂ := by simp [Q₂]
  have hQ₂_len (j : Fin 2) : Q₂.pieceLen j = Q.pieceLen j.succ / (1 - (uStar : ℝ)) := by
    fin_cases j
    · rw [UnitPartition.pieceLen_apply]
      change (Q₂.pts 1 : ℝ) - Q₂.pts 0 = Q.pieceLen 1 / (1 - (uStar : ℝ))
      rw [hQ₂_pts1, Q₂.pts_zero_eq, Icc.coe_zero, sub_zero, hQL1]
    · rw [UnitPartition.pieceLen_apply]
      change (Q₂.pts (Fin.last 2) : ℝ) - Q₂.pts 1 = Q.pieceLen 2 / (1 - (uStar : ℝ))
      rw [Q₂.pts_last_eq, hQ₂_pts1, Icc.coe_one, hQL2]
      change 1 - ((u : ℝ) - uStar) / (1 - uStar) = (1 - (u : ℝ)) / (1 - uStar)
      field_simp [h1us_pos.ne']; ring
  let G₅ : Matrix (Fin m₂) (Fin 2) ℝ :=
    Matrix.of fun r j ↦ (1 - (uStar : ℝ)) * G₁ (e.symm r).1 j.succ
  have hG₅_nn (r : Fin m₂) (j : Fin 2) : 0 ≤ G₅ r j :=
    mul_nonneg h1us_pos.le (hG₁_nn _ _)
  have hG₅_row : G₅ *ᵥ pieceVec Q₂ = onesVec m₂ := by
    ext r
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, onesVec_apply]
    simp only [G₅, Matrix.of_apply, pieceVec_apply, hQ₂_len]
    have h0 : G₁ (e.symm r).1 0 = 0 := hS₀c_zero (e.symm r).2
    have hrow := congrFun hG₁_row (e.symm r).1
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply] at hrow
    simp only [pieceVec_apply, h0, zero_mul, zero_add] at hrow
    have hne := h1us_pos.ne'
    calc (1 - (uStar : ℝ)) * G₁ (e.symm r).1 1 * (Q.pieceLen 1 / (1 - uStar)) +
          (1 - uStar) * G₁ (e.symm r).1 2 * (Q.pieceLen 2 / (1 - uStar))
        = G₁ (e.symm r).1 1 * Q.pieceLen 1 + G₁ (e.symm r).1 2 * Q.pieceLen 2 := by
          field_simp [hne]
      _ = 1 := hrow
  have hG₅_col : G₅ᵀ *ᵥ pieceVec P₂ = onesVec 2 := by
    ext j
    rw [Matrix.mulVec_apply_eq_sum, onesVec_apply]
    have hterm (r : Fin m₂) :
        G₅ᵀ j r * pieceVec P₂ r = G₁ (e.symm r).1 j.succ * P.pieceLen (e.symm r).1 := by
      rw [Matrix.transpose_apply, pieceVec_apply, hP₂_len r]
      simp only [G₅, Matrix.of_apply]
      field_simp [h1us_pos.ne']
    simp_rw [hterm]
    have hsum1 : (∑ r : Fin m₂, G₁ (e.symm r).1 j.succ * P.pieceLen (e.symm r).1) =
        ∑ k ∈ S₀ᶜ, G₁ k j.succ * P.pieceLen k := by
      have h1 := Fintype.sum_equiv e.symm (fun r ↦ G₁ (e.symm r).1 j.succ * P.pieceLen (e.symm r).1)
        (fun x : ↥S₀ᶜ ↦ G₁ x.1 j.succ * P.pieceLen x.1) fun _ ↦ rfl
      rw [h1, Finset.univ_eq_attach]
      exact Finset.sum_attach S₀ᶜ (fun k ↦ G₁ k j.succ * P.pieceLen k)
    have hsum2 : (∑ k ∈ S₀ᶜ, G₁ k j.succ * P.pieceLen k) =
        ∑ k : Fin m, G₁ k j.succ * P.pieceLen k := by
      rw [← Finset.sum_add_sum_compl S₀]
      have hz : ∑ k ∈ S₀, G₁ k j.succ * P.pieceLen k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hS₀_zero hk j, zero_mul]
      rw [hz, zero_add]
    rw [hsum1, hsum2]
    have hcol := congrFun hG₁_col j.succ
    rw [Matrix.mulVec_apply_eq_sum, onesVec_apply] at hcol
    simpa only [Matrix.transpose_apply, pieceVec_apply] using hcol
  obtain ⟨A₅, hA₅, hGA₅⟩ := (isDensityMatrix_iff P₂ Q₂ G₅).mpr ⟨hG₅_nn, hG₅_row, hG₅_col⟩
  have hG_A₅_psi (i j : Fin 2) :
      densityMatrix A₅.psi Q₂ Q₂ i j = (1 - (uStar : ℝ)) * densityMatrix A Q Q i.succ j.succ := by
    rw [densityMatrix_psi hA₅, hGA₅, hGA_psi, Matrix.mul_apply, Matrix.mul_apply]
    have hterm (r : Fin m₂) :
        (G₅ᵀ * diagPieceMat P₂) i r * G₅ r j =
          (1 - (uStar : ℝ)) *
            ((G₁ᵀ * diagPieceMat P) i.succ (e.symm r).1 * G₁ (e.symm r).1 j.succ) := by
      rw [diagPieceMat_def, diagPieceMat_def, Matrix.mul_diagonal, Matrix.mul_diagonal,
        Matrix.transpose_apply, Matrix.transpose_apply, hP₂_len r]
      simp only [G₅, Matrix.of_apply]
      field_simp [h1us_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have h1 := Fintype.sum_equiv e.symm
      (fun r ↦ (G₁ᵀ * diagPieceMat P) i.succ (e.symm r).1 * G₁ (e.symm r).1 j.succ)
      (fun x : ↥S₀ᶜ ↦ (G₁ᵀ * diagPieceMat P) i.succ x.1 * G₁ x.1 j.succ) fun _ ↦ rfl
    rw [h1, Finset.univ_eq_attach, Finset.sum_attach S₀ᶜ
      (fun k ↦ (G₁ᵀ * diagPieceMat P) i.succ k * G₁ k j.succ)]
    have hz : ∑ k ∈ S₀, (G₁ᵀ * diagPieceMat P) i.succ k * G₁ k j.succ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hS₀_zero hk j, mul_zero]
    rw [← add_zero (∑ k ∈ S₀ᶜ, _), ← hz, add_comm, Finset.sum_add_sum_compl S₀]
  have hM_A₅_psi (i j : Fin 2) :
      (1 - (uStar : ℝ)) * massMatrix A₅.psi Q₂ Q₂ i j = massMatrix A Q Q i.succ j.succ := by
    have hM1 := congrFun₂ (massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat
      (isCheckerboardOn_psi hA₅)) i j
    have hM2 := congrFun₂ (massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA)
      i.succ j.succ
    rw [diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul, hG_A₅_psi, hQ₂_len, hQ₂_len]
      at hM1
    rw [diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at hM2
    rw [hM1, hM2]
    field_simp [h1us_pos.ne']
  let D : Copula := Copula.ordinalSumTwo uStar Copula.indep A₅.psi
  have hQ_pts_succ (p : Fin 3) :
      (Q.pts p.succ : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts p := by
    fin_cases p
    · change (Q.pts 1 : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts 0
      rw [hQ1, Q₂.pts_zero_eq, Icc.coe_zero, mul_zero, add_zero]
    · change (Q.pts 2 : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts 1
      rw [hQ2, hQ₂_pts1]
      change (u : ℝ) = uStar + (1 - (uStar : ℝ)) * (((u : ℝ) - uStar) / (1 - uStar))
      field_simp [h1us_pos.ne']; ring
    · change (Q.pts (Fin.last 3) : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts (Fin.last 2)
      rw [hQ3, Q₂.pts_last_eq, Icc.coe_one, mul_one]; ring
  have hD_pts_succ (p q : Fin 3) :
      D (Q.pts p.succ) (Q.pts q.succ) =
        uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts p) (Q₂.pts q) := by
    have hp : uStar ≤ Q.pts p.succ :=
      hQ1 ▸ Q.mono ((by decide : ∀ r : Fin 3, (1 : Fin 4) ≤ r.succ) p)
    have hq : uStar ≤ Q.pts q.succ :=
      hQ1 ▸ Q.mono ((by decide : ∀ r : Fin 3, (1 : Fin 4) ≤ r.succ) q)
    dsimp only [D]
    rw [Copula.ordinalSumTwo_apply_of_ge uStar Copula.indep A₅.psi hp hq (hus_lt.trans hu1)]
    have harg1 :
        (⟨((Q.pts p.succ : ℝ) - uStar) / (1 - uStar),
          div_nonneg (sub_nonneg.mpr hp) h1us_pos.le,
          (div_le_one h1us_pos).mpr (sub_le_sub_right (unitInterval.le_one _) _)⟩ : unitInterval) =
          Q₂.pts p := by
      ext; dsimp only; rw [hQ_pts_succ p]; field_simp [h1us_pos.ne']; ring
    have harg2 :
        (⟨((Q.pts q.succ : ℝ) - uStar) / (1 - uStar),
          div_nonneg (sub_nonneg.mpr hq) h1us_pos.le,
          (div_le_one h1us_pos).mpr (sub_le_sub_right (unitInterval.le_one _) _)⟩ : unitInterval) =
          Q₂.pts q := by
      ext; dsimp only; rw [hQ_pts_succ q]; field_simp [h1us_pos.ne']; ring
    rw [harg1, harg2]
  have hD_cb : IsCheckerboardOn D Q Q := by
    rw [isCheckerboardOn_iff_bilinear]
    intro i j x y hx1 hx2 hy1 hy2 t s
    have hi : i = 0 ∨ ∃ a : Fin 2, i = a.succ := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
    have hj : j = 0 ∨ ∃ b : Fin 2, j = b.succ := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
    rcases hi with rfl | ⟨a, rfl⟩ <;> rcases hj with rfl | ⟨b, rfl⟩
    · have hxu : x ≤ uStar := hQ1 ▸ hx2
      have hyu : y ≤ uStar := hQ1 ▸ hy2
      have ht : t = (x : ℝ) / uStar := by
        dsimp only [t]; rw [hQL0]
        change ((x : ℝ) - Q.pts 0) / uStar = _; rw [hQ0, Icc.coe_zero, sub_zero]
      have hs : s = (y : ℝ) / uStar := by
        dsimp only [s]; rw [hQL0]
        change ((y : ℝ) - Q.pts 0) / uStar = _; rw [hQ0, Icc.coe_zero, sub_zero]
      have hx0 : (Q.pts (0 : Fin 3).castSucc : unitInterval) = 0 := hQ0
      have hx1' : (Q.pts (0 : Fin 3).succ : unitInterval) = uStar := hQ1
      rw [hx0, hx1', D.zero_left, D.zero_right, D.zero_left]
      have hDuu : D uStar uStar = uStar := Copula.ordinalSumTwo_same_split uStar _ _
      dsimp only [D]
      rw [Copula.ordinalSumTwo_apply_of_le uStar Copula.indep A₅.psi hxu hyu hus_pos,
        Copula.indep_apply, ht, hs, hDuu]
      field_simp [hus_pos.ne']; ring
    · have hxu : x ≤ uStar := hQ1 ▸ hx2
      have h1b : (1 : Fin 4) ≤ b.succ.castSucc :=
        (by decide : ∀ r : Fin 2, (1 : Fin 4) ≤ r.succ.castSucc) b
      have hyv : uStar ≤ y := (hQ1 ▸ Q.mono h1b).trans hy1
      have ht : t = (x : ℝ) / uStar := by
        dsimp only [t]; rw [hQL0]
        change ((x : ℝ) - Q.pts 0) / uStar = _; rw [hQ0, Icc.coe_zero, sub_zero]
      have hy_lo : uStar ≤ Q.pts b.succ.castSucc := hQ1 ▸ Q.mono h1b
      have hy_hi : uStar ≤ Q.pts b.succ.succ := hy_lo.trans (Q.mono (Fin.castSucc_le_succ _))
      have h0 : (Q.pts (0 : Fin 3).castSucc : unitInterval) = 0 := hQ0
      have h1 : (Q.pts (0 : Fin 3).succ : unitInterval) = uStar := hQ1
      rw [h0, h1, D.zero_left, D.zero_left]
      dsimp only [D]
      rw [Copula.ordinalSumTwo_apply_of_le_of_ge uStar Copula.indep A₅.psi hxu hyv,
        Copula.ordinalSumTwo_apply_of_le_of_ge uStar Copula.indep A₅.psi le_rfl hy_lo,
        Copula.ordinalSumTwo_apply_of_le_of_ge uStar Copula.indep A₅.psi le_rfl hy_hi,
        min_eq_left (Subtype.coe_le_coe.mpr (hxu.trans hyv)),
        min_eq_left (Subtype.coe_le_coe.mpr hy_lo),
        min_eq_left (Subtype.coe_le_coe.mpr hy_hi), ht]
      have hus_ne : (uStar : ℝ) ≠ 0 := hus_pos.ne'
      field_simp [hus_ne]; ring
    · have h1a : (1 : Fin 4) ≤ a.succ.castSucc :=
        (by decide : ∀ r : Fin 2, (1 : Fin 4) ≤ r.succ.castSucc) a
      have hxu : uStar ≤ x := (hQ1 ▸ Q.mono h1a).trans hx1
      have hyu : y ≤ uStar := hQ1 ▸ hy2
      have hs : s = (y : ℝ) / uStar := by
        dsimp only [s]; rw [hQL0]
        change ((y : ℝ) - Q.pts 0) / uStar = _; rw [hQ0, Icc.coe_zero, sub_zero]
      have hx_lo : uStar ≤ Q.pts a.succ.castSucc := hQ1 ▸ Q.mono h1a
      have hx_hi : uStar ≤ Q.pts a.succ.succ := hx_lo.trans (Q.mono (Fin.castSucc_le_succ _))
      have h0 : (Q.pts (0 : Fin 3).castSucc : unitInterval) = 0 := hQ0
      have h1 : (Q.pts (0 : Fin 3).succ : unitInterval) = uStar := hQ1
      rw [h0, h1, D.zero_right, D.zero_right]
      dsimp only [D]
      rw [Copula.ordinalSumTwo_apply_of_ge_of_le uStar Copula.indep A₅.psi hxu hyu,
        Copula.ordinalSumTwo_apply_of_ge_of_le uStar Copula.indep A₅.psi hx_lo le_rfl,
        Copula.ordinalSumTwo_apply_of_ge_of_le uStar Copula.indep A₅.psi hx_hi le_rfl,
        min_eq_right (Subtype.coe_le_coe.mpr (hyu.trans hxu)),
        min_eq_right (Subtype.coe_le_coe.mpr hx_lo),
        min_eq_right (Subtype.coe_le_coe.mpr hx_hi), hs]
      have hus_ne : (uStar : ℝ) ≠ 0 := hus_pos.ne'
      field_simp [hus_ne]; ring
    · have hxu : uStar ≤ x :=
        (hQ1 ▸ Q.mono ((by decide : ∀ r : Fin 2, (1 : Fin 4) ≤ r.succ.castSucc) a)).trans hx1
      have hyv : uStar ≤ y :=
        (hQ1 ▸ Q.mono ((by decide : ∀ r : Fin 2, (1 : Fin 4) ≤ r.succ.castSucc) b)).trans hy1
      let x' : unitInterval := ⟨((x : ℝ) - uStar) / (1 - uStar),
        div_nonneg (sub_nonneg.mpr hxu) h1us_pos.le,
        (div_le_one h1us_pos).mpr (sub_le_sub_right (unitInterval.le_one x) _)⟩
      let y' : unitInterval := ⟨((y : ℝ) - uStar) / (1 - uStar),
        div_nonneg (sub_nonneg.mpr hyv) h1us_pos.le,
        (div_le_one h1us_pos).mpr (sub_le_sub_right (unitInterval.le_one y) _)⟩
      have hx'1 : Q₂.pts a.castSucc ≤ x' := by
        change (Q₂.pts a.castSucc : ℝ) ≤ ((x : ℝ) - uStar) / (1 - uStar)
        rw [le_div_iff₀ h1us_pos]
        have hq := hQ_pts_succ a.castSucc
        change (Q.pts a.succ.castSucc : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts a.castSucc at hq
        linarith [show (Q.pts a.succ.castSucc : ℝ) ≤ x from hx1]
      have hx'2 : x' ≤ Q₂.pts a.succ := by
        change ((x : ℝ) - uStar) / (1 - uStar) ≤ Q₂.pts a.succ
        rw [div_le_iff₀ h1us_pos]
        have hq := hQ_pts_succ a.succ
        change (Q.pts a.succ.succ : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts a.succ at hq
        linarith [show (x : ℝ) ≤ Q.pts a.succ.succ from hx2]
      have hy'1 : Q₂.pts b.castSucc ≤ y' := by
        change (Q₂.pts b.castSucc : ℝ) ≤ ((y : ℝ) - uStar) / (1 - uStar)
        rw [le_div_iff₀ h1us_pos]
        have hq := hQ_pts_succ b.castSucc
        change (Q.pts b.succ.castSucc : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts b.castSucc at hq
        linarith [show (Q.pts b.succ.castSucc : ℝ) ≤ y from hy1]
      have hy'2 : y' ≤ Q₂.pts b.succ := by
        change ((y : ℝ) - uStar) / (1 - uStar) ≤ Q₂.pts b.succ
        rw [div_le_iff₀ h1us_pos]
        have hq := hQ_pts_succ b.succ
        change (Q.pts b.succ.succ : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts b.succ at hq
        linarith [show (y : ℝ) ≤ Q.pts b.succ.succ from hy2]
      have ht_eq : ((x' : ℝ) - Q₂.pts a.castSucc) / Q₂.pieceLen a = t := by
        dsimp only [t, x']
        rw [hQ₂_len a]
        have hq := hQ_pts_succ a.castSucc
        change (Q.pts a.succ.castSucc : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts a.castSucc at hq
        rw [hq]
        field_simp [h1us_pos.ne', (Q.pieceLen_pos a.succ).ne']
        ring
      have hs_eq : ((y' : ℝ) - Q₂.pts b.castSucc) / Q₂.pieceLen b = s := by
        dsimp only [s, y']
        rw [hQ₂_len b]
        have hq := hQ_pts_succ b.castSucc
        change (Q.pts b.succ.castSucc : ℝ) = uStar + (1 - (uStar : ℝ)) * Q₂.pts b.castSucc at hq
        rw [hq]
        field_simp [h1us_pos.ne', (Q.pieceLen_pos b.succ).ne']
        ring
      have hbil :=
        (isCheckerboardOn_iff_bilinear.mp (isCheckerboardOn_psi hA₅)) a b hx'1 hx'2 hy'1 hy'2
      dsimp only at hbil
      rw [ht_eq, hs_eq] at hbil
      have hc00 := hD_pts_succ a.castSucc b.castSucc
      have hc10 := hD_pts_succ a.succ b.castSucc
      have hc01 := hD_pts_succ a.castSucc b.succ
      have hc11 := hD_pts_succ a.succ b.succ
      change D (Q.pts a.succ.castSucc) (Q.pts b.succ.castSucc) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.castSucc) (Q₂.pts b.castSucc) at hc00
      change D (Q.pts a.succ.succ) (Q.pts b.succ.castSucc) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.succ) (Q₂.pts b.castSucc) at hc10
      change D (Q.pts a.succ.castSucc) (Q.pts b.succ.succ) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.castSucc) (Q₂.pts b.succ) at hc01
      change D (Q.pts a.succ.succ) (Q.pts b.succ.succ) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.succ) (Q₂.pts b.succ) at hc11
      have hDxy : D x y = uStar + (1 - (uStar : ℝ)) * A₅.psi x' y' := by
        dsimp only [D]
        exact Copula.ordinalSumTwo_apply_of_ge uStar Copula.indep A₅.psi hxu hyv
          (hus_lt.trans hu1)
      rw [hDxy, hbil, hc00, hc10, hc01, hc11]
      ring
  have hM_eq : massMatrix D Q Q = massMatrix A Q Q := by
    ext i j
    have hi : i = 0 ∨ ∃ a : Fin 2, i = a.succ := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
    have hj : j = 0 ∨ ∃ b : Fin 2, j = b.succ := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
    rcases hi with rfl | ⟨a, rfl⟩ <;> rcases hj with rfl | ⟨b, rfl⟩
    · rw [massMatrix_apply, Copula.rectVol_def, hMA00]
      change D (Q.pts 1) (Q.pts 1) - D (Q.pts 1) (Q.pts 0) -
        D (Q.pts 0) (Q.pts 1) + D (Q.pts 0) (Q.pts 0) = uStar
      rw [hQ0, hQ1, D.zero_right, D.zero_left, D.zero_left,
        Copula.ordinalSumTwo_same_split uStar _ _]
      ring
    · rw [massMatrix_apply]
      have h_eq :
          D.rectVol (Q.pts 0) (Q.pts 1) (Q.pts b.succ.castSucc) (Q.pts b.succ.succ) = 0 := by
        rw [Copula.rectVol_def, hQ0, hQ1, D.zero_left, D.zero_left]
        have hlo : uStar ≤ Q.pts b.succ.castSucc :=
          hQ1 ▸ Q.mono ((by decide : ∀ r : Fin 2, (1 : Fin 4) ≤ r.succ.castSucc) b)
        have hhi : uStar ≤ Q.pts b.succ.succ := hlo.trans (Q.mono (Fin.castSucc_le_succ _))
        dsimp only [D]
        rw [Copula.ordinalSumTwo_apply_of_le_of_ge uStar _ _ le_rfl hhi,
          Copula.ordinalSumTwo_apply_of_le_of_ge uStar _ _ le_rfl hlo,
          min_eq_left (Subtype.coe_le_coe.mpr hhi),
          min_eq_left (Subtype.coe_le_coe.mpr hlo)]
        ring
      change D.rectVol (Q.pts 0) (Q.pts 1) (Q.pts b.succ.castSucc) (Q.pts b.succ.succ) = _
      rw [h_eq]
      fin_cases b
      · exact hMA01.symm
      · exact hMA02.symm
    · rw [massMatrix_apply]
      have h_eq :
          D.rectVol (Q.pts a.succ.castSucc) (Q.pts a.succ.succ) (Q.pts 0) (Q.pts 1) = 0 := by
        rw [Copula.rectVol_def, hQ0, hQ1, D.zero_right, D.zero_right]
        have hlo : uStar ≤ Q.pts a.succ.castSucc :=
          hQ1 ▸ Q.mono ((by decide : ∀ r : Fin 2, (1 : Fin 4) ≤ r.succ.castSucc) a)
        have hhi : uStar ≤ Q.pts a.succ.succ := hlo.trans (Q.mono (Fin.castSucc_le_succ _))
        dsimp only [D]
        rw [Copula.ordinalSumTwo_apply_of_ge_of_le uStar _ _ hhi le_rfl,
          Copula.ordinalSumTwo_apply_of_ge_of_le uStar _ _ hlo le_rfl,
          min_eq_right (Subtype.coe_le_coe.mpr hhi),
          min_eq_right (Subtype.coe_le_coe.mpr hlo)]
        ring
      change D.rectVol (Q.pts a.succ.castSucc) (Q.pts a.succ.succ) (Q.pts 0) (Q.pts 1) = _
      rw [h_eq]
      fin_cases a
      · exact hMA10.symm
      · exact hMA20.symm
    · rw [massMatrix_apply, Copula.rectVol_def, ← hM_A₅_psi a b, massMatrix_apply,
        Copula.rectVol_def]
      have hc00 := hD_pts_succ a.castSucc b.castSucc
      have hc10 := hD_pts_succ a.succ b.castSucc
      have hc01 := hD_pts_succ a.castSucc b.succ
      have hc11 := hD_pts_succ a.succ b.succ
      change D (Q.pts a.succ.castSucc) (Q.pts b.succ.castSucc) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.castSucc) (Q₂.pts b.castSucc) at hc00
      change D (Q.pts a.succ.succ) (Q.pts b.succ.castSucc) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.succ) (Q₂.pts b.castSucc) at hc10
      change D (Q.pts a.succ.castSucc) (Q.pts b.succ.succ) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.castSucc) (Q₂.pts b.succ) at hc01
      change D (Q.pts a.succ.succ) (Q.pts b.succ.succ) =
          uStar + (1 - (uStar : ℝ)) * A₅.psi (Q₂.pts a.succ) (Q₂.pts b.succ) at hc11
      change D (Q.pts a.succ.succ) (Q.pts b.succ.succ) -
          D (Q.pts a.succ.succ) (Q.pts b.succ.castSucc) -
          D (Q.pts a.succ.castSucc) (Q.pts b.succ.succ) +
          D (Q.pts a.succ.castSucc) (Q.pts b.succ.castSucc) = _
      rw [hc11, hc10, hc01, hc00]
      ring
  have hD_eq_A : D = A := eq_of_massMatrix_eq hD_cb hA hM_eq
  let C₁ : Copula := Copula.ordinalSumTwo uStar Copula.frechetUpper A₅
  let C : Copula := C₁.psi
  have hC_psi : C = Copula.ordinalSumTwo uStar Copula.frechetUpper A₅.psi := by
    dsimp only [C, C₁]
    rw [psi_ordinalSumTwo, Copula.psi_frechetUpper]
  have hC_uu : C u u = w := by
    have hnot : ¬ (u ≤ uStar ∧ u ≤ uStar) := fun h ↦ absurd h.1 huStar_lt_u.not_ge
    rw [hC_psi, ordinalSumTwo_of_left_id uStar Copula.indep A₅.psi u u,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    change D u u = w
    rw [hD_eq_A, hAu]
  refine ⟨A, C, C₁, hAu, hAuStar', rfl, hC_uu, fun x y ↦ ?_⟩
  rw [hC_psi, ordinalSumTwo_of_left_id uStar Copula.indep A₅.psi x y]
  change (if x ≤ uStar ∧ y ≤ uStar then min (x : ℝ) y else D x y) = _
  rw [hD_eq_A]

/-- **Proposition `\ref{prop:real_zgornja3}` (left piecewise form)**: for `u ∈ (0, 1)` and
`w ∈ (u², u)`, with `u^* = (w - u²) / (w + 1 - 2u) ∈ (0, u)`, there exist `C = Ψ(C₁)` and a
checkerboard copula `A` such that `C(x, y) = min x y` on `[0, u^*]²`, `C(x, y) = A(x, y)`
elsewhere, and `C(u, u) = w`. -/
theorem exists_psi_upper_linear_left_piecewise {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 < w) (hw2 : w < u) :
    let uStarVal : ℝ := upperStar (u : ℝ) w
    have hus_pos : 0 < uStarVal := upperStar_pos_of_sq_lt hu1 hw1
    have hus_lt : uStarVal < u := upperStar_lt_of_lt hu1 hw1.le hw2
    let uStar : unitInterval := ⟨uStarVal, hus_pos.le, hus_lt.le.trans hu1.le⟩
    ∃ A C C₁ : Copula,
      C = C₁.psi ∧ C u u = w ∧
        ∀ x y : unitInterval,
          C x y = if x ≤ uStar ∧ y ≤ uStar then min (x : ℝ) y else A x y := by
  intro uStarVal hus_pos hus_lt uStar
  obtain ⟨A, C, C₁, _, _, hC_psi, hCuu, hC_pw⟩ :=
    exists_psi_upper_linear_left_piecewise_aux hu0 hu1 hw1 hw2
  exact ⟨A, C, C₁, hC_psi, hCuu, hC_pw⟩

/-- **Proposition `\ref{prop:real_zgornja3}` (left part)**: for `u ∈ (0, 1)` and `w ∈ [u², u]`,
there exists a copula `C = Ψ(C₁)` satisfying `C(u, u) = w` and `C(a, a) = a` for all
`a ∈ [0, u^*]`. -/
theorem exists_psi_upper_linear_left {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u) :
    ∃ C C₁ : Copula,
      C = C₁.psi ∧ C u u = w ∧
        ∀ a : unitInterval, (a : ℝ) ≤ upperStar (u : ℝ) w → C a a = a := by
  rcases eq_or_lt_of_le hw1 with hsq | hsq_lt
  · refine ⟨Copula.indep, Copula.indep, Copula.psi_indep.symm, ?_, fun a ha ↦ ?_⟩
    · rw [Copula.indep_apply, ← sq, hsq]
    · rw [← hsq, upperStar_eq_zero] at ha
      have ha0 : (a : ℝ) = 0 := le_antisymm ha (unitInterval.nonneg a)
      rw [Copula.indep_apply, ha0, mul_zero]
  · rcases eq_or_lt_of_le hw2 with heq | hlt
    · refine ⟨Copula.frechetUpper, Copula.frechetUpper, Copula.psi_frechetUpper.symm, ?_,
          fun a _ ↦ ?_⟩
      · rw [Copula.frechetUpper_apply, min_self, heq]
      · rw [Copula.frechetUpper_apply, min_self]
    · obtain ⟨A, C, C₁, hC_psi, hCuu, hC_pw⟩ :=
        exists_psi_upper_linear_left_piecewise hu0 hu1 hsq_lt hlt
      refine ⟨C, C₁, hC_psi, hCuu, fun a ha ↦ ?_⟩
      rw [hC_pw a a,
        ite_eq_left_iff.mpr fun h ↦
          absurd ⟨Subtype.coe_le_coe.mpr ha, Subtype.coe_le_coe.mpr ha⟩ h,
        min_self]

/-- **Proposition `\ref{prop:real_zgornja3}` (right part)**: for `u ∈ (0, 1)` and `w ∈ [u², u]`,
there exists a copula `D = Ψ(D₁)` satisfying `D(u, u) = w` and `D(a, a) = a` for all
`a ∈ [u^{**}, 1]`. -/
theorem exists_psi_upper_linear_right {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u) :
    ∃ D D₁ : Copula,
      D = D₁.psi ∧ D u u = w ∧
        ∀ a : unitInterval, upperStarStar (u : ℝ) w ≤ a → D a a = a := by
  let uHat : unitInterval := unitInterval.symm u
  let wHat : ℝ := w + 1 - 2 * (u : ℝ)
  have huHat0 : 0 < (uHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr hu1
  have huHat1 : (uHat : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have hwHat1 : (uHat : ℝ) ^ 2 ≤ wHat := by
    rw [unitInterval.coe_symm_eq]
    dsimp only [wHat]
    linarith [show w + 1 - 2 * (u : ℝ) - (1 - (u : ℝ)) ^ 2 = w - (u : ℝ) ^ 2 by ring]
  have hwHat2 : wHat ≤ (uHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    dsimp only [wHat]
    linarith
  obtain ⟨B, B₁, hB_psi, hBuu, hB_lin⟩ :=
    exists_psi_upper_linear_left huHat0 huHat1 hwHat1 hwHat2
  refine ⟨B.survival, B₁.survival, by rw [hB_psi, psi_survival], ?_, fun a ha ↦ ?_⟩
  · simp only [Copula.survival_apply]
    change (u : ℝ) + u - 1 + B uHat uHat = w
    rw [hBuu]
    dsimp only [wHat]
    ring
  · have haHat : (unitInterval.symm a : ℝ) ≤ upperStar (uHat : ℝ) wHat := by
      rw [unitInterval.coe_symm_eq]
      dsimp only [uHat, wHat]
      rw [unitInterval.coe_symm_eq]
      linarith [one_sub_upperStar_hat hu0 hw1]
    have hBa := hB_lin (unitInterval.symm a) haHat
    rw [Copula.survival_apply, hBa, unitInterval.coe_symm_eq]
    ring

/-- **Proposition `\ref{prop:real_zgornja3}`**: for any `u ∈ (0, 1)` and `w ∈ [u², u]`, there
exist copulas `C = Ψ(C₁)` attaining `C(a, a) = a` on `[0, u^*]` and `D = Ψ(D₁)` attaining
`D(a, a) = a` on `[u^{**}, 1]`, both satisfying `C(u, u) = D(u, u) = w`. -/
theorem exists_psi_upper_linear {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u) :
    (∃ C C₁ : Copula,
        C = C₁.psi ∧ C u u = w ∧
          ∀ a : unitInterval, (a : ℝ) ≤ upperStar (u : ℝ) w → C a a = a) ∧
      (∃ D D₁ : Copula,
        D = D₁.psi ∧ D u u = w ∧
          ∀ a : unitInterval, upperStarStar (u : ℝ) w ≤ a → D a a = a) :=
  ⟨exists_psi_upper_linear_left hu0 hu1 hw1 hw2,
    exists_psi_upper_linear_right hu0 hu1 hw1 hw2⟩

end LinearTailRealizability

/-! ### 2. Main Upper Bound Theorem (`Diagonal_sections_of_Markov_products.tex:1076-1089`) -/

section MainUpperBound

/-- **Main upper bound inequality** (`Diagonal_sections_of_Markov_products.tex:1076-1085`): if
`C = Ψ(C₁)` and `u ∈ (0, 1)` with `w = C(u, u)`, then `C(a, a) ≤ upperDiagBound u w a` for
every `a ∈ [0, 1]`. -/
theorem diagSection_le_upperDiagBound {C C₁ : Copula} (hC : C = C₁.psi) {u : unitInterval}
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) (a : unitInterval) :
    C a a ≤ upperDiagBound (u : ℝ) (C u u) (a : ℝ) := by
  have hw1 : (u : ℝ) ^ 2 ≤ C u u := by
    simpa only [hC, Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u
  have hw2 : C u u ≤ u := C.le_left u u
  rcases le_or_gt (a : ℝ) (upperStar (u : ℝ) (C u u)) with ha_us | ha_us
  · rw [upperDiagBound_of_le_left hu1 hw1 hw2 ha_us]
    exact C.le_left a a
  · rcases le_or_gt (a : ℝ) u with hau | hua
    · rw [upperDiagBound_of_mem_left ha_us.le hau]
      exact diagSection_le_upperF hC hu0 hu1 hau
    · rcases le_or_gt (a : ℝ) (upperStarStar (u : ℝ) (C u u)) with ha_uss | ha_uss
      · rw [upperDiagBound_of_mem_right hw1 hua.le ha_uss]
        exact diagSection_le_upperG hC hu0 hu1 hua.le
      · rw [upperDiagBound_of_gt_right hu0 hw1 hw2 ha_uss]
        exact C.le_left a a

/-- Pointwise sharpness of the main upper bound for every `a ∈ [0, 1]`. -/
theorem exists_psi_attains_upperDiagBound {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) {w : ℝ} (hw1 : (u : ℝ) ^ 2 ≤ w) (hw2 : w ≤ u) (a : unitInterval) :
    ∃ C C₁ : Copula, C = C₁.psi ∧ C u u = w ∧ C a a = upperDiagBound (u : ℝ) w (a : ℝ) := by
  rcases le_or_gt (a : ℝ) (upperStar (u : ℝ) w) with ha_us | ha_us
  · obtain ⟨C, C₁, hC_psi, hCuu, hClin⟩ := exists_psi_upper_linear_left hu0 hu1 hw1 hw2
    refine ⟨C, C₁, hC_psi, hCuu, ?_⟩
    rw [upperDiagBound_of_le_left hu1 hw1 hw2 ha_us, hClin a ha_us]
  · rcases lt_trichotomy (a : ℝ) u with hau | hau | hua
    · obtain ⟨_, _, _, _, A, A₁, _, _, _, hA_psi, hAu, hAa⟩ :=
        exists_checkerboard_psi_upperF hu0 hu1 hw1 hw2 ha_us.le hau
      refine ⟨A, A₁, hA_psi, hAu, ?_⟩
      rw [upperDiagBound_of_mem_left ha_us.le hau.le, hAa]
    · obtain ⟨C, C₁, hC_psi, hCuu, _⟩ := exists_psi_upper_linear_left hu0 hu1 hw1 hw2
      have ha_eq : a = u := Subtype.ext hau
      subst ha_eq
      refine ⟨C, C₁, hC_psi, hCuu, ?_⟩
      rw [upperDiagBound_self hu1 hw1 hw2, hCuu]
    · rcases le_or_gt (a : ℝ) (upperStarStar (u : ℝ) w) with ha_uss | ha_uss
      · obtain ⟨_, _, _, _, A, A₁, _, _, _, hA_psi, hAu, hAa⟩ :=
          exists_checkerboard_psi_upperG hu0 hu1 hw1 hw2 hua ha_uss
        refine ⟨A, A₁, hA_psi, hAu, ?_⟩
        rw [upperDiagBound_of_mem_right hw1 hua.le ha_uss, hAa]
      · obtain ⟨D, D₁, hD_psi, hDuu, hDlin⟩ := exists_psi_upper_linear_right hu0 hu1 hw1 hw2
        refine ⟨D, D₁, hD_psi, hDuu, ?_⟩
        rw [upperDiagBound_of_gt_right hu0 hw1 hw2 ha_uss, hDlin a ha_uss.le]

/-- **Main upper bound theorem** (`Diagonal_sections_of_Markov_products.tex:1076-1085`): for any
`C = Ψ(C₁)` with `u ∈ (0, 1)` and `w = C(u, u)`, every `a ∈ [0, 1]` satisfies
`C(a, a) ≤ upperDiagBound u w a`, and every point on the upper bound is attained by some
`D = Ψ(D₁)` with `D(u, u) = w`. -/
theorem main_upper_bound {C C₁ : Copula} (hC : C = C₁.psi) {u : unitInterval}
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    (∀ a : unitInterval, C a a ≤ upperDiagBound (u : ℝ) (C u u) (a : ℝ)) ∧
      (∀ a : unitInterval,
        ∃ D D₁ : Copula,
          D = D₁.psi ∧ D u u = C u u ∧ D a a = upperDiagBound (u : ℝ) (C u u) (a : ℝ)) := by
  have hw1 : (u : ℝ) ^ 2 ≤ C u u := by
    simpa only [hC, Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u
  exact ⟨diagSection_le_upperDiagBound hC hu0 hu1, fun a ↦
    exists_psi_attains_upperDiagBound hu0 hu1 hw1 (C.le_left u u) a⟩

/-- Unconditional form of the main upper bound theorem valid for every copula `C₁`. -/
theorem psi_le_upperDiagBound (C₁ : Copula) {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu1 : (u : ℝ) < 1) (a : unitInterval) :
    C₁.psi a a ≤ upperDiagBound (u : ℝ) (C₁.psi u u) (a : ℝ) :=
  diagSection_le_upperDiagBound rfl hu0 hu1 a

end MainUpperBound

/-! ### 3. Example (`\ref{ex:upper}` and Figure `\ref{fig:upper}`) -/

section ExampleUpper

private lemma checkerboard_diag_eq_sum_density {n : ℕ} {A : Copula} {Q : StrictUnitPartition n}
    (hA : IsCheckerboardOn A Q Q) (u : unitInterval) :
    A u u = ∑ i : Fin n, ∑ j : Fin n,
      densityMatrix A Q Q i j *
        (Q.pieceLen i * (Q.cellCov i u : ℝ)) * (Q.pieceLen j * (Q.cellCov j u : ℝ)) := by
  rw [hA.apply_eq_sum u u]
  have hM := massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun₂ hM i j
  rw [massMatrix_apply, diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  rw [hij]
  ring

/-- **Example `\ref{ex:upper}` (explicit bound formula)**: at `u = 2 / 5` and `w = 1 / 5`, we have
`u^* = 1 / 10`, `u^{**} = 4 / 5`, `upperDiagBound (2 / 5) (1 / 5)` simplifies to the explicit
piecewise square-root formula, and every `C = Ψ(C₁)` with `C(2/5, 2/5) = 1/5` obeys this bound. -/
theorem example_upper_bound (a : unitInterval) :
    upperStar (2 / 5 : ℝ) (1 / 5) = 1 / 10 ∧
      upperStarStar (2 / 5 : ℝ) (1 / 5) = 4 / 5 ∧
      upperDiagBound (2 / 5 : ℝ) (1 / 5) (a : ℝ) =
        (if (1 / 10 : ℝ) ≤ a ∧ (a : ℝ) ≤ 2 / 5 then
          2 / 5 * (a : ℝ) + 1 / 50 + 1 / 50 * Real.sqrt (-100 * (a : ℝ) ^ 2 + 40 * a + 1)
        else if (2 / 5 : ℝ) ≤ a ∧ (a : ℝ) ≤ 4 / 5 then
          7 / 5 * (a : ℝ) - 19 / 50 + 1 / 50 * Real.sqrt (-100 * (a : ℝ) ^ 2 + 140 * a - 39)
        else (a : ℝ)) ∧
      (∀ C C₁ : Copula, C = C₁.psi →
        C ⟨2 / 5, by norm_num, by norm_num⟩ ⟨2 / 5, by norm_num, by norm_num⟩ = 1 / 5 →
        C a a ≤ upperDiagBound (2 / 5 : ℝ) (1 / 5) (a : ℝ)) := by
  have hus : upperStar (2 / 5 : ℝ) (1 / 5) = 1 / 10 := by norm_num [upperStar_apply]
  have huss : upperStarStar (2 / 5 : ℝ) (1 / 5) = 4 / 5 := by norm_num [upperStarStar_apply]
  have hformula : upperDiagBound (2 / 5 : ℝ) (1 / 5) (a : ℝ) =
      if (1 / 10 : ℝ) ≤ a ∧ (a : ℝ) ≤ 2 / 5 then
        2 / 5 * (a : ℝ) + 1 / 50 + 1 / 50 * Real.sqrt (-100 * (a : ℝ) ^ 2 + 40 * a + 1)
      else if (2 / 5 : ℝ) ≤ a ∧ (a : ℝ) ≤ 4 / 5 then
        7 / 5 * (a : ℝ) - 19 / 50 + 1 / 50 * Real.sqrt (-100 * (a : ℝ) ^ 2 + 140 * a - 39)
      else (a : ℝ) := by
    rw [upperDiagBound_apply, hus, huss]
    split_ifs with h1 h2
    · have ha_mem : (a : ℝ) ∈ Icc 0 (2 / 5 : ℝ) := ⟨by linarith [h1.1], h1.2⟩
      rw [upperF_eq_form2 (by norm_num) ha_mem]
      have hsq : (1 / 50 : ℝ) = Real.sqrt (1 / 2500) := by
        rw [show (1 / 2500 : ℝ) = (1 / 50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hmul : (1 / 50 : ℝ) * Real.sqrt (-100 * (a : ℝ) ^ 2 + 40 * a + 1) =
          Real.sqrt ((1 / 5 - (2 / 5 : ℝ) ^ 2) *
            ((a : ℝ) * (2 / 5 - a) + 1 / 4 * (1 / 5 - (2 / 5 : ℝ) ^ 2))) := by
        conv_lhs => rw [hsq, ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      rw [hmul]; ring
    · rw [upperG_apply]
      have hsq : (1 / 50 : ℝ) = Real.sqrt (1 / 2500) := by
        rw [show (1 / 2500 : ℝ) = (1 / 50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hmul : (1 / 50 : ℝ) * Real.sqrt (-100 * (a : ℝ) ^ 2 + 140 * a - 39) =
          Real.sqrt ((1 / 5 - (2 / 5 : ℝ) ^ 2) *
            ((1 - (a : ℝ)) * (a - 2 / 5) + 1 / 4 * (1 / 5 - (2 / 5 : ℝ) ^ 2))) := by
        conv_lhs => rw [hsq, ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      rw [hmul]; ring
    · rfl
  refine ⟨hus, huss, hformula, fun C C₁ hC hCu ↦ ?_⟩
  let u : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
  have hle := diagSection_le_upperDiagBound hC (u := u) (by norm_num [u]) (by norm_num [u]) a
  simpa only [u, hCu] using hle

/-- **Example `\ref{ex:upper}` and Figure `\ref{fig:upper}` (copula `A` attaining the bound at
`a₁ = 1 / 5`)**: checkerboard copula `A = Ψ(A₁)` on `Q × Q` with splitting points
`{0, 1 / 5, 2 / 5, 1}` and exact algebraic density matrix
`G_A = !![(5 + √5)/2, 0, (5 - √5)/6; 0, (5 - √5)/2, (5 + √5)/6; (5 - √5)/6, (5 + √5)/6, 10/9]`,
verifying `A(2/5, 2/5) = 1/5`, `A(1/5, 1/5) = upperDiagBound (2/5) (1/5) (1/5)`, the exact
diagonal formulas in Figure `\ref{fig:upper}`, and `< 10⁻³` proximity to the 3-decimal printed
values (`3.618`, `0.461`, `1.382`, `1.206`, `1.111`, `-0.553`). -/
theorem example_upper_copula_left :
    let a₁ : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let u : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
    let Q : StrictUnitPartition 3 :=
      StrictUnitPartition.three a₁ u (by norm_num [a₁]) (by norm_num [a₁, u]) (by norm_num [u])
    let s : ℝ := Real.sqrt 5
    let GA : Matrix (Fin 3) (Fin 3) ℝ :=
      !![(5 + s) / 2, 0, (5 - s) / 6;
         0, (5 - s) / 2, (5 + s) / 6;
         (5 - s) / 6, (5 + s) / 6, 10 / 9]
    ∃ (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        densityMatrix A Q Q = GA ∧
        A u u = 1 / 5 ∧ A a₁ a₁ = upperDiagBound (2 / 5 : ℝ) (1 / 5) (1 / 5) ∧
        (∀ x : unitInterval, (x : ℝ) ≤ 1 / 5 → A x x = (5 + s) / 2 * (x : ℝ) ^ 2) ∧
        (∀ x : unitInterval, 1 / 5 ≤ (x : ℝ) → (x : ℝ) ≤ 2 / 5 →
          A x x = (5 - s) / 2 * (x : ℝ) ^ 2 - (5 - s) / 5 * x + 1 / 5) ∧
        (∀ x : unitInterval, 2 / 5 ≤ (x : ℝ) →
          A x x = 10 / 9 * (x : ℝ) ^ 2 - 2 / 9 * x + 1 / 9) ∧
        (|GA 0 0 - 3.618| < 1 / 1000 ∧ |GA 0 2 - 0.461| < 1 / 1000 ∧
          |GA 1 1 - 1.382| < 1 / 1000 ∧ |GA 1 2 - 1.206| < 1 / 1000 ∧
          |GA 2 2 - 1.111| < 1 / 1000 ∧ |(-(5 - s) / 5) - (-0.553)| < 1 / 1000) := by
  intro a₁ u Q s GA
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_lt : s < 5 := by
    rw [show s = Real.sqrt 5 from rfl, Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_sub_pos : 0 < 5 - s := sub_pos.mpr hs_lt
  have hs5_add_pos : 0 < 5 + s := by linarith
  have hpts1 : Q.pts 1 = a₁ := by simp [Q]
  have hpts2 : Q.pts 2 = u := by simp [Q]
  have hlen0 : Q.pieceLen 0 = 1 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 1 : ℝ) - Q.pts 0 = 1 / 5
    rw [hpts1, Q.pts_zero_eq, Icc.coe_zero, sub_zero]
  have hlen1 : Q.pieceLen 1 = 1 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 2 : ℝ) - Q.pts 1 = 1 / 5
    rw [hpts1, hpts2]; norm_num [a₁, u]
  have hlen2 : Q.pieceLen 2 = 3 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts (Fin.last 3) : ℝ) - Q.pts 2 = 3 / 5
    rw [Q.pts_last_eq, hpts2, Icc.coe_one]; norm_num [u]
  have hGA_nn (i j : Fin 3) : 0 ≤ GA i j := by
    fin_cases i <;> fin_cases j
    · exact div_nonneg hs5_add_pos.le (by norm_num)
    · exact le_rfl
    · exact div_nonneg hs5_sub_pos.le (by norm_num)
    · exact le_rfl
    · exact div_nonneg hs5_sub_pos.le (by norm_num)
    · exact div_nonneg hs5_add_pos.le (by norm_num)
    · exact div_nonneg hs5_sub_pos.le (by norm_num)
    · exact div_nonneg hs5_add_pos.le (by norm_num)
    · norm_num [GA]
  have hGA_row : GA *ᵥ pieceVec Q = onesVec 3 := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply]
    simp only [pieceVec_apply, hlen0, hlen1, hlen2]
    fin_cases i <;> simp [GA] <;> ring
  have hGA_symm : GAᵀ = GA := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GA]
  have hGA_col : GAᵀ *ᵥ pieceVec Q = onesVec 3 := by
    rw [hGA_symm, hGA_row]
  obtain ⟨A, hA, hGA⟩ := (isDensityMatrix_iff Q Q GA).mpr ⟨hGA_nn, hGA_row, hGA_col⟩
  let va : ℝ := Real.sqrt ((5 + s) / 2)
  let vc : ℝ := Real.sqrt ((5 - s) / 2)
  let vb : ℝ := (5 - s) / (6 * va)
  let vd : ℝ := (5 + s) / (6 * vc)
  have hva_pos : 0 < va := Real.sqrt_pos.mpr (by linarith)
  have hvc_pos : 0 < vc := Real.sqrt_pos.mpr (by linarith)
  have hva_sq : va * va = (5 + s) / 2 := Real.mul_self_sqrt (by linarith)
  have hvc_sq : vc * vc = (5 - s) / 2 := Real.mul_self_sqrt (by linarith)
  let V : Matrix (Fin 3) (Fin 2) ℝ := !![va, 0; 0, vc; vb, vd]
  have hV_nn (i : Fin 3) (k : Fin 2) : 0 ≤ V i k := by
    fin_cases i <;> fin_cases k
    · exact hva_pos.le
    · exact le_rfl
    · exact le_rfl
    · exact hvc_pos.le
    · exact div_nonneg hs5_sub_pos.le (mul_nonneg (by norm_num) hva_pos.le)
    · exact div_nonneg hs5_add_pos.le (mul_nonneg (by norm_num) hvc_pos.le)
  have hGA_eq : GA = V * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hva_ne : va ≠ 0 := hva_pos.ne'
    have hvc_ne : vc ≠ 0 := hvc_pos.ne'
    fin_cases i <;> fin_cases j
    · change (5 + s) / 2 = va * va + 0 * 0; rw [mul_zero, add_zero, hva_sq]
    · change (0 : ℝ) = va * 0 + 0 * vc; ring
    · change (5 - s) / 6 = va * vb + 0 * vd
      dsimp only [vb]; field_simp [hva_ne]; ring
    · change (0 : ℝ) = 0 * va + vc * 0; ring
    · change (5 - s) / 2 = 0 * 0 + vc * vc; rw [mul_zero, zero_add, hvc_sq]
    · change (5 + s) / 6 = 0 * vb + vc * vd
      dsimp only [vd]; field_simp [hvc_ne]; ring
    · change (5 - s) / 6 = vb * va + vd * 0
      dsimp only [vb]; field_simp [hva_ne]; ring
    · change (5 + s) / 6 = vb * 0 + vd * vc
      dsimp only [vd]; field_simp [hvc_ne]; ring
    · change (10 / 9 : ℝ) = vb * vb + vd * vd
      dsimp only [vb, vd]
      symm
      calc ((5 - s) / (6 * va)) * ((5 - s) / (6 * va)) +
            ((5 + s) / (6 * vc)) * ((5 + s) / (6 * vc))
          = ((5 - s) ^ 2 * (vc * vc) + (5 + s) ^ 2 * (va * va)) /
              (36 * (va * va * (vc * vc))) := by field_simp [hva_ne, hvc_ne]; ring
        _ = ((5 - s) ^ 2 * ((5 - s) / 2) + (5 + s) ^ 2 * ((5 + s) / 2)) /
              (36 * (((5 + s) / 2) * ((5 - s) / 2))) := by rw [hva_sq, hvc_sq]
        _ = (125 + 15 * s ^ 2) / (9 * (25 - s ^ 2)) := by ring
        _ = 10 / 9 := by rw [hs_sq]; norm_num
  have hcp : (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
    rw [hGA, Matrix.isCompletelyPositiveMatrix_iff]
    exact ⟨2, V, hV_nn, hGA_eq⟩
  obtain ⟨m, P, A₁, hA₁, hA_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hcp
  have hdiag1 (x : unitInterval) (hx : (x : ℝ) ≤ 1 / 5) :
      A x x = (5 + s) / 2 * (x : ℝ) ^ 2 := by
    have hx_le1 : x ≤ Q.pts 1 := by rw [hpts1]; exact hx
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 x : ℝ) = (x : ℝ) := by
      have h0 : Q.pts (0 : Fin 3).castSucc ≤ x := by
        change Q.pts 0 ≤ x; rw [Q.pts_zero_eq]; exact unitInterval.nonneg'
      rw [Q.coe_cellCov_of_mem_Icc 0 h0 hx_le1, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 0)]
      change (x : ℝ) - Q.pts 0 = x; rw [Q.pts_zero_eq, Icc.coe_zero, sub_zero]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 x : ℝ) = 0 := by
      rw [Q.cellCov_of_le 1 hx_le1, Icc.coe_zero, mul_zero]
    have hc2 : Q.pieceLen 2 * (Q.cellCov 2 x : ℝ) = 0 := by
      rw [Q.cellCov_of_le 2 (hx_le1.trans (Q.mono (by decide : (1 : Fin 4) ≤ 2))),
        Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hA x, hGA]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [GA]; ring
  have hdiag2 (x : unitInterval) (hx1 : 1 / 5 ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 2 / 5) :
      A x x = (5 - s) / 2 * (x : ℝ) ^ 2 - (5 - s) / 5 * x + 1 / 5 := by
    have hx_ge1 : Q.pts 1 ≤ x := by rw [hpts1]; exact hx1
    have hx_le2 : x ≤ Q.pts 2 := by rw [hpts2]; exact hx2
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 x : ℝ) = 1 / 5 := by
      rw [Q.cellCov_of_ge 0 hx_ge1, Icc.coe_one, mul_one, hlen0]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 x : ℝ) = (x : ℝ) - 1 / 5 := by
      rw [Q.coe_cellCov_of_mem_Icc 1 hx_ge1 hx_le2, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 1)]
      change (x : ℝ) - Q.pts 1 = x - 1 / 5; rw [hpts1]
    have hc2 : Q.pieceLen 2 * (Q.cellCov 2 x : ℝ) = 0 := by
      rw [Q.cellCov_of_le 2 hx_le2, Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hA x, hGA]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [GA]; ring
  have hdiag3 (x : unitInterval) (hx : 2 / 5 ≤ (x : ℝ)) :
      A x x = 10 / 9 * (x : ℝ) ^ 2 - 2 / 9 * x + 1 / 9 := by
    have hx_ge2 : Q.pts 2 ≤ x := by rw [hpts2]; exact hx
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 x : ℝ) = 1 / 5 := by
      rw [Q.cellCov_of_ge 0 ((Q.mono (by decide : (1 : Fin 4) ≤ 2)).trans hx_ge2),
        Icc.coe_one, mul_one, hlen0]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 x : ℝ) = 1 / 5 := by
      rw [Q.cellCov_of_ge 1 hx_ge2, Icc.coe_one, mul_one, hlen1]
    have hc2 : Q.pieceLen 2 * (Q.cellCov 2 x : ℝ) = (x : ℝ) - 2 / 5 := by
      have h3 : x ≤ Q.pts (2 : Fin 3).succ := by
        change x ≤ Q.pts (Fin.last 3); rw [Q.pts_last_eq]; exact unitInterval.le_one'
      rw [Q.coe_cellCov_of_mem_Icc 2 hx_ge2 h3, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 2)]
      change (x : ℝ) - Q.pts 2 = x - 2 / 5; rw [hpts2]
    rw [checkerboard_diag_eq_sum_density hA x, hGA]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [GA]; ring
  have hAuu : A u u = 1 / 5 := by
    rw [hdiag3 u (by norm_num [u])]
    norm_num [u]
  have hAa₁ : A a₁ a₁ = upperDiagBound (2 / 5 : ℝ) (1 / 5) (1 / 5) := by
    have hex := (example_upper_bound a₁).2.2.1
    change upperDiagBound (2 / 5 : ℝ) (1 / 5) (1 / 5) = _ at hex
    rw [hex, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num [a₁], by norm_num [a₁]⟩ h,
      hdiag1 a₁ (by norm_num [a₁])]
    have hrad : -100 * (1 / 5 : ℝ) ^ 2 + 40 * (1 / 5) + 1 = 5 := by norm_num
    change (5 + s) / 2 * (1 / 5 : ℝ) ^ 2 = 2 / 5 * (1 / 5) + 1 / 50 + 1 / 50 * Real.sqrt _
    rw [hrad]; change (5 + s) / 2 * (1 / 5 : ℝ) ^ 2 = 2 / 5 * (1 / 5) + 1 / 50 + 1 / 50 * s
    ring
  have hs_lo : (2.236 : ℝ) < s := by
    change (2.236 : ℝ) < Real.sqrt 5
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : s < (2.237 : ℝ) := by
    change Real.sqrt 5 < (2.237 : ℝ)
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have happrox :
      |GA 0 0 - 3.618| < 1 / 1000 ∧ |GA 0 2 - 0.461| < 1 / 1000 ∧
        |GA 1 1 - 1.382| < 1 / 1000 ∧ |GA 1 2 - 1.206| < 1 / 1000 ∧
        |GA 2 2 - 1.111| < 1 / 1000 ∧ |(-(5 - s) / 5) - (-0.553)| < 1 / 1000 := by
    change |(5 + s) / 2 - 3.618| < 1 / 1000 ∧ |(5 - s) / 6 - 0.461| < 1 / 1000 ∧
      |(5 - s) / 2 - 1.382| < 1 / 1000 ∧ |(5 + s) / 6 - 1.206| < 1 / 1000 ∧
      |(10 / 9 : ℝ) - 1.111| < 1 / 1000 ∧ |(-(5 - s) / 5) - (-0.553)| < 1 / 1000
    refine ⟨abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
      by norm_num,
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨m, P, A, A₁, hA, hA₁, hA_psi, hGA, hAuu, hAa₁, hdiag1, hdiag2, hdiag3, happrox⟩

/-- **Example `\ref{ex:upper}` and Figure `\ref{fig:upper}` (copula `B` attaining the bound at
`a₂ = 3 / 5`)**: checkerboard copula `B = Ψ(B₁)` on `Q' × Q'` with splitting points
`{0, 2 / 5, 3 / 5, 1}` and density matrix `!![5/4, 3/2, 1/2; 3/2, 2, 0; 1/2, 0, 2]`, verifying
`B(2/5, 2/5) = 1/5`, `B(3/5, 3/5) = upperDiagBound (2/5) (1/5) (3/5)`, and the exact diagonal
formulas in Figure `\ref{fig:upper}`. -/
theorem example_upper_copula_right :
    let u : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
    let a₂ : unitInterval := ⟨3 / 5, by norm_num, by norm_num⟩
    let Q' : StrictUnitPartition 3 :=
      StrictUnitPartition.three u a₂ (by norm_num [u]) (by norm_num [u, a₂]) (by norm_num [a₂])
    let GB : Matrix (Fin 3) (Fin 3) ℝ :=
      !![(5 / 4 : ℝ), 3 / 2, 1 / 2; 3 / 2, 2, 0; 1 / 2, 0, 2]
    ∃ (m : ℕ) (P : StrictUnitPartition m) (B B₁ : Copula),
      IsCheckerboardOn B Q' Q' ∧ IsCheckerboardOn B₁ P Q' ∧ B = B₁.psi ∧
        densityMatrix B Q' Q' = GB ∧
        B u u = 1 / 5 ∧ B a₂ a₂ = upperDiagBound (2 / 5 : ℝ) (1 / 5) (3 / 5) ∧
        (∀ x : unitInterval, (x : ℝ) ≤ 2 / 5 → B x x = 5 / 4 * (x : ℝ) ^ 2) ∧
        (∀ x : unitInterval, 2 / 5 ≤ (x : ℝ) → (x : ℝ) ≤ 3 / 5 →
          B x x = 2 * (x : ℝ) ^ 2 - 2 / 5 * x + 1 / 25) ∧
        (∀ x : unitInterval, 3 / 5 ≤ (x : ℝ) →
          B x x = 2 * (x : ℝ) ^ 2 - 2 * x + 1) := by
  intro u a₂ Q' GB
  have hpts1 : Q'.pts 1 = u := by simp [Q']
  have hpts2 : Q'.pts 2 = a₂ := by simp [Q']
  have hlen0 : Q'.pieceLen 0 = 2 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q'.pts 1 : ℝ) - Q'.pts 0 = 2 / 5
    rw [hpts1, Q'.pts_zero_eq, Icc.coe_zero, sub_zero]
  have hlen1 : Q'.pieceLen 1 = 1 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q'.pts 2 : ℝ) - Q'.pts 1 = 1 / 5
    rw [hpts1, hpts2]; norm_num [u, a₂]
  have hlen2 : Q'.pieceLen 2 = 2 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q'.pts (Fin.last 3) : ℝ) - Q'.pts 2 = 2 / 5
    rw [Q'.pts_last_eq, hpts2, Icc.coe_one]; norm_num [a₂]
  have hGB_nn (i j : Fin 3) : 0 ≤ GB i j := by
    fin_cases i <;> fin_cases j <;> norm_num [GB]
  have hGB_row : GB *ᵥ pieceVec Q' = onesVec 3 := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply]
    simp only [pieceVec_apply, hlen0, hlen1, hlen2]
    fin_cases i <;> norm_num [GB]
  have hGB_symm : GBᵀ = GB := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [GB]
  have hGB_col : GBᵀ *ᵥ pieceVec Q' = onesVec 3 := by
    rw [hGB_symm, hGB_row]
  obtain ⟨B, hB, hGB⟩ := (isDensityMatrix_iff Q' Q' GB).mpr ⟨hGB_nn, hGB_row, hGB_col⟩
  let s2 : ℝ := Real.sqrt 2
  have hs2 : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let V : Matrix (Fin 3) (Fin 2) ℝ :=
    !![3 / (2 * s2), 1 / (2 * s2); s2, 0; 0, s2]
  have hV_nn (i : Fin 3) (k : Fin 2) : 0 ≤ V i k := by
    fin_cases i <;> fin_cases k
    · exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    · exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    · exact Real.sqrt_nonneg _
    · exact le_rfl
    · exact le_rfl
    · exact Real.sqrt_nonneg _
  have hGB_eq : GB = V * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change (5 / 4 : ℝ) = (3 / (2 * s2)) * (3 / (2 * s2)) + (1 / (2 * s2)) * (1 / (2 * s2))
      field_simp [hs2_ne]
      rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]; norm_num
    · change (3 / 2 : ℝ) = (3 / (2 * s2)) * s2 + (1 / (2 * s2)) * 0
      field_simp [hs2_ne]; ring
    · change (1 / 2 : ℝ) = (3 / (2 * s2)) * 0 + (1 / (2 * s2)) * s2
      field_simp [hs2_ne]; ring
    · change (3 / 2 : ℝ) = s2 * (3 / (2 * s2)) + 0 * (1 / (2 * s2))
      field_simp [hs2_ne]; ring
    · change (2 : ℝ) = s2 * s2 + 0 * 0
      rw [mul_zero, add_zero, hs2]
    · change (0 : ℝ) = s2 * 0 + 0 * s2; ring
    · change (1 / 2 : ℝ) = 0 * (3 / (2 * s2)) + s2 * (1 / (2 * s2))
      field_simp [hs2_ne]; ring
    · change (0 : ℝ) = 0 * s2 + s2 * 0; ring
    · change (2 : ℝ) = 0 * 0 + s2 * s2
      rw [mul_zero, zero_add, hs2]
  have hcp : (densityMatrix B Q' Q').IsCompletelyPositiveMatrix := by
    rw [hGB, Matrix.isCompletelyPositiveMatrix_iff]
    exact ⟨2, V, hV_nn, hGB_eq⟩
  obtain ⟨m, P, B₁, hB₁, hB_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hB hcp
  have hdiag1 (x : unitInterval) (hx : (x : ℝ) ≤ 2 / 5) : B x x = 5 / 4 * (x : ℝ) ^ 2 := by
    have hx_le1 : x ≤ Q'.pts 1 := by rw [hpts1]; exact hx
    have hc0 : Q'.pieceLen 0 * (Q'.cellCov 0 x : ℝ) = (x : ℝ) := by
      have h0 : Q'.pts (0 : Fin 3).castSucc ≤ x := by
        change Q'.pts 0 ≤ x; rw [Q'.pts_zero_eq]; exact unitInterval.nonneg'
      rw [Q'.coe_cellCov_of_mem_Icc 0 h0 hx_le1, mul_div_cancel₀ _ (Q'.pieceLen_ne_zero 0)]
      change (x : ℝ) - Q'.pts 0 = x; rw [Q'.pts_zero_eq, Icc.coe_zero, sub_zero]
    have hc1 : Q'.pieceLen 1 * (Q'.cellCov 1 x : ℝ) = 0 := by
      rw [Q'.cellCov_of_le 1 hx_le1, Icc.coe_zero, mul_zero]
    have hc2 : Q'.pieceLen 2 * (Q'.cellCov 2 x : ℝ) = 0 := by
      rw [Q'.cellCov_of_le 2 (hx_le1.trans (Q'.mono (by decide : (1 : Fin 4) ≤ 2))),
        Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hB x, hGB]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [GB]; ring
  have hdiag2 (x : unitInterval) (hx1 : 2 / 5 ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 3 / 5) :
      B x x = 2 * (x : ℝ) ^ 2 - 2 / 5 * x + 1 / 25 := by
    have hx_ge1 : Q'.pts 1 ≤ x := by rw [hpts1]; exact hx1
    have hx_le2 : x ≤ Q'.pts 2 := by rw [hpts2]; exact hx2
    have hc0 : Q'.pieceLen 0 * (Q'.cellCov 0 x : ℝ) = 2 / 5 := by
      rw [Q'.cellCov_of_ge 0 hx_ge1, Icc.coe_one, mul_one, hlen0]
    have hc1 : Q'.pieceLen 1 * (Q'.cellCov 1 x : ℝ) = (x : ℝ) - 2 / 5 := by
      rw [Q'.coe_cellCov_of_mem_Icc 1 hx_ge1 hx_le2, mul_div_cancel₀ _ (Q'.pieceLen_ne_zero 1)]
      change (x : ℝ) - Q'.pts 1 = x - 2 / 5; rw [hpts1]
    have hc2 : Q'.pieceLen 2 * (Q'.cellCov 2 x : ℝ) = 0 := by
      rw [Q'.cellCov_of_le 2 hx_le2, Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hB x, hGB]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [GB]; ring
  have hdiag3 (x : unitInterval) (hx : 3 / 5 ≤ (x : ℝ)) :
      B x x = 2 * (x : ℝ) ^ 2 - 2 * x + 1 := by
    have hx_ge2 : Q'.pts 2 ≤ x := by rw [hpts2]; exact hx
    have hc0 : Q'.pieceLen 0 * (Q'.cellCov 0 x : ℝ) = 2 / 5 := by
      rw [Q'.cellCov_of_ge 0 ((Q'.mono (by decide : (1 : Fin 4) ≤ 2)).trans hx_ge2),
        Icc.coe_one, mul_one, hlen0]
    have hc1 : Q'.pieceLen 1 * (Q'.cellCov 1 x : ℝ) = 1 / 5 := by
      rw [Q'.cellCov_of_ge 1 hx_ge2, Icc.coe_one, mul_one, hlen1]
    have hc2 : Q'.pieceLen 2 * (Q'.cellCov 2 x : ℝ) = (x : ℝ) - 3 / 5 := by
      have h3 : x ≤ Q'.pts (2 : Fin 3).succ := by
        change x ≤ Q'.pts (Fin.last 3); rw [Q'.pts_last_eq]; exact unitInterval.le_one'
      rw [Q'.coe_cellCov_of_mem_Icc 2 hx_ge2 h3, mul_div_cancel₀ _ (Q'.pieceLen_ne_zero 2)]
      change (x : ℝ) - Q'.pts 2 = x - 3 / 5; rw [hpts2]
    rw [checkerboard_diag_eq_sum_density hB x, hGB]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [GB]; ring
  have hBuu : B u u = 1 / 5 := by
    rw [hdiag1 u (by norm_num [u])]; norm_num [u]
  have hBa₂ : B a₂ a₂ = upperDiagBound (2 / 5 : ℝ) (1 / 5) (3 / 5) := by
    have hex := (example_upper_bound a₂).2.2.1
    change upperDiagBound (2 / 5 : ℝ) (1 / 5) (3 / 5) = _ at hex
    rw [hex, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num [a₂]),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num [a₂], by norm_num [a₂]⟩ h,
      hdiag3 a₂ (by norm_num [a₂])]
    have hrad : -100 * (3 / 5 : ℝ) ^ 2 + 140 * (3 / 5) - 39 = 3 ^ 2 := by norm_num
    change 2 * (3 / 5 : ℝ) ^ 2 - 2 * (3 / 5) + 1 =
      7 / 5 * (3 / 5) - 19 / 50 + 1 / 50 * Real.sqrt _
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨m, P, B, B₁, hB, hB₁, hB_psi, hGB, hBuu, hBa₂, hdiag1, hdiag2, hdiag3⟩

end ExampleUpper

end Papers.arxiv_2610_13846
