module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, Yuji Nakatsukasa, "Accelerating
   preconditioned Jacobi methods via perturbation-inspired pivoting", arXiv:2607.23187,
   https://arxiv.org/abs/2607.23187. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23187.PivotingStrategy

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Convergence Theorem for Perturbation-Inspired Jacobi Pivoting

Formalization of Subsection 3.1 (Convergence analysis) of Nian Shao and Yuji Nakatsukasa,
*Accelerating preconditioned Jacobi methods via perturbation-inspired pivoting*
(`arXiv:2607.23187`), inside `namespace Papers.arxiv_2607_23187`.

## Main declarations

- **Algebraic & Frobenius bounds**: `Matrix.liLiPivotWeight_abs_sq_le_gap_add`,
  `Matrix.two_mul_sum_lt_sub_le_of_antitone`,
  `Matrix.offDiagFrobSq_le_of_liLiPivotWeight_le`,
  `Matrix.offDiagFrobSq_eq_frobenius_norm_sq_sub_diagonal`,
  `Matrix.abs_eigenvalues₀_sub_diag_sq_le_offDiagFrobSq`.
- **Main convergence theorem (`\label{thm:conv}`)**:
  `Matrix.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le`,
  `Matrix.IsHermitian.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le`.
- **Unordered diagonal, tolerance, and Algorithm 1 convergence**:
  `Matrix.eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le`,
  `Matrix.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le_tol`,
  `Matrix.eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le_tol`,
  `Matrix.exists_jacobiEvpIter_liLiPivot_converges`,
  `Matrix.exists_jacobiEvpIter_liLiPivot_converges_tol`.
- **Non-convergence of off-diagonal entries witness**:
  `Matrix.exists_small_liLiPivotWeight_large_offDiag`,
  `Matrix.small_liLiPivotWeight_large_offDiag_witness`.
- **Erratum counterexample & repaired intermediate step**:
  `Matrix.erratum_proof_step_counterexample`,
  `Matrix.repaired_liLiPivotWeight_le_iff_cases`.

## Source correspondence

- `main.tex`, Subsection 3.1 (lines 266–363):
  - Off-diagonal Frobenius and spread bounds (lines 291–320):
    `Matrix.liLiPivotWeight_abs_sq_le_gap_add`, `Matrix.two_mul_sum_lt_sub_le_of_antitone`,
    `Matrix.offDiagFrobSq_le_of_liLiPivotWeight_le`,
    `Matrix.offDiagFrobSq_eq_frobenius_norm_sq_sub_diagonal`,
    `Matrix.abs_eigenvalues₀_sub_diag_sq_le_offDiagFrobSq`.
  - Theorem `\label{thm:conv}` (lines 274–283) and proof (lines 287–362):
    `Matrix.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le`,
    `Matrix.IsHermitian.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le`.
  - Unordered diagonal remark (line 285):
    `Matrix.eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le`.
  - Prescribed tolerance stopping (lines 269–271) and Algorithm `\label{algo:EVP}`:
    `Matrix.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le_tol`,
    `Matrix.eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le_tol`,
    `Matrix.exists_jacobiEvpIter_liLiPivot_converges`,
    `Matrix.exists_jacobiEvpIter_liLiPivot_converges_tol`.
  - Large off-diagonal entry with small `L_{ij}` (line 268):
    `Matrix.exists_small_liLiPivotWeight_large_offDiag`,
    `Matrix.small_liLiPivotWeight_large_offDiag_witness`.

-/

@[expose] public section

namespace Papers.arxiv_2607_23187

open Matrix

/-! ### 1. Algebraic and Frobenius Bounds for Diagonal-Spread Estimates -/

section FrobeniusBounds

private lemma abs_diag_sub_le_spread {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : Antitone fun i : Fin n ↦ A i i) (i j : Fin n) :
    |A i i - A j j| ≤
      A ⟨0, i.pos⟩ ⟨0, i.pos⟩ -
        A ⟨n - 1, Nat.sub_lt i.pos zero_lt_one⟩ ⟨n - 1, Nat.sub_lt i.pos zero_lt_one⟩ := by
  have hi0 : (⟨0, i.pos⟩ : Fin n) ≤ i := by rw [Fin.le_def]; exact Nat.zero_le _
  have hj0 : (⟨0, i.pos⟩ : Fin n) ≤ j := by rw [Fin.le_def]; exact Nat.zero_le _
  have hil : i ≤ ⟨n - 1, Nat.sub_lt i.pos zero_lt_one⟩ := by
    rw [Fin.le_def]; exact Nat.le_pred_of_lt i.isLt
  have hjl : j ≤ ⟨n - 1, Nat.sub_lt i.pos zero_lt_one⟩ := by
    rw [Fin.le_def]; exact Nat.le_pred_of_lt j.isLt
  have h1 := hdiag hi0; have h2 := hdiag hil
  have h3 := hdiag hj0; have h4 := hdiag hjl
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- From `liLiPivotWeight A i j ≤ ε` and antitone diagonal entries of `A`, the squared entry
`|A i j| ^ 2` is bounded by `ε * (g + ε)`, where `g = A 0 0 - A (n - 1) (n - 1)`. -/
theorem liLiPivotWeight_abs_sq_le_gap_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : Antitone fun i : Fin n ↦ A i i) {i j : Fin n} {ε : ℝ}
    (hε : liLiPivotWeight A i j ≤ ε) :
    |A i j| ^ 2 ≤
      ε * ((A ⟨0, i.pos⟩ ⟨0, i.pos⟩ -
          A ⟨n - 1, Nat.sub_lt i.pos zero_lt_one⟩ ⟨n - 1, Nat.sub_lt i.pos zero_lt_one⟩) + ε) := by
  have hε_nn : 0 ≤ ε := (liLiPivotWeight_nonneg A i j).trans hε
  have hsq := abs_sq_le_of_liLiPivotWeight_le hε
  have hgap := abs_diag_sub_le_spread hdiag i j
  nlinarith

/-- For any antitone sequence `a : Fin n → ℝ`,
`2 * ∑ i < j, (a i - a j) ≤ n ^ 2 / 2 * (a 0 - a (n - 1))`. -/
theorem two_mul_sum_lt_sub_le_of_antitone :
    ∀ {n : ℕ} {a : Fin n → ℝ}, Antitone a →
      2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then a i - a j else 0) ≤
        (n : ℝ) ^ 2 / 2 *
          (if h : 0 < n then a ⟨0, h⟩ - a ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0)
  | 0, _, _ => by simp
  | 1, a, _ => by
    have h0 : ∀ i j : Fin 1, (if i < j then a i - a j else 0) = 0 := fun i j ↦ by
      split_ifs with hij
      · exact absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _)
      · rfl
    simp_rw [h0]
    simp
  | n + 2, a, ha => by
    let b : Fin n → ℝ := fun k ↦ a k.castSucc.succ
    have hb : Antitone b := fun k₁ k₂ hk ↦ ha (by
      rw [Fin.le_def] at hk ⊢; dsimp; omega)
    have ih := two_mul_sum_lt_sub_le_of_antitone (n := n) hb
    let last : Fin (n + 2) := Fin.last (n + 1)
    have hsplit (f : Fin (n + 2) → ℝ) :
        ∑ i : Fin (n + 2), f i =
          f 0 + (∑ k : Fin n, f k.castSucc.succ) + f last := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hlast : (Fin.last n).succ = last := Fin.ext (by simp [last])
      rw [hlast]; ring
    have hi0 : ∑ j : Fin (n + 2), (if (0 : Fin (n + 2)) < j then a 0 - a j else 0) =
        (∑ k : Fin n, (a 0 - b k)) + (a 0 - a last) := by
      rw [hsplit]
      have h00 : (if (0 : Fin (n + 2)) < 0 then a 0 - a 0 else 0) = 0 := by
        split_ifs with h
        · exact absurd h (lt_irrefl _)
        · rfl
      have h0k (k : Fin n) :
          (if (0 : Fin (n + 2)) < k.castSucc.succ then a 0 - a k.castSucc.succ else 0) =
            a 0 - b k := by
        split_ifs with h
        · rfl
        · exfalso; rw [Fin.lt_def] at h; dsimp at h; omega
      have h0l : (if (0 : Fin (n + 2)) < last then a 0 - a last else 0) = a 0 - a last := by
        split_ifs with h
        · rfl
        · exfalso; rw [Fin.lt_def] at h; dsimp [last] at h; omega
      simp_rw [h00, h0k, h0l, zero_add]
    have hil : ∑ j : Fin (n + 2), (if last < j then a last - a j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h
        · exact absurd h (not_lt.mpr (Fin.le_last j))
        · rfl
    have hik (k₁ : Fin n) :
        ∑ j : Fin (n + 2), (if k₁.castSucc.succ < j then a k₁.castSucc.succ - a j else 0) =
          (∑ k₂ : Fin n, if k₁ < k₂ then b k₁ - b k₂ else 0) + (b k₁ - a last) := by
      rw [hsplit]
      have hk0 : (if k₁.castSucc.succ < 0 then a k₁.castSucc.succ - a 0 else 0) = 0 := by
        split_ifs with h
        · rw [Fin.lt_def] at h; dsimp at h; omega
        · rfl
      have hkk (k₂ : Fin n) :
          (if k₁.castSucc.succ < k₂.castSucc.succ then
              a k₁.castSucc.succ - a k₂.castSucc.succ else 0) =
            if k₁ < k₂ then b k₁ - b k₂ else 0 := by
        have hlt : k₁.castSucc.succ < k₂.castSucc.succ ↔ k₁ < k₂ := by
          rw [Fin.lt_def, Fin.lt_def]; dsimp; omega
        simp only [hlt, b]
      have hkl :
          (if k₁.castSucc.succ < last then a k₁.castSucc.succ - a last else 0) =
            b k₁ - a last := by
        split_ifs with h
        · rfl
        · exfalso; rw [Fin.lt_def] at h; dsimp [last] at h; omega
      simp_rw [hk0, hkk, hkl, zero_add]
    have hsum : ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (if i < j then a i - a j else 0) =
        ((n : ℝ) + 1) * (a 0 - a last) +
          ∑ k₁ : Fin n, ∑ k₂ : Fin n, (if k₁ < k₂ then b k₁ - b k₂ else 0) := by
      rw [hsplit, hi0, hil, add_zero]
      simp_rw [hik, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hpos : 0 < n + 2 := Nat.succ_pos _
    have h0eq : (⟨0, hpos⟩ : Fin (n + 2)) = 0 := rfl
    have hleq : (⟨n + 2 - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (n + 2)) = last := by
      ext; simp [last]
    have hdite_lhs :
        (if h : 0 < n + 2 then a ⟨0, h⟩ - a ⟨n + 2 - 1, Nat.sub_lt h zero_lt_one⟩ else 0) =
          a 0 - a last := by
      split_ifs; rw [h0eq, hleq]
    rw [hdite_lhs, hsum]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add]
      linarith
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hdite_ih :
          (if h : 0 < n then b ⟨0, h⟩ - b ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0) =
            b ⟨0, hn_pos⟩ - b ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ := by
        split_ifs; rfl
      rw [hdite_ih] at ih
      have hb0 : b ⟨0, hn_pos⟩ ≤ a 0 := ha (by rw [Fin.le_def]; dsimp; omega)
      have hbl : a last ≤ b ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ :=
        ha (by rw [Fin.le_def]; dsimp [last]; omega)
      have hspread : b ⟨0, hn_pos⟩ - b ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ ≤ a 0 - a last := by
        linarith
      have hcoef : 0 ≤ (n : ℝ) ^ 2 / 2 := by positivity
      calc
        2 * (((n : ℝ) + 1) * (a 0 - a last) +
            ∑ k₁ : Fin n, ∑ k₂ : Fin n, (if k₁ < k₂ then b k₁ - b k₂ else 0))
            = 2 * ((n : ℝ) + 1) * (a 0 - a last) +
              2 * ∑ k₁ : Fin n, ∑ k₂ : Fin n, (if k₁ < k₂ then b k₁ - b k₂ else 0) := by ring
        _ ≤ 2 * ((n : ℝ) + 1) * (a 0 - a last) +
              (n : ℝ) ^ 2 / 2 * (b ⟨0, hn_pos⟩ - b ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩) := by
            linarith
        _ ≤ 2 * ((n : ℝ) + 1) * (a 0 - a last) + (n : ℝ) ^ 2 / 2 * (a 0 - a last) := by
            gcongr
        _ = ((n + 2 : ℕ) : ℝ) ^ 2 / 2 * (a 0 - a last) := by push_cast; ring

/-- Off-diagonal Frobenius energy bound under uniform pivot-weight control
`liLiPivotWeight A i j ≤ ε` and antitone diagonal entries. -/
theorem offDiagFrobSq_le_of_liLiPivotWeight_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : Antitone fun i : Fin n ↦ A i i) {ε : ℝ}
    (hε : ∀ i j : Fin n, i ≠ j → liLiPivotWeight A i j ≤ ε) :
    let g : ℝ := if h : 0 < n then
      A ⟨0, h⟩ ⟨0, h⟩ - A ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ ⟨n - 1, Nat.sub_lt h zero_lt_one⟩
    else 0
    offDiagFrobSq A ≤ (n : ℝ) ^ 2 / 2 * ε * g + (n : ℝ) * ((n : ℝ) - 1) * ε ^ 2 := by
  intro g
  rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hn2
  · have hn : n = 0 := by omega
    subst hn
    rw [offDiagFrobSq_def]; simp [g]
  · subst hn1
    have h0 : offDiagFrobSq A = 0 := by
      rw [offDiagFrobSq_eq_zero_iff]
      intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    rw [h0]
    dsimp [g]
    simp
  · have hε_nn : 0 ≤ ε := by
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      exact (liLiPivotWeight_nonneg A ⟨0, by omega⟩ ⟨1, by omega⟩).trans (hε _ _ hne)
    have hentry : offDiagFrobSq A ≤
        ε * (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then |A i i - A j j| else 0)) +
          (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0)) * ε ^ 2 := by
      rw [offDiagFrobSq_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hij
      · rw [one_mul, ← sq_abs (A i j)]
        exact abs_sq_le_of_liLiPivotWeight_le (hε i j hij)
      · simp
    have hcard : (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0)) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      have hcnt : (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0)) =
          ((offDiagPairs n).card : ℝ) := by
        rw [offDiagPairs_def, Finset.card_filter, Fintype.sum_prod_type]
        push_cast; rfl
      rw [hcnt, card_offDiagPairs, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hsymm : (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then |A i i - A j j| else 0)) =
        2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then A i i - A j j else 0) := by
      have hterm (i j : Fin n) :
          (if i ≠ j then |A i i - A j j| else 0) =
            (if i < j then A i i - A j j else 0) + (if j < i then A j j - A i i else 0) := by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij.ne, hij, hij.not_gt, ne_eq, not_false_eq_true, ↓reduceIte, add_zero]
          exact abs_of_nonneg (sub_nonneg.mpr (hdiag hij.le))
        · simp
        · simp only [hji.ne', hji.not_gt, hji, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr (hdiag hji.le))
      simp_rw [hterm, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, (if j < i then A j j - A i i else 0)) =
          ∑ i : Fin n, ∑ j : Fin n, (if i < j then A i i - A j j else 0) := by
        rw [Finset.sum_comm]
      linarith
    have hsum_le := two_mul_sum_lt_sub_le_of_antitone hdiag
    change 2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then A i i - A j j else 0) ≤
      (n : ℝ) ^ 2 / 2 * g at hsum_le
    rw [hsymm, hcard] at hentry
    nlinarith

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `offDiagFrobSq A` equals
`‖A - diagonal (fun i ↦ A i i)‖ ^ 2`. -/
theorem offDiagFrobSq_eq_frobenius_norm_sq_sub_diagonal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    offDiagFrobSq A = ‖A - diagonal (fun i ↦ A i i)‖ ^ 2 := by
  let D := A - diagonal (fun i ↦ A i i)
  have hdiag : ∀ i : Fin n, D i i = 0 := fun i ↦ by simp [D]
  have hoff : offDiagFrobSq D = offDiagFrobSq A := by
    rw [offDiagFrobSq_def, offDiagFrobSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · simp [D, diagonal_apply_ne _ hij]
    · rfl
  have hsq := offDiagFrobSq_eq_frob_norm_sq_sub_diag D
  simp only [hdiag, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, sub_zero] at hsq
  exact hoff.symm.trans hsq

/-- Connecting Weyl's perturbation inequality with the off-diagonal Frobenius norm: when `A` is
symmetric with antitone diagonal entries, `|λ_k(A) - A k k| ^ 2 ≤ offDiagFrobSq A`. -/
theorem abs_eigenvalues₀_sub_diag_sq_le_offDiagFrobSq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hdiag : Antitone fun i : Fin n ↦ A i i) (k : Fin n) :
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) - A k k| ^ 2 ≤ offDiagFrobSq A := by
  let D := diagonal (fun i : Fin n ↦ A i i)
  let hD := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun i : Fin n ↦ A i i)
  let k' := Fin.cast (Fintype.card_fin n).symm k
  have hkD : hD.eigenvalues₀ k' = A k k := by
    rw [IsHermitian.eigenvalues₀_diagonal_of_antitone hdiag]
    exact congrArg (fun i ↦ A i i) (Fin.ext rfl)
  have hweyl : |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀ k' - A k k| ≤
      (A - D).spectralNorm := by
    rw [← hkD, spectralNorm_eq_l2OpNorm]
    exact (isHermitian_iff_isSymm.mpr hA).abs_eigenvalues₀_sub_le_norm hD k'
  have hfrob : |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀ k' - A k k| ≤
      @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (A - D) :=
    hweyl.trans (spectralNorm_le_frobenius_norm (A - D))
  have hsq : |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀ k' - A k k| ^ 2 ≤
      (@Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (A - D)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hfrob 2
  exact hsq.trans_eq (offDiagFrobSq_eq_frobenius_norm_sq_sub_diagonal A).symm

end FrobeniusBounds

/-! ### 2. Main Convergence Theorem (`\label{thm:conv}`) -/

section MainTheorem

private lemma submatrix_castSucc_isSymm {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsSymm) : (A.submatrix Fin.castSucc Fin.castSucc).IsSymm := by
  ext i j
  exact hA.apply i.castSucc j.castSucc

private lemma eigenvalues₀_sub_diag_border_step {m : ℕ}
    (ih : ∀ {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm),
      (Antitone fun i : Fin m ↦ B i i) →
      ∀ {ε : ℝ}, (∀ i j : Fin m, i ≠ j → liLiPivotWeight B i j ≤ ε) →
      ∀ k : Fin m,
        |(isHermitian_iff_isSymm.mpr hB).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm k) - B k k| ≤
          2 * (m : ℝ) * ((m : ℝ) - 1) * ε)
    (hm : 2 ≤ m) {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsSymm)
    (hdiag : Antitone fun i : Fin (m + 1) ↦ A i i) {ε : ℝ} (hε_nn : 0 ≤ ε)
    (hε : ∀ i j : Fin (m + 1), i ≠ j → liLiPivotWeight A i j ≤ ε) (k : Fin (m + 1))
    (hgt : 8 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 2) * ε <
      A 0 0 - A (Fin.last m) (Fin.last m))
    (hside : A 0 0 - A k k ≤ A k k - A (Fin.last m) (Fin.last m)) :
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin (m + 1)).symm k) - A k k| ≤
      2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * ε := by
  let g : ℝ := A 0 0 - A (Fin.last m) (Fin.last m)
  have hg_pos : 0 < g := by
    have hm2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    have hnonneg : 0 ≤ 8 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 2) * ε :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm2)) hε_nn
    exact hnonneg.trans_lt hgt
  have hk_lt : k.1 < m := by
    by_contra! hge
    have hkl : k = Fin.last m := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
    rw [hkl, sub_self] at hside
    linarith
  let k₀ : Fin m := ⟨k.1, hk_lt⟩
  have hk₀_cast : k₀.castSucc = k := Fin.ext rfl
  have hhalf : g / 2 ≤ A k k - A (Fin.last m) (Fin.last m) := by dsimp [g]; linarith
  let A_hat : Matrix (Fin m) (Fin m) ℝ := A.submatrix Fin.castSucc Fin.castSucc
  have hA_hat_symm : A_hat.IsSymm := submatrix_castSucc_isSymm hA
  have hA_hat_diag : Antitone fun i : Fin m ↦ A_hat i i := fun i j hij ↦
    hdiag (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hA_hat_ε : ∀ i j : Fin m, i ≠ j → liLiPivotWeight A_hat i j ≤ ε := fun i j hij ↦
    hε i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective m h))
  have h_ih := ih hA_hat_symm hA_hat_diag hA_hat_ε k₀
  have hA_hat_kk : A_hat k₀ k₀ = A k k := by simp [A_hat, hk₀_cast]
  rw [hA_hat_kk] at h_ih
  let d : ℝ := A (Fin.last m) (Fin.last m)
  let eVec : Fin m → ℝ := fun j ↦ A (Fin.last m) j.castSucc
  let E : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ eVec j
  let T₂ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ d
  let hA_hat := isHermitian_iff_isSymm.mpr hA_hat_symm
  let hT₂ := isHermitian_diagonal_ofReal (𝕜 := ℝ) (fun _ : Fin 1 ↦ d)
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have hA_eq : A = (fromBlocks A_hat Eᴴ E T₂).reindex e e := by
    ext r c
    rcases Fin.lt_or_eq_of_le (Fin.le_last r) with hr | rfl <;>
      rcases Fin.lt_or_eq_of_le (Fin.le_last c) with hc | rfl
    · let r₀ : Fin m := ⟨r.1, hr⟩
      let c₀ : Fin m := ⟨c.1, hc⟩
      have her : e.symm r = Sum.inl r₀ := (Equiv.symm_apply_eq e).mpr (Fin.ext rfl)
      have hec : e.symm c = Sum.inl c₀ := (Equiv.symm_apply_eq e).mpr (Fin.ext rfl)
      simp [A_hat, her, hec, r₀, c₀]
    · let r₀ : Fin m := ⟨r.1, hr⟩
      have her : e.symm r = Sum.inl r₀ := (Equiv.symm_apply_eq e).mpr (Fin.ext rfl)
      have hec : e.symm (Fin.last m) = Sum.inr 0 :=
        (Equiv.symm_apply_eq e).mpr (Fin.ext (by simp [e, Fin.last]))
      simpa [E, eVec, her, hec, r₀, Function.swap] using (hA.apply r (Fin.last m)).symm
    · let c₀ : Fin m := ⟨c.1, hc⟩
      have her : e.symm (Fin.last m) = Sum.inr 0 :=
        (Equiv.symm_apply_eq e).mpr (Fin.ext (by simp [e, Fin.last]))
      have hec : e.symm c = Sum.inl c₀ := (Equiv.symm_apply_eq e).mpr (Fin.ext rfl)
      simp [E, eVec, her, hec, c₀]
    · have hel : e.symm (Fin.last m) = Sum.inr 0 :=
        (Equiv.symm_apply_eq e).mpr (Fin.ext (by simp [e, Fin.last]))
      simp [T₂, d, hel]
  let hA_herm := isHermitian_iff_isSymm.mpr hA
  let hM := hA_hat.fromBlocks_conjTranspose hT₂ E
  let i : Fin (Fintype.card (Fin m ⊕ Fin 1)) :=
    Fin.castLE (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _)
      (Fin.cast (Fintype.card_fin m).symm k₀)
  have heig_eq : hA_herm.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm k) =
      hM.eigenvalues₀ i := by
    have hc := congrFun (IsHermitian.eigenvalues₀_congr hA_eq hA_herm (hM.reindex e))
      (Fin.cast (Fintype.card_fin (m + 1)).symm k)
    rw [hc, hM.eigenvalues₀_reindex e]
    exact congrArg hM.eigenvalues₀ (Fin.ext (by simp [i, k₀]))
  let g_hat : ℝ := g - 4 * (m : ℝ) * ((m : ℝ) - 1) * ε
  let δ : ℝ := g_hat / 2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hg_hat_gt : g / 2 < g_hat := by
    have h8 : 8 * (m : ℝ) * ((m : ℝ) - 1) * ε ≤
        8 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 2) * ε := by
      have hpoly : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 2) - (m : ℝ) * ((m : ℝ) - 1) =
          (m : ℝ) - 1 := by push_cast; ring
      have hdiff : 0 ≤ (m : ℝ) - 1 := by linarith
      nlinarith
    dsimp [g_hat]
    linarith [hgt]
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ hA_hat.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k₀) - d := by
    have hlow := (abs_le.mp h_ih).1
    dsimp [δ, g_hat, d]
    linarith
  have hborder := hA_hat.eigenvalues₀_border_sub_le_liLiBound eVec d k₀ hδ_pos hδ_le
  have hS_nonneg : 0 ≤ ∑ j : Fin m, (eVec j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hborder_li :
      |hA_hat.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k₀) - hM.eigenvalues₀ i| ≤
        liLiBound δ (Real.sqrt (∑ j : Fin m, (eVec j) ^ 2)) :=
    hborder.trans_eq (liLiBound_sqrt_of_nonneg δ hS_nonneg).symm
  have hS_le : ∑ j : Fin m, (eVec j) ^ 2 ≤ (m : ℝ) * ε * (g + ε) := by
    calc
      ∑ j : Fin m, (eVec j) ^ 2 = ∑ j : Fin m, |A (Fin.last m) j.castSucc| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [eVec, sq_abs]
      _ ≤ ∑ _j : Fin m, ε * (g + ε) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hne : Fin.last m ≠ j.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp [Fin.last] at this; omega
          have hbd := liLiPivotWeight_abs_sq_le_gap_add hdiag (hε (Fin.last m) j.castSucc hne)
          have h0eq : (⟨0, (Fin.last m).pos⟩ : Fin (m + 1)) = 0 := rfl
          have hleq : (⟨m + 1 - 1, Nat.sub_lt (Fin.last m).pos zero_lt_one⟩ : Fin (m + 1)) =
              Fin.last m := Fin.ext (by simp [Fin.last])
          rw [h0eq, hleq] at hbd
          exact hbd
      _ = (m : ℝ) * ε * (g + ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hli_le : liLiBound δ (Real.sqrt (∑ j : Fin m, (eVec j) ^ 2)) ≤ 4 * (m : ℝ) * ε := by
    rw [liLiBound_le_iff hδ_pos.le (by positivity), Real.sq_sqrt hS_nonneg]
    refine hS_le.trans ?_
    have hcalc : (m : ℝ) * ε * (g + ε) ≤
        4 * (m : ℝ) * ε * δ + (4 * (m : ℝ) * ε) ^ 2 := by
      have h1 : 2 * δ = g_hat := by dsimp [δ]; ring
      have h2 : 4 * (m : ℝ) * ε * δ = 2 * (m : ℝ) * ε * g_hat := by
        rw [show 4 * (m : ℝ) * ε * δ = 2 * (m : ℝ) * ε * (2 * δ) by ring, h1]
      rw [h2]
      have h3 : (m : ℝ) * ε * g ≤ 2 * (m : ℝ) * ε * g_hat := by
        have hg2 : g ≤ 2 * g_hat := by linarith
        nlinarith
      have h4 : (m : ℝ) * ε ^ 2 ≤ (4 * (m : ℝ) * ε) ^ 2 := by nlinarith
      linarith
    exact hcalc
  have hstep1 : |hM.eigenvalues₀ i - hA_hat.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k₀)| ≤
      4 * (m : ℝ) * ε := by
    rw [abs_sub_comm]
    exact hborder_li.trans hli_le
  have htri : |hM.eigenvalues₀ i - A k k| ≤
      |hM.eigenvalues₀ i - hA_hat.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k₀)| +
        |hA_hat.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k₀) - A k k| :=
    abs_sub_le _ _ _
  rw [heig_eq]
  have hfinal : 4 * (m : ℝ) * ε + 2 * (m : ℝ) * ((m : ℝ) - 1) * ε =
      2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * ε := by push_cast; ring
  linarith

private lemma eigenvalues₀_sub_diag_le_aux :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm),
      (Antitone fun i : Fin n ↦ A i i) → ∀ {ε : ℝ},
      (∀ i j : Fin n, i ≠ j → liLiPivotWeight A i j ≤ ε) → ∀ (k : Fin n),
      |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm k) - A k k| ≤
        2 * (n : ℝ) * ((n : ℝ) - 1) * ε
  | 0, _, _, _, _, _, k => Fin.elim0 k
  | 1, A, hA, hdiag, ε, _, k => by
    have hsq := abs_eigenvalues₀_sub_diag_sq_le_offDiagFrobSq hA hdiag k
    have hoff0 : offDiagFrobSq A = 0 := by
      rw [offDiagFrobSq_eq_zero_iff]
      intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    rw [hoff0] at hsq
    have h0 : (isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin 1).symm k) - A k k = 0 :=
      abs_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    simp [h0]
  | 2, A, hA, hdiag, ε, hε, k => by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hε_nn : 0 ≤ ε := (liLiPivotWeight_nonneg A 0 1).trans (hε 0 1 h01)
    have hpair := liLiPivotWeight_eq_finTwo_eig_diff hA (hdiag (by decide : (0 : Fin 2) ≤ 1))
      (isHermitian_iff_isSymm.mpr hA)
    have hwt : liLiPivotWeight A 0 1 ≤ ε := hε 0 1 h01
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    have h4 : ε ≤ 2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * ε := by norm_num; linarith
    rcases hk with rfl | rfl
    · have heq : (Fin.cast (Fintype.card_fin 2).symm (0 : Fin 2)) = ⟨0, by simp⟩ := Fin.ext rfl
      rw [heq]
      exact hpair.1.le.trans (hwt.trans h4)
    · have heq : (Fin.cast (Fintype.card_fin 2).symm (1 : Fin 2)) = ⟨1, by simp⟩ := Fin.ext rfl
      rw [heq]
      exact hpair.2.le.trans (hwt.trans h4)
  | m + 3, A, hA, hdiag, ε, hε, k => by
    let m' := m + 2
    have hm : 2 ≤ m' := by omega
    have h01 : (⟨0, by omega⟩ : Fin (m' + 1)) ≠ ⟨1, by omega⟩ := by simp
    have hε_nn : 0 ≤ ε := (liLiPivotWeight_nonneg A _ _).trans (hε _ _ h01)
    let g : ℝ := A 0 0 - A (Fin.last m') (Fin.last m')
    by_cases hg : g ≤ 8 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 2) * ε
    · have hsq := abs_eigenvalues₀_sub_diag_sq_le_offDiagFrobSq hA hdiag k
      have hoff := offDiagFrobSq_le_of_liLiPivotWeight_le hdiag hε
      have hn_pos : 0 < m' + 1 := Nat.succ_pos m'
      have hdite : (if h : 0 < m' + 1 then
          A ⟨0, h⟩ ⟨0, h⟩ - A ⟨m' + 1 - 1, Nat.sub_lt h zero_lt_one⟩
            ⟨m' + 1 - 1, Nat.sub_lt h zero_lt_one⟩ else 0) = g := by
        split_ifs
        have h0eq : (⟨0, hn_pos⟩ : Fin (m' + 1)) = 0 := rfl
        have hleq : (⟨m' + 1 - 1, Nat.sub_lt hn_pos zero_lt_one⟩ : Fin (m' + 1)) =
            Fin.last m' := Fin.ext (by simp [Fin.last])
        rw [h0eq, hleq]
      dsimp only at hoff
      rw [hdite] at hoff
      have hcoef : 0 ≤ ((m' + 1 : ℕ) : ℝ) ^ 2 / 2 * ε := by positivity
      have hoff2 : offDiagFrobSq A ≤
          (4 * ((m' + 1 : ℕ) : ℝ) ^ 3 * (((m' + 1 : ℕ) : ℝ) - 2) +
            ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1)) * ε ^ 2 := by
        have hm1 : ((m' + 1 : ℕ) : ℝ) ^ 2 / 2 * ε *
            (8 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 2) * ε) +
            ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1) * ε ^ 2 =
            (4 * ((m' + 1 : ℕ) : ℝ) ^ 3 * (((m' + 1 : ℕ) : ℝ) - 2) +
              ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1)) * ε ^ 2 := by ring
        nlinarith
      have hpoly : 4 * ((m' + 1 : ℕ) : ℝ) ^ 3 * (((m' + 1 : ℕ) : ℝ) - 2) +
          ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1) ≤
          (2 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1)) ^ 2 := by
        nlinarith
      have hsq_bd : |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
          (Fin.cast (Fintype.card_fin (m' + 1)).symm k) - A k k| ^ 2 ≤
          (2 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1) * ε) ^ 2 := by
        have hε_sq : 0 ≤ ε ^ 2 := sq_nonneg ε
        nlinarith
      have hrhs_nn : 0 ≤ 2 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1) * ε := by
        have hm1 : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m' + 1)
        nlinarith
      exact (sq_le_sq₀ (abs_nonneg _) hrhs_nn).mp hsq_bd
    · have hgt : 8 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 2) * ε < g := lt_of_not_ge hg
      by_cases hside : A 0 0 - A k k ≤ A k k - A (Fin.last m') (Fin.last m')
      · exact eigenvalues₀_sub_diag_border_step
          eigenvalues₀_sub_diag_le_aux
          hm hA hdiag hε_nn hε k hgt hside
      · let B : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ := (-A).reindex Fin.revPerm Fin.revPerm
        have hB_entry (i j : Fin (m' + 1)) : B i j = -A i.rev j.rev := rfl
        have hB_symm : B.IsSymm := by
          ext i j; rw [transpose_apply, hB_entry, hB_entry, hA.apply i.rev j.rev]
        have hB_diag : Antitone fun i : Fin (m' + 1) ↦ B i i := fun i j hij ↦ by
          simp only [hB_entry, neg_le_neg_iff]
          exact hdiag (Fin.rev_le_rev.mpr hij)
        have hB_ε : ∀ i j : Fin (m' + 1), i ≠ j → liLiPivotWeight B i j ≤ ε := fun i j hij ↦ by
          have hne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
          have hwt : liLiPivotWeight B i j = liLiPivotWeight A i.rev j.rev := by
            rw [liLiPivotWeight_def, liLiPivotWeight_def]
            simp only [hB_entry, abs_neg, neg_sub_neg, abs_sub_comm]
          rw [hwt]; exact hε i.rev j.rev hne
        have hB00 : B 0 0 = -A (Fin.last m') (Fin.last m') := by
          have h0rev : (0 : Fin (m' + 1)).rev = Fin.last m' :=
            Fin.ext (by simp [Fin.last])
          rw [hB_entry, h0rev]
        have hBll : B (Fin.last m') (Fin.last m') = -A 0 0 := by
          have hlrev : (Fin.last m').rev = 0 := Fin.ext (by simp [Fin.last])
          rw [hB_entry, hlrev]
        have hBkk : B k.rev k.rev = -A k k := by
          rw [hB_entry, Fin.rev_rev]
        have hBgt : 8 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 2) * ε <
            B 0 0 - B (Fin.last m') (Fin.last m') := by
          rw [hB00, hBll]
          dsimp [g] at hgt
          linarith
        have hBside : B 0 0 - B k.rev k.rev ≤ B k.rev k.rev - B (Fin.last m') (Fin.last m') := by
          rw [hB00, hBll, hBkk]; linarith
        have hres := eigenvalues₀_sub_diag_border_step
          eigenvalues₀_sub_diag_le_aux
          hm hB_symm hB_diag hε_nn hB_ε k.rev hBgt hBside
        have hA_herm := isHermitian_iff_isSymm.mpr hA
        have hB_herm := isHermitian_iff_isSymm.mpr hB_symm
        have heig_rev : hB_herm.eigenvalues₀
            (Fin.cast (Fintype.card_fin (m' + 1)).symm k.rev) =
            -hA_herm.eigenvalues₀ (Fin.cast (Fintype.card_fin (m' + 1)).symm k) := by
          have hcon := congrFun (IsHermitian.eigenvalues₀_congr rfl hB_herm
            (hA_herm.neg.reindex Fin.revPerm)) (Fin.cast (Fintype.card_fin (m' + 1)).symm k.rev)
          rw [hcon, hA_herm.eigenvalues₀_neg_reindex_rev]
          congr 1; congr 1; ext
          simp only [Fin.val_cast, Fin.val_rev, Fintype.card_fin, m']
          omega
        rw [heig_rev, hBkk, show (-hA_herm.eigenvalues₀ _ - (-A k k)) =
          -(hA_herm.eigenvalues₀ _ - A k k) by ring, abs_neg] at hres
        exact hres

/-- **Main convergence theorem** (`\label{thm:conv}`): if `A : Matrix (Fin n) (Fin n) ℝ` is
symmetric with antitone diagonal entries and `liLiPivotWeight A i j ≤ ε` for all `i ≠ j`, then
every `k`-th largest eigenvalue differs from `A k k` by at most `2 * n * (n - 1) * ε`. -/
theorem eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hdiag : Antitone fun i : Fin n ↦ A i i) {ε : ℝ}
    (hε : ∀ i j : Fin n, i ≠ j → liLiPivotWeight A i j ≤ ε) (k : Fin n) :
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) - A k k| ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * ε :=
  eigenvalues₀_sub_diag_le_aux hA hdiag hε k

/-- `IsHermitian` dot-notation variant of
`Matrix.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le`. -/
theorem IsHermitian.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hdiag : Antitone fun i : Fin n ↦ A i i) {ε : ℝ}
    (hε : ∀ i j : Fin n, i ≠ j → liLiPivotWeight A i j ≤ ε) (k : Fin n) :
    |hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) - A k k| ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * ε :=
  Papers.arxiv_2607_23187.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le hA.isSymm hdiag hε k

end MainTheorem

/-! ### 3. Unordered Diagonal, Tolerance Stopping, and Algorithm 1 Convergence -/

section CorollariesAndAlgorithm

/-- Unordered-diagonal corollary: for any real symmetric matrix `A` satisfying
`liLiPivotWeight A i j ≤ ε` for all `i ≠ j`, sorting the diagonal entries descending via
`π := Tuple.sortDesc (fun i ↦ A i i)` yields
`|λ_k(A) - A (π k) (π k)| ≤ 2 * n * (n - 1) * ε`. -/
theorem eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {ε : ℝ}
    (hε : ∀ i j : Fin n, i ≠ j → liLiPivotWeight A i j ≤ ε) (k : Fin n) :
    let π := Tuple.sortDesc (fun i ↦ A i i)
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) - A (π k) (π k)| ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * ε := by
  intro π
  let B : Matrix (Fin n) (Fin n) ℝ := A.reindex π.symm π.symm
  have hB_symm : B.IsSymm := by ext i j; simp [B, hA.apply (π i) (π j)]
  have hB_diag : Antitone fun i : Fin n ↦ B i i := fun i j hij ↦ by
    simp only [B, reindex_apply, submatrix_apply, Equiv.symm_symm]
    exact Tuple.antitone_sortDesc (fun r ↦ A r r) hij
  have hB_ε : ∀ i j : Fin n, i ≠ j → liLiPivotWeight B i j ≤ ε := fun i j hij ↦ by
    have hwt : liLiPivotWeight B i j = liLiPivotWeight A (π i) (π j) := by
      simp only [liLiPivotWeight_def, B, reindex_apply, submatrix_apply, Equiv.symm_symm]
    rw [hwt]; exact hε (π i) (π j) (fun h ↦ hij (π.injective h))
  have hA_herm := isHermitian_iff_isSymm.mpr hA
  have hB_herm := isHermitian_iff_isSymm.mpr hB_symm
  have heig : hB_herm.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) =
      hA_herm.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) := by
    have hc := congrFun
      (Matrix.IsHermitian.eigenvalues₀_congr rfl hB_herm (hA_herm.reindex π.symm))
      (Fin.cast (Fintype.card_fin n).symm k)
    rw [hc, hA_herm.eigenvalues₀_reindex π.symm]
    exact congrArg hA_herm.eigenvalues₀ (Fin.ext rfl)
  have hmain := IsHermitian.eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le hB_herm hB_diag hB_ε k
  have hBkk : B k k = A (π k) (π k) := by
    simp only [B, reindex_apply, submatrix_apply, Equiv.symm_symm]
  rw [heig, hBkk] at hmain
  exact hmain

/-- Tolerance stopping corollary (ordered diagonal): for `2 ≤ n`, stopping once
`liLiPivotWeight A i j ≤ τ / (2 * n * (n - 1))` (which forces `0 ≤ τ`) guarantees eigenvalue
accuracy `τ`. -/
theorem eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le_tol {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hdiag : Antitone fun i : Fin n ↦ A i i) {τ : ℝ}
    (hε : ∀ i j : Fin n, i ≠ j →
      liLiPivotWeight A i j ≤ τ / (2 * (n : ℝ) * ((n : ℝ) - 1))) (k : Fin n) :
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) - A k k| ≤ τ := by
  have hden : 2 * (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  exact (eigenvalues₀_sub_diag_le_of_liLiPivotWeight_le hA hdiag hε k).trans_eq
    (mul_div_cancel₀ τ hden)

/-- Tolerance stopping corollary (unordered diagonal): for `2 ≤ n`, stopping once
`liLiPivotWeight A i j ≤ τ / (2 * n * (n - 1))` (which forces `0 ≤ τ`) guarantees sorted
eigenvalue accuracy `τ` along `π := Tuple.sortDesc (fun i ↦ A i i)`. -/
theorem eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le_tol {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {τ : ℝ}
    (hε : ∀ i j : Fin n, i ≠ j →
      liLiPivotWeight A i j ≤ τ / (2 * (n : ℝ) * ((n : ℝ) - 1))) (k : Fin n) :
    let π := Tuple.sortDesc (fun i ↦ A i i)
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) - A (π k) (π k)| ≤ τ := by
  have hden : 2 * (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  exact (eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le hA hε k).trans_eq
    (mul_div_cancel₀ τ hden)

private lemma offDiagFrobSq_jacobiEvpIter_le_of_gt {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hfail : ∀ t : ℕ, t < T →
      ε < liLiPivotWeight (jacobiEvpIter (liLiPivot hn) A t)
        (liLiPivot hn (jacobiEvpIter (liLiPivot hn) A t)).1
        (liLiPivot hn (jacobiEvpIter (liLiPivot hn) A t)).2) :
    offDiagFrobSq (jacobiEvpIter (liLiPivot hn) A T) ≤
      offDiagFrobSq A - (T : ℝ) * (2 * ε ^ 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hfailT := ih (fun t ht ↦ hfail t (Nat.lt_succ_of_lt ht))
    let A_T := jacobiEvpIter (liLiPivot hn) A T
    let p := liLiPivot hn A_T
    have hSymmT : A_T.IsSymm := isSymm_jacobiEvpIter (liLiPivot hn) hA T
    have hp_ne : p.1 ≠ p.2 := liLiPivot_ne hn A_T
    have hstep := offDiagFrobSq_jacobiEvpStep (liLiPivot hn) hSymmT hp_ne
    have hwt : ε < |A_T p.1 p.2| :=
      (hfail T (Nat.lt_succ_self T)).trans_le (liLiPivotWeight_le_abs A_T p.1 p.2)
    have hsq : ε ^ 2 ≤ (A_T p.1 p.2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hε.le hwt.le 2
    rw [jacobiEvpIter_succ]
    change offDiagFrobSq (jacobiEvpStep (liLiPivot hn) A_T) ≤ _
    rw [hstep]
    push_cast
    linarith

/-- **Algorithm 1 convergence (`\label{algo:EVP}`)**: for `2 ≤ n`, symmetric `A`, and `0 < ε`,
Jacobi iteration with `liLiPivot hn` reaches `liLiPivotWeight ≤ ε` for all off-diagonal pairs
within `t ≤ offDiagFrobSq A / (2 * ε ^ 2)` steps, yielding eigenvalue approximation error at most
`2 * n * (n - 1) * ε` up to a permutation `π` of the diagonal entries. -/
theorem exists_jacobiEvpIter_liLiPivot_converges {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, (t : ℝ) ≤ offDiagFrobSq A / (2 * ε ^ 2) ∧
      (∀ i j : Fin n, i ≠ j →
        liLiPivotWeight (jacobiEvpIter (liLiPivot hn) A t) i j ≤ ε) ∧
      ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n,
        |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm k) -
          (jacobiEvpIter (liLiPivot hn) A t) (π k) (π k)| ≤
          2 * (n : ℝ) * ((n : ℝ) - 1) * ε := by
  let N : ℕ := Nat.floor (offDiagFrobSq A / (2 * ε ^ 2))
  have hdiv_nn : 0 ≤ offDiagFrobSq A / (2 * ε ^ 2) :=
    div_nonneg (offDiagFrobSq_nonneg A) (by positivity)
  have ht_exists : ∃ t : ℕ, t ≤ N ∧
      liLiPivotWeight (jacobiEvpIter (liLiPivot hn) A t)
        (liLiPivot hn (jacobiEvpIter (liLiPivot hn) A t)).1
        (liLiPivot hn (jacobiEvpIter (liLiPivot hn) A t)).2 ≤ ε := by
    by_contra! hfail
    have hfail' : ∀ t : ℕ, t < N + 1 →
        ε < liLiPivotWeight (jacobiEvpIter (liLiPivot hn) A t)
          (liLiPivot hn (jacobiEvpIter (liLiPivot hn) A t)).1
          (liLiPivot hn (jacobiEvpIter (liLiPivot hn) A t)).2 :=
      fun t ht ↦ hfail t (Nat.lt_succ_iff.mp ht)
    have hdrop := offDiagFrobSq_jacobiEvpIter_le_of_gt hn hA hε (N + 1) hfail'
    have hnn := offDiagFrobSq_nonneg (jacobiEvpIter (liLiPivot hn) A (N + 1))
    have hN : ((N + 1 : ℕ) : ℝ) * (2 * ε ^ 2) ≤ offDiagFrobSq A := by linarith
    have hle_div : ((N : ℝ) + 1) ≤ offDiagFrobSq A / (2 * ε ^ 2) := by
      have : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [← this]
      exact (le_div_iff₀ (by positivity)).mpr hN
    linarith [Nat.lt_floor_add_one (offDiagFrobSq A / (2 * ε ^ 2))]
  obtain ⟨t, htN, ht_wt⟩ := ht_exists
  have ht_bound : (t : ℝ) ≤ offDiagFrobSq A / (2 * ε ^ 2) :=
    (Nat.cast_le.mpr htN).trans (Nat.floor_le hdiv_nn)
  have ht_all : ∀ i j : Fin n, i ≠ j →
      liLiPivotWeight (jacobiEvpIter (liLiPivot hn) A t) i j ≤ ε :=
    fun i j hij ↦ liLiPivotWeight_le_of_liLiPivot_le ht_wt hij
  let A_t := jacobiEvpIter (liLiPivot hn) A t
  have hSymm_t : A_t.IsSymm := isSymm_jacobiEvpIter (liLiPivot hn) hA t
  have hHerm_t : A_t.IsHermitian := isHermitian_iff_isSymm.mpr hSymm_t
  have hHerm_A : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have heig_t := eigenvalues₀_jacobiEvpIter (liLiPivot hn) (liLiPivot_ne hn) hHerm_A t hHerm_t
  refine ⟨t, ht_bound, ht_all, Tuple.sortDesc (fun i ↦ A_t i i), fun k ↦ ?_⟩
  have hconv := eigenvalues₀_sub_diag_sortDesc_le_of_liLiPivotWeight_le hSymm_t ht_all k
  simpa only [heig_t] using hconv

/-- Tolerance-parameterized Algorithm 1 convergence (`\label{algo:EVP}`): for `2 ≤ n`, symmetric
`A`, and `0 < τ`, Jacobi iteration with `liLiPivot hn` reaches eigenvalue accuracy `τ` (up to
permutation `π`) within `offDiagFrobSq A / (2 * (τ / (2 * n * (n - 1))) ^ 2)` steps. -/
theorem exists_jacobiEvpIter_liLiPivot_converges_tol {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {τ : ℝ} (hτ : 0 < τ) :
    let ε : ℝ := τ / (2 * (n : ℝ) * ((n : ℝ) - 1))
    ∃ t : ℕ, (t : ℝ) ≤ offDiagFrobSq A / (2 * ε ^ 2) ∧
      (∀ i j : Fin n, i ≠ j →
        liLiPivotWeight (jacobiEvpIter (liLiPivot hn) A t) i j ≤ ε) ∧
      ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n,
        |(isHermitian_iff_isSymm.mpr hA).eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm k) -
          (jacobiEvpIter (liLiPivot hn) A t) (π k) (π k)| ≤ τ := by
  intro ε
  have hden_pos : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hε_pos : 0 < ε := div_pos hτ hden_pos
  obtain ⟨t, ht_bd, ht_all, π, hπ⟩ := exists_jacobiEvpIter_liLiPivot_converges hn hA hε_pos
  refine ⟨t, ht_bd, ht_all, π, fun k ↦ ?_⟩
  exact (hπ k).trans_eq (mul_div_cancel₀ τ hden_pos.ne')

end CorollariesAndAlgorithm

/-! ### 4. Non-Convergence of Off-Diagonal Entries Witness -/

section NonDiagWitness

private lemma finTwo_offDiag_forall {P : Fin 2 → Fin 2 → Prop}
    (h01 : P 0 1) (h10 : P 1 0) : ∀ i j : Fin 2, i ≠ j → P i j := by
  intro i j hij
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij
  · exact h01
  · exact h10
  · exact absurd rfl hij

/-- For arbitrary `M > 0` and `ε > 0`, there exists a `2 × 2` symmetric matrix with
`liLiPivotWeight A i j ≤ ε` for all `i ≠ j` while `M ≤ |A 0 1|`. -/
theorem exists_small_liLiPivotWeight_large_offDiag :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        A.IsSymm ∧ (∀ i j : Fin 2, i ≠ j → liLiPivotWeight A i j ≤ ε) ∧ M ≤ |A 0 1| := by
  intro M ε hM hε
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then M ^ 2 / ε else M) else (if j = 0 then M else 0)
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h01 : liLiPivotWeight A 0 1 ≤ ε := by
    have hdiff : |A 0 0 - A 1 1| = M ^ 2 / ε := by
      simp only [A, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, sub_zero]
      exact abs_of_pos (div_pos (sq_pos_of_pos hM) hε)
    have h01_eq : A 0 1 = M := rfl
    rw [liLiPivotWeight_eq_liLiBound, liLiBound_le_iff (abs_nonneg _) hε.le, hdiff, h01_eq,
      mul_div_cancel₀ _ hε.ne']
    linarith [sq_nonneg ε]
  refine ⟨A, hA_symm, finTwo_offDiag_forall h01 ?_, by simp [A, abs_of_pos hM]⟩
  rwa [liLiPivotWeight_comm hA_symm 1 0]

/-- Concrete numerical witness: `A = [[10^6, 1], [1, 0]]` satisfies
`liLiPivotWeight A i j < 10^(-6)` for all `i ≠ j` while `|A 0 1| = 1`. -/
theorem small_liLiPivotWeight_large_offDiag_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (10 : ℝ) ^ (6 : ℕ) else 1)
        else (if j = 0 then 1 else 0)
    A.IsSymm ∧ ¬ A.IsDiag ∧
      (∀ i j : Fin 2, i ≠ j → liLiPivotWeight A i j < (10 : ℝ) ^ (-6 : ℤ)) ∧
      |A 0 1| = 1 := by
  intro A
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hnot_diag : ¬ A.IsDiag := fun h ↦ by
    have h01 := @h 0 1 (by decide)
    simp [A] at h01
  have h01_lt : liLiPivotWeight A 0 1 < (10 : ℝ) ^ (-6 : ℤ) := by
    have hdiff : |A 0 0 - A 1 1| = (10 : ℝ) ^ (6 : ℕ) := by
      simp [A, abs_of_pos]
    have h01_eq : |A 0 1| = 1 := by simp [A]
    have hsqrt : (10 : ℝ) ^ (6 : ℕ) < Real.sqrt (((10 : ℝ) ^ (6 : ℕ)) ^ 2 + 4 * 1 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [liLiPivotWeight_def, hdiff, h01_eq]
    calc
      2 * (1 : ℝ) ^ 2 /
          ((10 : ℝ) ^ (6 : ℕ) + Real.sqrt (((10 : ℝ) ^ (6 : ℕ)) ^ 2 + 4 * 1 ^ 2))
          < 2 * (1 : ℝ) ^ 2 / ((10 : ℝ) ^ (6 : ℕ) + (10 : ℝ) ^ (6 : ℕ)) :=
            div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      _ = (10 : ℝ) ^ (-6 : ℤ) := by norm_num
  refine ⟨hA_symm, hnot_diag, finTwo_offDiag_forall h01_lt ?_, by simp [A]⟩
  rwa [liLiPivotWeight_comm hA_symm 1 0]

end NonDiagWitness

/-! ### 5. Erratum Witness and Repaired Intermediate Equivalence -/

section ErratumWitness

/-- Counterexample on a genuine symmetric `2 × 2` matrix with antitone diagonal entries
showing that both intermediate clauses printed in `main.tex` lines 295–302 can fail when
`liLiPivotWeight A i j ≤ ε` and `|A i j| ^ 2 ≤ ε * |A i i - A j j| + ε ^ 2` hold. -/
theorem erratum_proof_step_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (10 : ℝ) else 1) else (if j = 0 then 1 else 0)
    let ε : ℝ := 995 / 10000
    A.IsSymm ∧ (Antitone fun i : Fin 2 ↦ A i i) ∧ 0 < ε ∧
      (∀ i j : Fin 2, i ≠ j → liLiPivotWeight A i j ≤ ε) ∧
      ¬ (|A 0 1| ^ 2 ≤ ε * |A 0 0 - A 1 1|) ∧
      ¬ (0 < 2 * |A 0 1| ^ 2 - |A 0 0 - A 1 1|) ∧
      |A 0 1| ^ 2 ≤ ε * |A 0 0 - A 1 1| + ε ^ 2 := by
  intro A ε
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdiag : Antitone fun i : Fin 2 ↦ A i i := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hε_pos : 0 < ε := by norm_num [ε]
  have hdiff : |A 0 0 - A 1 1| = 10 := by simp [A]
  have h01_abs : |A 0 1| = 1 := by simp [A]
  have hquad : |A 0 1| ^ 2 ≤ ε * |A 0 0 - A 1 1| + ε ^ 2 := by
    rw [h01_abs, hdiff]; norm_num [ε]
  have h01 : liLiPivotWeight A 0 1 ≤ ε := by
    rw [liLiPivotWeight_eq_liLiBound, liLiBound_le_iff (abs_nonneg _) hε_pos.le, ← sq_abs]
    exact hquad
  refine ⟨hA_symm, hdiag, hε_pos, finTwo_offDiag_forall h01 ?_, ?_, ?_, hquad⟩
  · rwa [liLiPivotWeight_comm hA_symm 1 0]
  · rw [h01_abs, hdiff]; norm_num [ε]
  · rw [h01_abs, hdiff]; norm_num

/-- Repaired intermediate algebraic equivalence from `liLiPivotWeight A i j ≤ ε` (for `0 ≤ ε`):
1. `liLiPivotWeight A i j ≤ ε` holds iff `2 * |A i j| ^ 2 ≤ ε * |A i i - A j j|` or
   `0 < 2 * |A i j| ^ 2 - ε * |A i i - A j j| ≤ ε * √(|A i i - A j j| ^ 2 + 4 * |A i j| ^ 2)`.
2. In the positive-excess branch `0 < 2 * |A i j| ^ 2 - ε * |A i i - A j j|`, that radical
   inequality is equivalent to `|A i j| ^ 2 ≤ ε * |A i i - A j j| + ε ^ 2`. -/
theorem repaired_liLiPivotWeight_le_iff_cases {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (liLiPivotWeight A i j ≤ ε ↔
      2 * |A i j| ^ 2 ≤ ε * |A i i - A j j| ∨
        (0 < 2 * |A i j| ^ 2 - ε * |A i i - A j j| ∧
          2 * |A i j| ^ 2 - ε * |A i i - A j j| ≤
            ε * Real.sqrt (|A i i - A j j| ^ 2 + 4 * |A i j| ^ 2))) ∧
      (0 < 2 * |A i j| ^ 2 - ε * |A i i - A j j| →
        (2 * |A i j| ^ 2 - ε * |A i i - A j j| ≤
            ε * Real.sqrt (|A i i - A j j| ^ 2 + 4 * |A i j| ^ 2) ↔
          |A i j| ^ 2 ≤ ε * |A i i - A j j| + ε ^ 2)) := by
  set a := |A i j|
  set d := |A i i - A j j|
  have ha : 0 ≤ a := abs_nonneg _
  have hd : 0 ≤ d := abs_nonneg _
  have hrad_nn : 0 ≤ d ^ 2 + 4 * a ^ 2 := by positivity
  have hsqrt_sq : Real.sqrt (d ^ 2 + 4 * a ^ 2) ^ 2 = d ^ 2 + 4 * a ^ 2 :=
    Real.sq_sqrt hrad_nn
  have hpos_branch :
      0 < 2 * a ^ 2 - ε * d →
        (2 * a ^ 2 - ε * d ≤ ε * Real.sqrt (d ^ 2 + 4 * a ^ 2) ↔
          a ^ 2 ≤ ε * d + ε ^ 2) := by
    intro hpos
    have ha_pos : 0 < a ^ 2 := by nlinarith
    have hrhs_nn : 0 ≤ ε * Real.sqrt (d ^ 2 + 4 * a ^ 2) := by positivity
    rw [← sq_le_sq₀ hpos.le hrhs_nn, mul_pow, hsqrt_sq]
    constructor <;> intro h
    · by_contra! hgt
      have : (2 * a ^ 2 - ε * d) ^ 2 - ε ^ 2 * (d ^ 2 + 4 * a ^ 2) =
          4 * a ^ 2 * (a ^ 2 - (ε * d + ε ^ 2)) := by ring
      nlinarith
    · have : (2 * a ^ 2 - ε * d) ^ 2 - ε ^ 2 * (d ^ 2 + 4 * a ^ 2) =
          4 * a ^ 2 * (a ^ 2 - (ε * d + ε ^ 2)) := by ring
      nlinarith
  refine ⟨?_, hpos_branch⟩
  have hdisj :
      liLiPivotWeight A i j ≤ ε ↔
        2 * a ^ 2 ≤ ε * d ∨
          (0 < 2 * a ^ 2 - ε * d ∧
            2 * a ^ 2 - ε * d ≤ ε * Real.sqrt (d ^ 2 + 4 * a ^ 2)) := by
    rw [liLiPivotWeight_eq_liLiBound, liLiBound_le_iff hd hε, ← sq_abs (A i j)]
    change a ^ 2 ≤ ε * d + ε ^ 2 ↔ _
    by_cases hle : 2 * a ^ 2 ≤ ε * d
    · have ha2 : a ^ 2 ≤ ε * d + ε ^ 2 := by nlinarith [sq_nonneg ε]
      exact iff_of_true ha2 (Or.inl hle)
    · have hpos : 0 < 2 * a ^ 2 - ε * d := by linarith
      rw [hpos_branch hpos]
      exact ⟨fun h ↦ Or.inr ⟨hpos, h⟩, fun h ↦ h.elim (fun h1 ↦ absurd h1 hle) (fun h2 ↦ h2.2)⟩
  exact hdisj

end ErratumWitness

end Papers.arxiv_2607_23187
