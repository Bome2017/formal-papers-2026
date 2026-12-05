module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, Nikita Kalinin, "Weighted
   error-sum identities for periodic continued fractions and their generalizations",
   arXiv:2601.07862 (v2), https://arxiv.org/abs/2601.07862. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.MultiplierUnits
public import Papers.arxiv_2601_07862.ContinuedFractions

/-!
# Geometric Error Decomposition and Weighted Error Sums for Purely Periodic Continued Fractions

Formalizes Section 2 of Kevin Calderon and Nikita Kalinin, *Weighted error-sum
identities for periodic continued fractions and their generalizations*
(`FQtemplate25g.tex`, `arXiv:2601.07862v2`, updated `2026-08-03`,
lines 254–778):

1. **Period matrix and Proof 1 (matrix approach)**: `cfPeriodMatrix`, its convergent entries and
   determinant, right eigenvector `![ξ, 1]` with `periodUnit ξ N`, left eigenvector `![1, -ξ]` with
   `(-1)^N / periodUnit ξ N`, convergent-vector shift, the cyclic period matrix `M_r` formalized by
   `cfShiftedErrMatrix`, and matrix proofs `cfErr_geom_proof1_matrix` and
   `cfErr_geom_proof1_shifted_matrix`.
2. **Proof 2 (algebraic conjugation and Vieta)**: `cfVieta_relations`, `lemma1_periodUnit_conj`,
   `eq_error_expand`, `cfErr_pred_two_eq`, `cfErr_pred_one_eq`, and `cfErr_geom_proof2_vieta`.
3. **Proof 3 (complete quotients and Corollary 2.5)**: `cfErr_eq_neg_one_pow_div_cfIter`,
   `completeQuot_den_period_scale`, `cfErr_geom_proof3_completeQuot`, `cfErr_geom_ratio_eq`, and
   `cfErr_geom_ratio_eq_conj`.
4. **Theorem 3, weighted error sums, and Theorem 4**: `theorem3_cfErr_geom_decomposition`,
   `weightedErrorSum` (`f_ξ(s)`), `subErrorSum` (`β_k(s)` on `ℕ`), `subErrorSumZ` (`β_r(s)` on
   `ℤ`), `summable_subErrorSum`, `summable_weightedErrorSum`, `theorem4_subErrorSumZ_eq`,
   `subErrorSum_eq_of_lt`, `subErrorSum_last_eq`, `weightedErrorSum_eq_sum_subErrorSum`, and
   quadratic-field rationality `subErrorSum_mem_adjoin` and `weightedErrorSum_mem_adjoin`.
5. **Supplementary converse results**: pure-periodicity criterion
   `isPurelyPeriodicWith_of_err_eq_neg_one_pow_div_periodDen` and quadratic-irrationality criterion
   `isQuadraticIrrational_of_geom_cfErr`.

## Main declarations

- `Papers.arxiv_2601_07862.cfPeriodMatrix`, `Papers.arxiv_2601_07862.cfPeriodMatrix_def`,
  `Papers.arxiv_2601_07862.cfPeriodMatrix_eq_entries`,
  `Papers.arxiv_2601_07862.det_cfPeriodMatrix`,
  `Papers.arxiv_2601_07862.cfPeriodMatrix_mulVec_eig`,
  `Papers.arxiv_2601_07862.cfPeriodMatrix_transpose_mulVec_leftEig`,
  `Papers.arxiv_2601_07862.cfPeriodMatrix_mulVec_conv`,
  `Papers.arxiv_2601_07862.cfShiftedErrMatrix`,
  `Papers.arxiv_2601_07862.cfShiftedErrMatrix_def`,
  `Papers.arxiv_2601_07862.cfShiftedErrMatrix_mulVec_err_pair`,
  `Papers.arxiv_2601_07862.cfShiftedErrMatrix_eq_transpose_cfPeriodMatrix`,
  `Papers.arxiv_2601_07862.cfShiftedErrMatrix_eigen_identities`,
  `Papers.arxiv_2601_07862.cfErr_geom_proof1_matrix`,
  `Papers.arxiv_2601_07862.cfErr_geom_proof1_shifted_matrix`
- `Papers.arxiv_2601_07862.cfVieta_relations`, `Papers.arxiv_2601_07862.lemma1_periodUnit_conj`,
  `Papers.arxiv_2601_07862.eq_error_expand`, `Papers.arxiv_2601_07862.cfErr_pred_two_eq`,
  `Papers.arxiv_2601_07862.cfErr_pred_one_eq`,
  `Papers.arxiv_2601_07862.cfErr_geom_proof2_vieta`
- `Papers.arxiv_2601_07862.cfErr_eq_neg_one_pow_div_cfIter`,
  `Papers.arxiv_2601_07862.completeQuot_den_period_scale`,
  `Papers.arxiv_2601_07862.cfErr_geom_proof3_completeQuot`,
  `Papers.arxiv_2601_07862.cfErr_geom_ratio_eq`,
  `Papers.arxiv_2601_07862.cfErr_geom_ratio_eq_conj`
- `Papers.arxiv_2601_07862.theorem3_cfErr_geom_decomposition`,
  `Papers.arxiv_2601_07862.weightedErrorSum`, `Papers.arxiv_2601_07862.weightedErrorSum_def`,
  `Papers.arxiv_2601_07862.subErrorSum`, `Papers.arxiv_2601_07862.subErrorSum_def`,
  `Papers.arxiv_2601_07862.subErrorSumZ`, `Papers.arxiv_2601_07862.subErrorSumZ_def`,
  `Papers.arxiv_2601_07862.summable_subErrorSum`,
  `Papers.arxiv_2601_07862.summable_weightedErrorSum`,
  `Papers.arxiv_2601_07862.theorem4_subErrorSumZ_eq`,
  `Papers.arxiv_2601_07862.subErrorSum_eq_of_lt`,
  `Papers.arxiv_2601_07862.subErrorSum_last_eq`,
  `Papers.arxiv_2601_07862.weightedErrorSum_eq_sum_subErrorSum`,
  `Papers.arxiv_2601_07862.subErrorSum_mem_adjoin`,
  `Papers.arxiv_2601_07862.weightedErrorSum_mem_adjoin`
- `Papers.arxiv_2601_07862.isPurelyPeriodicWith_of_err_eq_neg_one_pow_div_periodDen`,
  `Papers.arxiv_2601_07862.isQuadraticIrrational_of_geom_cfErr`

## Source correspondence

All references are to `FQtemplate25g.tex` (`arXiv:2601.07862v2`,
updated `2026-08-03`, Section 2, lines 254–778):
- Theorem `\label{th3}` (lines 261–266):
  `Papers.arxiv_2601_07862.theorem3_cfErr_geom_decomposition`.
- Series `f_ξ(s)` `\label{eq:second}` and `β_k(s)` (lines 274–300):
  `Papers.arxiv_2601_07862.weightedErrorSum`, `Papers.arxiv_2601_07862.subErrorSum`,
  `Papers.arxiv_2601_07862.subErrorSumZ`,
  `Papers.arxiv_2601_07862.weightedErrorSum_eq_sum_subErrorSum`.
- Theorem `\label{th4}` (Theorem 2.3, lines 303–311, 734–747):
  `Papers.arxiv_2601_07862.theorem4_subErrorSumZ_eq`,
  `Papers.arxiv_2601_07862.subErrorSum_eq_of_lt`,
  `Papers.arxiv_2601_07862.subErrorSum_last_eq`.
- Corollary (lines 749–769): `Papers.arxiv_2601_07862.weightedErrorSum_mem_adjoin`,
  `Papers.arxiv_2601_07862.subErrorSum_mem_adjoin`.
- Subsection 2.1 (lines 323–493; `M_r` at lines 347–378): `Papers.arxiv_2601_07862.cfPeriodMatrix`
  through `Papers.arxiv_2601_07862.cfErr_geom_proof1_shifted_matrix`.
- Subsection 2.2 (`\label{lm1}`, lines 501–624):
  `Papers.arxiv_2601_07862.cfVieta_relations` through
  `Papers.arxiv_2601_07862.cfErr_geom_proof2_vieta`.
- Subsection 2.3 and Corollary 2.5 (lines 627–729):
  `Papers.arxiv_2601_07862.cfErr_eq_neg_one_pow_div_cfIter` through
  `Papers.arxiv_2601_07862.cfErr_geom_ratio_eq_conj`.
- Supplementary converse criteria:
  `Papers.arxiv_2601_07862.isPurelyPeriodicWith_of_err_eq_neg_one_pow_div_periodDen`,
  `Papers.arxiv_2601_07862.isQuadraticIrrational_of_geom_cfErr`.
-/

public section

namespace Papers.arxiv_2601_07862

open Filter Matrix PaperLib Topology
open scoped Matrix

private lemma cfNumZ_pred_nat_eq {ξ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    cfNumZ ξ ((N : ℤ) - 1) = Dynamics.convNumPred ξ N ∧
      cfNumZ ξ ((N : ℤ) - 2) = Dynamics.convNumPred ξ (N - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine ⟨?_, ?_⟩
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, cfNumZ_natCast,
      Dynamics.convNumPred_succ]
  · cases m with
    | zero => simp
    | succ k =>
      rw [show ((k + 1 + 1 : ℕ) : ℤ) - 2 = (k : ℤ) by omega, cfNumZ_natCast,
        show k + 1 + 1 - 1 = k + 1 by omega, Dynamics.convNumPred_succ]

private lemma cfDenZ_pred_nat_eq {ξ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    cfDenZ ξ ((N : ℤ) - 1) = (Dynamics.convDenPred ξ N : ℤ) ∧
      cfDenZ ξ ((N : ℤ) - 2) = (Dynamics.convDenPred ξ (N - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine ⟨?_, ?_⟩
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, cfDenZ_natCast,
      Dynamics.convDenPred_succ]
  · cases m with
    | zero => simp
    | succ k =>
      rw [show ((k + 1 + 1 : ℕ) : ℤ) - 2 = (k : ℤ) by omega, cfDenZ_natCast,
        show k + 1 + 1 - 1 = k + 1 by omega, Dynamics.convDenPred_succ]

private lemma periodUnit_eq_cfDenZ {ξ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    Real.periodUnit ξ N =
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ) := by
  obtain ⟨h1, h2⟩ := cfDenZ_pred_nat_eq (ξ := ξ) hN
  rw [Real.periodUnit_def, h1, h2]
  norm_cast

private lemma cfNumZ_mul_cfDenZ_pred_sub_rev {ξ : ℝ} (hξ : Irrational ξ) {N : ℕ} (hN : 1 ≤ N) :
    cfNumZ ξ ((N : ℤ) - 1) * cfDenZ ξ ((N : ℤ) - 2) -
      cfDenZ ξ ((N : ℤ) - 1) * cfNumZ ξ ((N : ℤ) - 2) = (-1 : ℤ) ^ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hdet := cfNumZ_mul_cfDenZ_pred_sub hξ m
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
    show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by omega, pow_succ]
  linear_combination -hdet

private lemma map_intCast_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 1. Period Matrix and Matrix Proof (`FQtemplate25g.tex`, lines 323–493) -/

section MatrixProof

/-- The `2 × 2` integer period matrix `R = ∏_{j=0}^{N-1} [[a_j, 1], [1, 0]]` of `ξ : ℝ`. -/
noncomputable def cfPeriodMatrix (ξ : ℝ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  GenContFract.continuantMatrix ((List.range N).map fun j ↦ Dynamics.cfPartQuot ξ j)

/-- Definitional formula for `cfPeriodMatrix ξ N`. -/
theorem cfPeriodMatrix_def (ξ : ℝ) (N : ℕ) :
    cfPeriodMatrix ξ N =
      GenContFract.continuantMatrix ((List.range N).map fun j ↦ Dynamics.cfPartQuot ξ j) := by
  rfl

/-- Explicit convergent-entry formula for `cfPeriodMatrix ξ N`. -/
theorem cfPeriodMatrix_eq_entries {ξ : ℝ} (hξ : Irrational ξ) (N : ℕ) :
    cfPeriodMatrix ξ N = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => cfNumZ ξ ((N : ℤ) - 1)
      | 0, 1 => cfNumZ ξ ((N : ℤ) - 2)
      | 1, 0 => cfDenZ ξ ((N : ℤ) - 1)
      | 1, 1 => cfDenZ ξ ((N : ℤ) - 2) := by
  induction N with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cfPeriodMatrix_def]
  | succ n ih =>
    rw [cfPeriodMatrix_def, List.range_succ, List.map_append, List.map_singleton,
      GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_singleton,
      ← cfPeriodMatrix_def, ih]
    have hnum := cfNumZ_recurrence ξ (Int.natCast_nonneg n)
    have hden := cfDenZ_recurrence hξ (Int.natCast_nonneg n)
    rw [cfCoeff_natCast] at hnum hden
    ext i j
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
        GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one]
    · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, hnum]; ring
    · rw [show ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 by omega]; ring
    · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, hden]; ring
    · rw [show ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 by omega]; ring

@[simp]
theorem cfPeriodMatrix_zero_zero {ξ : ℝ} (hξ : Irrational ξ) (N : ℕ) :
    cfPeriodMatrix ξ N 0 0 = cfNumZ ξ ((N : ℤ) - 1) := by
  rw [cfPeriodMatrix_eq_entries hξ N]; rfl

@[simp]
theorem cfPeriodMatrix_zero_one {ξ : ℝ} (hξ : Irrational ξ) (N : ℕ) :
    cfPeriodMatrix ξ N 0 1 = cfNumZ ξ ((N : ℤ) - 2) := by
  rw [cfPeriodMatrix_eq_entries hξ N]; rfl

@[simp]
theorem cfPeriodMatrix_one_zero {ξ : ℝ} (hξ : Irrational ξ) (N : ℕ) :
    cfPeriodMatrix ξ N 1 0 = cfDenZ ξ ((N : ℤ) - 1) := by
  rw [cfPeriodMatrix_eq_entries hξ N]; rfl

@[simp]
theorem cfPeriodMatrix_one_one {ξ : ℝ} (hξ : Irrational ξ) (N : ℕ) :
    cfPeriodMatrix ξ N 1 1 = cfDenZ ξ ((N : ℤ) - 2) := by
  rw [cfPeriodMatrix_eq_entries hξ N]; rfl

/-- Determinant identity `det (cfPeriodMatrix ξ N) = (-1) ^ N`. -/
@[simp]
theorem det_cfPeriodMatrix (ξ : ℝ) (N : ℕ) :
    (cfPeriodMatrix ξ N).det = (-1 : ℤ) ^ N := by
  rw [cfPeriodMatrix_def, GenContFract.det_continuantMatrix, List.length_map, List.length_range]

/-- Right eigenvector identity `R *ᵥ ![ξ, 1] = Real.periodUnit ξ N • ![ξ, 1]` for purely
`N`-periodic `ξ`. -/
theorem cfPeriodMatrix_mulVec_eig {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N) :
    (cfPeriodMatrix ξ N).map (Int.cast : ℤ → ℝ) *ᵥ ![ξ, 1] =
      Real.periodUnit ξ N • ![ξ, 1] := by
  have hu_pos : 0 < Real.periodUnit ξ N := zero_lt_one.trans (Real.one_lt_periodUnit h)
  have hden : Real.periodUnit ξ N =
      ξ * (Dynamics.convDenPred ξ N : ℝ) + (Dynamics.convDenPred ξ (N - 1) : ℝ) := by
    rw [Real.periodUnit_def]; ring
  have hnum_eq := congrArg (· * Real.periodUnit ξ N) h.mobius_eq
  rw [← hden, div_mul_cancel₀ _ hu_pos.ne'] at hnum_eq
  obtain ⟨hn1, hn2⟩ := cfNumZ_pred_nat_eq (ξ := ξ) h.period_pos
  obtain ⟨hd1, hd2⟩ := cfDenZ_pred_nat_eq (ξ := ξ) h.period_pos
  ext i
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      cfPeriodMatrix_zero_zero h.irrational N, cfPeriodMatrix_zero_one h.irrational N,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul, hn1, hn2]
    linarith
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      cfPeriodMatrix_one_zero h.irrational N, cfPeriodMatrix_one_one h.irrational N,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul, hd1, hd2]
    rw [Real.periodUnit_def]
    push_cast
    ring

/-- Left eigenvector identity `Rᵀ *ᵥ ![1, -ξ] = ((-1) ^ N / Real.periodUnit ξ N) • ![1, -ξ]`
for purely `N`-periodic `ξ`. -/
theorem cfPeriodMatrix_transpose_mulVec_leftEig {ξ : ℝ} {N : ℕ}
    (h : Real.IsPurelyPeriodicWith ξ N) :
    (cfPeriodMatrix ξ N).transpose.map (Int.cast : ℤ → ℝ) *ᵥ ![1, -ξ] =
      ((-1 : ℝ) ^ N / Real.periodUnit ξ N) • ![1, -ξ] := by
  have hu_pos : 0 < Real.periodUnit ξ N := zero_lt_one.trans (Real.one_lt_periodUnit h)
  have heig0 := congrFun (cfPeriodMatrix_mulVec_eig h) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    cfPeriodMatrix_zero_zero h.irrational N, cfPeriodMatrix_zero_one h.irrational N,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at heig0
  have hu_eq := periodUnit_eq_cfDenZ (ξ := ξ) h.period_pos
  have hdetR : (cfNumZ ξ ((N : ℤ) - 1) : ℝ) * (cfDenZ ξ ((N : ℤ) - 2) : ℝ) -
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (cfNumZ ξ ((N : ℤ) - 2) : ℝ) = (-1 : ℝ) ^ N := by
    exact_mod_cast cfNumZ_mul_cfDenZ_pred_sub_rev h.irrational h.period_pos
  have hrow0 : (cfNumZ ξ ((N : ℤ) - 1) : ℝ) - ξ * (cfDenZ ξ ((N : ℤ) - 1) : ℝ) =
      (-1 : ℝ) ^ N / Real.periodUnit ξ N := by
    rw [eq_div_iff hu_pos.ne']
    linear_combination hdetR + (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * heig0 +
      (cfNumZ ξ ((N : ℤ) - 1) : ℝ) * hu_eq
  have hrow1 : (cfNumZ ξ ((N : ℤ) - 2) : ℝ) - ξ * (cfDenZ ξ ((N : ℤ) - 2) : ℝ) =
      ((-1 : ℝ) ^ N / Real.periodUnit ξ N) * -ξ := by
    linear_combination -ξ * hrow0 + heig0 + ξ * hu_eq
  ext i
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.transpose_apply, cfPeriodMatrix_zero_zero h.irrational N,
      cfPeriodMatrix_one_zero h.irrational N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    linear_combination hrow0
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.transpose_apply, cfPeriodMatrix_zero_one h.irrational N,
      cfPeriodMatrix_one_one h.irrational N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    linear_combination hrow1

/-- Convergent-pair shift identity `R *ᵥ ![h_n, k_n] = ![h_{n+N}, k_{n+N}]` for purely
`N`-periodic `ξ` and all `n ≥ -1`. -/
theorem cfPeriodMatrix_mulVec_conv {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {n : ℤ} (hn : -1 ≤ n) :
    cfPeriodMatrix ξ N *ᵥ ![cfNumZ ξ n, cfDenZ ξ n] =
      ![cfNumZ ξ (n + N), cfDenZ ξ (n + N)] := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n + 1)
  have hnm : n = (m : ℤ) - 1 := by omega
  have hlist : (List.range (N + m)).map (fun j ↦ Dynamics.cfPartQuot ξ j) =
      (List.range N).map (fun j ↦ Dynamics.cfPartQuot ξ j) ++
        (List.range m).map (fun j ↦ Dynamics.cfPartQuot ξ j) := by
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, Nat.add_comm N j]
    exact h.period_eq j
  have hmat : cfPeriodMatrix ξ (N + m) = cfPeriodMatrix ξ N * cfPeriodMatrix ξ m := by
    rw [cfPeriodMatrix_def, hlist, GenContFract.continuantMatrix_append, ← cfPeriodMatrix_def,
      ← cfPeriodMatrix_def]
  have hcol : ∀ k : ℕ, cfPeriodMatrix ξ k *ᵥ ![1, 0] =
      ![cfNumZ ξ ((k : ℤ) - 1), cfDenZ ξ ((k : ℤ) - 1)] := fun k ↦ by
    ext i
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.irrational]
  have hcol0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M *ᵥ ![1, 0]) hmat
  rw [hcol (N + m), ← Matrix.mulVec_mulVec, hcol m, ← hnm,
    show ((N + m : ℕ) : ℤ) - 1 = n + N by omega] at hcol0
  exact hcol0.symm

/-- Cyclic period error matrix `M_r = A_{r+N} ⋯ A_{r+1}` from Subsection 2.1 (`FQtemplate25g.tex`,
lines 347–378), formalized as `((List.range N).reverse.map fun j ↦ S(a_{r+1+j})).prod`. -/
noncomputable def cfShiftedErrMatrix (ξ : ℝ) (N : ℕ) (r : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((List.range N).reverse.map
    fun j : ℕ ↦ GenContFract.simpStepMatrix (cfCoeff ξ (r + 1 + (j : ℤ)))).prod

/-- Definitional formula for `cfShiftedErrMatrix ξ N r`. -/
theorem cfShiftedErrMatrix_def (ξ : ℝ) (N : ℕ) (r : ℤ) :
    cfShiftedErrMatrix ξ N r =
      ((List.range N).reverse.map
        fun j : ℕ ↦ GenContFract.simpStepMatrix (cfCoeff ξ (r + 1 + (j : ℤ)))).prod := by
  rfl

/-- Exact transition identity for consecutive error pairs under `cfShiftedErrMatrix ξ N r`:
for purely `N`-periodic `ξ`, `m : ℕ`, and `r ≥ -1`,
`cfShiftedErrMatrix ξ N r *ᵥ ![ε_{mN+r}, ε_{mN+r-1}] = ![ε_{(m+1)N+r}, ε_{(m+1)N+r-1}]`. -/
theorem cfShiftedErrMatrix_mulVec_err_pair {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (m : ℕ) {r : ℤ} (hr : -1 ≤ r) :
    (cfShiftedErrMatrix ξ N r).map (Int.cast : ℤ → ℝ) *ᵥ
        ![cfErr ξ (m * N + r), cfErr ξ (m * N + r - 1)] =
      ![cfErr ξ (((m + 1 : ℕ) : ℤ) * N + r), cfErr ξ (((m + 1 : ℕ) : ℤ) * N + r - 1)] := by
  have hgen : ∀ k : ℕ,
      (((List.range k).reverse.map
        fun j : ℕ ↦ GenContFract.simpStepMatrix (cfCoeff ξ (r + 1 + (j : ℤ)))).prod).map
          (Int.cast : ℤ → ℝ) *ᵥ ![cfErr ξ (m * N + r), cfErr ξ (m * N + r - 1)] =
        ![cfErr ξ (m * N + r + k), cfErr ξ (m * N + r + k - 1)] := by
    intro k
    induction k with
    | zero =>
      simp [Matrix.one_mulVec]
    | succ k ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, map_intCast_mul, ← Matrix.mulVec_mulVec, ih]
      have hmN : (0 : ℤ) ≤ (m : ℤ) * N := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg N)
      have hidx : 0 ≤ (m : ℤ) * N + r + k + 1 := by omega
      have hrec := cfErr_recurrence h.irrational hidx
      obtain ⟨r0, hr0⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r + 1)
      have ha_eq : cfCoeff ξ (m * N + r + k + 1) = cfCoeff ξ (r + 1 + (k : ℤ)) := by
        rw [show (m : ℤ) * N + r + k + 1 = ((m * N + (r0 + k) : ℕ) : ℤ) by omega,
          show r + 1 + (k : ℤ) = ((r0 + k : ℕ) : ℤ) by omega,
          cfCoeff_natCast, cfCoeff_natCast, Nat.add_comm (m * N) (r0 + k)]
        exact h.add_mul m (r0 + k)
      rw [ha_eq, show (m : ℤ) * N + r + k + 1 - 1 = (m : ℤ) * N + r + k by omega,
        show (m : ℤ) * N + r + k + 1 - 2 = (m : ℤ) * N + r + k - 1 by omega] at hrec
      ext i
      rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul]
        rw [show (m : ℤ) * N + r + ((k + 1 : ℕ) : ℤ) = (m : ℤ) * N + r + k + 1 by omega, hrec]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero, one_mul,
          zero_mul, add_zero]
        rw [show (m : ℤ) * N + r + ((k + 1 : ℕ) : ℤ) - 1 = (m : ℤ) * N + r + k by omega]
  have hN := hgen N
  rw [cfShiftedErrMatrix_def]
  rw [show (((m + 1 : ℕ) : ℤ) * N + r) = (m : ℤ) * N + r + (N : ℤ) by push_cast; ring,
    show (m : ℤ) * N + r + (N : ℤ) - 1 = (m : ℤ) * N + r + (N : ℤ) - 1 by rfl]
  exact hN

private lemma isPurelyPeriodicWith_cfIter {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (s : ℕ) : Real.IsPurelyPeriodicWith (Dynamics.cfIter ξ s) N := by
  refine ⟨Dynamics.irrational_cfIter h.irrational s, h.period_pos, fun n ↦ ?_⟩
  rw [← Dynamics.cfPartQuot_add, ← Dynamics.cfPartQuot_add, show s + (n + N) = (s + n) + N by omega]
  exact h.period_eq (s + n)

private lemma prod_range_cfIter_shift {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (s : ℕ) :
    ∏ i ∈ Finset.range N, Dynamics.cfIter ξ (s + i) = Real.periodUnit ξ N := by
  rw [Real.periodUnit_eq_prod_cfIter h]
  induction s with
  | zero => simp
  | succ k ih =>
    have hne : Dynamics.cfIter ξ k ≠ 0 :=
      (Dynamics.irrational_cfIter h.irrational k).ne_zero
    have h1 : (∏ i ∈ Finset.range N, Dynamics.cfIter ξ (k + 1 + i)) * Dynamics.cfIter ξ k =
        ∏ i ∈ Finset.range (N + 1), Dynamics.cfIter ξ (k + i) := by
      rw [Finset.prod_range_succ' (fun i ↦ Dynamics.cfIter ξ (k + i)) N, add_zero]
      exact congrArg (· * Dynamics.cfIter ξ k) (Finset.prod_congr rfl fun i _ ↦ by
        rw [Nat.add_assoc, Nat.add_comm 1 i])
    have h2 : ∏ i ∈ Finset.range (N + 1), Dynamics.cfIter ξ (k + i) =
        (∏ i ∈ Finset.range N, Dynamics.cfIter ξ (k + i)) * Dynamics.cfIter ξ k := by
      rw [Finset.prod_range_succ, h.cfIter_add_period k]
    exact mul_right_cancel₀ hne (h1.trans (h2.trans (by rw [ih])))

private lemma periodUnit_cfIter_eq {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (s : ℕ) : Real.periodUnit (Dynamics.cfIter ξ s) N = Real.periodUnit ξ N := by
  have hper_s := isPurelyPeriodicWith_cfIter h s
  rw [Real.periodUnit_eq_prod_cfIter hper_s]
  simpa [Dynamics.cfIter_add] using prod_range_cfIter_shift h s

/-- Identification
`cfShiftedErrMatrix ξ N r = (cfPeriodMatrix (Dynamics.cfIter ξ (r + 1).toNat) N)ᵀ`
for `-1 ≤ r : ℤ`. -/
theorem cfShiftedErrMatrix_eq_transpose_cfPeriodMatrix (ξ : ℝ) (N : ℕ) {r : ℤ} (hr : -1 ≤ r) :
    cfShiftedErrMatrix ξ N r =
      (cfPeriodMatrix (Dynamics.cfIter ξ (r + 1).toNat) N).transpose := by
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r + 1)
  have hs_nat : (r + 1).toNat = s := by omega
  rw [hs_nat, cfPeriodMatrix_def, GenContFract.transpose_continuantMatrix,
    GenContFract.continuantMatrix_def, cfShiftedErrMatrix_def, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply]
  rw [show r + 1 + (j : ℤ) = ((s + j : ℕ) : ℤ) by omega, cfCoeff_natCast,
    Dynamics.cfPartQuot_add]

/-- Right and left spectral identities for `cfShiftedErrMatrix ξ N r`:
`E *ᵥ ![1, -β] = λ₂ • ![1, -β]` and `![β, 1] ᵥ* E = u • ![β, 1]` where
`β = Dynamics.cfIter ξ (r + 1).toNat` and `u = Real.periodUnit ξ N`. -/
theorem cfShiftedErrMatrix_eigen_identities {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {r : ℤ} (hr : -1 ≤ r) :
    let β : ℝ := Dynamics.cfIter ξ (r + 1).toNat
    let u : ℝ := Real.periodUnit ξ N
    (cfShiftedErrMatrix ξ N r).map (Int.cast : ℤ → ℝ) *ᵥ ![1, -β] =
        ((-1 : ℝ) ^ N / u) • ![1, -β] ∧
      ![β, 1] ᵥ* (cfShiftedErrMatrix ξ N r).map (Int.cast : ℤ → ℝ) = u • ![β, 1] := by
  dsimp only
  set s : ℕ := (r + 1).toNat
  set β : ℝ := Dynamics.cfIter ξ s
  have hβ : Real.IsPurelyPeriodicWith β N := isPurelyPeriodicWith_cfIter h s
  have hu_eq : Real.periodUnit β N = Real.periodUnit ξ N := periodUnit_cfIter_eq h s
  have hE : cfShiftedErrMatrix ξ N r = (cfPeriodMatrix β N).transpose :=
    cfShiftedErrMatrix_eq_transpose_cfPeriodMatrix ξ N hr
  refine ⟨?_, ?_⟩
  · rw [hE, ← hu_eq]
    exact cfPeriodMatrix_transpose_mulVec_leftEig hβ
  · have htr : ((cfShiftedErrMatrix ξ N r).map (Int.cast : ℤ → ℝ)).transpose =
        (cfPeriodMatrix β N).map (Int.cast : ℤ → ℝ) := by
      rw [hE]
      ext i j; rfl
    rw [← Matrix.mulVec_transpose, htr, ← hu_eq]
    exact cfPeriodMatrix_mulVec_eig hβ

/-- **Proof 1 (Matrix approach, via left eigenvector of `M_N`)**: for purely `N`-periodic `ξ` and
`-1 ≤ n : ℤ`, `cfErr ξ (n + N) = ((-1) ^ N / Real.periodUnit ξ N) * cfErr ξ n`. -/
theorem cfErr_geom_proof1_matrix {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {n : ℤ} (hn : -1 ≤ n) :
    cfErr ξ (n + N) = ((-1 : ℝ) ^ N / Real.periodUnit ξ N) * cfErr ξ n := by
  have hconv : (cfPeriodMatrix ξ N).map (Int.cast : ℤ → ℝ) *ᵥ ![((cfNumZ ξ n : ℤ) : ℝ),
      ((cfDenZ ξ n : ℤ) : ℝ)] =
      ![((cfNumZ ξ (n + N) : ℤ) : ℝ), ((cfDenZ ξ (n + N) : ℤ) : ℝ)] := by
    have hZ := cfPeriodMatrix_mulVec_conv h hn
    ext i
    have hi := congrFun hZ i
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrArg (Int.cast : ℤ → ℝ) hi
  have hdot : ![1, -ξ] ⬝ᵥ ![((cfNumZ ξ (n + N) : ℤ) : ℝ), ((cfDenZ ξ (n + N) : ℤ) : ℝ)] =
      (((cfPeriodMatrix ξ N).transpose.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, -ξ]) ⬝ᵥ
        ![((cfNumZ ξ n : ℤ) : ℝ), ((cfDenZ ξ n : ℤ) : ℝ)] := by
    rw [← hconv]
    have htr : (cfPeriodMatrix ξ N).transpose.map (Int.cast : ℤ → ℝ) =
        ((cfPeriodMatrix ξ N).map (Int.cast : ℤ → ℝ)).transpose := by ext i j; rfl
    rw [htr, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [cfPeriodMatrix_transpose_mulVec_leftEig h, smul_dotProduct] at hdot
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, smul_eq_mul] at hdot
  rw [cfErr_def, cfErr_def]
  linear_combination hdot

/-- **Proof 1 (Matrix approach, via reversed shifted period matrix `cfShiftedErrMatrix`)**: for
purely `N`-periodic `ξ`, `m : ℕ`, and `-1 ≤ r : ℤ`, the `λ₁`-component of `![ε_r, ε_{r-1}]`
vanishes by `cfErr_tendsto_zero`, yielding
`cfErr ξ (m * N + r) = cfErr ξ r * ((-1) ^ N / Real.periodUnit ξ N) ^ m`. -/
theorem cfErr_geom_proof1_shifted_matrix {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (m : ℕ) {r : ℤ} (hr : -1 ≤ r) :
    cfErr ξ ((m : ℤ) * N + r) =
      cfErr ξ r * ((-1 : ℝ) ^ N / Real.periodUnit ξ N) ^ m := by
  set E : Matrix (Fin 2) (Fin 2) ℝ := (cfShiftedErrMatrix ξ N r).map (Int.cast : ℤ → ℝ)
  set s : ℕ := (r + 1).toNat
  set β : ℝ := Dynamics.cfIter ξ s
  set u : ℝ := Real.periodUnit ξ N
  set V : ℕ → Fin 2 → ℝ := fun k ↦ ![cfErr ξ ((k : ℤ) * N + r), cfErr ξ ((k : ℤ) * N + r - 1)]
  have hstep : ∀ k : ℕ, V (k + 1) = E *ᵥ V k := fun k ↦
    (cfShiftedErrMatrix_mulVec_err_pair h k hr).symm
  obtain ⟨_, hleft⟩ := cfShiftedErrMatrix_eigen_identities h hr
  have hdot_step : ∀ k : ℕ, ![β, 1] ⬝ᵥ V (k + 1) = u * (![β, 1] ⬝ᵥ V k) := fun k ↦ by
    rw [hstep k, Matrix.dotProduct_mulVec, hleft, smul_dotProduct, smul_eq_mul]
  have hdot_pow : ∀ k : ℕ, ![β, 1] ⬝ᵥ V k = u ^ k * (![β, 1] ⬝ᵥ V 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hdot_step k, ih, pow_succ']; ring
  have hV_tend : Tendsto (fun k : ℕ ↦ ![β, 1] ⬝ᵥ V k) atTop (𝓝 0) := by
    have htend : ∀ c : ℕ, 1 ≤ c → c ≤ 2 →
        Tendsto (fun k : ℕ ↦ cfErr ξ (((k + 2 : ℕ) : ℤ) * N + r + 1 - c)) atTop (𝓝 0) := by
      intro c hc1 hc2
      have hsub : Tendsto (fun k : ℕ ↦
          cfErr ξ ((k + 2) * N + (r + 1).toNat - c : ℕ)) atTop (𝓝 0) :=
        (cfErr_tendsto_zero h.irrational).comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by
          have hkN : k + 2 ≤ (k + 2) * N := Nat.le_mul_of_pos_right (k + 2) h.period_pos
          omega⟩)
      refine hsub.congr fun k ↦ ?_
      have h2N : 2 ≤ (k + 2) * N := by nlinarith [h.period_pos]
      have hs_eq : ((r + 1).toNat : ℤ) = r + 1 := Int.toNat_of_nonneg (by omega)
      congr 1; omega
    have hshift : Tendsto (fun k : ℕ ↦ ![β, 1] ⬝ᵥ V (k + 2)) atTop (𝓝 0) := by
      have h0 := htend 1 le_rfl (by omega)
      have h1 := htend 2 (by omega) le_rfl
      have hcomb := (tendsto_const_nhds (x := β).mul h0).add h1
      rw [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun k ↦ ?_
      simp only [dotProduct, Fin.sum_univ_two, V, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
    exact (tendsto_add_atTop_iff_nat 2).mp hshift
  have hdot0 : ![β, 1] ⬝ᵥ V 0 = 0 := by
    by_contra hc
    have hu1 : 1 < u := Real.one_lt_periodUnit h
    have hpos : 0 < |![β, 1] ⬝ᵥ V 0| := abs_pos.mpr hc
    have hbound : ∀ k : ℕ, |![β, 1] ⬝ᵥ V 0| ≤ |![β, 1] ⬝ᵥ V k| := fun k ↦ by
      rw [hdot_pow k, abs_mul, abs_pow, abs_of_pos (zero_lt_one.trans hu1)]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hu1.le)
    have hlim_abs := hV_tend.abs
    rw [abs_zero] at hlim_abs
    exact lt_irrefl 0 (hpos.trans_le (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_abs hbound))
  have hV0_eig : V 0 = cfErr ξ r • ![1, -β] := by
    have hdot_eq : β * cfErr ξ r + cfErr ξ (r - 1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_two, V] using hdot0
    ext i
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · simp [V]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, V,
        Nat.cast_zero, zero_mul, zero_add]
      linarith
  obtain ⟨hright, _⟩ := cfShiftedErrMatrix_eigen_identities h hr
  have hVm : ∀ k : ℕ, V k = (cfErr ξ r * ((-1 : ℝ) ^ N / u) ^ k) • ![1, -β] := by
    intro k
    induction k with
    | zero => simpa using hV0_eig
    | succ k ih =>
      rw [hstep k, ih, Matrix.mulVec_smul, hright, smul_smul, pow_succ]
      congr 1
      ring
  have hres := congrFun (hVm m) 0
  simpa [V] using hres

end MatrixProof

/-! ### 2. Proof 2: Algebraic Conjugation and Vieta (`FQtemplate25g.tex`, lines 501–624) -/

section VietaProof

/-- Vieta's sum and product formulas for a purely `N`-periodic quadratic irrational `ξ` and its
Galois conjugate `hqi.conj`. -/
theorem cfVieta_relations {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (hqi : Real.IsQuadraticIrrational ξ) :
    ξ * hqi.conj = -(cfNumZ ξ ((N : ℤ) - 2) : ℝ) / (cfDenZ ξ ((N : ℤ) - 1) : ℝ) ∧
      ξ + hqi.conj =
        ((cfNumZ ξ ((N : ℤ) - 1) : ℝ) - (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) /
          (cfDenZ ξ ((N : ℤ) - 1) : ℝ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h.period_pos
  set A : ℤ := cfDenZ ξ ((N : ℤ) - 1)
  set B : ℤ := cfDenZ ξ ((N : ℤ) - 2) - cfNumZ ξ ((N : ℤ) - 1)
  set C : ℤ := -cfNumZ ξ ((N : ℤ) - 2)
  obtain ⟨hn1, hn2⟩ := cfNumZ_pred_nat_eq (ξ := ξ) h.period_pos
  obtain ⟨hd1, hd2⟩ := cfDenZ_pred_nat_eq (ξ := ξ) h.period_pos
  have hA_ne : A ≠ 0 := by
    dsimp only [A]
    rw [hd1, hm, Dynamics.convDenPred_succ]
    exact_mod_cast Nat.ne_of_gt (Dynamics.one_le_convDen h.irrational m)
  have hquad : (A : ℝ) * ξ ^ 2 + B * ξ + C = 0 := by
    dsimp only [A, B, C]
    rw [hn1, hn2, hd1, hd2]
    push_cast
    linear_combination h.quad_eq_zero
  refine ⟨?_, ?_⟩
  · rw [hqi.mul_conj hA_ne hquad]
    dsimp only [A, C]
    push_cast
    rfl
  · rw [hqi.add_conj hA_ne hquad]
    dsimp only [A, B]
    push_cast
    ring

/-- **Lemma 1**: for purely `N`-periodic `ξ` with quadratic conjugate `hqi.conj`,
`u = k_{N-1} ξ + k_{N-2}` and `ū = k_{N-1} ξ̄ + k_{N-2}` satisfy `u * ū = (-1)^N`, `1 < |u|`,
and `|ū| < 1`. -/
theorem lemma1_periodUnit_conj {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (hqi : Real.IsQuadraticIrrational ξ) :
    let u := Real.periodUnit ξ N
    let uConj := (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)
    u * uConj = (-1 : ℝ) ^ N ∧ 1 < |u| ∧ |uConj| < 1 := by
  dsimp only
  obtain ⟨hd1, hd2⟩ := cfDenZ_pred_nat_eq (ξ := ξ) h.period_pos
  have hprod : Real.periodUnit ξ N *
      ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) =
      (-1 : ℝ) ^ N := by
    rw [hd1, hd2]
    push_cast
    exact Real.periodUnit_mul_conj h hqi
  have hu1 : 1 < |Real.periodUnit ξ N| := by
    have hu := Real.one_lt_periodUnit h
    rwa [abs_of_pos (zero_lt_one.trans hu)]
  have hprod_abs : |Real.periodUnit ξ N| *
      |(cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)| = 1 := by
    rw [← abs_mul, hprod, abs_pow, abs_neg, abs_one, one_pow]
  have huConj_lt :
      |(cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)| < 1 := by
    nlinarith [abs_nonneg ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj +
      (cfDenZ ξ ((N : ℤ) - 2) : ℝ))]
  exact ⟨hprod, hu1, huConj_lt⟩

/-- **Error expansion**: for purely `N`-periodic `ξ` and `-1 ≤ n : ℤ`,
`ε_{n+N} = ε_{N-1} * h_n + ε_{N-2} * k_n`. -/
theorem eq_error_expand {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {n : ℤ} (hn : -1 ≤ n) :
    cfErr ξ (n + N) =
      cfErr ξ ((N : ℤ) - 1) * (cfNumZ ξ n : ℝ) + cfErr ξ ((N : ℤ) - 2) * (cfDenZ ξ n : ℝ) := by
  have hconv := cfPeriodMatrix_mulVec_conv h hn
  have h0 := congrArg (Int.cast : ℤ → ℝ) (congrFun hconv 0)
  have h1 := congrArg (Int.cast : ℤ → ℝ) (congrFun hconv 1)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cfPeriodMatrix_zero_zero h.irrational N,
    cfPeriodMatrix_zero_one h.irrational N, cfPeriodMatrix_one_zero h.irrational N,
    cfPeriodMatrix_one_one h.irrational N, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_add, Int.cast_mul] at h0 h1
  simp only [cfErr_def]
  linear_combination -h0 + ξ * h1

/-- Relation `ε_{N-2} = -ξ * ε_{N-1}` for purely `N`-periodic `ξ`. -/
theorem cfErr_pred_two_eq {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N) :
    cfErr ξ ((N : ℤ) - 2) = -ξ * cfErr ξ ((N : ℤ) - 1) := by
  have heig := congrFun (cfPeriodMatrix_transpose_mulVec_leftEig h) 1
  have heig0 := congrFun (cfPeriodMatrix_transpose_mulVec_leftEig h) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.transpose_apply, cfPeriodMatrix_zero_zero h.irrational N,
    cfPeriodMatrix_one_zero h.irrational N, cfPeriodMatrix_zero_one h.irrational N,
    cfPeriodMatrix_one_one h.irrational N, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul] at heig heig0
  rw [cfErr_def, cfErr_def]
  linear_combination heig - (-ξ) * heig0

/-- Evaluation `ε_{N-1} = (-1) ^ N / Real.periodUnit ξ N` for purely `N`-periodic `ξ`. -/
theorem cfErr_pred_one_eq {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N) :
    cfErr ξ ((N : ℤ) - 1) = (-1 : ℝ) ^ N / Real.periodUnit ξ N := by
  have heig0 := congrFun (cfPeriodMatrix_transpose_mulVec_leftEig h) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.transpose_apply, cfPeriodMatrix_zero_zero h.irrational N,
    cfPeriodMatrix_one_zero h.irrational N, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul] at heig0
  rw [cfErr_def]
  linear_combination heig0

/-- **Proof 2 (Vieta / algebraic conjugation approach)**: for purely `N`-periodic `ξ` and
`-1 ≤ n : ℤ`, `cfErr ξ (n + N) = ((-1) ^ N / Real.periodUnit ξ N) * cfErr ξ n`. -/
theorem cfErr_geom_proof2_vieta {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {n : ℤ} (hn : -1 ≤ n) :
    cfErr ξ (n + N) = ((-1 : ℝ) ^ N / Real.periodUnit ξ N) * cfErr ξ n := by
  rw [eq_error_expand h hn, cfErr_pred_two_eq h, cfErr_pred_one_eq h, cfErr_def]
  ring

end VietaProof

/-! ### 3. Proof 3: Complete Quotients and Corollary 2.5 (`FQtemplate25g.tex`, lines 627–729) -/

section CompleteQuotientsProof

/-- Exact complete-quotient formula `ε_n = (-1) ^ (n + 1) / (ξ_{n+1} k_n + k_{n-1})` for
irrational `ξ` and `n : ℕ`. -/
theorem cfErr_eq_neg_one_pow_div_cfIter {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    cfErr ξ n =
      (-1 : ℝ) ^ (n + 1) /
        (Dynamics.cfIter ξ (n + 1) * (cfDenZ ξ n : ℝ) + (cfDenZ ξ ((n : ℤ) - 1) : ℝ)) := by
  have hdist := Dynamics.cfApproxDist_eq_one_div hξ n
  have hsign := Dynamics.cfApproxDist_eq_neg_one_pow_mul hξ n
  have hden_eq : (cfDenZ ξ ((n : ℤ) - 1) : ℝ) = (Dynamics.convDenPred ξ n : ℝ) := by
    cases n with
    | zero => simp
    | succ k =>
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, cfDenZ_natCast,
        Dynamics.convDenPred_succ]
      norm_cast
  have herr_eq : cfErr ξ n = (-1 : ℝ) ^ (n + 1) * Dynamics.cfApproxDist ξ n := by
    rw [cfErr_natCast, hsign, ← mul_assoc, ← pow_add,
      show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
    norm_num
    ring
  rw [herr_eq, hdist, hden_eq, cfDenZ_natCast]
  push_cast
  ring

/-- Period-scaling identity for complete-quotient denominators:
`ξ_{n+1} k_{n+N} + k_{n+N-1} = u * (ξ_{n+1} k_n + k_{n-1})` for purely `N`-periodic `ξ` and all
`n : ℕ`. -/
theorem completeQuot_den_period_scale {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (n : ℕ) :
    Dynamics.cfIter ξ (n + 1) * (cfDenZ ξ (n + N : ℕ) : ℝ) +
        (cfDenZ ξ ((n + N : ℕ) - 1 : ℤ) : ℝ) =
      Real.periodUnit ξ N *
        (Dynamics.cfIter ξ (n + 1) * (cfDenZ ξ n : ℝ) + (cfDenZ ξ ((n : ℤ) - 1) : ℝ)) := by
  let D : ℕ → ℝ := fun k ↦
    Dynamics.cfIter ξ (k + 1) * (cfDenZ ξ k : ℝ) + (cfDenZ ξ ((k : ℤ) - 1) : ℝ)
  have hstep : ∀ k : ℕ, D (k + 1) = Dynamics.cfIter ξ (k + 2) * D k := by
    intro k
    have hne : Dynamics.cfIter ξ (k + 2) ≠ 0 :=
      (zero_lt_one.trans (Dynamics.one_lt_cfIter_succ h.irrational (k + 1))).ne'
    have hiter : Dynamics.cfIter ξ (k + 1) =
        (Dynamics.cfPartQuot ξ (k + 1) : ℝ) + (Dynamics.cfIter ξ (k + 2))⁻¹ := by
      have h2 := Dynamics.cfIter_succ ξ (k + 1)
      rw [h2, inv_inv, Dynamics.cfPartQuot_def]
      exact (Int.floor_add_fract _).symm
    have hden := cfDenZ_recurrence h.irrational (Int.natCast_nonneg (k + 1))
    rw [cfCoeff_natCast] at hden
    have hdenR : (cfDenZ ξ (k + 1 : ℕ) : ℝ) =
        (Dynamics.cfPartQuot ξ (k + 1) : ℝ) * (cfDenZ ξ k : ℝ) +
          (cfDenZ ξ ((k : ℤ) - 1) : ℝ) := by
      have hden' : (cfDenZ ξ ((k + 1 : ℕ) : ℤ) : ℝ) =
          (Dynamics.cfPartQuot ξ (k + 1) : ℝ) * (cfDenZ ξ ((k + 1 : ℕ) - 1 : ℤ) : ℝ) +
            (cfDenZ ξ ((k + 1 : ℕ) - 2 : ℤ) : ℝ) := by
        exact_mod_cast hden
      rwa [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega] at hden'
    dsimp only [D]
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, hdenR, hiter]
    field_simp [hne]
    ring
  have hprod : ∀ k : ℕ, D k = ∏ i ∈ Finset.range (k + 1), Dynamics.cfIter ξ (i + 1) := by
    intro k
    induction k with
    | zero =>
      simp [D]
    | succ k ih =>
      rw [hstep k, ih, Finset.prod_range_succ (fun i ↦ Dynamics.cfIter ξ (i + 1)) (k + 1),
        mul_comm]
  have hsplit : D (n + N) =
      D n * ∏ i ∈ Finset.range N, Dynamics.cfIter ξ (n + 2 + i) := by
    rw [hprod (n + N), hprod n, show n + N + 1 = (n + 1) + N by omega, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    omega
  have hiter_per : Dynamics.cfIter ξ (n + N + 1) = Dynamics.cfIter ξ (n + 1) := by
    rw [show n + N + 1 = (n + 1) + N by omega]
    exact h.cfIter_add_period (n + 1)
  have hLHS : Dynamics.cfIter ξ (n + 1) * (cfDenZ ξ (n + N : ℕ) : ℝ) +
      (cfDenZ ξ ((n + N : ℕ) - 1 : ℤ) : ℝ) = D (n + N) := by
    dsimp only [D]
    rw [hiter_per]
  rw [hLHS, hsplit, prod_range_cfIter_shift h (n + 2), mul_comm]

/-- **Proof 3 (Complete quotients approach)**: for purely `N`-periodic `ξ` and `n : ℕ`,
`cfErr ξ (n + N : ℕ) = ((-1) ^ N / Real.periodUnit ξ N) * cfErr ξ n`. -/
theorem cfErr_geom_proof3_completeQuot {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (n : ℕ) :
    cfErr ξ (n + N : ℕ) = ((-1 : ℝ) ^ N / Real.periodUnit ξ N) * cfErr ξ n := by
  have hu_pos : 0 < Real.periodUnit ξ N := zero_lt_one.trans (Real.one_lt_periodUnit h)
  have hD_pos :
      0 < Dynamics.cfIter ξ (n + 1) * (cfDenZ ξ n : ℝ) + (cfDenZ ξ ((n : ℤ) - 1) : ℝ) := by
    have h1 : 0 < Dynamics.cfIter ξ (n + 1) :=
      zero_lt_one.trans (Dynamics.one_lt_cfIter_succ h.irrational n)
    have h2 : (0 : ℝ) < cfDenZ ξ n := by
      rw [cfDenZ_natCast]
      exact_mod_cast Dynamics.one_le_convDen h.irrational n
    have h3 : (0 : ℝ) ≤ cfDenZ ξ ((n : ℤ) - 1) := by
      cases n with
      | zero => simp
      | succ k =>
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, cfDenZ_natCast]
        exact Int.cast_nonneg (Nat.cast_nonneg _)
    positivity
  have h1 := cfErr_eq_neg_one_pow_div_cfIter h.irrational (n + N)
  have h2 := cfErr_eq_neg_one_pow_div_cfIter h.irrational n
  have hiter_per : Dynamics.cfIter ξ (n + N + 1) = Dynamics.cfIter ξ (n + 1) := by
    rw [show n + N + 1 = (n + 1) + N by omega]
    exact h.cfIter_add_period (n + 1)
  rw [h1, h2, hiter_per, completeQuot_den_period_scale h n,
    show n + N + 1 = N + (n + 1) by omega, pow_add]
  field_simp [hu_pos.ne', hD_pos.ne']

/-- **Corollary 2.5 (`FQtemplate25g.tex`, lines 720–729), part 1**: if the errors `ε_{mN}` of a
purely `N`-periodic continued fraction `ξ` satisfy `ε_{mN} = ε₀ · ρ ^ m`, then necessarily
`ρ = (-1) ^ N / Real.periodUnit ξ N`. -/
theorem cfErr_geom_ratio_eq {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N) {ρ : ℝ}
    (hgeom : ∀ m : ℕ, cfErr ξ (m * N : ℕ) = cfErr ξ 0 * ρ ^ m) :
    ρ = (-1 : ℝ) ^ N / Real.periodUnit ξ N := by
  have h0_ne : cfErr ξ ((0 : ℕ) : ℤ) ≠ 0 := by
    have hpos : 0 < |cfErr ξ ((0 : ℕ) : ℤ)| := by
      rw [abs_cfErr_eq_cfApproxDist]
      exact Dynamics.cfApproxDist_pos h.irrational 0
    exact abs_pos.mp hpos
  have h1 := hgeom 1
  rw [one_mul, pow_one] at h1
  have hp := cfErr_geom_proof3_completeQuot h 0
  rw [zero_add] at hp
  have hprod : cfErr ξ ((0 : ℕ) : ℤ) * ρ =
      cfErr ξ ((0 : ℕ) : ℤ) * ((-1 : ℝ) ^ N / Real.periodUnit ξ N) := by
    rw [Nat.cast_zero] at hp ⊢
    rw [← h1, hp, mul_comm]
  exact mul_left_cancel₀ (by simpa using h0_ne) hprod

/-- **Corollary 2.5 (`FQtemplate25g.tex`, lines 720–729)**: for purely `N`-periodic quadratic
irrational `ξ`, if `ε_{mN} = ε₀ · ρ ^ m`, then `ρ = (-1)^N / u` where
`u = k_{N-1} ξ + k_{N-2} = Real.periodUnit ξ N`, and equivalently `ρ = ū` where
`ū = k_{N-1} ξ̄ + k_{N-2}`. -/
theorem cfErr_geom_ratio_eq_conj {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (hqi : Real.IsQuadraticIrrational ξ) {ρ : ℝ}
    (hgeom : ∀ m : ℕ, cfErr ξ (m * N : ℕ) = cfErr ξ 0 * ρ ^ m) :
    let u := (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)
    let uConj := (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * hqi.conj + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)
    ρ = (-1 : ℝ) ^ N / u ∧ u = Real.periodUnit ξ N ∧ ρ = uConj := by
  dsimp only
  have hρ := cfErr_geom_ratio_eq h hgeom
  have hu_eq : Real.periodUnit ξ N =
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ) :=
    periodUnit_eq_cfDenZ (ξ := ξ) h.period_pos
  have hu_ne : Real.periodUnit ξ N ≠ 0 := (zero_lt_one.trans (Real.one_lt_periodUnit h)).ne'
  obtain ⟨hprod, _, _⟩ := lemma1_periodUnit_conj h hqi
  refine ⟨?_, hu_eq.symm, ?_⟩
  · rw [hρ, hu_eq]
  · rw [hρ, div_eq_iff hu_ne, mul_comm]
    exact hprod.symm

end CompleteQuotientsProof

/-! ### 4. Theorem 3, Weighted Error Sums, and Theorem 4 (`FQtemplate25g.tex`, lines 261–311,
  734–777) -/

section WeightedErrorSums

/-- **Theorem 3**: for any purely `N`-periodic continued fraction `ξ`, there exists
`ρ ∈ ℚ(ξ)` with `|ρ| < 1` and `ρ = (-1) ^ N / Real.periodUnit ξ N` such that
`ε_{mN+r} = ε_r · ρ ^ m` for every residue `0 ≤ r < N` (`m ≥ 0`), and more generally for every
integer `r ≥ -1` and `m ≥ 0`. -/
theorem theorem3_cfErr_geom_decomposition {ξ : ℝ} {N : ℕ}
    (h : Real.IsPurelyPeriodicWith ξ N) :
    ∃ ρ ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ),
      |ρ| < 1 ∧ ρ = (-1 : ℝ) ^ N / Real.periodUnit ξ N ∧
        (∀ (r : ℕ), r < N → ∀ (m : ℕ), cfErr ξ (m * N + r : ℕ) = cfErr ξ r * ρ ^ m) ∧
        (∀ (m : ℕ) (r : ℤ), -1 ≤ r → cfErr ξ ((m : ℤ) * N + r) = cfErr ξ r * ρ ^ m) := by
  set ρ : ℝ := (-1 : ℝ) ^ N / Real.periodUnit ξ N
  have hmem_u : Real.periodUnit ξ N ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ) :=
    Real.mem_adjoin_of_mem_multiplierSubring (Real.periodUnit_mem_multiplierSubring h)
  have hmem_num : (-1 : ℝ) ^ N ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ) := by
    have hpow : (((-1 : ℤ) ^ N : ℤ) : ℝ) ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ) :=
      IntermediateField.intCast_mem _ ((-1 : ℤ) ^ N)
    simpa using hpow
  have hmem : ρ ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ) := div_mem hmem_num hmem_u
  have hu1 : 1 < Real.periodUnit ξ N := Real.one_lt_periodUnit h
  have habs_lt : |ρ| < 1 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (zero_lt_one.trans hu1)]
    exact (div_lt_one (zero_lt_one.trans hu1)).mpr hu1
  have hgen : ∀ (m : ℕ) (r : ℤ), -1 ≤ r → cfErr ξ ((m : ℤ) * N + r) = cfErr ξ r * ρ ^ m :=
    fun m r hr ↦ cfErr_geom_proof1_shifted_matrix h m hr
  refine ⟨ρ, hmem, habs_lt, rfl, fun r _ m ↦ ?_, hgen⟩
  simpa [Nat.cast_add, Nat.cast_mul] using hgen m (r : ℤ) (by omega)

/-- The weighted `s`-th power error sum `f_ξ(s) = ∑_{n=-1}^∞ a_{n+1} |h_n - ξ k_n|^s`
(`\label{eq:second}`, `FQtemplate25g.tex`, line 275). -/
noncomputable def weightedErrorSum (ξ s : ℝ) : ℝ :=
  ∑' n : ℕ, (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s

/-- Definitional formula for `weightedErrorSum ξ s`. -/
theorem weightedErrorSum_def (ξ s : ℝ) :
    weightedErrorSum ξ s = ∑' n : ℕ, (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s := by
  rfl

/-- The `k`-th modular subseries `β_k(s) = ∑_{j ≥ -1, j ≡ k [ZMOD N]} |h_j - ξ k_j|^s`
indexed by `k : ℕ` (`FQtemplate25g.tex`, line 289). -/
noncomputable def subErrorSum (ξ : ℝ) (N k : ℕ) (s : ℝ) : ℝ :=
  ∑' j : {j : ℤ // -1 ≤ j ∧ j ≡ (k : ℤ) [ZMOD (N : ℤ)]}, |cfErr ξ j.1| ^ s

/-- Definitional formula for `subErrorSum ξ N k s`. -/
theorem subErrorSum_def (ξ : ℝ) (N k : ℕ) (s : ℝ) :
    subErrorSum ξ N k s =
      ∑' j : {j : ℤ // -1 ≤ j ∧ j ≡ (k : ℤ) [ZMOD (N : ℤ)]}, |cfErr ξ j.1| ^ s := by
  rfl

/-- The `r`-th modular subseries `β_r(s) = ∑_{j ≥ -1, j ≡ r [ZMOD N]} |h_j - ξ k_j|^s`
indexed uniformly by `r : ℤ` (`FQtemplate25g.tex`, lines 287–289). -/
noncomputable def subErrorSumZ (ξ : ℝ) (N : ℕ) (r : ℤ) (s : ℝ) : ℝ :=
  ∑' j : {j : ℤ // -1 ≤ j ∧ j ≡ r [ZMOD (N : ℤ)]}, |cfErr ξ j.1| ^ s

/-- Definitional formula for `subErrorSumZ ξ N r s`. -/
theorem subErrorSumZ_def (ξ : ℝ) (N : ℕ) (r : ℤ) (s : ℝ) :
    subErrorSumZ ξ N r s =
      ∑' j : {j : ℤ // -1 ≤ j ∧ j ≡ r [ZMOD (N : ℤ)]}, |cfErr ξ j.1| ^ s := by
  rfl

private def subErrorEquivZ (N : ℕ) (hN : 1 ≤ N) (r : ℤ) (hr : -1 ≤ r ∧ r ≤ (N : ℤ) - 2) :
    ℕ ≃ {j : ℤ // -1 ≤ j ∧ j ≡ r [ZMOD (N : ℤ)]} where
  toFun m := ⟨(m : ℤ) * N + r, by
    have hmN : (0 : ℤ) ≤ (m : ℤ) * N := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg N)
    refine ⟨by omega, ?_⟩
    exact Int.modEq_iff_dvd.mpr ⟨-(m : ℤ), by ring⟩⟩
  invFun j := Int.natAbs ((j.1 - r) / (N : ℤ))
  left_inv m := by
    dsimp only
    have hN0 : (N : ℤ) ≠ 0 := by omega
    rw [add_sub_cancel_right, Int.mul_ediv_cancel _ hN0, Int.natAbs_natCast]
  right_inv j := by
    ext
    dsimp only
    obtain ⟨hj1, hjmod⟩ := j.2
    have hdvd : (N : ℤ) ∣ j.1 - r := Int.modEq_iff_dvd.mp hjmod.symm
    obtain ⟨q, hq⟩ := hdvd
    have hq_nn : 0 ≤ q := by
      by_contra hneg
      have hq1 : q ≤ -1 := by omega
      have hNpos : (0 : ℤ) < N := by omega
      have hmul : (N : ℤ) * q ≤ -(N : ℤ) := by nlinarith
      omega
    have hN0 : (N : ℤ) ≠ 0 := by omega
    rw [hq, Int.mul_ediv_cancel_left q hN0, Int.natAbs_of_nonneg hq_nn, mul_comm, ← hq]
    ring

private lemma abs_periodRatio_rpow_lt_one {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {s : ℝ} (hs : 0 < s) :
    |(-1 : ℝ) ^ N / Real.periodUnit ξ N| ^ s < 1 := by
  have hu1 : 1 < Real.periodUnit ξ N := Real.one_lt_periodUnit h
  have hρ_lt : |(-1 : ℝ) ^ N / Real.periodUnit ξ N| < 1 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (zero_lt_one.trans hu1)]
    exact (div_lt_one (zero_lt_one.trans hu1)).mpr hu1
  exact Real.rpow_lt_one (abs_nonneg _) hρ_lt hs

private lemma subErrorSumZ_hasSum_aux {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {r : ℤ} (hr : -1 ≤ r ∧ r ≤ (N : ℤ) - 2) {s : ℝ} (hs : 0 < s) :
    let ρ : ℝ := (-1 : ℝ) ^ N / Real.periodUnit ξ N
    HasSum (fun j : {j : ℤ // -1 ≤ j ∧ j ≡ r [ZMOD (N : ℤ)]} ↦ |cfErr ξ j.1| ^ s)
      (|cfErr ξ r| ^ s / (1 - |ρ| ^ s)) := by
  dsimp only
  set ρ : ℝ := (-1 : ℝ) ^ N / Real.periodUnit ξ N
  have hrpow_nn : 0 ≤ |ρ| ^ s := Real.rpow_nonneg (abs_nonneg _) s
  have hrpow_lt : |ρ| ^ s < 1 := abs_periodRatio_rpow_lt_one h hs
  have hgeom : HasSum (fun m : ℕ ↦ |cfErr ξ r| ^ s * (|ρ| ^ s) ^ m)
      (|cfErr ξ r| ^ s / (1 - |ρ| ^ s)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hrpow_nn hrpow_lt).mul_left _
  have hcongr : ((fun j : {j : ℤ // -1 ≤ j ∧ j ≡ r [ZMOD (N : ℤ)]} ↦ |cfErr ξ j.1| ^ s) ∘
      ⇑(subErrorEquivZ N h.period_pos r hr)) =
      (fun m : ℕ ↦ |cfErr ξ r| ^ s * (|ρ| ^ s) ^ m) := by
    ext m
    dsimp only [Function.comp_apply, subErrorEquivZ, Equiv.coe_fn_mk]
    rw [cfErr_geom_proof1_shifted_matrix h m hr.1, abs_mul, abs_pow,
      Real.mul_rpow (abs_nonneg _) (pow_nonneg (abs_nonneg _) m)]
    congr 1
    rw [← Real.rpow_natCast |ρ| m, ← Real.rpow_mul (abs_nonneg _), mul_comm (m : ℝ) s,
      Real.rpow_mul (abs_nonneg _), Real.rpow_natCast]
  rw [← (subErrorEquivZ N h.period_pos r hr).hasSum_iff, hcongr]
  exact hgeom

/-- **Theorem 2.3 (`\label{th4}`, `FQtemplate25g.tex`, lines 303–311, 734–747)**: for purely
`N`-periodic `ξ`, every residue class `r ∈ {-1, 0, …, N - 2}`, and every `0 < s : ℝ`,
`β_r(s) = |h_r - ξ k_r|^s / (1 - |ρ|^s)` where `ρ = (-1)^N / Real.periodUnit ξ N`. -/
theorem theorem4_subErrorSumZ_eq {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {r : ℤ} (hr : -1 ≤ r ∧ r ≤ (N : ℤ) - 2) {s : ℝ} (hs : 0 < s) :
    subErrorSumZ ξ N r s =
      |cfErr ξ r| ^ s / (1 - |(-1 : ℝ) ^ N / Real.periodUnit ξ N| ^ s) := by
  rw [subErrorSumZ_def]
  exact (subErrorSumZ_hasSum_aux h hr hs).tsum_eq

private def subErrorRes (N k : ℕ) : ℤ :=
  if k % N = N - 1 then -1 else ((k % N : ℕ) : ℤ)

private lemma subErrorRes_bounds {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    -1 ≤ subErrorRes N k ∧ subErrorRes N k ≤ (N : ℤ) - 2 ∧
      subErrorRes N k ≡ (k : ℤ) [ZMOD (N : ℤ)] := by
  have hmod_lt : k % N < N := Nat.mod_lt k hN
  dsimp only [subErrorRes]
  split_ifs with hlast
  · refine ⟨by omega, by omega, ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨((k / N : ℕ) : ℤ) + 1, ?_⟩
    have hdiv : (N : ℤ) * (k / N : ℕ) + (k % N : ℕ) = k := by
      exact_mod_cast Nat.div_add_mod k N
    have hlastZ : ((k % N : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    nlinarith
  · refine ⟨by omega, by omega, ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨((k / N : ℕ) : ℤ), ?_⟩
    have hdiv : (N : ℤ) * (k / N : ℕ) + (k % N : ℕ) = k := by
      exact_mod_cast Nat.div_add_mod k N
    linarith

private lemma subErrorSum_hasSum_aux {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    let ρ : ℝ := (-1 : ℝ) ^ N / Real.periodUnit ξ N
    HasSum (fun j : {j : ℤ // -1 ≤ j ∧ j ≡ (k : ℤ) [ZMOD (N : ℤ)]} ↦ |cfErr ξ j.1| ^ s)
      (|cfErr ξ (subErrorRes N k)| ^ s / (1 - |ρ| ^ s)) := by
  have hb := subErrorRes_bounds h.period_pos k
  let e : {j : ℤ // -1 ≤ j ∧ j ≡ (k : ℤ) [ZMOD (N : ℤ)]} ≃
      {j : ℤ // -1 ≤ j ∧ j ≡ subErrorRes N k [ZMOD (N : ℤ)]} :=
    { toFun := fun j ↦ ⟨j.1, j.2.1, j.2.2.trans hb.2.2.symm⟩
      invFun := fun j ↦ ⟨j.1, j.2.1, j.2.2.trans hb.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.hasSum_iff.mpr (subErrorSumZ_hasSum_aux h ⟨hb.1, hb.2.1⟩ hs)

/-- Summability of the modular error subseries `β_k(s)` for any purely `N`-periodic `ξ` and
`0 < s : ℝ`. -/
theorem summable_subErrorSum {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable fun j : {j : ℤ // -1 ≤ j ∧ j ≡ (k : ℤ) [ZMOD (N : ℤ)]} ↦ |cfErr ξ j.1| ^ s :=
  (subErrorSum_hasSum_aux h k hs).summable

private lemma weightedErrorSum_hasSum_aux {ξ : ℝ} {N : ℕ}
    (h : Real.IsPurelyPeriodicWith ξ N) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s)
      ((∑ j ∈ Finset.range N, (cfCoeff ξ j : ℝ) * |cfErr ξ ((j : ℤ) - 1)| ^ s) /
        (1 - |(-1 : ℝ) ^ N / Real.periodUnit ξ N| ^ s)) := by
  let f : ℕ → ℝ := fun n ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s
  set ρ : ℝ := (-1 : ℝ) ^ N / Real.periodUnit ξ N
  set r : ℝ := |ρ| ^ s
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (abs_nonneg _) s
  have hr_lt : r < 1 := abs_periodRatio_rpow_lt_one h hs
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    have ha : (0 : ℝ) ≤ (cfCoeff ξ n : ℝ) := by
      rw [cfCoeff_natCast]
      exact_mod_cast le_trans zero_le_one (h.one_le_cfPartQuot n)
    exact mul_nonneg ha (Real.rpow_nonneg (abs_nonneg _) s)
  have hf_shift : ∀ m j : ℕ, f (m * N + j) = f j * r ^ m := fun m j ↦ by
    have ha : cfCoeff ξ (m * N + j : ℕ) = cfCoeff ξ j := by
      rw [cfCoeff_natCast, cfCoeff_natCast, add_comm]
      exact h.add_mul m j
    have herr := cfErr_geom_proof1_shifted_matrix h m (by omega : -1 ≤ (j : ℤ) - 1)
    dsimp only [f]
    rw [ha, show ((m * N + j : ℕ) : ℤ) - 1 = (m : ℤ) * N + ((j : ℤ) - 1) by push_cast; ring,
      herr, abs_mul, abs_pow, Real.mul_rpow (abs_nonneg _) (pow_nonneg (abs_nonneg _) m),
      ← Real.rpow_natCast |ρ| m, ← Real.rpow_mul (abs_nonneg _), mul_comm (m : ℝ) s,
      Real.rpow_mul (abs_nonneg _), Real.rpow_natCast]
    ring
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range (M * N), f n =
      (∑ j ∈ Finset.range N, f j) * ∑ m ∈ Finset.range M, r ^ m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ hf_shift M j
  set C : ℝ := ∑ j ∈ Finset.range N, f j
  have hgeom : Tendsto (fun M : ℕ ↦ C * ∑ m ∈ Finset.range M, r ^ m) atTop
      (𝓝 (C / (1 - r))) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr_nn hr_lt).tendsto_sum_nat.const_mul C
  have hMN : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M * N), f n) atTop (𝓝 (C / (1 - r))) :=
    hgeom.congr fun M ↦ (hpart M).symm
  have hdiv : Tendsto (fun K : ℕ ↦ K / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B * N, fun K hK ↦ (Nat.le_div_iff_mul_le h.period_pos).mpr hK⟩
  have hdiv1 : Tendsto (fun K : ℕ ↦ K / N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B * N, fun K hK ↦
      le_trans ((Nat.le_div_iff_mul_le h.period_pos).mpr hK) (Nat.le_succ _)⟩
  have hle : ∀ K : ℕ, ∑ n ∈ Finset.range (K / N * N), f n ≤ ∑ n ∈ Finset.range K, f n :=
    fun K ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.div_mul_le_self K N)) fun _ _ _ ↦ hf_nn _
  have hge : ∀ K : ℕ, ∑ n ∈ Finset.range K, f n ≤ ∑ n ∈ Finset.range ((K / N + 1) * N), f n :=
    fun K ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by nlinarith [Nat.div_add_mod K N, Nat.mod_lt K h.period_pos]))
      fun _ _ _ ↦ hf_nn _
  have htend := tendsto_of_tendsto_of_tendsto_of_le_of_le (hMN.comp hdiv) (hMN.comp hdiv1) hle hge
  exact (hasSum_iff_tendsto_nat_of_nonneg hf_nn (C / (1 - r))).mpr htend

/-- Summability of the weighted error series `f_ξ(s)` for any purely periodic `ξ` and `0 < s : ℝ`.
-/
theorem summable_weightedErrorSum {ξ : ℝ} (h : Real.IsPurelyPeriodic ξ) {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)| ^ s := by
  obtain ⟨N, hN⟩ := h
  exact (weightedErrorSum_hasSum_aux hN hs).summable

/-- **Theorem 2.3 for `0 ≤ m < N - 1`** (`ℕ`-indexed specialization):
`β_m(s) = |h_m - ξ k_m|^s / (1 - |ρ|^s)` for every `0 < s : ℝ`. -/
theorem subErrorSum_eq_of_lt {ξ : ℝ} {N m : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (hm : m < N - 1) {s : ℝ} (hs : 0 < s) :
    let ρ : ℝ := (-1 : ℝ) ^ N / Real.periodUnit ξ N
    subErrorSum ξ N m s = |cfErr ξ m| ^ s / (1 - |ρ| ^ s) := by
  have hmod : m % N = m := Nat.mod_eq_of_lt (by omega)
  have hres : subErrorRes N m = (m : ℤ) := by
    dsimp only [subErrorRes]
    rw [hmod]
    split_ifs with hlast
    · omega
    · rfl
  have hsum := subErrorSum_hasSum_aux h m hs
  rw [hres] at hsum
  exact hsum.tsum_eq

/-- **Theorem 2.3 at `m = N - 1`** (`ℕ`-indexed specialization, matching
`r = -1`): `β_{N-1}(s) = |h_{-1} - ξ k_{-1}|^s / (1 - |ρ|^s) = 1 / (1 - |ρ|^s)` for every
`0 < s : ℝ`. -/
theorem subErrorSum_last_eq {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    {s : ℝ} (hs : 0 < s) :
    let ρ : ℝ := (-1 : ℝ) ^ N / Real.periodUnit ξ N
    subErrorSum ξ N (N - 1) s = |cfErr ξ (-1)| ^ s / (1 - |ρ| ^ s) ∧
      subErrorSum ξ N (N - 1) s = 1 / (1 - |ρ| ^ s) := by
  have hN := h.period_pos
  have hmod : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
  have hres : subErrorRes N (N - 1) = -1 := by
    dsimp only [subErrorRes]
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd hmod hne]
  have hsum := subErrorSum_hasSum_aux h (N - 1) hs
  rw [hres] at hsum
  have h1 : subErrorSum ξ N (N - 1) s =
      |cfErr ξ (-1)| ^ s / (1 - |(-1 : ℝ) ^ N / Real.periodUnit ξ N| ^ s) :=
    hsum.tsum_eq
  refine ⟨h1, ?_⟩
  rw [h1, cfErr_neg_one, abs_one, Real.one_rpow]

/-- Decomposition `f_ξ(s) = ∑_{i=0}^{N-1} a_{i+1} β_i(s)` (`FQtemplate25g.tex`, line 300) for
purely `N`-periodic `ξ` and `0 < s : ℝ`. -/
theorem weightedErrorSum_eq_sum_subErrorSum {ξ : ℝ} {N : ℕ}
    (h : Real.IsPurelyPeriodicWith ξ N) {s : ℝ} (hs : 0 < s) :
    weightedErrorSum ξ s =
      ∑ i ∈ Finset.range N, (cfCoeff ξ (i + 1) : ℝ) * subErrorSum ξ N i s := by
  rw [weightedErrorSum_def, (weightedErrorSum_hasSum_aux h hs).tsum_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h.period_pos
  have hk_sub : N - 1 = k := by omega
  have hsplit1 : ∑ j ∈ Finset.range N, (cfCoeff ξ j : ℝ) * |cfErr ξ ((j : ℤ) - 1)| ^ s =
      (cfCoeff ξ 0 : ℝ) * |cfErr ξ (-1)| ^ s +
        ∑ i ∈ Finset.range k, (cfCoeff ξ (i + 1) : ℝ) * |cfErr ξ i| ^ s := by
    rw [hk, Finset.sum_range_succ']
    simp [add_comm]
  have ha0 : (cfCoeff ξ 0 : ℝ) = (cfCoeff ξ (k + 1 : ℕ) : ℝ) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, cfCoeff_natCast, cfCoeff_natCast,
      show k + 1 = 0 + N by omega, h.period_eq 0]
  have hlast := (subErrorSum_last_eq h hs).1
  rw [hk_sub] at hlast
  rw [hsplit1, ha0, add_div, Finset.sum_div, add_comm]
  conv_rhs => rw [hk, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < N - 1 := by rw [hk_sub]; exact Finset.mem_range.mp hi
    rw [← hk, subErrorSum_eq_of_lt h hi' hs]
    ring
  · rw [← hk, hlast, hk, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
    ring

private lemma subErrorSum_mod {ξ : ℝ} {N : ℕ} (k : ℕ) (s : ℝ) :
    subErrorSum ξ N k s = subErrorSum ξ N (k % N) s := by
  have hmod_eq : ∀ j : ℤ, j ≡ (k : ℤ) [ZMOD (N : ℤ)] ↔ j ≡ ((k % N : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
    intro j
    have hk : (k : ℤ) ≡ ((k % N : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((k / N : ℕ) : ℤ), ?_⟩
      have hdiv : (N : ℤ) * (k / N : ℕ) + (k % N : ℕ) = k := by
        exact_mod_cast Nat.div_add_mod k N
      linarith
    exact ⟨fun hj ↦ hj.trans hk, fun hj ↦ hj.trans hk.symm⟩
  let e : {j : ℤ // -1 ≤ j ∧ j ≡ (k : ℤ) [ZMOD (N : ℤ)]} ≃
      {j : ℤ // -1 ≤ j ∧ j ≡ ((k % N : ℕ) : ℤ) [ZMOD (N : ℤ)]} :=
    { toFun := fun j ↦ ⟨j.1, j.2.1, (hmod_eq j.1).mp j.2.2⟩
      invFun := fun j ↦ ⟨j.1, j.2.1, (hmod_eq j.1).mpr j.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [subErrorSum_def, subErrorSum_def]
  exact e.tsum_eq (fun j ↦ |cfErr ξ j.1| ^ s)

/-- For every integer `s ≥ 1` and residue `k`, `β_k(s) ∈ ℚ(ξ)` (`FQtemplate25g.tex`,
lines 757–769). -/
theorem subErrorSum_mem_adjoin {ξ : ℝ} {N : ℕ} (h : Real.IsPurelyPeriodicWith ξ N)
    (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    subErrorSum ξ N k (s : ℝ) ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ) := by
  set K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  obtain ⟨ρ, hρ_mem, _, hρ_eq, _⟩ := theorem3_cfErr_geom_decomposition h
  have hξ_mem : ξ ∈ K := IntermediateField.mem_adjoin_simple_self ℚ ξ
  have herr_mem : ∀ r : ℤ, cfErr ξ r ∈ K := fun r ↦ by
    rw [cfErr_def]
    exact sub_mem (IntermediateField.intCast_mem K _)
      (mul_mem hξ_mem (IntermediateField.intCast_mem K _))
  have habs_mem : ∀ x : ℝ, x ∈ K → |x| ∈ K := fun x hx ↦ by
    rcases abs_cases x with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · rwa [hpos]
    · rw [hneg]; exact neg_mem hx
  have hden_mem : (1 : ℝ) - |ρ| ^ (s : ℝ) ∈ K := by
    rw [Real.rpow_natCast]
    exact sub_mem (one_mem K) (pow_mem (habs_mem ρ hρ_mem) s)
  rw [subErrorSum_mod k]
  have hlt : k % N < N := Nat.mod_lt k h.period_pos
  by_cases hlast : k % N = N - 1
  · rw [hlast, (subErrorSum_last_eq h hsR).1, ← hρ_eq, Real.rpow_natCast]
    exact div_mem (pow_mem (habs_mem (cfErr ξ (-1)) (herr_mem (-1))) s)
      (by simpa [Real.rpow_natCast] using hden_mem)
  · have hlt' : k % N < N - 1 := by omega
    rw [subErrorSum_eq_of_lt h hlt' hsR, ← hρ_eq, Real.rpow_natCast]
    exact div_mem (pow_mem (habs_mem (cfErr ξ (k % N : ℕ)) (herr_mem (k % N : ℕ))) s)
      (by simpa [Real.rpow_natCast] using hden_mem)

/-- **Corollary (`FQtemplate25g.tex`, lines 749–769)**: for every purely periodic `ξ` and integer
`s ≥ 1`, `f_ξ(s) ∈ ℚ(ξ)`. -/
theorem weightedErrorSum_mem_adjoin {ξ : ℝ} (h : Real.IsPurelyPeriodic ξ)
    {s : ℕ} (hs : 1 ≤ s) :
    weightedErrorSum ξ (s : ℝ) ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ) := by
  obtain ⟨N, hN⟩ := h
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rw [weightedErrorSum_eq_sum_subErrorSum hN hsR]
  exact sum_mem fun i _ ↦ mul_mem (IntermediateField.intCast_mem _ _)
    (subErrorSum_mem_adjoin hN i hs)

end WeightedErrorSums

/-! ### 5. Supplementary Converse Results -/

section ConverseAnalysis

/-- **Supplementary converse criterion (pure periodicity)**: if `ξ` is irrational, `1 ≤ N`, and
`ε_{N-1} = (-1)^N / (k_{N-1} ξ + k_{N-2})`, then `ξ` is purely `N`-periodic. -/
theorem isPurelyPeriodicWith_of_err_eq_neg_one_pow_div_periodDen {ξ : ℝ} (hξ : Irrational ξ)
    {N : ℕ} (hN : 1 ≤ N)
    (herr : cfErr ξ ((N : ℤ) - 1) =
      (-1 : ℝ) ^ N / ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ))) :
    Real.IsPurelyPeriodicWith ξ N := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN
  have hk_pos : 1 ≤ cfDenZ ξ ((N : ℤ) - 1) := by
    obtain ⟨hd1, _⟩ := cfDenZ_pred_nat_eq (ξ := ξ) hN
    rw [hd1, hm, Dynamics.convDenPred_succ]
    exact_mod_cast Dynamics.one_le_convDen hξ m
  have hk_ne : (cfDenZ ξ ((N : ℤ) - 1) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by omega : cfDenZ ξ ((N : ℤ) - 1) ≠ 0)
  have hden_ne : (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ) ≠ 0 := by
    intro h0
    apply hξ
    refine ⟨-(cfDenZ ξ ((N : ℤ) - 2) : ℚ) / (cfDenZ ξ ((N : ℤ) - 1) : ℚ), ?_⟩
    push_cast
    field_simp [hk_ne]
    linarith
  have hmul := congrArg (· * ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ +
    (cfDenZ ξ ((N : ℤ) - 2) : ℝ))) herr
  rw [div_mul_cancel₀ _ hden_ne, cfErr_def] at hmul
  have hdetR : (cfNumZ ξ ((N : ℤ) - 1) : ℝ) * (cfDenZ ξ ((N : ℤ) - 2) : ℝ) -
      (cfDenZ ξ ((N : ℤ) - 1) : ℝ) * (cfNumZ ξ ((N : ℤ) - 2) : ℝ) = (-1 : ℝ) ^ N := by
    exact_mod_cast cfNumZ_mul_cfDenZ_pred_sub_rev hξ hN
  have hquad_fac : (cfDenZ ξ ((N : ℤ) - 1) : ℝ) *
      (((cfNumZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfNumZ ξ ((N : ℤ) - 2) : ℝ)) -
        ξ * ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ))) = 0 := by
    linear_combination hmul - hdetR
  have hmob_ξ : (cfNumZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfNumZ ξ ((N : ℤ) - 2) : ℝ) =
      ξ * ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) := by
    have hz := (mul_eq_zero.mp hquad_fac).resolve_left hk_ne
    linarith
  have hself := Dynamics.self_eq_mobius_cfIter hξ m
  obtain ⟨hn1, hn2⟩ := cfNumZ_pred_nat_eq (ξ := ξ) hN
  obtain ⟨hd1, hd2⟩ := cfDenZ_pred_nat_eq (ξ := ξ) hN
  have hiter_den_pos :
      0 < Dynamics.cfIter ξ N * (cfDenZ ξ ((N : ℤ) - 1) : ℝ) +
        (cfDenZ ξ ((N : ℤ) - 2) : ℝ) := by
    have h1 : 0 < Dynamics.cfIter ξ N := by
      rw [hm]
      exact zero_lt_one.trans (Dynamics.one_lt_cfIter_succ hξ m)
    have h2 : (0 : ℝ) < cfDenZ ξ ((N : ℤ) - 1) := by exact_mod_cast hk_pos
    have h3 : (0 : ℝ) ≤ cfDenZ ξ ((N : ℤ) - 2) := by
      rw [hd2]; exact Nat.cast_nonneg _
    positivity
  have hmob_iter : Dynamics.cfIter ξ N * (cfNumZ ξ ((N : ℤ) - 1) : ℝ) +
      (cfNumZ ξ ((N : ℤ) - 2) : ℝ) =
      ξ * (Dynamics.cfIter ξ N * (cfDenZ ξ ((N : ℤ) - 1) : ℝ) +
        (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) := by
    have hcross := congrArg (· * (Dynamics.cfIter ξ N * (cfDenZ ξ ((N : ℤ) - 1) : ℝ) +
        (cfDenZ ξ ((N : ℤ) - 2) : ℝ))) hself
    rw [show Dynamics.cfIter ξ (m + 1) = Dynamics.cfIter ξ N by rw [hm],
      show (Dynamics.convNum ξ m : ℝ) = (cfNumZ ξ ((N : ℤ) - 1) : ℝ) by
        rw [hn1, hm, Dynamics.convNumPred_succ],
      show (Dynamics.convNumPred ξ m : ℝ) = (cfNumZ ξ ((N : ℤ) - 2) : ℝ) by
        rw [hn2, hm, Nat.add_sub_cancel],
      show (Dynamics.convDen ξ m : ℝ) = (cfDenZ ξ ((N : ℤ) - 1) : ℝ) by
        rw [hd1, hm, Dynamics.convDenPred_succ]; norm_cast,
      show (Dynamics.convDenPred ξ m : ℝ) = (cfDenZ ξ ((N : ℤ) - 2) : ℝ) by
        rw [hd2, hm, Nat.add_sub_cancel]; norm_cast,
      div_mul_cancel₀ _ hiter_den_pos.ne'] at hcross
    linear_combination -hcross
  have hdet_diff : (-1 : ℝ) ^ N * (ξ - Dynamics.cfIter ξ N) = 0 := by
    linear_combination -hdetR * (ξ - Dynamics.cfIter ξ N) +
      (Dynamics.cfIter ξ N * (cfDenZ ξ ((N : ℤ) - 1) : ℝ) + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) *
        hmob_ξ -
      ((cfDenZ ξ ((N : ℤ) - 1) : ℝ) * ξ + (cfDenZ ξ ((N : ℤ) - 2) : ℝ)) * hmob_iter
  have hiter_eq : Dynamics.cfIter ξ N = ξ := by
    have hdiff := (mul_eq_zero.mp hdet_diff).resolve_left (pow_ne_zero N (by norm_num))
    linarith
  exact (Real.isPurelyPeriodicWith_iff_cfIter_eq hξ hN).mpr hiter_eq

/-- **Supplementary converse criterion (quadratic irrationality)**: if `ξ` is irrational, `1 ≤ N`,
and the residue-`0` errors satisfy `ε_{mN} = ε₀ · ρ ^ m` for some `ρ : ℝ`, then `ξ` is a quadratic
irrational. -/
theorem isQuadraticIrrational_of_geom_cfErr {ξ : ℝ} (hξ : Irrational ξ) {N : ℕ} (hN : 1 ≤ N)
    (hgeom : ∃ ρ : ℝ, ∀ m : ℕ, cfErr ξ (m * N : ℕ) = cfErr ξ 0 * ρ ^ m) :
    Real.IsQuadraticIrrational ξ := by
  obtain ⟨ρ, hρ⟩ := hgeom
  have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2
  rw [zero_mul, pow_zero, mul_one] at h0
  rw [one_mul, pow_one] at h1
  rw [pow_two] at h2
  have hrel : (cfErr ξ (N : ℕ)) ^ 2 = cfErr ξ (2 * N : ℕ) * cfErr ξ ((0 : ℕ) : ℤ) := by
    rw [h1, h2, Nat.cast_zero]; ring
  set h0Z : ℤ := cfNumZ ξ 0; set k0Z : ℤ := cfDenZ ξ 0
  set h1Z : ℤ := cfNumZ ξ N; set k1Z : ℤ := cfDenZ ξ N
  set h2Z : ℤ := cfNumZ ξ (2 * N); set k2Z : ℤ := cfDenZ ξ (2 * N)
  set A : ℤ := k1Z ^ 2 - k2Z * k0Z
  set B : ℤ := -2 * h1Z * k1Z + h2Z * k0Z + h0Z * k2Z
  set C : ℤ := h1Z ^ 2 - h2Z * h0Z
  have hquad : (A : ℝ) * ξ ^ 2 + B * ξ + C = 0 := by
    rw [show cfErr ξ ((0 : ℕ) : ℤ) = (h0Z : ℝ) - ξ * k0Z by simp [cfErr_def, h0Z, k0Z],
      show cfErr ξ (N : ℕ) = (h1Z : ℝ) - ξ * k1Z by simp [cfErr_def, h1Z, k1Z],
      show cfErr ξ (2 * N : ℕ) = (h2Z : ℝ) - ξ * k2Z by simp [cfErr_def, h2Z, k2Z]] at hrel
    dsimp only [A, B, C]; push_cast; linear_combination hrel
  have hk0_pos : (0 : ℝ) < k0Z := by
    dsimp only [k0Z]; rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, cfDenZ_natCast]
    exact_mod_cast Dynamics.one_le_convDen hξ 0
  have hk1_pos : (0 : ℝ) < k1Z := by
    dsimp only [k1Z]; rw [cfDenZ_natCast]; exact_mod_cast Dynamics.one_le_convDen hξ N
  have hk2_pos : (0 : ℝ) < k2Z := by
    dsimp only [k2Z]; rw [show (2 : ℤ) * N = ((2 * N : ℕ) : ℤ) by push_cast; rfl, cfDenZ_natCast]
    exact_mod_cast Dynamics.one_le_convDen hξ (2 * N)
  set x : ℝ := (h1Z : ℝ) / k1Z
  have hPx_ne : (A : ℝ) * x ^ 2 + B * x + C ≠ 0 := by
    have hfac : (A : ℝ) * x ^ 2 + B * x + C =
        -((h2Z : ℝ) - k2Z * x) * ((h0Z : ℝ) - k0Z * x) := by
      dsimp only [A, B, C, x]; push_cast; field_simp [hk1_pos.ne']; ring
    have hne01 : (h0Z : ℝ) / k0Z ≠ x := by
      simpa [h0Z, k0Z, x, h1Z, k1Z] using cfNumZ_div_cfDenZ_ne hξ (show 0 < N by omega)
    have hne12 : x ≠ (h2Z : ℝ) / k2Z := by
      simpa [h1Z, k1Z, x, h2Z, k2Z] using cfNumZ_div_cfDenZ_ne hξ (show N < 2 * N by omega)
    have hf0 : (h0Z : ℝ) - k0Z * x ≠ 0 :=
      fun hzero ↦ hne01 (by field_simp [hk0_pos.ne']; linarith)
    have hf2 : (h2Z : ℝ) - k2Z * x ≠ 0 :=
      fun hzero ↦ hne12 (by field_simp [hk2_pos.ne']; linarith)
    rw [hfac]; exact mul_ne_zero (neg_ne_zero.mpr hf2) hf0
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hAR : (A : ℝ) = 0 := by exact_mod_cast hA0
    rw [hAR, zero_mul, zero_add] at hquad hPx_ne
    have hB_ne : B ≠ 0 := fun hB0 ↦ by
      have hBR : (B : ℝ) = 0 := by exact_mod_cast hB0
      rw [hBR, zero_mul, zero_add] at hquad hPx_ne; exact hPx_ne hquad
    have hBR : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB_ne
    exact hξ ⟨-(C : ℚ) / B, by push_cast; field_simp [hBR]; linarith⟩
  exact ⟨hξ, A, B, C, hA_ne, hquad⟩

end ConverseAnalysis

end Papers.arxiv_2601_07862
