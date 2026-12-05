module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spectral Setup and Power-Law Spectrum Bounds

This module establishes descending eigenvalue ordering, the sorted orthogonal eigendecomposition
$H = Q \Lambda Q^\top$, spectral extrema $\lambda_{\max}, \lambda_{\min}, \kappa$, and two-sided
power-law trace/extremum bounds from Section 3 of `arXiv:2606.19179v1`.

## Main declarations

- `Papers.«arxiv-2606.19179».sortedEigPerm`, `Papers.«arxiv-2606.19179».sortedEigenvalues`,
  `Papers.«arxiv-2606.19179».sortedEigenUnitary`, `Papers.«arxiv-2606.19179».eigMax`,
  `Papers.«arxiv-2606.19179».eigMin`, `Papers.«arxiv-2606.19179».condNum`.
- `Papers.«arxiv-2606.19179».eq_sortedEigenUnitary_mul_diagonal`,
  `Papers.«arxiv-2606.19179».sortedEigenUnitary_conj_eq_diagonal`,
  `Papers.«arxiv-2606.19179».sum_sortedEigenvalues_eq_trace`.
- `Papers.«arxiv-2606.19179».IsPowerLawSpectrum`,
  `Papers.«arxiv-2606.19179».sum_rpow_neg_bounds`,
  `Papers.«arxiv-2606.19179».powerLaw_spectrum_bounds`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`):
- Section 3 (`\label{sec:main_results}`, lines 346–359): eigendecomposition $H = Q \Lambda Q^\top$,
  $\lambda_{\max} = \lambda_1 \ge \cdots \ge \lambda_d = \lambda_{\min} > 0$, condition number
  $\kappa$, and power-law spectrum $\lambda_i \asymp i^{-a}$ ($a > 1$).

-/

@[expose] public section

namespace Papers.arxiv_2606_19179

open scoped Matrix MatrixOrder BigOperators

section SpectralSetup

variable {d : ℕ}

/-- Permutation of `Fin d` sorting the eigenvalues of a real symmetric matrix `H` in descending
order. -/
noncomputable def sortedEigPerm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    Equiv.Perm (Fin d) :=
  Tuple.sortDesc hH.eigenvalues

/-- Descendingly ordered eigenvalues `λ_0 ≥ λ_1 ≥ ... ≥ λ_{d-1}` of a real symmetric
matrix `H`. -/
noncomputable def sortedEigenvalues {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    Fin d → ℝ :=
  hH.eigenvalues ∘ sortedEigPerm hH

lemma sortedEigenvalues_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    sortedEigenvalues hH = hH.eigenvalues ∘ sortedEigPerm hH := rfl

@[simp]
lemma sortedEigenvalues_apply {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (i : Fin d) :
    sortedEigenvalues hH i = hH.eigenvalues (sortedEigPerm hH i) := rfl

/-- The sorted eigenvalues of `H` are antitone (`i ≤ j → λ_j ≤ λ_i`). -/
theorem antitone_sortedEigenvalues {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    Antitone (sortedEigenvalues hH) :=
  Tuple.antitone_sortDesc hH.eigenvalues

/-- Every sorted eigenvalue of a positive-definite matrix `H` is strictly positive. -/
theorem pos_sortedEigenvalues {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (i : Fin d) :
    0 < sortedEigenvalues hH.1 i :=
  hH.eigenvalues_pos (sortedEigPerm hH.1 i)

/-- Every sorted eigenvalue of a positive-semidefinite matrix `H` is nonnegative. -/
theorem nonneg_sortedEigenvalues {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (i : Fin d) :
    0 ≤ sortedEigenvalues hH.1 i :=
  hH.eigenvalues_nonneg (sortedEigPerm hH.1 i)

/-- Orthogonal matrix `Q` whose columns are orthonormal eigenvectors ordered to match
`sortedEigenvalues hH`. -/
noncomputable def sortedEigenUnitary {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id (sortedEigPerm hH)

lemma sortedEigenUnitary_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    sortedEigenUnitary hH =
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id (sortedEigPerm hH) := rfl

/-- `sortedEigenUnitary hH` has orthonormal columns: `Qᵀ * Q = 1`. -/
theorem sortedEigenUnitary_transpose_mul {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    (sortedEigenUnitary hH)ᵀ * sortedEigenUnitary hH = 1 := by
  classical
  let Q : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hQ : Qᵀ * Q = 1 := by
    have hu := hH.eigenvectorUnitary.2
    simpa [Q, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hu.1
  ext i j
  rw [sortedEigenUnitary_def, Matrix.mul_apply]
  have hid : (Qᵀ * Q) (sortedEigPerm hH i) (sortedEigPerm hH j) =
      (1 : Matrix (Fin d) (Fin d) ℝ) (sortedEigPerm hH i) (sortedEigPerm hH j) := by rw [hQ]
  rw [Matrix.mul_apply] at hid
  simpa [Q, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq] using hid

/-- `sortedEigenUnitary hH` has orthonormal rows: `Q * Qᵀ = 1`. -/
theorem sortedEigenUnitary_mul_transpose {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    sortedEigenUnitary hH * (sortedEigenUnitary hH)ᵀ = 1 := by
  classical
  let Q : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hQ : Q * Qᵀ = 1 := by
    have hu := hH.eigenvectorUnitary.2
    simpa [Q, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hu.2
  ext i j
  rw [sortedEigenUnitary_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [Equiv.sum_comp (sortedEigPerm hH : Fin d ≃ Fin d) fun k ↦ Q i k * Q j k]
  have hid : (Q * Qᵀ) i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rw [hQ]
  simpa [Q, Matrix.mul_apply, Matrix.transpose_apply] using hid

/-- Spectral decomposition of `H` in the descending eigenbasis:
`H = Q * diagonal (sortedEigenvalues hH) * Qᵀ`. -/
theorem eq_sortedEigenUnitary_mul_diagonal {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    H = sortedEigenUnitary hH * Matrix.diagonal (sortedEigenvalues hH) *
      (sortedEigenUnitary hH)ᵀ := by
  classical
  let Q : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hspec : H = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
    have hs := hH.spectral_theorem
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  ext i j
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.transpose_apply, sortedEigenUnitary_def, Matrix.submatrix_apply, id_eq,
    sortedEigenvalues_apply]
  exact (Equiv.sum_comp (sortedEigPerm hH : Fin d ≃ Fin d)
    fun k ↦ Q i k * hH.eigenvalues k * Q j k).symm

/-- Diagonalization of `H` by its sorted eigenbasis:
`Qᵀ * H * Q = diagonal (sortedEigenvalues hH)`. -/
theorem sortedEigenUnitary_conj_eq_diagonal {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    (sortedEigenUnitary hH)ᵀ * H * sortedEigenUnitary hH =
      Matrix.diagonal (sortedEigenvalues hH) := by
  have hs := eq_sortedEigenUnitary_mul_diagonal hH
  calc
    (sortedEigenUnitary hH)ᵀ * H * sortedEigenUnitary hH
        = (sortedEigenUnitary hH)ᵀ * (sortedEigenUnitary hH *
            Matrix.diagonal (sortedEigenvalues hH) * (sortedEigenUnitary hH)ᵀ) *
            sortedEigenUnitary hH :=
          congrArg (fun M ↦ (sortedEigenUnitary hH)ᵀ * M * sortedEigenUnitary hH) hs
    _ = ((sortedEigenUnitary hH)ᵀ * sortedEigenUnitary hH) *
          Matrix.diagonal (sortedEigenvalues hH) *
          ((sortedEigenUnitary hH)ᵀ * sortedEigenUnitary hH) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (sortedEigenvalues hH) := by
          rw [sortedEigenUnitary_transpose_mul hH, Matrix.one_mul, Matrix.mul_one]

/-- The sum of sorted eigenvalues equals the trace of `H`. -/
theorem sum_sortedEigenvalues_eq_trace {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    ∑ i : Fin d, sortedEigenvalues hH i = H.trace := by
  have htr : (Matrix.diagonal (sortedEigenvalues hH)).trace = H.trace := by
    rw [← sortedEigenUnitary_conj_eq_diagonal hH, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      sortedEigenUnitary_mul_transpose hH, Matrix.one_mul]
  simpa only [Matrix.trace_diagonal] using htr

section PosDefExtrema

variable [NeZero d]

/-- Largest eigenvalue `λ_max = λ_0` of `H`. -/
noncomputable def eigMax {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) : ℝ :=
  sortedEigenvalues hH ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩

lemma eigMax_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    eigMax hH = sortedEigenvalues hH ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ := rfl

/-- Smallest eigenvalue `λ_min = λ_{d-1}` of `H`. -/
noncomputable def eigMin {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) : ℝ :=
  sortedEigenvalues hH ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) one_pos⟩

lemma eigMin_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    eigMin hH =
      sortedEigenvalues hH ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) one_pos⟩ := rfl

/-- Condition number `κ = λ_max / λ_min` of `H`. -/
noncomputable def condNum {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) : ℝ :=
  eigMax hH / eigMin hH

lemma condNum_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    condNum hH = eigMax hH / eigMin hH := rfl

/-- Every eigenvalue is bounded above by `eigMax hH`. -/
theorem sortedEigenvalues_le_eigMax {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (i : Fin d) : sortedEigenvalues hH i ≤ eigMax hH :=
  antitone_sortedEigenvalues hH (Fin.zero_le i)

/-- Every eigenvalue is bounded below by `eigMin hH`. -/
theorem eigMin_le_sortedEigenvalues {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (i : Fin d) : eigMin hH ≤ sortedEigenvalues hH i :=
  antitone_sortedEigenvalues hH (Nat.le_sub_one_of_lt i.isLt)

theorem eigMax_pos {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) : 0 < eigMax hH.1 :=
  pos_sortedEigenvalues hH _

theorem eigMin_pos {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) : 0 < eigMin hH.1 :=
  pos_sortedEigenvalues hH _

theorem eigMin_le_eigMax {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    eigMin hH ≤ eigMax hH :=
  eigMin_le_sortedEigenvalues hH _

theorem trace_pos_of_posDef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) : 0 < H.trace := by
  rw [← sum_sortedEigenvalues_eq_trace hH.1]
  exact Finset.sum_pos (fun i _ ↦ pos_sortedEigenvalues hH i) Finset.univ_nonempty

theorem eigMax_le_trace {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    eigMax hH.1 ≤ H.trace := by
  rw [← sum_sortedEigenvalues_eq_trace hH.1]
  exact Finset.single_le_sum (f := sortedEigenvalues hH.1)
    (fun i _ ↦ nonneg_sortedEigenvalues hH i) (Finset.mem_univ _)

theorem one_le_condNum {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    1 ≤ condNum hH.1 :=
  (one_le_div (eigMin_pos hH)).mpr (eigMin_le_eigMax hH.1)

end PosDefExtrema

end SpectralSetup

section PowerLaw

/-- Two-sided power-law spectrum assumption `λ_i ≍ i^{-a}` with exponent `a > 1` and uniform
constants `0 < c₁ ≤ c₂`: `c₁ (i+1)^{-a} ≤ λ_i ≤ c₂ (i+1)^{-a}` for all `i : Fin d`. -/
structure IsPowerLawSpectrum {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (a c₁ c₂ : ℝ) : Prop where
  /-- Power-law decay exponent strictly greater than `1`, ensuring summable spectrum. -/
  one_lt_a : 1 < a
  /-- Strict positivity of the lower multiplicative envelope constant `c₁`. -/
  c₁_pos : 0 < c₁
  /-- Ordering between the lower and upper envelope constants `c₁ ≤ c₂`. -/
  c₁_le_c₂ : c₁ ≤ c₂
  /-- Symmetry and positive definiteness of the data covariance matrix `H`. -/
  posDef : H.PosDef
  /-- Pointwise lower power-law bound `c₁ (i + 1)^{-a} ≤ λ_i` on sorted eigenvalues. -/
  lower : ∀ i : Fin d, c₁ * ((i.1 : ℝ) + 1) ^ (-a) ≤ sortedEigenvalues posDef.1 i
  /-- Pointwise upper power-law bound `λ_i ≤ c₂ (i + 1)^{-a}` on sorted eigenvalues. -/
  upper : ∀ i : Fin d, sortedEigenvalues posDef.1 i ≤ c₂ * ((i.1 : ℝ) + 1) ^ (-a)

lemma isPowerLawSpectrum_iff {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {a c₁ c₂ : ℝ} :
    IsPowerLawSpectrum H a c₁ c₂ ↔
      1 < a ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∃ hH : H.PosDef,
          (∀ i : Fin d, c₁ * ((i.1 : ℝ) + 1) ^ (-a) ≤ sortedEigenvalues hH.1 i) ∧
          (∀ i : Fin d, sortedEigenvalues hH.1 i ≤ c₂ * ((i.1 : ℝ) + 1) ^ (-a)) := by
  constructor
  · rintro ⟨ha, hc1, hle, hH, hlo, hhi⟩
    exact ⟨ha, hc1, hle, hH, hlo, hhi⟩
  · rintro ⟨ha, hc1, hle, hH, hlo, hhi⟩
    exact ⟨ha, hc1, hle, hH, hlo, hhi⟩

private lemma intervalIntegrable_rpow_of_pos {a x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-a)) MeasureTheory.volume x y := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hxy]
  exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hx ht.1).ne'

/-- Elementary integral bound: for `a > 1` and `m ≥ 1`,
`(m + 1) ^ (-a) ≤ ∫ x in m..(m + 1), x ^ (-a)`. -/
private lemma rpow_neg_le_integral_succ {a : ℝ} (ha : 1 < a) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) + 1) ^ (-a) ≤ ∫ x in (m : ℝ)..((m : ℝ) + 1), x ^ (-a) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-a)) MeasureTheory.volume
      (m : ℝ) ((m : ℝ) + 1) :=
    intervalIntegrable_rpow_of_pos hm0 (by linarith)
  have hconst : ((m : ℝ) + 1) ^ (-a) =
      ∫ _ in (m : ℝ)..((m : ℝ) + 1), ((m : ℝ) + 1) ^ (-a) := by
    simp
  rw [hconst]
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_lt_of_le hm0 hx.1
  exact Real.rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith)

/-- Power-law harmonic sum bound: for `a > 1` and `d ≥ 1`,
`1 ≤ ∑ i : Fin d, ((i.1 : ℝ) + 1) ^ (-a) ≤ a / (a - 1)`. -/
theorem sum_rpow_neg_bounds {d : ℕ} [NeZero d] {a : ℝ} (ha : 1 < a) :
    1 ≤ ∑ i : Fin d, ((i.1 : ℝ) + 1) ^ (-a) ∧
      ∑ i : Fin d, ((i.1 : ℝ) + 1) ^ (-a) ≤ a / (a - 1) := by
  have h1_lt : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hsplit : ∑ i : Fin d, ((i.1 : ℝ) + 1) ^ (-a) =
      1 + ∑ k ∈ Finset.Ico 1 d, ((k : ℝ) + 1) ^ (-a) := by
    have hfin : ∑ i : Fin d, ((i.1 : ℝ) + 1) ^ (-a) =
        ∑ k ∈ Finset.range d, ((k : ℝ) + 1) ^ (-a) := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hfin, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h1_lt]
    norm_num
  have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 d, ((k : ℝ) + 1) ^ (-a) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨by linarith, ?_⟩
  rw [hsplit]
  have hsum_le : ∑ k ∈ Finset.Ico 1 d, ((k : ℝ) + 1) ^ (-a) ≤
      ∑ k ∈ Finset.Ico 1 d, ∫ x in (k : ℝ)..((k : ℝ) + 1), x ^ (-a) :=
    Finset.sum_le_sum fun k hk ↦ rpow_neg_le_integral_succ ha k (Finset.mem_Ico.mp hk).1
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Ico 1 n, ∫ x in (k : ℝ)..((k : ℝ) + 1), x ^ (-a) =
        ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-a) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h1m : IntervalIntegrable (fun x : ℝ ↦ x ^ (-a)) MeasureTheory.volume 1 (m : ℝ) :=
        intervalIntegrable_rpow_of_pos zero_lt_one hm1
      have hmm1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-a)) MeasureTheory.volume
          (m : ℝ) ((m : ℝ) + 1) :=
        intervalIntegrable_rpow_of_pos (by linarith) (by linarith)
      simpa [Nat.cast_add, Nat.cast_one] using
        (intervalIntegral.integral_add_adjacent_intervals h1m hmm1)
  have hint_eval : ∫ x in (1 : ℝ)..(d : ℝ), x ^ (-a) =
      (1 - (d : ℝ) ^ (1 - a)) / (a - 1) := by
    have hne : -a ≠ -1 := by linarith
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast h1_lt
    have h0mem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (d : ℝ) := by
      rw [Set.uIcc_of_le h1d]
      intro h0
      linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨hne, h0mem⟩)]
    have hsub : -a + 1 = -(a - 1) := by ring
    rw [hsub, Real.one_rpow]
    have ha1 : a - 1 ≠ 0 := by linarith
    have hdrpow : (d : ℝ) ^ (-(a - 1)) = (d : ℝ) ^ (1 - a) := by congr 1; ring
    rw [hdrpow]
    field_simp [ha1]
    ring
  have hdrpow_nonneg : 0 ≤ (d : ℝ) ^ (1 - a) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have ha1_pos : 0 < a - 1 := by linarith
  calc
    1 + ∑ k ∈ Finset.Ico 1 d, ((k : ℝ) + 1) ^ (-a)
        ≤ 1 + ∫ x in (1 : ℝ)..(d : ℝ), x ^ (-a) := by
          linarith [hsum_le, htele d h1_lt]
    _ = 1 + (1 - (d : ℝ) ^ (1 - a)) / (a - 1) := by rw [hint_eval]
    _ ≤ 1 + 1 / (a - 1) := by
        gcongr
        linarith
    _ = a / (a - 1) := by field_simp [ha1_pos.ne']; ring

/-- Two-sided trace, `eigMax`, and `eigMin` bounds for a power-law spectrum. -/
theorem powerLaw_spectrum_bounds {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} {a c₁ c₂ : ℝ}
    (hpow : IsPowerLawSpectrum H a c₁ c₂) :
    (c₁ ≤ eigMax hpow.posDef.1 ∧ eigMax hpow.posDef.1 ≤ c₂) ∧
    (c₁ * (d : ℝ) ^ (-a) ≤ eigMin hpow.posDef.1 ∧
      eigMin hpow.posDef.1 ≤ c₂ * (d : ℝ) ^ (-a)) ∧
    (c₁ ≤ H.trace ∧ H.trace ≤ c₂ * (a / (a - 1))) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hmax_lo := hpow.lower ⟨0, hd⟩
  have hmax_hi := hpow.upper ⟨0, hd⟩
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hmax_lo hmax_hi
  have hmin_lo := hpow.lower ⟨d - 1, Nat.sub_lt hd one_pos⟩
  have hmin_hi := hpow.upper ⟨d - 1, Nat.sub_lt hd one_pos⟩
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub hd]; simp
  rw [hd_cast] at hmin_lo hmin_hi
  have hsum := sum_rpow_neg_bounds (d := d) hpow.one_lt_a
  have htr_lo : c₁ * ∑ i : Fin d, ((i.1 : ℝ) + 1) ^ (-a) ≤ H.trace := by
    rw [← sum_sortedEigenvalues_eq_trace hpow.posDef.1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hpow.lower i
  have htr_hi : H.trace ≤ c₂ * ∑ i : Fin d, ((i.1 : ℝ) + 1) ^ (-a) := by
    rw [← sum_sortedEigenvalues_eq_trace hpow.posDef.1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hpow.upper i
  refine ⟨⟨hmax_lo, hmax_hi⟩, ⟨hmin_lo, hmin_hi⟩, ?_, ?_⟩
  · exact (le_mul_of_one_le_right hpow.c₁_pos.le hsum.1).trans htr_lo
  · exact htr_hi.trans (mul_le_mul_of_nonneg_left hsum.2 (hpow.c₁_pos.le.trans hpow.c₁_le_c₂))

end PowerLaw

end Papers.arxiv_2606_19179
