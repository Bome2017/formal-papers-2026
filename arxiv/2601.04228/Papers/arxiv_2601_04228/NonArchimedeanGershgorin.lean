module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean Brauer
   Oval (of Cassini) Theorem and Applications", arXiv:2601.04228,
   https://arxiv.org/abs/2601.04228. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04228.BrauerOval

/-!
# Non-Archimedean Gershgorin (Nica–Sprague), Frobenius, Polynomial Bounds, and Li–Li Nonsingularity

This module formalizes the non-Archimedean results in Section 1 of K. Mahesh Krishna,
*Non-Archimedean Brauer Oval (of Cassini) Theorem and Applications* (`arXiv:2601.04228`), over an
arbitrary non-Archimedean valued field `[NormedField K] [IsUltrametricDist K]`:

1. **Nica–Sprague disk and nonsingularity theorems and their equivalence**: row and column
   non-Archimedean Gershgorin disk inclusions, strict diagonal dominance nonsingularity, and their
   equivalence for every $n \in \mathbb{N}$.
2. **Non-Archimedean Frobenius eigenvalue and determinant bounds**: upper bounds on eigenvalues and
   determinants in terms of `maxRowMax A` and `maxColMax A`.
3. **Nica–Sprague polynomial zero bounds and direct companion-free proof**: companion-matrix upper
   and reciprocal lower bounds on polynomial roots, together with the paper's direct ultrametric
   proof via division by $\lambda^n$.
4. **Li–Li (Non-Archimedean Ostrowski) nonsingularity theorem**: pairwise row or column dominance
   implies invertibility for square matrices of order at least $2$.

## Main declarations

- `Papers.arxiv_2601_04228.nicaSprague_row_inclusion`,
  `Papers.arxiv_2601_04228.nicaSprague_col_inclusion`,
  `Papers.arxiv_2601_04228.nicaSprague_disk_theorem`:
  Nica–Sprague Disk Theorem.
- `Papers.arxiv_2601_04228.nicaSprague_nonsingularity`,
  `Papers.arxiv_2601_04228.nicaSprague_row_iff_nonsingularity`,
  `Papers.arxiv_2601_04228.nicaSprague_col_iff_nonsingularity`:
  Nica–Sprague Nonsingularity Theorem and row/column equivalences.
- `Papers.arxiv_2601_04228.nonArch_frobenius_eigenvalue_bound`,
  `Papers.arxiv_2601_04228.nonArch_frobenius_det_bound`:
  non-Archimedean Frobenius bounds.
- `Papers.arxiv_2601_04228.nicaSprague_poly_row_bound`,
  `Papers.arxiv_2601_04228.nicaSprague_poly_col_bound`,
  `Papers.arxiv_2601_04228.nicaSprague_poly_upper_bound`,
  `Papers.arxiv_2601_04228.nicaSprague_poly_upper_bound_direct`,
  `Papers.arxiv_2601_04228.nicaSprague_poly_inv_row_bound`,
  `Papers.arxiv_2601_04228.nicaSprague_poly_inv_col_bound`,
  `Papers.arxiv_2601_04228.nicaSprague_poly_lower_bound`:
  Nica–Sprague upper and lower bounds for polynomial zeros and direct proof.
- `Papers.arxiv_2601_04228.liLi_nonsingularity_theorem`,
  `Papers.arxiv_2601_04228.liLi_nonsingularity_theorem_fin`:
  Li–Li Nonsingularity Theorem.

## Source correspondence

- `BRAUER.tex` (`arXiv:2601.04228`), Section 1 (lines 373–543):
  - `\label{NS}` (lines 374–382): `nicaSprague_row_inclusion`, `nicaSprague_col_inclusion`,
    `nicaSprague_disk_theorem`.
  - `\label{NS2}` (lines 383–393): `isUnit_of_offDiagRowMax_lt_norm_diag`,
    `isUnit_of_offDiagColMax_lt_norm_diag`, `nicaSprague_nonsingularity`.
  - Unlabelled Nica–Sprague equivalences (lines 395–422):
    `nicaSprague_row_iff_nonsingularity`, `nicaSprague_col_iff_nonsingularity`.
  - Unlabelled non-Archimedean Frobenius theorem (lines 424–434):
    `nonArch_frobenius_eigenvalue_bound`, `nonArch_frobenius_det_bound`.
  - Unlabelled Nica–Sprague polynomial theorems and `\label{NSB}` (lines 449–512):
    `nicaSprague_poly_row_bound`, `nicaSprague_poly_col_bound`, `nicaSprague_poly_upper_bound`,
    `nicaSprague_poly_inv_row_bound`, `nicaSprague_poly_inv_col_bound`,
    `nicaSprague_poly_lower_bound`.
  - Direct ultrametric proof of `\label{NSB}` (lines 513–530):
    `nicaSprague_poly_upper_bound_direct`.
  - `\label{LLT}` (lines 532–543): `isUnit_of_offDiagRowMax_mul_lt_norm_diag_mul`,
    `isUnit_of_offDiagColMax_mul_lt_norm_diag_mul`, `liLi_nonsingularity_theorem`,
    `liLi_nonsingularity_theorem_fin`.

## Formalization Notes

- On line 466, $|c_o|$ is a typographical variant of $|c_0|$.
- `\label{LLT}` (`BRAUER.tex:532-543`) requires matrix order $n \ge 2$ (`[Nontrivial ι]` or
  `2 ≤ n`); at $n = 1$ the pairwise condition $j \neq k$ is vacuous for $[0] \in \mathrm{M}_1(K)$
  (formalized in `Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2601_04228

open Polynomial
open scoped Matrix

/-! ### 1. Nica–Sprague Disk and Nonsingularity Theorems and Equivalences -/

section NicaSpragueMatrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

private lemma norm_sum_le_sup_ultra [IsUltrametricDist K] {α : Type*} (s : Finset α) (f : α → K) :
    ‖∑ a ∈ s, f a‖ ≤ ↑(s.sup fun a ↦ ‖f a‖₊) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hna := IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mp
      (inferInstance : IsUltrametricDist K)
    rw [Finset.sum_insert ha, Finset.sup_insert, NNReal.coe_max, coe_nnNorm]
    exact (hna (f a) (∑ x ∈ s, f x)).trans (max_le_max le_rfl ih)

/-- **Nica–Sprague row disk localization (`mulVec` form)**: over a non-Archimedean valued field, if
`A *ᵥ x = lam • x` with `x ≠ 0`, then `lam ∈ nonArchRowDisk A j` for some `j : ι`. -/
theorem exists_mem_nonArchRowDisk_of_mulVec_eq_smul [IsUltrametricDist K] {A : Matrix ι ι K}
    {x : ι → K} {lam : K} (hAx : A *ᵥ x = lam • x) (hx : x ≠ 0) :
    ∃ j : ι, lam ∈ nonArchRowDisk A j := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
  have hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  obtain ⟨j, -, hj_sup⟩ := Finset.exists_mem_eq_sup' hne_univ (fun l ↦ ‖x l‖)
  have hxj_pos : 0 < ‖x j‖ := (norm_pos_iff.mpr hk₀).trans_le
    (hj_sup ▸ Finset.le_sup' (fun l ↦ ‖x l‖) (Finset.mem_univ k₀))
  have hrow : (lam - A j j) * x j = ∑ p ∈ Finset.univ.erase j, A j p * x p := by
    have hj : ∑ p : ι, A j p * x p = lam * x j := congrFun hAx j
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ A j p * x p) (Finset.mem_univ j)] at hj
    linear_combination hj.symm
  have hprod : ‖lam - A j j‖ * ‖x j‖ ≤ offDiagRowMax A j * ‖x j‖ := by
    calc
      ‖lam - A j j‖ * ‖x j‖ = ‖(lam - A j j) * x j‖ := (norm_mul _ _).symm
      _ = ‖∑ p ∈ Finset.univ.erase j, A j p * x p‖ := by rw [hrow]
      _ ≤ ↑((Finset.univ.erase j).sup fun p ↦ ‖A j p * x p‖₊) := norm_sum_le_sup_ultra _ _
      _ ≤ offDiagRowMax A j * ‖x j‖ := by
        have hnn : 0 ≤ offDiagRowMax A j * ‖x j‖ :=
          mul_nonneg (offDiagRowMax_nonneg A j) hxj_pos.le
        rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
        refine Finset.sup_le fun p hp ↦ ?_
        have hp_ne : p ≠ j := (Finset.mem_erase.mp hp).1
        have hx_le : ‖x p‖ ≤ ‖x j‖ :=
          hj_sup ▸ Finset.le_sup' (fun l ↦ ‖x l‖) (Finset.mem_univ p)
        refine (Real.le_toNNReal_iff_coe_le hnn).mpr ?_
        rw [coe_nnNorm, norm_mul]
        exact mul_le_mul (norm_le_offDiagRowMax hp_ne) hx_le (norm_nonneg _)
          (offDiagRowMax_nonneg A j)
  exact ⟨j, mem_nonArchRowDisk_iff.mpr (le_of_mul_le_mul_right hprod hxj_pos)⟩

/-- **Nica–Sprague row disk inclusion**: over a non-Archimedean valued field, `matrixSpectrum A`
is contained in `⋃ j : ι, nonArchRowDisk A j`. -/
theorem nicaSprague_row_inclusion [IsUltrametricDist K] (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ j : ι, nonArchRowDisk A j := by
  intro lam hlam
  obtain ⟨x, hx_ne, hAx⟩ := mem_matrixSpectrum_iff_exists_mulVec.mp hlam
  obtain ⟨j, hj⟩ := exists_mem_nonArchRowDisk_of_mulVec_eq_smul hAx hx_ne
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- **Nica–Sprague column disk inclusion**: over a non-Archimedean valued field, `matrixSpectrum A`
is contained in `⋃ k : ι, nonArchColDisk A k`. -/
theorem nicaSprague_col_inclusion [IsUltrametricDist K] (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ k : ι, nonArchColDisk A k := by
  rw [← matrixSpectrum_transpose A]
  refine (nicaSprague_row_inclusion Aᵀ).trans ?_
  refine Set.iUnion_mono fun k ↦ ?_
  rw [nonArchColDisk_eq_transpose]

/-- **Nica–Sprague Disk Theorem** (combined row and column inclusions). -/
theorem nicaSprague_disk_theorem [IsUltrametricDist K] (A : Matrix ι ι K) :
    (matrixSpectrum A ⊆ ⋃ j : ι, nonArchRowDisk A j) ∧
      (matrixSpectrum A ⊆ ⋃ k : ι, nonArchColDisk A k) :=
  ⟨nicaSprague_row_inclusion A, nicaSprague_col_inclusion A⟩

/-- Strict non-Archimedean row diagonal dominance `h_j(A) < ‖A j j‖` implies `IsUnit A`. -/
theorem isUnit_of_offDiagRowMax_lt_norm_diag [IsUltrametricDist K] {A : Matrix ι ι K}
    (hA : ∀ j : ι, offDiagRowMax A j < ‖A j j‖) :
    IsUnit A := by
  by_contra hnot
  have h0 : (0 : K) ∈ matrixSpectrum A := zero_mem_matrixSpectrum_iff_not_isUnit.mpr hnot
  have hmem := nicaSprague_row_inclusion A h0
  simp only [Set.mem_iUnion, mem_nonArchRowDisk_iff, zero_sub, norm_neg] at hmem
  obtain ⟨j, hj⟩ := hmem
  exact (hA j).not_ge hj

/-- Strict non-Archimedean column diagonal dominance `v_k(A) < ‖A k k‖` implies `IsUnit A`. -/
theorem isUnit_of_offDiagColMax_lt_norm_diag [IsUltrametricDist K] {A : Matrix ι ι K}
    (hA : ∀ k : ι, offDiagColMax A k < ‖A k k‖) :
    IsUnit A := by
  have hunit_tr : IsUnit Aᵀ := isUnit_of_offDiagRowMax_lt_norm_diag fun k ↦ by
    simpa [offDiagRowMax_transpose] using hA k
  exact A.isUnit_iff_isUnit_det.mpr
    (by simpa [Matrix.det_transpose] using Aᵀ.isUnit_iff_isUnit_det.mp hunit_tr)

/-- **Nica–Sprague Nonsingularity Theorem** (strict non-Archimedean row or column diagonal
dominance). -/
theorem nicaSprague_nonsingularity [IsUltrametricDist K] {A : Matrix ι ι K}
    (hA : (∀ j : ι, offDiagRowMax A j < ‖A j j‖) ∨ (∀ k : ι, offDiagColMax A k < ‖A k k‖)) :
    IsUnit A :=
  hA.elim isUnit_of_offDiagRowMax_lt_norm_diag isUnit_of_offDiagColMax_lt_norm_diag

end NicaSpragueMatrix

section NicaSpragueEquivalence

/-- **Theorem 1.18** (`BRAUER.tex:395`): equivalence of Nica–Sprague row disk inclusion and strict
row dominance nonsingularity for every `n : ℕ`. -/
theorem nicaSprague_row_iff_nonsingularity (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K, matrixSpectrum A ⊆ ⋃ j : Fin n, nonArchRowDisk A j) ↔
    (∀ B : Matrix (Fin n) (Fin n) K,
      (∀ j : Fin n, offDiagRowMax B j < ‖B j j‖) → IsUnit B) := by
  refine ⟨fun hinc B hdom ↦ ?_, fun hunit A lam hlam ↦ ?_⟩
  · by_contra hnot
    have h0 : (0 : K) ∈ matrixSpectrum B := zero_mem_matrixSpectrum_iff_not_isUnit.mpr hnot
    have hmem := hinc B h0
    simp only [Set.mem_iUnion, mem_nonArchRowDisk_iff, zero_sub, norm_neg] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact (hdom j).not_ge hj
  · by_contra hnot
    simp only [Set.mem_iUnion, mem_nonArchRowDisk_iff, not_exists, not_le] at hnot
    let B : Matrix (Fin n) (Fin n) K := lam • 1 - A
    have hnot_unit : ¬ IsUnit B :=
      zero_mem_matrixSpectrum_iff_not_isUnit.mp
        (mem_matrixSpectrum_iff_zero_mem_smul_one_sub.mp hlam)
    refine hnot_unit (hunit B fun j ↦ ?_)
    have hlt := hnot j
    have hbj : ‖B j j‖ = ‖lam - A j j‖ := by simp [B]
    rw [offDiagRowMax_smul_one_sub, hbj]
    exact hlt

/-- **Theorem 1.19** (`BRAUER.tex:409`): equivalence of Nica–Sprague column disk inclusion and
strict column dominance nonsingularity for every `n : ℕ`. -/
theorem nicaSprague_col_iff_nonsingularity (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K, matrixSpectrum A ⊆ ⋃ k : Fin n, nonArchColDisk A k) ↔
    (∀ B : Matrix (Fin n) (Fin n) K,
      (∀ k : Fin n, offDiagColMax B k < ‖B k k‖) → IsUnit B) := by
  have hrow := nicaSprague_row_iff_nonsingularity K n
  refine ⟨fun hcol ↦ ?_, fun hcol_unit ↦ ?_⟩
  · have hrow_inc : ∀ A : Matrix (Fin n) (Fin n) K,
        matrixSpectrum A ⊆ ⋃ j : Fin n, nonArchRowDisk A j := by
      intro A
      simpa [matrixSpectrum_transpose, nonArchColDisk_eq_transpose] using hcol Aᵀ
    intro B hdom
    have hunit_tr : IsUnit Bᵀ := hrow.mp hrow_inc Bᵀ fun k ↦ by
      simpa [offDiagRowMax_transpose] using hdom k
    exact B.isUnit_iff_isUnit_det.mpr
      (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
  · have hrow_unit : ∀ B : Matrix (Fin n) (Fin n) K,
        (∀ j : Fin n, offDiagRowMax B j < ‖B j j‖) → IsUnit B := by
      intro B hdom
      have hunit_tr : IsUnit Bᵀ := hcol_unit Bᵀ fun k ↦ by
        simpa [offDiagColMax_transpose] using hdom k
      exact B.isUnit_iff_isUnit_det.mpr
        (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
    intro A
    simpa [matrixSpectrum_transpose, nonArchColDisk_eq_transpose] using (hrow.mpr hrow_unit) Aᵀ

end NicaSpragueEquivalence

section NonArchFrobeniusAndPoly
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-! ### 2. Non-Archimedean Frobenius Eigenvalue and Determinant Bounds -/

/-- **Non-Archimedean Frobenius eigenvalue bound**: over a non-Archimedean valued field, every
eigenvalue `lam ∈ matrixSpectrum A` satisfies
`‖lam‖ ≤ min (maxRowMax A) (maxColMax A) ≤ (maxRowMax A + maxColMax A) / 2`. -/
theorem nonArch_frobenius_eigenvalue_bound [IsUltrametricDist K] (A : Matrix ι ι K) {lam : K}
    (hlam : lam ∈ matrixSpectrum A) :
    ‖lam‖ ≤ min (maxRowMax A) (maxColMax A) ∧
      min (maxRowMax A) (maxColMax A) ≤ (maxRowMax A + maxColMax A) / 2 := by
  refine ⟨?_, ?_⟩
  · have hmem := nicaSprague_row_inclusion A hlam
    simp only [Set.mem_iUnion, mem_nonArchRowDisk_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hna := IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mp
      (inferInstance : IsUltrametricDist K)
    have hlam_le : ‖lam‖ ≤ Matrix.maxEntryNorm A := by
      have hsplit : lam = (lam - A j j) + A j j := by ring
      calc
        ‖lam‖ = ‖(lam - A j j) + A j j‖ := congrArg norm hsplit
        _ ≤ max ‖lam - A j j‖ ‖A j j‖ := hna _ _
        _ ≤ max (offDiagRowMax A j) ‖A j j‖ := max_le_max hj le_rfl
        _ ≤ Matrix.maxEntryNorm A := by
          refine max_le ?_ (Matrix.norm_apply_le_maxEntryNorm A j j)
          rw [offDiagRowMax_le_iff]
          exact ⟨Matrix.maxEntryNorm_nonneg A,
            fun k _ ↦ Matrix.norm_apply_le_maxEntryNorm A j k⟩
    rw [maxRowMax_eq_maxEntryNorm, maxColMax_eq_maxEntryNorm, min_self]
    exact hlam_le
  · have h1 := min_le_left (maxRowMax A) (maxColMax A)
    have h2 := min_le_right (maxRowMax A) (maxColMax A)
    linarith

/-- **Non-Archimedean Frobenius determinant bound**: over a non-Archimedean valued field, for any
`A : Matrix ι ι K` with `n = Fintype.card ι`,
`‖A.det‖ ≤ min (maxRowMax A ^ n) (maxColMax A ^ n) ≤ (maxRowMax A ^ n + maxColMax A ^ n) / 2`. -/
theorem nonArch_frobenius_det_bound [IsUltrametricDist K] (A : Matrix ι ι K) :
    ‖A.det‖ ≤ min (maxRowMax A ^ Fintype.card ι) (maxColMax A ^ Fintype.card ι) ∧
      min (maxRowMax A ^ Fintype.card ι) (maxColMax A ^ Fintype.card ι) ≤
        (maxRowMax A ^ Fintype.card ι + maxColMax A ^ Fintype.card ι) / 2 := by
  refine ⟨?_, ?_⟩
  · rw [maxRowMax_eq_maxEntryNorm, maxColMax_eq_maxEntryNorm, min_self, Matrix.det_apply]
    have hnn : 0 ≤ Matrix.maxEntryNorm A ^ Fintype.card ι :=
      pow_nonneg (Matrix.maxEntryNorm_nonneg A) _
    have hsup_le : ↑((Finset.univ : Finset (Equiv.Perm ι)).sup
        fun σ ↦ ‖Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i‖₊) ≤
        Matrix.maxEntryNorm A ^ Fintype.card ι := by
      rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
      refine Finset.sup_le fun σ _ ↦ (Real.le_toNNReal_iff_coe_le hnn).mpr ?_
      rw [coe_nnNorm]
      have hsign : ‖Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i‖ = ‖∏ i : ι, A (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · rw [h1, one_smul]
        · rw [hm1, Units.neg_smul, one_smul, norm_neg]
      rw [hsign, norm_prod]
      calc
        (∏ i : ι, ‖A (σ i) i‖) ≤ ∏ _i : ι, Matrix.maxEntryNorm A := by
          gcongr with i
          exact Matrix.norm_apply_le_maxEntryNorm A (σ i) i
        _ = Matrix.maxEntryNorm A ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_univ]
    exact (norm_sum_le_sup_ultra _ _).trans hsup_le
  · have h1 := min_le_left (maxRowMax A ^ Fintype.card ι) (maxColMax A ^ Fintype.card ι)
    have h2 := min_le_right (maxRowMax A ^ Fintype.card ι) (maxColMax A ^ Fintype.card ι)
    linarith

/-! ### 3. Nica–Sprague Polynomial Zero Bounds and Direct Proof -/

/-- **Theorem 1.21** (`BRAUER.tex:449`, Nica–Sprague row companion bound for polynomial zeros): for
monic `p` of `natDegree = n` and root `lam`, either `‖lam‖ ≤ 1` or
`‖lam + p.coeff (n - 1)‖ ≤ max_{0 ≤ j ≤ n - 2} ‖p.coeff j‖`. -/
theorem nicaSprague_poly_row_bound [IsUltrametricDist K] {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ 1 ∨
      ‖lam + p.coeff (n - 1)‖ ≤ ↑((Finset.range (n - 1)).sup fun j ↦ ‖p.coeff j‖₊) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
    (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
  have hloc := nicaSprague_row_inclusion (frobeniusCompanion (d + 1) p) hmem_spec
  simp only [Set.mem_iUnion, mem_nonArchRowDisk_iff] at hloc
  obtain ⟨i, hi⟩ := hloc
  by_cases hlt : i.1 < d
  · left
    rw [frobeniusCompanion_diag, ite_eq_left hlt, offDiagRowMax_frobeniusCompanion,
      ite_eq_left hlt, sub_zero] at hi
    exact hi
  · right
    rw [frobeniusCompanion_diag, ite_eq_right hlt, offDiagRowMax_frobeniusCompanion,
      ite_eq_right hlt, sub_neg_eq_add] at hi
    simpa using hi

/-- **Nica–Sprague column companion bound for polynomial zeros**: for monic `p` of `natDegree = n`
and root `lam`, either `‖lam‖ ≤ ‖p.coeff 0‖`, or `‖lam‖ ≤ max 1 ‖p.coeff j‖` for some
`1 ≤ j ≤ n - 2`, or `‖lam + p.coeff (n - 1)‖ ≤ 1`. -/
theorem nicaSprague_poly_col_bound [IsUltrametricDist K] {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ ‖p.coeff 0‖ ∨
      (∃ j ∈ Finset.Ico 1 (n - 1), ‖lam‖ ≤ max 1 ‖p.coeff j‖) ∨
      ‖lam + p.coeff (n - 1)‖ ≤ 1 := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    left
    have hr : p.eval lam = 0 := hroot
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, mul_one, pow_one, ← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff,
      one_mul] at hr
    have hlam_eq : lam = -p.coeff 0 := by linear_combination hr
    rw [hlam_eq, norm_neg]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
      (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
    have hloc := nicaSprague_col_inclusion (frobeniusCompanion (d + 1) p) hmem_spec
    simp only [Set.mem_iUnion, mem_nonArchColDisk_iff] at hloc
    obtain ⟨k, hk⟩ := hloc
    rw [offDiagColMax_frobeniusCompanion hd] at hk
    by_cases hk0 : k.1 = 0
    · left
      have hk_lt_d : k.1 < d := by omega
      rw [ite_eq_left hk0, frobeniusCompanion_diag, ite_eq_left hk_lt_d, sub_zero] at hk
      exact hk
    · rw [ite_eq_right hk0] at hk
      by_cases hk_lt_d : k.1 < d
      · right
        left
        rw [ite_eq_left hk_lt_d, frobeniusCompanion_diag, ite_eq_left hk_lt_d, sub_zero] at hk
        exact ⟨k.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hk⟩
      · right
        right
        rw [ite_eq_right hk_lt_d, frobeniusCompanion_diag, ite_eq_right hk_lt_d,
          sub_neg_eq_add] at hk
        simpa using hk

/-- **Nica–Sprague upper bound** (derived from companion-matrix disk localization):
every root `lam` of a monic polynomial `p` of `natDegree = n` satisfies
`‖lam‖ ≤ max 1 (max_{0 ≤ j < n} ‖p.coeff j‖)`. -/
theorem nicaSprague_poly_upper_bound [IsUltrametricDist K] {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ max 1 ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases nicaSprague_poly_row_bound hp hdeg hroot with h1 | h2
  · exact h1.trans (le_max_left _ _)
  · have hna := IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mp
      (inferInstance : IsUltrametricDist K)
    have hsplit : lam = (lam + p.coeff (n - 1)) + (-p.coeff (n - 1)) := by ring
    have hsup1 : ↑((Finset.range (n - 1)).sup fun j ↦ ‖p.coeff j‖₊) ≤
        ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) :=
      NNReal.coe_le_coe.mpr (Finset.sup_mono (Finset.range_mono (Nat.sub_le n 1)))
    have hcn1 : ‖p.coeff (n - 1)‖ ≤ ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) := by
      have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊) hmem)
    calc
      ‖lam‖ = ‖(lam + p.coeff (n - 1)) + (-p.coeff (n - 1))‖ := congrArg norm hsplit
      _ ≤ max ‖lam + p.coeff (n - 1)‖ ‖-p.coeff (n - 1)‖ := hna _ _
      _ = max ‖lam + p.coeff (n - 1)‖ ‖p.coeff (n - 1)‖ := by rw [norm_neg]
      _ ≤ ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) := max_le (h2.trans hsup1) hcn1
      _ ≤ max 1 ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) := le_max_right _ _

/-- **Direct companion-free proof of the Nica–Sprague upper bound**:
if `1 < ‖lam‖` and `p(lam) = 0`, dividing by `lam ^ n` gives
`-1 = ∑_{0 ≤ j < n} p.coeff j / lam ^ (n - j)` and applying the ultrametric triangle inequality
yields `1 ≤ (1 / ‖lam‖) * max_{0 ≤ j < n} ‖p.coeff j‖`. -/
theorem nicaSprague_poly_upper_bound_direct [IsUltrametricDist K] {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ max 1 ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) := by
  by_cases hle1 : ‖lam‖ ≤ 1
  · exact hle1.trans (le_max_left _ _)
  · push Not at hle1
    have hlam_pos : 0 < ‖lam‖ := zero_lt_one.trans hle1
    have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
    have heval : (∑ j ∈ Finset.range n, p.coeff j * lam ^ j) + lam ^ n = 0 := by
      have hr : p.eval lam = 0 := hroot
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
        Polynomial.coeff_natDegree, hp.leadingCoeff, one_mul, hdeg] at hr
      exact hr
    have hdiv : (-1 : K) = ∑ j ∈ Finset.range n, p.coeff j / lam ^ (n - j) := by
      have hpow_ne : lam ^ n ≠ 0 := pow_ne_zero n hlam_ne
      apply mul_right_cancel₀ hpow_ne
      rw [neg_one_mul, Finset.sum_mul]
      have hsum_eq : (∑ j ∈ Finset.range n, p.coeff j / lam ^ (n - j) * lam ^ n) =
          ∑ j ∈ Finset.range n, p.coeff j * lam ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        have hpow_split : lam ^ n = lam ^ (n - j) * lam ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
        have hsub_ne : lam ^ (n - j) ≠ 0 := pow_ne_zero _ hlam_ne
        rw [hpow_split]
        field_simp [hsub_ne]
      rw [hsum_eq]
      linear_combination -heval
    let M : ℝ := ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊)
    have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
    have hnn : 0 ≤ M / ‖lam‖ := div_nonneg hM_nn hlam_pos.le
    have hsup_le : ↑((Finset.range n).sup fun j ↦ ‖p.coeff j / lam ^ (n - j)‖₊) ≤
        M / ‖lam‖ := by
      rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
      refine Finset.sup_le fun j hj ↦ (Real.le_toNNReal_iff_coe_le hnn).mpr ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hpow_ge : ‖lam‖ ≤ ‖lam‖ ^ (n - j) := by
        simpa using pow_le_pow_right₀ hle1.le (by omega : 1 ≤ n - j)
      have hcj : ‖p.coeff j‖ ≤ M :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ ‖p.coeff k‖₊) hj)
      rw [coe_nnNorm, norm_div, norm_pow]
      calc
        ‖p.coeff j‖ / ‖lam‖ ^ (n - j) ≤ M / ‖lam‖ ^ (n - j) :=
          div_le_div_of_nonneg_right hcj (pow_nonneg hlam_pos.le _)
        _ ≤ M / ‖lam‖ := div_le_div_of_nonneg_left hM_nn hlam_pos hpow_ge
    have h1_le : (1 : ℝ) ≤ M / ‖lam‖ := by
      calc
        (1 : ℝ) = ‖(-1 : K)‖ := by simp
        _ = ‖∑ j ∈ Finset.range n, p.coeff j / lam ^ (n - j)‖ := congrArg norm hdiv
        _ ≤ ↑((Finset.range n).sup fun j ↦ ‖p.coeff j / lam ^ (n - j)‖₊) :=
          norm_sum_le_sup_ultra _ _
        _ ≤ M / ‖lam‖ := hsup_le
    have hlam_le_M : ‖lam‖ ≤ M := by
      have hm := mul_le_mul_of_nonneg_right h1_le hlam_pos.le
      rwa [one_mul, div_mul_cancel₀ _ (ne_of_gt hlam_pos)] at hm
    exact hlam_le_M.trans (le_max_right 1 M)

/-- **Theorem 1.23** (`BRAUER.tex:481`, Nica–Sprague reciprocal row bound) for roots of monic `p`
with `p.coeff 0 ≠ 0`. -/
theorem nicaSprague_poly_inv_row_bound [IsUltrametricDist K] {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    1 / ‖lam‖ ≤ 1 ∨
      ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤
        max (1 / ‖p.coeff 0‖) ↑((Finset.Ico 2 n).sup fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  rcases nicaSprague_poly_row_bound hq_monic hq_deg hq_root with h1 | h2
  · left
    simpa [one_div] using h1
  · right
    have hqn1 : q.coeff (n - 1) = p.coeff 1 / p.coeff 0 := by
      rw [coeff_normalizedReciprocalPoly_of_le p (by omega)]
      have hsub : p.natDegree - (n - 1) = 1 := by omega
      rw [hsub]
    have hrhs_nn : 0 ≤ max (1 / ‖p.coeff 0‖)
        ↑((Finset.Ico 2 n).sup fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) := by positivity
    have hsup_le : ↑((Finset.range (n - 1)).sup fun m ↦ ‖q.coeff m‖₊) ≤
        max (1 / ‖p.coeff 0‖) ↑((Finset.Ico 2 n).sup fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) := by
      rw [← Real.coe_toNNReal _ hrhs_nn, NNReal.coe_le_coe]
      refine Finset.sup_le fun m hm ↦ ?_
      have hm_lt : m < n - 1 := Finset.mem_range.mp hm
      rcases eq_or_ne m 0 with rfl | hm_ne0
      · have hq0 : ‖q.coeff 0‖ = 1 / ‖p.coeff 0‖ := by
          rw [coeff_zero_normalizedReciprocalPoly hp, norm_inv, one_div]
        exact (Real.le_toNNReal_iff_coe_le hrhs_nn).mpr (hq0.le.trans (le_max_left _ _))
      · have hqm : ‖q.coeff m‖ = ‖p.coeff (n - m)‖ / ‖p.coeff 0‖ := by
          rw [coeff_normalizedReciprocalPoly_of_le p (by omega), hdeg, norm_div]
        have hmem_Ico : n - m ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hle_sup : ‖p.coeff (n - m)‖ / ‖p.coeff 0‖ ≤
            ↑((Finset.Ico 2 n).sup fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) := by
          have hcast : ‖p.coeff (n - m)‖ / ‖p.coeff 0‖ =
              ↑(‖p.coeff (n - m)‖₊ / ‖p.coeff 0‖₊) := by simp
          rw [hcast]
          exact NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) hmem_Ico)
        exact (Real.le_toNNReal_iff_coe_le hrhs_nn).mpr
          ((hqm.le.trans hle_sup).trans (le_max_right _ _))
    rw [← one_div lam, hqn1] at h2
    exact h2.trans hsup_le

/-- **Theorem 1.24** (`BRAUER.tex:495`, Nica–Sprague reciprocal column bound) for roots of monic `p`
with `p.coeff 0 ≠ 0`. -/
theorem nicaSprague_poly_inv_col_bound [IsUltrametricDist K] {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    1 / ‖lam‖ ≤ 1 / ‖p.coeff 0‖ ∨
      (∃ j ∈ Finset.Ico 2 n, 1 / ‖lam‖ ≤ max 1 (‖p.coeff j‖ / ‖p.coeff 0‖)) ∨
      ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤ 1 := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  rcases nicaSprague_poly_col_bound hq_monic hq_deg hq_root with h1 | ⟨m, hm, h2⟩ | h3
  · left
    rw [norm_inv, coeff_zero_normalizedReciprocalPoly hp, norm_inv] at h1
    simpa [one_div] using h1
  · right
    left
    have hm_bounds := Finset.mem_Ico.mp hm
    rw [norm_inv, ← one_div, coeff_normalizedReciprocalPoly_of_le p (by omega), hdeg,
      norm_div] at h2
    exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩
  · right
    right
    have hqn1 : q.coeff (n - 1) = p.coeff 1 / p.coeff 0 := by
      rw [coeff_normalizedReciprocalPoly_of_le p (by omega)]
      have hsub : p.natDegree - (n - 1) = 1 := by omega
      rw [hsub]
    simpa [one_div, hqn1] using h3

/-- **Nica–Sprague lower bound** for roots of monic `p` of `natDegree = n` with `p.coeff 0 ≠ 0`:
`‖p.coeff 0‖ / max 1 (max_{0 ≤ j < n} ‖p.coeff j‖) ≤ ‖lam‖`. -/
theorem nicaSprague_poly_lower_bound [IsUltrametricDist K] {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    ‖p.coeff 0‖ / max 1 ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) ≤ ‖lam‖ := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hc0_pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hc0
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  have hup := nicaSprague_poly_upper_bound hq_monic hq_deg hq_root
  let M : ℝ := max 1 ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnn : 0 ≤ M / ‖p.coeff 0‖ := div_nonneg hM_pos.le hc0_pos.le
  have hq_sup_le : max 1 ↑((Finset.range n).sup fun m ↦ ‖q.coeff m‖₊) ≤ M / ‖p.coeff 0‖ := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hc0_pos, one_mul]
      have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hc0_le : ‖p.coeff 0‖ ≤ ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊) h0_mem)
      exact hc0_le.trans (le_max_right 1 _)
    · rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
      refine Finset.sup_le fun m hm ↦ (Real.le_toNNReal_iff_coe_le hnn).mpr ?_
      rw [coe_nnNorm]
      have hm_lt : m < n := Finset.mem_range.mp hm
      rcases eq_or_ne m 0 with rfl | hm_ne0
      · rw [coeff_zero_normalizedReciprocalPoly hp, norm_inv, ← one_div]
        exact div_le_div_of_nonneg_right (le_max_left 1 _) hc0_pos.le
      · rw [coeff_normalizedReciprocalPoly_of_le p (by omega), hdeg, norm_div]
        have hmem : n - m ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hle_sup : ‖p.coeff (n - m)‖ ≤ ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) :=
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊) hmem)
        exact div_le_div_of_nonneg_right (hle_sup.trans (le_max_right 1 _)) hc0_pos.le
  have hinv_le : ‖lam‖⁻¹ ≤ M / ‖p.coeff 0‖ := by
    rw [← norm_inv]
    exact hup.trans hq_sup_le
  rw [div_le_iff₀ hM_pos]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hinv_le hc0_pos.le) hlam_pos.le
  have h1 : ‖lam‖⁻¹ * ‖p.coeff 0‖ * ‖lam‖ = ‖p.coeff 0‖ := by
    field_simp [ne_of_gt hlam_pos]
  have h2 : M / ‖p.coeff 0‖ * ‖p.coeff 0‖ * ‖lam‖ = ‖lam‖ * M := by
    field_simp [ne_of_gt hc0_pos]
  linarith

/-! ### 4. Li–Li (Non-Archimedean Ostrowski) Nonsingularity Theorem -/

/-- **Li–Li row nonsingularity**: over a non-Archimedean valued field, when `[Nontrivial ι]`, if
`h_j(A) * h_k(A) < ‖A j j‖ * ‖A k k‖` for all `j ≠ k`, then `IsUnit A`. -/
theorem isUnit_of_offDiagRowMax_mul_lt_norm_diag_mul [IsUltrametricDist K] [Nontrivial ι]
    {A : Matrix ι ι K}
    (hA : ∀ j k : ι, j ≠ k → offDiagRowMax A j * offDiagRowMax A k < ‖A j j‖ * ‖A k k‖) :
    IsUnit A := by
  by_contra hnot
  have h0 : (0 : K) ∈ matrixSpectrum A := zero_mem_matrixSpectrum_iff_not_isUnit.mpr hnot
  have hmem := nonArch_brauer_row_inclusion A h0
  simp only [Set.mem_iUnion, mem_nonArchRowOval_iff, zero_sub, norm_neg] at hmem
  obtain ⟨j, k, hjk, hle⟩ := hmem
  exact (hA j k hjk).not_ge hle

/-- **Li–Li column nonsingularity**: over a non-Archimedean valued field, when `[Nontrivial ι]`, if
`v_j(A) * v_k(A) < ‖A j j‖ * ‖A k k‖` for all `j ≠ k`, then `IsUnit A`. -/
theorem isUnit_of_offDiagColMax_mul_lt_norm_diag_mul [IsUltrametricDist K] [Nontrivial ι]
    {A : Matrix ι ι K}
    (hA : ∀ j k : ι, j ≠ k → offDiagColMax A j * offDiagColMax A k < ‖A j j‖ * ‖A k k‖) :
    IsUnit A := by
  have hunit_tr : IsUnit Aᵀ := isUnit_of_offDiagRowMax_mul_lt_norm_diag_mul fun j k hjk ↦ by
    simpa [offDiagRowMax_transpose] using hA j k hjk
  exact A.isUnit_iff_isUnit_det.mpr
    (by simpa [Matrix.det_transpose] using Aᵀ.isUnit_iff_isUnit_det.mp hunit_tr)

/-- **Li–Li (Non-Archimedean Ostrowski) Nonsingularity Theorem** over `[Nontrivial ι]`. -/
theorem liLi_nonsingularity_theorem [IsUltrametricDist K] [Nontrivial ι] {A : Matrix ι ι K}
    (hA : (∀ j k : ι, j ≠ k → offDiagRowMax A j * offDiagRowMax A k < ‖A j j‖ * ‖A k k‖) ∨
      (∀ j k : ι, j ≠ k → offDiagColMax A j * offDiagColMax A k < ‖A j j‖ * ‖A k k‖)) :
    IsUnit A :=
  hA.elim isUnit_of_offDiagRowMax_mul_lt_norm_diag_mul isUnit_of_offDiagColMax_mul_lt_norm_diag_mul

/-- Explicit `Fin n` (`2 ≤ n`) form of the **Li–Li Nonsingularity Theorem**. -/
theorem liLi_nonsingularity_theorem_fin [IsUltrametricDist K] {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) K}
    (hA : (∀ j k : Fin n, j ≠ k → offDiagRowMax A j * offDiagRowMax A k < ‖A j j‖ * ‖A k k‖) ∨
      (∀ j k : Fin n, j ≠ k → offDiagColMax A j * offDiagColMax A k < ‖A j j‖ * ‖A k k‖)) :
    IsUnit A := by
  have hcard : 1 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have instNontriv : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact liLi_nonsingularity_theorem hA

end NonArchFrobeniusAndPoly

end Papers.arxiv_2601_04228
