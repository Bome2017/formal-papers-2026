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

public import Papers.arxiv_2601_04228.Defs

/-!
# Classical Gershgorin, Frobenius, Bell–Lagrange–Cauchy, Levy–Desplanques, Brauer, and Ostrowski

This module formalizes all classical Archimedean theorems in Section 1 of K. Mahesh Krishna,
*Non-Archimedean Brauer Oval (of Cassini) Theorem and Applications* (`arXiv:2601.04228`), stated
over arbitrary normed fields `[NormedField K]` (specializing directly to `ℂ`):

1. **Gershgorin disk theorem and Frobenius eigenvalue/determinant bounds**.
2. **Bell, Lagrange, Montel, and Cauchy upper and lower bounds for polynomial zeros**
   (`\label{LB}`, and reciprocal lower bounds).
3. **Levy–Desplanques strict diagonal dominance nonsingularity and equivalence with Gershgorin**.
4. **Brauer oval of Cassini theorem, polynomial zero bounds, Ostrowski nonsingularity, and
   equivalences**.

## Main declarations

- `Papers.arxiv_2601_04228.gershgorin_disk_theorem`,
  `Papers.arxiv_2601_04228.frobenius_eigenvalue_bound`,
  `Papers.arxiv_2601_04228.frobenius_det_bound`.
- `Papers.arxiv_2601_04228.bell_poly_row_bound`,
  `Papers.arxiv_2601_04228.lagrange_poly_upper_bound`,
  `Papers.arxiv_2601_04228.montel_poly_upper_bound`,
  `Papers.arxiv_2601_04228.bell_poly_col_bound`,
  `Papers.arxiv_2601_04228.bell_poly_upper_bound`,
  `Papers.arxiv_2601_04228.cauchy_poly_upper_bound`,
  `Papers.arxiv_2601_04228.bell_poly_inv_row_bound`,
  `Papers.arxiv_2601_04228.lagrange_and_montel_poly_lower_bounds`,
  `Papers.arxiv_2601_04228.bell_poly_inv_col_bound`,
  `Papers.arxiv_2601_04228.bell_and_cauchy_poly_lower_bounds`.
- `Papers.arxiv_2601_04228.levyDesplanques_nonsingularity`,
  `Papers.arxiv_2601_04228.gershgorin_row_iff_levyDesplanques_row`,
  `Papers.arxiv_2601_04228.gershgorin_col_iff_levyDesplanques_col`.
- `Papers.arxiv_2601_04228.brauer_oval_theorem`,
  `Papers.arxiv_2601_04228.brauer_oval_theorem_fin`,
  `Papers.arxiv_2601_04228.brauer_poly_row_bound`,
  `Papers.arxiv_2601_04228.brauer_poly_col_bound`,
  `Papers.arxiv_2601_04228.ostrowski_nonsingularity_theorem`,
  `Papers.arxiv_2601_04228.ostrowski_nonsingularity_theorem_fin`,
  `Papers.arxiv_2601_04228.brauer_row_iff_ostrowski_row`,
  `Papers.arxiv_2601_04228.brauer_col_iff_ostrowski_col`.

## Source correspondence

- `BRAUER.tex` (`arXiv:2601.04228`), Section 1 (lines 102–361):
  - `\label{GEIT}` (lines 102–111): `gershgorin_row_inclusion`, `gershgorin_col_inclusion`,
    `gershgorin_disk_theorem`.
  - `\label{FROBENIUST}` (lines 113–123): `frobenius_eigenvalue_bound`, `frobenius_det_bound`.
  - Bell/Lagrange/Montel/Cauchy polynomial theorems and `\label{LB}`, `\label{BB}` (lines
    138–238): `bell_poly_row_bound`, `lagrange_poly_upper_bound`, `montel_poly_upper_bound`,
    `bell_poly_col_bound`, `bell_poly_upper_bound`, `cauchy_poly_upper_bound`,
    `bell_poly_inv_row_bound`, `lagrange_and_montel_poly_lower_bounds`,
    `bell_poly_inv_col_bound`, `bell_and_cauchy_poly_lower_bounds`.
  - `\label{SDDT}` and row/column equivalences (lines 240–279):
    `levyDesplanques_nonsingularity`, `gershgorin_row_iff_levyDesplanques_row`,
    `gershgorin_col_iff_levyDesplanques_col`.
  - `\label{BET}`, Brauer polynomial theorems, and equivalences (lines 281–361):
    `brauer_oval_theorem`, `brauer_oval_theorem_fin`, `brauer_poly_row_bound`,
    `brauer_poly_col_bound`, `ostrowski_nonsingularity_theorem`,
    `ostrowski_nonsingularity_theorem_fin`, `brauer_row_iff_ostrowski_row`,
    `brauer_col_iff_ostrowski_col`.

## Formalization Notes

- On line 236 (Cauchy lower bound), $|a_1|, \dots, |a_{n-1}|$ is a typographical variant for the
  polynomial coefficients $|c_1|, \dots, |c_{n-1}|$.
- `\label{BET}` (`BRAUER.tex:281-290`) and `\label{ONT}` (`BRAUER.tex:322-332`) require matrix
  order $n \ge 2$ (`[Nontrivial ι]` or `2 ≤ n`), with $n = 1$ counterexamples formalized in
  `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2601_04228

open Polynomial
open scoped Matrix

/-! ### 1. Gershgorin Disk Theorem and Frobenius Bounds -/

section GershgorinAndFrobenius
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- **Gershgorin row disk inclusion**: `matrixSpectrum A ⊆ ⋃ j : ι, A.gershgorinRowDisk j`. -/
theorem gershgorin_row_inclusion (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ j : ι, A.gershgorinRowDisk j := by
  intro lam hlam
  obtain ⟨j, hj⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue
    (mem_matrixSpectrum_iff.mp hlam)
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- **Gershgorin column disk inclusion**: `matrixSpectrum A ⊆ ⋃ k : ι, gershgorinColDisk A k`. -/
theorem gershgorin_col_inclusion (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ k : ι, gershgorinColDisk A k := by
  rw [← matrixSpectrum_transpose A]
  refine (gershgorin_row_inclusion Aᵀ).trans ?_
  refine Set.iUnion_mono fun k ↦ ?_
  rw [gershgorinColDisk_eq_transpose]

/-- **Gershgorin Disk Theorem** (combined row and column inclusions). -/
theorem gershgorin_disk_theorem (A : Matrix ι ι K) :
    (matrixSpectrum A ⊆ ⋃ j : ι, A.gershgorinRowDisk j) ∧
      (matrixSpectrum A ⊆ ⋃ k : ι, gershgorinColDisk A k) :=
  ⟨gershgorin_row_inclusion A, gershgorin_col_inclusion A⟩

/-- **Frobenius eigenvalue bound**: every `lam ∈ matrixSpectrum A` satisfies
`‖lam‖ ≤ min (maxRowSum A) (maxColSum A) ≤ (maxRowSum A + maxColSum A) / 2`. -/
theorem frobenius_eigenvalue_bound (A : Matrix ι ι K) {lam : K} (hlam : lam ∈ matrixSpectrum A) :
    ‖lam‖ ≤ min (maxRowSum A) (maxColSum A) ∧
      min (maxRowSum A) (maxColSum A) ≤ (maxRowSum A + maxColSum A) / 2 := by
  have hrow_bound : ∀ B : Matrix ι ι K, lam ∈ matrixSpectrum B → ‖lam‖ ≤ maxRowSum B := by
    intro B hB
    have hmem := gershgorin_row_inclusion B hB
    simp only [Set.mem_iUnion, Matrix.mem_gershgorinRowDisk_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hsplit : lam = (lam - B j j) + B j j := by ring
    have hfull : ‖B j j‖ + B.offDiagRowSum j = ∑ k : ι, ‖B j k‖ := by
      rw [Matrix.offDiagRowSum_def]
      exact Finset.add_sum_erase Finset.univ (fun k ↦ ‖B j k‖) (Finset.mem_univ j)
    calc
      ‖lam‖ = ‖(lam - B j j) + B j j‖ := congrArg norm hsplit
      _ ≤ ‖lam - B j j‖ + ‖B j j‖ := norm_add_le _ _
      _ ≤ B.offDiagRowSum j + ‖B j j‖ := by linarith
      _ = ∑ k : ι, ‖B j k‖ := by linarith
      _ ≤ maxRowSum B := row_sum_le_maxRowSum B j
  refine ⟨le_min (hrow_bound A hlam) ?_,
    by linarith [min_le_left (maxRowSum A) (maxColSum A),
      min_le_right (maxRowSum A) (maxColSum A)]⟩
  rw [← maxRowSum_transpose]
  exact hrow_bound Aᵀ ((matrixSpectrum_transpose A).symm ▸ hlam)

private lemma norm_det_le_maxRowSum_pow (A : Matrix ι ι K) :
    ‖A.det‖ ≤ maxRowSum A ^ Fintype.card ι := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  let emb : Equiv.Perm ι ↪ (ι → ι) := ⟨fun σ i ↦ σ i, Equiv.coe_fn_injective⟩
  calc
    ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, Aᵀ (σ i) i‖
      ≤ ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i : ι, Aᵀ (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i : ι, ‖A i (σ i)‖ := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsign : ‖Equiv.Perm.sign σ • ∏ i : ι, Aᵀ (σ i) i‖ = ‖∏ i : ι, Aᵀ (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · rw [h1, one_smul]
        · rw [hm1, Units.neg_smul, one_smul, norm_neg]
      rw [hsign, norm_prod]
      rfl
    _ = ∑ f ∈ Finset.univ.map emb, ∏ i : ι, ‖A i (f i)‖ :=
      (Finset.sum_map Finset.univ emb fun f ↦ ∏ i : ι, ‖A i (f i)‖).symm
    _ ≤ ∑ f : ι → ι, ∏ i : ι, ‖A i (f i)‖ :=
      Finset.sum_le_univ_sum_of_nonneg fun f ↦ Finset.prod_nonneg fun i _ ↦ norm_nonneg _
    _ = ∏ i : ι, ∑ k : ι, ‖A i k‖ := (Fintype.prod_sum fun i k ↦ ‖A i k‖).symm
    _ ≤ ∏ _i : ι, maxRowSum A := by
      gcongr with i
      exact row_sum_le_maxRowSum A i
    _ = maxRowSum A ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

/-- **Frobenius determinant bound**: for `A : Matrix ι ι K` with `n = Fintype.card ι`,
`‖A.det‖ ≤ min (maxRowSum A ^ n) (maxColSum A ^ n) ≤ (maxRowSum A ^ n + maxColSum A ^ n) / 2`. -/
theorem frobenius_det_bound (A : Matrix ι ι K) :
    ‖A.det‖ ≤ min (maxRowSum A ^ Fintype.card ι) (maxColSum A ^ Fintype.card ι) ∧
      min (maxRowSum A ^ Fintype.card ι) (maxColSum A ^ Fintype.card ι) ≤
        (maxRowSum A ^ Fintype.card ι + maxColSum A ^ Fintype.card ι) / 2 := by
  refine ⟨le_min (norm_det_le_maxRowSum_pow A) ?_,
    by linarith [min_le_left (maxRowSum A ^ Fintype.card ι) (maxColSum A ^ Fintype.card ι),
      min_le_right (maxRowSum A ^ Fintype.card ι) (maxColSum A ^ Fintype.card ι)]⟩
  rw [← maxRowSum_transpose, ← Matrix.det_transpose]
  exact norm_det_le_maxRowSum_pow Aᵀ

end GershgorinAndFrobenius

/-! ### 2. Bell, Lagrange, Montel, and Cauchy Polynomial Zero Bounds -/

section ClassicalPolynomialBounds
variable {K : Type*} [NormedField K]

private lemma monic_deg_one_root_add_eq_zero {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = 1)
    {lam : K} (hroot : p.IsRoot lam) :
    lam + p.coeff 0 = 0 := by
  have hr : p.eval lam = 0 := hroot
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, mul_one, pow_one, ← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff,
    one_mul] at hr
  linear_combination hr

/-- **Bell's row companion bound for polynomial zeros**: for monic `p` of `natDegree = n` and root
`lam`, either `‖lam‖ ≤ 1` or `‖lam + p.coeff (n - 1)‖ ≤ ∑_{0 ≤ j < n - 1} ‖p.coeff j‖`. -/
theorem bell_poly_row_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ 1 ∨ ‖lam + p.coeff (n - 1)‖ ≤ ∑ j ∈ Finset.range (n - 1), ‖p.coeff j‖ := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
    (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
  have hloc := gershgorin_row_inclusion (frobeniusCompanion (d + 1) p) hmem_spec
  simp only [Set.mem_iUnion, Matrix.mem_gershgorinRowDisk_iff] at hloc
  obtain ⟨i, hi⟩ := hloc
  by_cases hlt : i.1 < d
  · left
    rw [frobeniusCompanion_diag, ite_eq_left hlt, offDiagRowSum_frobeniusCompanion,
      ite_eq_left hlt, sub_zero] at hi
    exact hi
  · right
    rw [frobeniusCompanion_diag, ite_eq_right hlt, offDiagRowSum_frobeniusCompanion,
      ite_eq_right hlt, sub_neg_eq_add] at hi
    simpa using hi

/-- **Lagrange upper bound**: every root `lam` of a monic polynomial `p` of `natDegree = n`
satisfies `‖lam‖ ≤ max 1 (∑_{0 ≤ j < n} ‖p.coeff j‖)`. -/
theorem lagrange_poly_upper_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ max 1 (∑ j ∈ Finset.range n, ‖p.coeff j‖) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  rcases bell_poly_row_bound hp hdeg hroot with h1 | h2
  · exact h1.trans (le_max_left _ _)
  · have hsplit : lam = (lam + p.coeff d) + (-p.coeff d) := by ring
    have hsum : (∑ j ∈ Finset.range d, ‖p.coeff j‖) + ‖p.coeff d‖ =
        ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ :=
      (Finset.sum_range_succ (fun j ↦ ‖p.coeff j‖) d).symm
    have hle : ‖lam‖ ≤ ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ := by
      calc
        ‖lam‖ = ‖(lam + p.coeff d) + (-p.coeff d)‖ := congrArg norm hsplit
        _ ≤ ‖lam + p.coeff d‖ + ‖-p.coeff d‖ := norm_add_le _ _
        _ = ‖lam + p.coeff d‖ + ‖p.coeff d‖ := by rw [norm_neg]
        _ ≤ (∑ j ∈ Finset.range d, ‖p.coeff j‖) + ‖p.coeff d‖ := by simpa using h2
        _ = ∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ := hsum
    exact hle.trans (le_max_right _ _)

/-- **Montel upper bound**: every root `lam` of a monic polynomial `p` of `natDegree = n` satisfies
`‖lam‖ ≤ 1 + ∑_{0 ≤ j < n} ‖p.coeff j‖`. -/
theorem montel_poly_upper_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ 1 + ∑ j ∈ Finset.range n, ‖p.coeff j‖ := by
  have hlag := lagrange_poly_upper_bound hp hdeg hroot
  have hnn : 0 ≤ ∑ j ∈ Finset.range n, ‖p.coeff j‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact hlag.trans (max_le (by linarith) (by linarith))

/-- **Bell's column companion bound for polynomial zeros**: for monic `p` of `natDegree = n` and
root `lam`, either `‖lam‖ ≤ ‖p.coeff 0‖`, or `‖lam‖ ≤ 1 + ‖p.coeff j‖` for some
`1 ≤ j ≤ n - 2`, or `‖lam + p.coeff (n - 1)‖ ≤ 1`. -/
theorem bell_poly_col_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ ‖p.coeff 0‖ ∨
      (∃ j ∈ Finset.Ico 1 (n - 1), ‖lam‖ ≤ 1 + ‖p.coeff j‖) ∨
      ‖lam + p.coeff (n - 1)‖ ≤ 1 := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    left
    have hzero := monic_deg_one_root_add_eq_zero hp hdeg hroot
    have hlam_eq : lam = -p.coeff 0 := eq_neg_of_add_eq_zero_left hzero
    rw [hlam_eq, norm_neg]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
      (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
    have hloc := gershgorin_col_inclusion (frobeniusCompanion (d + 1) p) hmem_spec
    simp only [Set.mem_iUnion, mem_gershgorinColDisk_iff] at hloc
    obtain ⟨k, hk⟩ := hloc
    rw [offDiagColSum_frobeniusCompanion hd] at hk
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

/-- **Bell upper bound**: every root `lam` of a monic polynomial `p` of `natDegree = n`
satisfies `‖lam‖ ≤ max ‖p.coeff 0‖ (max_{1 ≤ j < n} (1 + ‖p.coeff j‖))`. -/
theorem bell_poly_upper_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ max ‖p.coeff 0‖ ↑((Finset.Ico 1 n).sup fun j ↦ 1 + ‖p.coeff j‖₊) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases bell_poly_col_bound hp hdeg hroot with h0 | ⟨j, hj, hmid⟩ | hlast
  · exact h0.trans (le_max_left _ _)
  · have hj_bounds := Finset.mem_Ico.mp hj
    have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj_bounds.1, by omega⟩
    have hcast : 1 + ‖p.coeff j‖ = ↑(1 + ‖p.coeff j‖₊) := by simp
    have hsup : 1 + ‖p.coeff j‖ ≤ ↑((Finset.Ico 1 n).sup fun m ↦ 1 + ‖p.coeff m‖₊) := by
      rw [hcast]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun m ↦ 1 + ‖p.coeff m‖₊) hj_mem)
    exact (hmid.trans hsup).trans (le_max_right _ _)
  · rcases eq_or_lt_of_le hn_pos with hn1 | hn2
    · subst hn1
      have hzero := monic_deg_one_root_add_eq_zero hp hdeg hroot
      have hlam_eq : lam = -p.coeff 0 := eq_neg_of_add_eq_zero_left hzero
      rw [hlam_eq, norm_neg]
      exact le_max_left _ _
    · have hsplit : lam = (lam + p.coeff (n - 1)) + (-p.coeff (n - 1)) := by ring
      have hle1 : ‖lam‖ ≤ 1 + ‖p.coeff (n - 1)‖ := by
        calc
          ‖lam‖ = ‖(lam + p.coeff (n - 1)) + (-p.coeff (n - 1))‖ := congrArg norm hsplit
          _ ≤ ‖lam + p.coeff (n - 1)‖ + ‖-p.coeff (n - 1)‖ := norm_add_le _ _
          _ = ‖lam + p.coeff (n - 1)‖ + ‖p.coeff (n - 1)‖ := by rw [norm_neg]
          _ ≤ 1 + ‖p.coeff (n - 1)‖ := by linarith
      have hmem : n - 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hcast : 1 + ‖p.coeff (n - 1)‖ = ↑(1 + ‖p.coeff (n - 1)‖₊) := by simp
      have hsup : 1 + ‖p.coeff (n - 1)‖ ≤
          ↑((Finset.Ico 1 n).sup fun m ↦ 1 + ‖p.coeff m‖₊) := by
        rw [hcast]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun m ↦ 1 + ‖p.coeff m‖₊) hmem)
      exact (hle1.trans hsup).trans (le_max_right _ _)

/-- **Cauchy upper bound**: every root `lam` of a monic polynomial `p` of `natDegree = n` satisfies
`‖lam‖ ≤ 1 + max_{0 ≤ j < n} ‖p.coeff j‖`. -/
theorem cauchy_poly_upper_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ 1 + ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hbell := bell_poly_upper_bound hp hdeg hroot
  let M : ℝ := ↑((Finset.range n).sup fun j ↦ ‖p.coeff j‖₊)
  refine hbell.trans (max_le ?_ ?_)
  · have h0 : ‖p.coeff 0‖ ≤ M :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊)
        (Finset.mem_range.mpr (by omega)))
    linarith
  · have hnn : 0 ≤ 1 + M := by
      have hM : 0 ≤ M := NNReal.coe_nonneg _
      linarith
    rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun j hj ↦ (Real.le_toNNReal_iff_coe_le hnn).mpr ?_
    have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
    have hcj : ‖p.coeff j‖ ≤ M :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun m ↦ ‖p.coeff m‖₊) (Finset.mem_range.mpr hj_lt))
    have hcast : ↑(1 + ‖p.coeff j‖₊) = 1 + ‖p.coeff j‖ := by simp
    linarith

/-- **Reciprocal Bell row disjunction**: for monic `p` of `natDegree = n` with `p.coeff 0 ≠ 0` and
root `lam`, either `1 / ‖lam‖ ≤ 1` or
`‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤ 1 / ‖p.coeff 0‖ + ∑_{2 ≤ j < n} ‖p.coeff j‖ / ‖p.coeff 0‖`.
-/
theorem bell_poly_inv_row_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    1 / ‖lam‖ ≤ 1 ∨
      ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤
        1 / ‖p.coeff 0‖ + ∑ j ∈ Finset.Ico 2 n, ‖p.coeff j‖ / ‖p.coeff 0‖ := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  rcases bell_poly_row_bound hq_monic hq_deg hq_root with h1 | h2
  · left
    simpa [one_div] using h1
  · right
    rcases eq_or_lt_of_le hn_pos with hn1 | hn2
    · subst hn1
      have hzero := monic_deg_one_root_add_eq_zero hp hdeg hroot
      have hlam_eq : lam = -p.coeff 0 := eq_neg_of_add_eq_zero_left hzero
      have hp1 : p.coeff 1 = 1 := by simpa [← hdeg] using hp.leadingCoeff
      rw [hlam_eq, hp1]
      have hcancel : 1 / (-p.coeff 0) + 1 / p.coeff 0 = 0 := by ring
      rw [hcancel, norm_zero]
      positivity
    · have hqn1 : q.coeff (n - 1) = p.coeff 1 / p.coeff 0 := by
        rw [coeff_normalizedReciprocalPoly_of_le p (by omega)]
        have hsub : p.natDegree - (n - 1) = 1 := by omega
        rw [hsub]
      have hsplit_range : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have h0_notin : (0 : ℕ) ∉ Finset.Ico 1 (n - 1) := by simp
      rw [hsplit_range, Finset.sum_insert h0_notin] at h2
      have hq0 : ‖q.coeff 0‖ = 1 / ‖p.coeff 0‖ := by
        rw [coeff_zero_normalizedReciprocalPoly hp, norm_inv, one_div]
      have hbij : (∑ m ∈ Finset.Ico 1 (n - 1), ‖q.coeff m‖) =
          ∑ j ∈ Finset.Ico 2 n, ‖p.coeff j‖ / ‖p.coeff 0‖ := by
        refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
        · intro m hm
          have hm_b := Finset.mem_Ico.mp hm
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          have hb₁ := Finset.mem_Ico.mp hm₁
          have hb₂ := Finset.mem_Ico.mp hm₂
          omega
        · intro j hj
          have hjb := Finset.mem_Ico.mp hj
          exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          have hm_b := Finset.mem_Ico.mp hm
          rw [coeff_normalizedReciprocalPoly_of_le p (by omega), hdeg, norm_div]
      rw [← one_div lam, hqn1, hq0, hbij] at h2
      exact h2

/-- **Lagrange and Montel lower bounds** for roots of monic `p` of `natDegree = n` with
`p.coeff 0 ≠ 0`. -/
theorem lagrange_and_montel_poly_lower_bounds {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    ‖p.coeff 0‖ / (1 + ∑ j ∈ Finset.range n, ‖p.coeff j‖) ≤
      ‖p.coeff 0‖ / max ‖p.coeff 0‖ (1 + ∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖) ∧
    ‖p.coeff 0‖ / max ‖p.coeff 0‖ (1 + ∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖) ≤ ‖lam‖ := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hc0_pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hc0
  have hsplit_range : (∑ j ∈ Finset.range n, ‖p.coeff j‖) =
      ‖p.coeff 0‖ + ∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖ := by
    have hr : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_insert (by simp)]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let D : ℝ := max ‖p.coeff 0‖ (1 + ∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖)
  have hD_pos : 0 < D := lt_of_lt_of_le hc0_pos (le_max_left _ _)
  have hD_le : D ≤ 1 + ∑ j ∈ Finset.range n, ‖p.coeff j‖ := by
    rw [hsplit_range]
    exact max_le (by linarith) (by linarith)
  refine ⟨div_le_div_of_nonneg_left hc0_pos.le hD_pos hD_le, ?_⟩
  rcases bell_poly_inv_row_bound hp hdeg hc0 hroot with h1 | h2
  · rw [div_le_iff₀ hD_pos]
    have hm : ‖p.coeff 0‖ ≤ D := le_max_left _ _
    have hlam_ge1 : 1 ≤ ‖lam‖ := by
      have hm1 := mul_le_mul_of_nonneg_right h1 hlam_pos.le
      rwa [one_div, inv_mul_cancel₀ (ne_of_gt hlam_pos), one_mul] at hm1
    calc
      ‖p.coeff 0‖ ≤ D := hm
      _ = 1 * D := (one_mul D).symm
      _ ≤ ‖lam‖ * D := mul_le_mul_of_nonneg_right hlam_ge1 hD_pos.le
  · have hsplit_inv : 1 / lam = (1 / lam + p.coeff 1 / p.coeff 0) +
        (-(p.coeff 1 / p.coeff 0)) := by ring
    have hinv_le : 1 / ‖lam‖ ≤ D / ‖p.coeff 0‖ := by
      rcases eq_or_lt_of_le hn_pos with hn1 | hn2
      · subst hn1
        have hzero := monic_deg_one_root_add_eq_zero hp hdeg hroot
        have hlam_eq : lam = -p.coeff 0 := eq_neg_of_add_eq_zero_left hzero
        have h1_le_D : 1 ≤ D := by
          dsimp [D]
          simp
        rw [hlam_eq, norm_neg]
        exact div_le_div_of_nonneg_right h1_le_D hc0_pos.le
      · have hsplit_Ico : (∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖) =
            ‖p.coeff 1‖ + ∑ j ∈ Finset.Ico 2 n, ‖p.coeff j‖ := by
          have hi : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
            ext m
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hi, Finset.sum_insert (by simp)]
        have hsum_div : 1 / ‖p.coeff 0‖ +
            (∑ j ∈ Finset.Ico 2 n, ‖p.coeff j‖ / ‖p.coeff 0‖) + ‖p.coeff 1‖ / ‖p.coeff 0‖ =
            (1 + ∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖) / ‖p.coeff 0‖ := by
          rw [hsplit_Ico, ← Finset.sum_div]
          ring
        calc
          1 / ‖lam‖ = ‖1 / lam‖ := by simp
          _ = ‖(1 / lam + p.coeff 1 / p.coeff 0) + (-(p.coeff 1 / p.coeff 0))‖ :=
            congrArg norm hsplit_inv
          _ ≤ ‖1 / lam + p.coeff 1 / p.coeff 0‖ + ‖-(p.coeff 1 / p.coeff 0)‖ := norm_add_le _ _
          _ = ‖1 / lam + p.coeff 1 / p.coeff 0‖ + ‖p.coeff 1‖ / ‖p.coeff 0‖ := by
            rw [norm_neg, norm_div]
          _ ≤ 1 / ‖p.coeff 0‖ + (∑ j ∈ Finset.Ico 2 n, ‖p.coeff j‖ / ‖p.coeff 0‖) +
              ‖p.coeff 1‖ / ‖p.coeff 0‖ := by linarith
          _ = (1 + ∑ j ∈ Finset.Ico 1 n, ‖p.coeff j‖) / ‖p.coeff 0‖ := hsum_div
          _ ≤ D / ‖p.coeff 0‖ := div_le_div_of_nonneg_right (le_max_right _ _) hc0_pos.le
    rw [div_le_iff₀ hD_pos]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinv_le hc0_pos.le) hlam_pos.le
    have h1 : 1 / ‖lam‖ * ‖p.coeff 0‖ * ‖lam‖ = ‖p.coeff 0‖ := by
      field_simp [ne_of_gt hlam_pos]
    have h3 : D / ‖p.coeff 0‖ * ‖p.coeff 0‖ * ‖lam‖ = ‖lam‖ * D := by
      field_simp [ne_of_gt hc0_pos]
    linarith

/-- **Reciprocal Bell column disjunction**: for monic `p` of `natDegree = n` with `p.coeff 0 ≠ 0`
and root `lam`, either `1 / ‖lam‖ ≤ 1 / ‖p.coeff 0‖`, or
`1 / ‖lam‖ ≤ 1 + ‖p.coeff j‖ / ‖p.coeff 0‖` for some `2 ≤ j < n`, or
`‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤ 1`. -/
theorem bell_poly_inv_col_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    1 / ‖lam‖ ≤ 1 / ‖p.coeff 0‖ ∨
      (∃ j ∈ Finset.Ico 2 n, 1 / ‖lam‖ ≤ 1 + ‖p.coeff j‖ / ‖p.coeff 0‖) ∨
      ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤ 1 := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  rcases bell_poly_col_bound hq_monic hq_deg hq_root with h1 | ⟨m, hm, h2⟩ | h3
  · left
    rw [norm_inv, coeff_zero_normalizedReciprocalPoly hp, norm_inv] at h1
    simpa [one_div] using h1
  · right
    left
    have hm_b := Finset.mem_Ico.mp hm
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

/-- **Bell and Cauchy lower bounds** for roots of monic `p` of `natDegree = n` with
`p.coeff 0 ≠ 0`. -/
theorem bell_and_cauchy_poly_lower_bounds {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    ‖p.coeff 0‖ / (‖p.coeff 0‖ + max 1 ↑((Finset.Ico 1 n).sup fun j ↦ ‖p.coeff j‖₊)) ≤
      ‖p.coeff 0‖ / max 1 ↑((Finset.Ico 1 n).sup fun j ↦ ‖p.coeff 0‖₊ + ‖p.coeff j‖₊) ∧
    ‖p.coeff 0‖ / max 1 ↑((Finset.Ico 1 n).sup fun j ↦ ‖p.coeff 0‖₊ + ‖p.coeff j‖₊) ≤ ‖lam‖ := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hc0_pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hc0
  let B : ℝ := max 1 ↑((Finset.Ico 1 n).sup fun j ↦ ‖p.coeff 0‖₊ + ‖p.coeff j‖₊)
  let Cmax : ℝ := max 1 ↑((Finset.Ico 1 n).sup fun j ↦ ‖p.coeff j‖₊)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBC_nn : 0 ≤ ‖p.coeff 0‖ + Cmax := by
    have hC : 1 ≤ Cmax := le_max_left _ _
    linarith
  have hB_le : B ≤ ‖p.coeff 0‖ + Cmax := by
    refine max_le ?_ ?_
    · have hC : 1 ≤ Cmax := le_max_left _ _
      linarith
    · rw [← Real.coe_toNNReal _ hBC_nn, NNReal.coe_le_coe]
      refine Finset.sup_le fun j hj ↦ (Real.le_toNNReal_iff_coe_le hBC_nn).mpr ?_
      have hcj : ‖p.coeff j‖ ≤ Cmax := by
        have hle : ‖p.coeff j‖ ≤ ↑((Finset.Ico 1 n).sup fun m ↦ ‖p.coeff m‖₊) :=
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun m ↦ ‖p.coeff m‖₊) hj)
        exact hle.trans (le_max_right _ _)
      have hcast : ↑(‖p.coeff 0‖₊ + ‖p.coeff j‖₊) = ‖p.coeff 0‖ + ‖p.coeff j‖ := by simp
      linarith
  refine ⟨div_le_div_of_nonneg_left hc0_pos.le hB_pos hB_le, ?_⟩
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  have hbell_q := bell_poly_upper_bound hq_monic hq_deg hq_root
  have hnn : 0 ≤ B / ‖p.coeff 0‖ := div_nonneg hB_pos.le hc0_pos.le
  have hq_le : max ‖q.coeff 0‖ ↑((Finset.Ico 1 n).sup fun m ↦ 1 + ‖q.coeff m‖₊) ≤
      B / ‖p.coeff 0‖ := by
    refine max_le ?_ ?_
    · rw [coeff_zero_normalizedReciprocalPoly hp, norm_inv, ← one_div]
      exact div_le_div_of_nonneg_right (le_max_left 1 _) hc0_pos.le
    · rw [← Real.coe_toNNReal _ hnn, NNReal.coe_le_coe]
      refine Finset.sup_le fun m hm ↦ (Real.le_toNNReal_iff_coe_le hnn).mpr ?_
      have hm_b := Finset.mem_Ico.mp hm
      have hqm : ↑(1 + ‖q.coeff m‖₊) =
          (‖p.coeff 0‖ + ‖p.coeff (n - m)‖) / ‖p.coeff 0‖ := by
        have hc : ↑(1 + ‖q.coeff m‖₊) = 1 + ‖q.coeff m‖ := by simp
        rw [hc, coeff_normalizedReciprocalPoly_of_le p (by omega), hdeg, norm_div]
        field_simp [ne_of_gt hc0_pos]
      have hmem : n - m ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hnum_le : ‖p.coeff 0‖ + ‖p.coeff (n - m)‖ ≤ B := by
        have hcast : ‖p.coeff 0‖ + ‖p.coeff (n - m)‖ =
            ↑(‖p.coeff 0‖₊ + ‖p.coeff (n - m)‖₊) := by simp
        have hle : ‖p.coeff 0‖ + ‖p.coeff (n - m)‖ ≤
            ↑((Finset.Ico 1 n).sup fun j ↦ ‖p.coeff 0‖₊ + ‖p.coeff j‖₊) := by
          rw [hcast]
          exact NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun j ↦ ‖p.coeff 0‖₊ + ‖p.coeff j‖₊) hmem)
        exact hle.trans (le_max_right _ _)
      rw [hqm]
      exact div_le_div_of_nonneg_right hnum_le hc0_pos.le
  have hinv_le : ‖lam‖⁻¹ ≤ B / ‖p.coeff 0‖ := by
    rw [← norm_inv]
    exact hbell_q.trans hq_le
  rw [div_le_iff₀ hB_pos]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hinv_le hc0_pos.le) hlam_pos.le
  have h1 : ‖lam‖⁻¹ * ‖p.coeff 0‖ * ‖lam‖ = ‖p.coeff 0‖ := by
    field_simp [ne_of_gt hlam_pos]
  have h2 : B / ‖p.coeff 0‖ * ‖p.coeff 0‖ * ‖lam‖ = ‖lam‖ * B := by
    field_simp [ne_of_gt hc0_pos]
  linarith

end ClassicalPolynomialBounds

/-! ### 3. Levy–Desplanques Nonsingularity, Brauer Ovals, Ostrowski Nonsingularity, Equivalences -/

section DominanceBrauerOstrowski
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- **Levy–Desplanques Strict Diagonal Dominance Theorem**: if every diagonal entry of `A` strictly
dominates its off-diagonal row sum, or every diagonal entry strictly dominates its off-diagonal
column sum, then `A` is invertible. -/
theorem levyDesplanques_nonsingularity {A : Matrix ι ι K}
    (hA : (∀ j : ι, A.offDiagRowSum j < ‖A j j‖) ∨ (∀ k : ι, A.offDiagColSum k < ‖A k k‖)) :
    IsUnit A := by
  by_contra hnot
  have h0 : (0 : K) ∈ matrixSpectrum A := zero_mem_matrixSpectrum_iff_not_isUnit.mpr hnot
  rcases hA with hrow | hcol
  · have hmem := gershgorin_row_inclusion A h0
    simp only [Set.mem_iUnion, Matrix.mem_gershgorinRowDisk_iff, zero_sub, norm_neg] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact (hrow j).not_ge hj
  · have hmem := gershgorin_col_inclusion A h0
    simp only [Set.mem_iUnion, mem_gershgorinColDisk_iff, zero_sub, norm_neg] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact (hcol k).not_ge hk

end DominanceBrauerOstrowski

section GershgorinEquivalence

/-- **Theorem 1.8** (`BRAUER.tex:252`): equivalence of Gershgorin row disk inclusion and
Levy–Desplanques row nonsingularity for every `n : ℕ`. -/
theorem gershgorin_row_iff_levyDesplanques_row (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K, matrixSpectrum A ⊆ ⋃ j : Fin n, A.gershgorinRowDisk j) ↔
    (∀ B : Matrix (Fin n) (Fin n) K, (∀ j : Fin n, B.offDiagRowSum j < ‖B j j‖) → IsUnit B) := by
  refine ⟨fun hinc B hdom ↦ ?_, fun hunit A lam hlam ↦ ?_⟩
  · by_contra hnot
    have h0 : (0 : K) ∈ matrixSpectrum B := zero_mem_matrixSpectrum_iff_not_isUnit.mpr hnot
    have hmem := hinc B h0
    simp only [Set.mem_iUnion, Matrix.mem_gershgorinRowDisk_iff, zero_sub, norm_neg] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact (hdom j).not_ge hj
  · by_contra hnot
    simp only [Set.mem_iUnion, Matrix.mem_gershgorinRowDisk_iff, not_exists, not_le] at hnot
    let B : Matrix (Fin n) (Fin n) K := lam • 1 - A
    have hnot_unit : ¬ IsUnit B :=
      zero_mem_matrixSpectrum_iff_not_isUnit.mp
        (mem_matrixSpectrum_iff_zero_mem_smul_one_sub.mp hlam)
    refine hnot_unit (hunit B fun j ↦ ?_)
    have hrow_eq : B.offDiagRowSum j = A.offDiagRowSum j := by
      rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [B, Matrix.one_apply_ne hjk]
    have hbj : ‖B j j‖ = ‖lam - A j j‖ := by simp [B]
    rw [hrow_eq, hbj]
    exact hnot j

/-- **Theorem 1.9** (`BRAUER.tex:266`): equivalence of Gershgorin column disk inclusion and
Levy–Desplanques column nonsingularity for every `n : ℕ`. -/
theorem gershgorin_col_iff_levyDesplanques_col (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K, matrixSpectrum A ⊆ ⋃ k : Fin n, gershgorinColDisk A k) ↔
    (∀ B : Matrix (Fin n) (Fin n) K, (∀ k : Fin n, B.offDiagColSum k < ‖B k k‖) → IsUnit B) := by
  have hrow := gershgorin_row_iff_levyDesplanques_row K n
  refine ⟨fun hcol ↦ ?_, fun hcol_unit ↦ ?_⟩
  · have hrow_inc : ∀ A : Matrix (Fin n) (Fin n) K,
        matrixSpectrum A ⊆ ⋃ j : Fin n, A.gershgorinRowDisk j := by
      intro A
      simpa [matrixSpectrum_transpose, gershgorinColDisk_eq_transpose] using hcol Aᵀ
    intro B hdom
    have hunit_tr : IsUnit Bᵀ := hrow.mp hrow_inc Bᵀ fun k ↦ by
      simpa [Matrix.offDiagRowSum_transpose] using hdom k
    exact B.isUnit_iff_isUnit_det.mpr
      (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
  · have hrow_unit : ∀ B : Matrix (Fin n) (Fin n) K,
        (∀ j : Fin n, B.offDiagRowSum j < ‖B j j‖) → IsUnit B := by
      intro B hdom
      have hunit_tr : IsUnit Bᵀ := hcol_unit Bᵀ fun k ↦ by
        simpa [Matrix.offDiagColSum_transpose] using hdom k
      exact B.isUnit_iff_isUnit_det.mpr
        (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
    intro A
    simpa [matrixSpectrum_transpose, gershgorinColDisk_eq_transpose] using (hrow.mpr hrow_unit) Aᵀ

end GershgorinEquivalence

section BrauerAndOstrowski
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- **Classical Brauer row oval inclusion** (`[Nontrivial ι]`). -/
theorem brauer_row_inclusion [Nontrivial ι] (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), A.brauerCassiniOval j k := by
  intro lam hlam
  obtain ⟨j, k, hjk, hmem⟩ := Matrix.exists_mem_brauerCassiniOval_of_hasEigenvalue
    (mem_matrixSpectrum_iff.mp hlam)
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hjk, hmem⟩⟩⟩

/-- **Classical Brauer column oval inclusion** (`[Nontrivial ι]`). -/
theorem brauer_col_inclusion [Nontrivial ι] (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), brauerColOval A j k := by
  rw [← matrixSpectrum_transpose A]
  refine (brauer_row_inclusion Aᵀ).trans ?_
  refine Set.iUnion₂_mono fun j k ↦ Set.iUnion_mono fun _ ↦ ?_
  rw [brauerColOval_eq_transpose]

/-- **Classical Brauer Oval (of Cassini) Theorem** (combined row and column inclusions over
`[Nontrivial ι]`). -/
theorem brauer_oval_theorem [Nontrivial ι] (A : Matrix ι ι K) :
    (matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), A.brauerCassiniOval j k) ∧
      (matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), brauerColOval A j k) :=
  ⟨brauer_row_inclusion A, brauer_col_inclusion A⟩

/-- Explicit `Fin n` (`2 ≤ n`) form of the **Classical Brauer Oval (of Cassini) Theorem**. -/
theorem brauer_oval_theorem_fin {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) K) :
    (matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), A.brauerCassiniOval j k) ∧
      (matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), brauerColOval A j k) := by
  have hcard : 1 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have instNontriv : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact brauer_oval_theorem A

/-- **Theorem 1.11** (`BRAUER.tex:292`, classical Brauer row bound for polynomial zeros): for monic
`p` of `natDegree = n` and root `lam`, either `‖lam‖ ≤ 1` or
`‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ ∑_{0 ≤ j < n - 1} ‖p.coeff j‖`. -/
theorem brauer_poly_row_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ 1 ∨ ‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ ∑ j ∈ Finset.range (n - 1), ‖p.coeff j‖ := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    right
    have hzero := monic_deg_one_root_add_eq_zero hp hdeg hroot
    simp [hzero]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
      (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
    have hloc := (brauer_oval_theorem_fin (by omega) (frobeniusCompanion (d + 1) p)).1 hmem_spec
    simp only [Set.mem_iUnion, Matrix.mem_brauerCassiniOval_iff] at hloc
    obtain ⟨j, k, hjk, hoval⟩ := hloc
    by_cases hj : j.1 < d
    · by_cases hk : k.1 < d
      · left
        rw [frobeniusCompanion_diag, ite_eq_left hj, frobeniusCompanion_diag, ite_eq_left hk,
          offDiagRowSum_frobeniusCompanion, ite_eq_left hj, offDiagRowSum_frobeniusCompanion,
          ite_eq_left hk, sub_zero, mul_one] at hoval
        nlinarith [norm_nonneg lam]
      · right
        rw [frobeniusCompanion_diag, ite_eq_left hj, frobeniusCompanion_diag, ite_eq_right hk,
          offDiagRowSum_frobeniusCompanion, ite_eq_left hj, offDiagRowSum_frobeniusCompanion,
          ite_eq_right hk, sub_zero, sub_neg_eq_add, one_mul] at hoval
        simpa using hoval
    · have hj_eq : j.1 = d := by omega
      have hk : k.1 < d := by
        have hkne : k.1 ≠ d := fun hv ↦ hjk (Fin.ext (hj_eq.trans hv.symm))
        omega
      right
      rw [frobeniusCompanion_diag, ite_eq_right hj, frobeniusCompanion_diag, ite_eq_left hk,
        offDiagRowSum_frobeniusCompanion, ite_eq_right hj, offDiagRowSum_frobeniusCompanion,
        ite_eq_left hk, sub_zero, sub_neg_eq_add, mul_one,
        mul_comm ‖lam + p.coeff d‖ ‖lam‖] at hoval
      simpa using hoval

/-- **Theorem 1.12** (`BRAUER.tex:302`, classical Brauer column bound for polynomial zeros):
four-branch localization of any root `lam` of monic `p` of `natDegree = n`. -/
theorem brauer_poly_col_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    (∃ j ∈ Finset.Ico 1 (n - 1), ‖lam‖ ^ 2 ≤ ‖p.coeff 0‖ * (1 + ‖p.coeff j‖)) ∨
      ‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ ‖p.coeff 0‖ ∨
      (∃ j ∈ Finset.Ico 1 (n - 1), ∃ k ∈ Finset.Ico 1 (n - 1),
        j ≠ k ∧ ‖lam‖ ^ 2 ≤ (1 + ‖p.coeff j‖) * (1 + ‖p.coeff k‖)) ∨
      (∃ j ∈ Finset.Ico 1 (n - 1), ‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ 1 + ‖p.coeff j‖) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    right
    left
    have hzero := monic_deg_one_root_add_eq_zero hp hdeg hroot
    simp [hzero]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
      (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
    have hloc := (brauer_oval_theorem_fin (by omega) (frobeniusCompanion (d + 1) p)).2 hmem_spec
    simp only [Set.mem_iUnion, mem_brauerColOval_iff] at hloc
    obtain ⟨j₀, k₀, hjk₀, hoval₀⟩ := hloc
    have hord : ∃ j k : Fin (d + 1), j.1 < k.1 ∧
        ‖lam - frobeniusCompanion (d + 1) p j j‖ * ‖lam - frobeniusCompanion (d + 1) p k k‖ ≤
          (frobeniusCompanion (d + 1) p).offDiagColSum j *
            (frobeniusCompanion (d + 1) p).offDiagColSum k := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk₀) with hlt | hgt
      · exact ⟨j₀, k₀, hlt, hoval₀⟩
      · refine ⟨k₀, j₀, hgt, ?_⟩
        linarith
    obtain ⟨j, k, hjlt_k, hoval⟩ := hord
    have hj_lt_d : j.1 < d := by omega
    rw [frobeniusCompanion_diag, ite_eq_left hj_lt_d, sub_zero,
      offDiagColSum_frobeniusCompanion hd] at hoval
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0] at hoval
      by_cases hk_lt_d : k.1 < d
      · left
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_left hk_lt_d, sub_zero,
          offDiagColSum_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_left hk_lt_d,
          ← sq] at hoval
        exact ⟨k.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hoval⟩
      · right
        left
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_right hk_lt_d, sub_neg_eq_add,
          offDiagColSum_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_right hk_lt_d,
          mul_one] at hoval
        simpa using hoval
    · rw [ite_eq_right hj0, ite_eq_left hj_lt_d] at hoval
      by_cases hk_lt_d : k.1 < d
      · right
        right
        left
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_left hk_lt_d, sub_zero,
          offDiagColSum_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_left hk_lt_d,
          ← sq] at hoval
        exact ⟨j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          k.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, hoval⟩
      · right
        right
        right
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_right hk_lt_d, sub_neg_eq_add,
          offDiagColSum_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_right hk_lt_d,
          mul_one] at hoval
        refine ⟨j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        simpa using hoval

/-- **Ostrowski Nonsingularity Theorem** (pairwise row or column product dominance over
`[Nontrivial ι]`). -/
theorem ostrowski_nonsingularity_theorem [Nontrivial ι] {A : Matrix ι ι K}
    (hA : (∀ j k : ι, j ≠ k → A.offDiagRowSum j * A.offDiagRowSum k < ‖A j j‖ * ‖A k k‖) ∨
      (∀ j k : ι, j ≠ k → A.offDiagColSum j * A.offDiagColSum k < ‖A j j‖ * ‖A k k‖)) :
    IsUnit A := by
  rcases hA with hrow | hcol
  · exact Matrix.isUnit_of_offDiagRowSum_mul_lt_norm_diag_mul hrow
  · have hunit_tr : IsUnit Aᵀ := Matrix.isUnit_of_offDiagRowSum_mul_lt_norm_diag_mul
      fun j k hjk ↦ by simpa [Matrix.offDiagRowSum_transpose] using hcol j k hjk
    exact A.isUnit_iff_isUnit_det.mpr
      (by simpa [Matrix.det_transpose] using Aᵀ.isUnit_iff_isUnit_det.mp hunit_tr)

/-- Explicit `Fin n` (`2 ≤ n`) form of the **Ostrowski Nonsingularity Theorem**. -/
theorem ostrowski_nonsingularity_theorem_fin {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (hA : (∀ j k : Fin n, j ≠ k → A.offDiagRowSum j * A.offDiagRowSum k < ‖A j j‖ * ‖A k k‖) ∨
      (∀ j k : Fin n, j ≠ k → A.offDiagColSum j * A.offDiagColSum k < ‖A j j‖ * ‖A k k‖)) :
    IsUnit A := by
  have hcard : 1 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have instNontriv : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact ostrowski_nonsingularity_theorem hA

end BrauerAndOstrowski

section BrauerOstrowskiEquivalence

/-- **Theorem 1.14** (`BRAUER.tex:334`): equivalence of classical Brauer row oval inclusion and
Ostrowski row nonsingularity for every `n : ℕ`. -/
theorem brauer_row_iff_ostrowski_row (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K,
      matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), A.brauerCassiniOval j k) ↔
    (∀ B : Matrix (Fin n) (Fin n) K,
      (∀ j k : Fin n, j ≠ k → B.offDiagRowSum j * B.offDiagRowSum k < ‖B j j‖ * ‖B k k‖) →
        IsUnit B) := by
  refine ⟨fun hinc B hdom ↦ ?_, fun hunit A lam hlam ↦ ?_⟩
  · by_contra hnot
    have h0 : (0 : K) ∈ matrixSpectrum B := zero_mem_matrixSpectrum_iff_not_isUnit.mpr hnot
    have hmem := hinc B h0
    simp only [Set.mem_iUnion, Matrix.mem_brauerCassiniOval_iff, zero_sub, norm_neg] at hmem
    obtain ⟨j, k, hjk, hle⟩ := hmem
    exact (hdom j k hjk).not_ge hle
  · by_contra hnot
    simp only [Set.mem_iUnion, Matrix.mem_brauerCassiniOval_iff, not_exists, not_le] at hnot
    let B : Matrix (Fin n) (Fin n) K := lam • 1 - A
    have hnot_unit : ¬ IsUnit B :=
      zero_mem_matrixSpectrum_iff_not_isUnit.mp
        (mem_matrixSpectrum_iff_zero_mem_smul_one_sub.mp hlam)
    refine hnot_unit (hunit B fun j k hjk ↦ ?_)
    have hrow_eq : ∀ r : Fin n, B.offDiagRowSum r = A.offDiagRowSum r := fun r ↦ by
      rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
      simp [B, Matrix.one_apply_ne hrs]
    have hbj : ‖B j j‖ = ‖lam - A j j‖ := by simp [B]
    have hbk : ‖B k k‖ = ‖lam - A k k‖ := by simp [B]
    rw [hrow_eq j, hrow_eq k, hbj, hbk]
    exact hnot j k hjk

/-- **Theorem 1.15** (`BRAUER.tex:348`): equivalence of classical Brauer column oval inclusion and
Ostrowski column nonsingularity for every `n : ℕ`. -/
theorem brauer_col_iff_ostrowski_col (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K,
      matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), brauerColOval A j k) ↔
    (∀ B : Matrix (Fin n) (Fin n) K,
      (∀ j k : Fin n, j ≠ k → B.offDiagColSum j * B.offDiagColSum k < ‖B j j‖ * ‖B k k‖) →
        IsUnit B) := by
  have hrow := brauer_row_iff_ostrowski_row K n
  refine ⟨fun hcol ↦ ?_, fun hcol_unit ↦ ?_⟩
  · have hrow_inc : ∀ A : Matrix (Fin n) (Fin n) K,
        matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), A.brauerCassiniOval j k := by
      intro A
      simpa [matrixSpectrum_transpose, brauerColOval_eq_transpose] using hcol Aᵀ
    intro B hdom
    have hunit_tr : IsUnit Bᵀ := hrow.mp hrow_inc Bᵀ fun j k hjk ↦ by
      simpa [Matrix.offDiagRowSum_transpose] using hdom j k hjk
    exact B.isUnit_iff_isUnit_det.mpr
      (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
  · have hrow_unit : ∀ B : Matrix (Fin n) (Fin n) K,
        (∀ j k : Fin n, j ≠ k → B.offDiagRowSum j * B.offDiagRowSum k < ‖B j j‖ * ‖B k k‖) →
          IsUnit B := by
      intro B hdom
      have hunit_tr : IsUnit Bᵀ := hcol_unit Bᵀ fun j k hjk ↦ by
        simpa [Matrix.offDiagColSum_transpose] using hdom j k hjk
      exact B.isUnit_iff_isUnit_det.mpr
        (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
    intro A
    simpa [matrixSpectrum_transpose, brauerColOval_eq_transpose] using (hrow.mpr hrow_unit) Aᵀ

end BrauerOstrowskiEquivalence

end Papers.arxiv_2601_04228
