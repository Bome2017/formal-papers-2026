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
# Non-Archimedean Brauer Oval of Cassini Theorem, Polynomial Zero Bounds, and Li–Li Equivalence

This module formalizes Section 2 of K. Mahesh Krishna, *Non-Archimedean Brauer Oval (of Cassini)
Theorem and Applications* (`arXiv:2601.04228`), over an arbitrary non-Archimedean valued field
`[NormedField K] [IsUltrametricDist K]`:

1. **Non-Archimedean Brauer Oval (of Cassini) Theorem**: every eigenvalue of a square matrix of
   order at least $2$ lies in the union of row ovals `nonArchRowOval A j k` ($j \neq k$) and in
   the union of column ovals `nonArchColOval A j k` ($j \neq k$).
2. **Non-Archimedean Brauer polynomial zero bounds**: upper and reciprocal lower zero localization
   theorems for monic polynomials via row and column ovals of the Frobenius companion matrix $C_p$
   and of the normalized reciprocal companion matrix $C_q$.
3. **Refinement of Nica–Sprague disks**: every non-Archimedean Brauer oval is contained in the
   union of its two corresponding Nica–Sprague disks, so the union of Brauer ovals refines the
   union of Nica–Sprague disks.
4. **Equivalence with the Li–Li nonsingularity theorem**: for every $n \in \mathbb{N}$, row (resp.
   column) non-Archimedean Brauer oval localization on $\mathrm{M}_n(K)$ is equivalent to the row
   (resp. column) Li–Li nonsingularity criterion on $\mathrm{M}_n(K)$.

## Main declarations

- `Papers.arxiv_2601_04228.exists_mem_nonArchRowOval_of_mulVec_eq_smul`,
  `Papers.arxiv_2601_04228.nonArch_brauer_row_inclusion`,
  `Papers.arxiv_2601_04228.nonArch_brauer_col_inclusion`,
  `Papers.arxiv_2601_04228.nonArch_brauer_oval_theorem`,
  `Papers.arxiv_2601_04228.nonArch_brauer_oval_theorem_fin`:
  Non-Archimedean Brauer Oval (of Cassini) Theorem.
- `Papers.arxiv_2601_04228.nonArch_brauer_poly_row_bound`,
  `Papers.arxiv_2601_04228.nonArch_brauer_poly_col_bound`,
  `Papers.arxiv_2601_04228.nonArch_brauer_poly_inv_row_bound`,
  `Papers.arxiv_2601_04228.nonArch_brauer_poly_inv_col_bound`:
  four non-Archimedean Brauer zero-localization theorems for monic polynomials.
- `Papers.arxiv_2601_04228.nonArchRowOval_subset_nonArchRowDisk_union`,
  `Papers.arxiv_2601_04228.iUnion_nonArchRowOval_subset_iUnion_nonArchRowDisk`,
  `Papers.arxiv_2601_04228.iUnion_nonArchColOval_subset_iUnion_nonArchColDisk`,
  `Papers.arxiv_2601_04228.nonArch_brauer_subset_nicaSprague`:
  inclusion of non-Archimedean Brauer oval unions inside Nica–Sprague disk unions.
- `Papers.arxiv_2601_04228.nonArch_brauer_row_iff_liLi_row`,
  `Papers.arxiv_2601_04228.nonArch_brauer_col_iff_liLi_col`:
  equivalence between non-Archimedean Brauer oval inclusion and Li–Li nonsingularity
  (`\label{E1}` and `\label{E2}`).

## Source correspondence

- `BRAUER.tex` (`arXiv:2601.04228`), Section 2:
  - `\label{NAB}` (lines 553–628): `exists_mem_nonArchRowOval_of_mulVec_eq_smul`,
    `nonArch_brauer_row_inclusion`, `nonArch_brauer_col_inclusion`,
    `nonArch_brauer_oval_theorem`, `nonArch_brauer_oval_theorem_fin`.
  - Unlabelled row polynomial theorem (lines 630–639): `nonArch_brauer_poly_row_bound`.
  - Unlabelled column polynomial theorem (lines 640–657): `nonArch_brauer_poly_col_bound`.
  - Unlabelled reciprocal row polynomial theorem (lines 658–667):
    `nonArch_brauer_poly_inv_row_bound`.
  - Unlabelled reciprocal column polynomial theorem (lines 668–685):
    `nonArch_brauer_poly_inv_col_bound`.
  - Unlabelled oval-in-disk refinement theorem (lines 705–740):
    `nonArchRowOval_subset_nonArchRowDisk_union`,
    `iUnion_nonArchRowOval_subset_iUnion_nonArchRowDisk`,
    `iUnion_nonArchColOval_subset_iUnion_nonArchColDisk`,
    `nonArch_brauer_subset_nicaSprague`.
  - `\label{E1}` (lines 742–781): `nonArch_brauer_row_iff_liLi_row`.
  - `\label{E2}` (lines 783–796): `nonArch_brauer_col_iff_liLi_col`.

## Formalization Notes

- `\label{NAB}` (`BRAUER.tex:553-563`) implicitly assumes matrix order $n \ge 2$ (`[Nontrivial ι]`
  or `2 ≤ n`), used on line 573 when choosing a second index $k \neq j$; at $n = 1$ the union over
  $j \neq k$ is empty while every $1 \times 1$ matrix has a nonempty spectrum (formalized in
  `Counterexamples.lean`).
- In the proof of the oval-in-disk inclusion (`BRAUER.tex:726, 738`), the final union is written
  with $v_l(A)$ instead of $h_l(A)$; the theorem statement (`BRAUER.tex:706-714`) is unaffected.
-/

public section

namespace Papers.arxiv_2601_04228

open Polynomial
open scoped Matrix

/-! ### 1. Ultrametric Finite-Sum Helpers and Non-Archimedean Brauer Oval Theorem -/

section NonArchimedeanBrauerTheorem
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K] [IsUltrametricDist K]

private lemma norm_sum_le_sup_nnnorm {α : Type*} (s : Finset α) (f : α → K) :
    ‖∑ a ∈ s, f a‖ ≤ ↑(s.sup fun a ↦ ‖f a‖₊) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hna := IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mp
      (inferInstance : IsUltrametricDist K)
    rw [Finset.sum_insert ha, Finset.sup_insert, NNReal.coe_max, coe_nnNorm]
    exact (hna (f a) (∑ x ∈ s, f x)).trans (max_le_max le_rfl ih)

private lemma norm_sub_diag_mul_le_offDiagRowMax_mul {A : Matrix ι ι K} {x : ι → K} {lam : K}
    (hAx : A *ᵥ x = lam • x) (j : ι) {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ p : ι, p ≠ j → ‖x p‖ ≤ R) :
    ‖lam - A j j‖ * ‖x j‖ ≤ offDiagRowMax A j * R := by
  have hrow : (lam - A j j) * x j = ∑ p ∈ Finset.univ.erase j, A j p * x p := by
    have hj : ∑ p : ι, A j p * x p = lam * x j := congrFun hAx j
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ A j p * x p) (Finset.mem_univ j)] at hj
    linear_combination hj.symm
  have hsup_le : ↑((Finset.univ.erase j).sup fun p ↦ ‖A j p * x p‖₊) ≤
      offDiagRowMax A j * R := by
    have hnn : 0 ≤ offDiagRowMax A j * R := mul_nonneg (offDiagRowMax_nonneg A j) hR
    rw [← Real.coe_toNNReal (offDiagRowMax A j * R) hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun p hp ↦ ?_
    have hp_ne : p ≠ j := (Finset.mem_erase.mp hp).1
    have hmul : ‖A j p * x p‖ ≤ offDiagRowMax A j * R := by
      rw [norm_mul]
      exact mul_le_mul (norm_le_offDiagRowMax hp_ne) (hx p hp_ne) (norm_nonneg _)
        (offDiagRowMax_nonneg A j)
    exact (Real.le_toNNReal_iff_coe_le hnn).mpr hmul
  calc
    ‖lam - A j j‖ * ‖x j‖ = ‖(lam - A j j) * x j‖ := (norm_mul _ _).symm
    _ = ‖∑ p ∈ Finset.univ.erase j, A j p * x p‖ := by rw [hrow]
    _ ≤ ↑((Finset.univ.erase j).sup fun p ↦ ‖A j p * x p‖₊) := norm_sum_le_sup_nnnorm _ _
    _ ≤ offDiagRowMax A j * R := hsup_le

/-- **Non-Archimedean Brauer oval localization (`mulVec` form)**: over a non-Archimedean valued
field, when `[Nontrivial ι]`, every `lam : K` with `A *ᵥ x = lam • x` (`x ≠ 0`) lies in
`nonArchRowOval A j k` for some distinct indices `j ≠ k`. -/
theorem exists_mem_nonArchRowOval_of_mulVec_eq_smul [Nontrivial ι] {A : Matrix ι ι K}
    {x : ι → K} {lam : K} (hAx : A *ᵥ x = lam • x) (hx : x ≠ 0) :
    ∃ j k : ι, j ≠ k ∧ lam ∈ nonArchRowOval A j k := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
  obtain ⟨j, -, hj_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun l ↦ ‖x l‖)
  have hxj_pos : 0 < ‖x j‖ := (norm_pos_iff.mpr hk₀).trans_le
    (hj_sup ▸ Finset.le_sup' (fun l ↦ ‖x l‖) (Finset.mem_univ k₀))
  obtain ⟨k₁, hk₁⟩ := exists_ne j
  obtain ⟨k, hk_mem, hk_sup⟩ := Finset.exists_mem_eq_sup'
    ⟨k₁, Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ k₁⟩⟩ (fun l ↦ ‖x l‖)
  have hrow_j : ‖lam - A j j‖ * ‖x j‖ ≤ offDiagRowMax A j * ‖x k‖ :=
    norm_sub_diag_mul_le_offDiagRowMax_mul hAx j (norm_nonneg (x k)) fun p hp ↦
      hk_sup ▸ Finset.le_sup' (fun l ↦ ‖x l‖) (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)
  refine ⟨j, k, (Finset.mem_erase.mp hk_mem).1.symm, ?_⟩
  rw [mem_nonArchRowOval_iff]
  rcases eq_or_lt_of_le (norm_nonneg (x k)) with hxk0 | hxk_pos
  · rw [← hxk0, mul_zero] at hrow_j
    have hlam_eq : ‖lam - A j j‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hrow_j hxj_pos) (norm_nonneg _)
    rw [hlam_eq, zero_mul]
    exact mul_nonneg (offDiagRowMax_nonneg A j) (offDiagRowMax_nonneg A k)
  · have hrow_k : ‖lam - A k k‖ * ‖x k‖ ≤ offDiagRowMax A k * ‖x j‖ :=
      norm_sub_diag_mul_le_offDiagRowMax_mul hAx k (norm_nonneg (x j)) fun q _ ↦
        hj_sup ▸ Finset.le_sup' (fun l ↦ ‖x l‖) (Finset.mem_univ q)
    have hprod := mul_le_mul hrow_j hrow_k (mul_nonneg (norm_nonneg _) hxk_pos.le)
      (mul_nonneg (offDiagRowMax_nonneg A j) hxk_pos.le)
    have hrearr : (‖lam - A j j‖ * ‖lam - A k k‖) * (‖x j‖ * ‖x k‖) ≤
        (offDiagRowMax A j * offDiagRowMax A k) * (‖x j‖ * ‖x k‖) := by linarith
    exact le_of_mul_le_mul_right hrearr (mul_pos hxj_pos hxk_pos)

/-- **Non-Archimedean Brauer row oval inclusion**: when `[Nontrivial ι]`, the eigenvalue spectrum
of `A : Matrix ι ι K` is contained in the union of `nonArchRowOval A j k` over all `j ≠ k`. -/
theorem nonArch_brauer_row_inclusion [Nontrivial ι] (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchRowOval A j k := by
  intro lam hlam
  obtain ⟨x, hx_ne, hAx⟩ := mem_matrixSpectrum_iff_exists_mulVec.mp hlam
  obtain ⟨j, k, hjk, hmem⟩ := exists_mem_nonArchRowOval_of_mulVec_eq_smul hAx hx_ne
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hjk, hmem⟩⟩⟩

/-- **Non-Archimedean Brauer column oval inclusion**: when `[Nontrivial ι]`, the eigenvalue
spectrum of `A : Matrix ι ι K` is contained in the union of `nonArchColOval A j k` over all
`j ≠ k`. -/
theorem nonArch_brauer_col_inclusion [Nontrivial ι] (A : Matrix ι ι K) :
    matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchColOval A j k := by
  rw [← matrixSpectrum_transpose A]
  refine (nonArch_brauer_row_inclusion Aᵀ).trans ?_
  refine Set.iUnion₂_mono fun j k ↦ Set.iUnion_mono fun _ ↦ ?_
  rw [nonArchColOval_eq_transpose]

/-- **Non-Archimedean Brauer Oval (of Cassini) Theorem** (combined row and column inclusions over
`[Nontrivial ι]`). -/
theorem nonArch_brauer_oval_theorem [Nontrivial ι] (A : Matrix ι ι K) :
    (matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchRowOval A j k) ∧
      (matrixSpectrum A ⊆ ⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchColOval A j k) :=
  ⟨nonArch_brauer_row_inclusion A, nonArch_brauer_col_inclusion A⟩

/-- Explicit `Fin n` (`2 ≤ n`) form of the **Non-Archimedean Brauer Oval (of Cassini) Theorem**. -/
theorem nonArch_brauer_oval_theorem_fin {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) K) :
    (matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), nonArchRowOval A j k) ∧
      (matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), nonArchColOval A j k) := by
  have hcard : 1 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have instNontriv : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact nonArch_brauer_oval_theorem A

end NonArchimedeanBrauerTheorem

/-! ### 2. Non-Archimedean Brauer Polynomial Zero Bounds -/

section PolynomialZeroBounds
variable {K : Type*} [NormedField K]

private lemma root_monic_deg_one {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = 1) {lam : K}
    (hroot : p.IsRoot lam) :
    lam + p.coeff 0 = 0 := by
  have hr : p.eval lam = 0 := hroot
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, mul_one, pow_one, ← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff,
    one_mul] at hr
  linear_combination hr

variable [IsUltrametricDist K]

/-- **Non-Archimedean Brauer row bound for polynomial zeros**: if `p` is monic of `natDegree = n`
and `lam` is a root of `p`, then `‖lam‖ ≤ 1` or
`‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ max_{0 ≤ j ≤ n - 2} ‖p.coeff j‖`. -/
theorem nonArch_brauer_poly_row_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    ‖lam‖ ≤ 1 ∨
      ‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ ↑((Finset.range (n - 1)).sup fun j ↦ ‖p.coeff j‖₊) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    right
    have hzero := root_monic_deg_one hp hdeg hroot
    simp [hzero]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
      (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
    have hloc := (nonArch_brauer_oval_theorem_fin (by omega) (frobeniusCompanion (d + 1) p)).1
      hmem_spec
    simp only [Set.mem_iUnion, mem_nonArchRowOval_iff] at hloc
    obtain ⟨j, k, hjk, hoval⟩ := hloc
    by_cases hj : j.1 < d
    · by_cases hk : k.1 < d
      · left
        rw [frobeniusCompanion_diag, ite_eq_left hj, frobeniusCompanion_diag, ite_eq_left hk,
          offDiagRowMax_frobeniusCompanion, ite_eq_left hj, offDiagRowMax_frobeniusCompanion,
          ite_eq_left hk, sub_zero, mul_one] at hoval
        nlinarith [norm_nonneg lam]
      · right
        rw [frobeniusCompanion_diag, ite_eq_left hj, frobeniusCompanion_diag, ite_eq_right hk,
          offDiagRowMax_frobeniusCompanion, ite_eq_left hj, offDiagRowMax_frobeniusCompanion,
          ite_eq_right hk, sub_zero, sub_neg_eq_add, one_mul] at hoval
        simpa using hoval
    · have hj_eq : j.1 = d := by omega
      have hk : k.1 < d := by
        have hkne : k.1 ≠ d := fun hv ↦ hjk (Fin.ext (hj_eq.trans hv.symm))
        omega
      right
      rw [frobeniusCompanion_diag, ite_eq_right hj, frobeniusCompanion_diag, ite_eq_left hk,
        offDiagRowMax_frobeniusCompanion, ite_eq_right hj, offDiagRowMax_frobeniusCompanion,
        ite_eq_left hk, sub_zero, sub_neg_eq_add, mul_one,
        mul_comm ‖lam + p.coeff d‖ ‖lam‖] at hoval
      simpa using hoval

/-- **Non-Archimedean Brauer column bound for polynomial zeros**: four-branch localization of any
root `lam` of a monic polynomial `p` of `natDegree = n` via pairwise column ovals of $C_p$. -/
theorem nonArch_brauer_poly_col_bound {n : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {lam : K} (hroot : p.IsRoot lam) :
    (∃ j ∈ Finset.Ico 1 (n - 1), ‖lam‖ ^ 2 ≤ ‖p.coeff 0‖ * max 1 ‖p.coeff j‖) ∨
      ‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ ‖p.coeff 0‖ ∨
      (∃ j ∈ Finset.Ico 1 (n - 1), ∃ k ∈ Finset.Ico 1 (n - 1),
        j ≠ k ∧ ‖lam‖ ^ 2 ≤ max 1 ‖p.coeff j‖ * max 1 ‖p.coeff k‖) ∨
      (∃ j ∈ Finset.Ico 1 (n - 1), ‖lam‖ * ‖lam + p.coeff (n - 1)‖ ≤ max 1 ‖p.coeff j‖) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · subst hn1
    right
    left
    have hzero := root_monic_deg_one hp hdeg hroot
    simp [hzero]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have hmem_spec : lam ∈ matrixSpectrum (frobeniusCompanion (d + 1) p) :=
      (mem_matrixSpectrum_frobeniusCompanion_iff hp hdeg).mpr hroot
    have hloc := (nonArch_brauer_oval_theorem_fin (by omega) (frobeniusCompanion (d + 1) p)).2
      hmem_spec
    simp only [Set.mem_iUnion, mem_nonArchColOval_iff] at hloc
    obtain ⟨j₀, k₀, hjk₀, hoval₀⟩ := hloc
    have hord : ∃ j k : Fin (d + 1), j.1 < k.1 ∧
        ‖lam - frobeniusCompanion (d + 1) p j j‖ * ‖lam - frobeniusCompanion (d + 1) p k k‖ ≤
          offDiagColMax (frobeniusCompanion (d + 1) p) j *
            offDiagColMax (frobeniusCompanion (d + 1) p) k := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk₀) with hlt | hgt
      · exact ⟨j₀, k₀, hlt, hoval₀⟩
      · refine ⟨k₀, j₀, hgt, ?_⟩
        linarith
    obtain ⟨j, k, hjlt_k, hoval⟩ := hord
    have hj_lt_d : j.1 < d := by omega
    rw [frobeniusCompanion_diag, ite_eq_left hj_lt_d, sub_zero,
      offDiagColMax_frobeniusCompanion hd] at hoval
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0] at hoval
      by_cases hk_lt_d : k.1 < d
      · left
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_left hk_lt_d, sub_zero,
          offDiagColMax_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_left hk_lt_d,
          ← sq] at hoval
        exact ⟨k.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hoval⟩
      · right
        left
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_right hk_lt_d, sub_neg_eq_add,
          offDiagColMax_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_right hk_lt_d,
          mul_one] at hoval
        simpa using hoval
    · rw [ite_eq_right hj0, ite_eq_left hj_lt_d] at hoval
      by_cases hk_lt_d : k.1 < d
      · right
        right
        left
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_left hk_lt_d, sub_zero,
          offDiagColMax_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_left hk_lt_d,
          ← sq] at hoval
        exact ⟨j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          k.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, hoval⟩
      · right
        right
        right
        have hk_ne0 : k.1 ≠ 0 := by omega
        rw [frobeniusCompanion_diag, ite_eq_right hk_lt_d, sub_neg_eq_add,
          offDiagColMax_frobeniusCompanion hd, ite_eq_right hk_ne0, ite_eq_right hk_lt_d,
          mul_one] at hoval
        refine ⟨j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        simpa using hoval

/-- **Non-Archimedean Brauer reciprocal row bound for polynomial zeros**: when `p` is monic of
`natDegree = n` with `p.coeff 0 ≠ 0` and `p.IsRoot lam`, either `1 / ‖lam‖ ≤ 1` or
`(1 / ‖lam‖) * ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤ max (1 / ‖p.coeff 0‖) (max_{2 ≤ j < n}
‖p.coeff j‖ / ‖p.coeff 0‖)`. -/
theorem nonArch_brauer_poly_inv_row_bound {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    1 / ‖lam‖ ≤ 1 ∨
      (1 / ‖lam‖) * ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤
        max (1 / ‖p.coeff 0‖) ↑((Finset.Ico 2 n).sup fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  rcases nonArch_brauer_poly_row_bound hq_monic hq_deg hq_root with h1 | h2
  · left
    simpa [one_div] using h1
  · right
    have hqn1 : q.coeff (n - 1) = p.coeff 1 / p.coeff 0 := by
      have hle : n - 1 ≤ p.natDegree := by omega
      rw [coeff_normalizedReciprocalPoly_of_le p hle]
      have hsub : p.natDegree - (n - 1) = 1 := by omega
      rw [hsub]
    have hsup_le : ↑((Finset.range (n - 1)).sup fun m ↦ ‖q.coeff m‖₊) ≤
        max (1 / ‖p.coeff 0‖) ↑((Finset.Ico 2 n).sup fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) := by
      have hrhs_nn : 0 ≤ max (1 / ‖p.coeff 0‖)
          ↑((Finset.Ico 2 n).sup fun j ↦ ‖p.coeff j‖₊ / ‖p.coeff 0‖₊) := by positivity
      rw [← Real.coe_toNNReal _ hrhs_nn, NNReal.coe_le_coe]
      refine Finset.sup_le fun m hm ↦ ?_
      have hm_lt : m < n - 1 := Finset.mem_range.mp hm
      rcases eq_or_ne m 0 with rfl | hm_ne0
      · have hq0 : ‖q.coeff 0‖ = 1 / ‖p.coeff 0‖ := by
          rw [coeff_zero_normalizedReciprocalPoly hp, norm_inv, one_div]
        exact (Real.le_toNNReal_iff_coe_le hrhs_nn).mpr (hq0.le.trans (le_max_left _ _))
      · have hm_le : m ≤ p.natDegree := by omega
        have hqm : ‖q.coeff m‖ = ‖p.coeff (n - m)‖ / ‖p.coeff 0‖ := by
          rw [coeff_normalizedReciprocalPoly_of_le p hm_le, hdeg, norm_div]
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
    rw [norm_inv, ← one_div ‖lam‖, ← one_div lam, hqn1] at h2
    exact h2.trans hsup_le

/-- **Non-Archimedean Brauer reciprocal column bound for polynomial zeros**: four-branch lower
zero localization for monic `p` of `natDegree = n` with `p.coeff 0 ≠ 0`. -/
theorem nonArch_brauer_poly_inv_col_bound {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hc0 : p.coeff 0 ≠ 0) {lam : K} (hroot : p.IsRoot lam) :
    (∃ j ∈ Finset.Ico 2 n, 1 / ‖lam‖ ^ 2 ≤ (1 / ‖p.coeff 0‖) * max 1 (‖p.coeff j‖ / ‖p.coeff 0‖)) ∨
      (1 / ‖lam‖) * ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤ 1 / ‖p.coeff 0‖ ∨
      (∃ j ∈ Finset.Ico 2 n, ∃ k ∈ Finset.Ico 2 n, j ≠ k ∧
        1 / ‖lam‖ ^ 2 ≤ max 1 (‖p.coeff j‖ / ‖p.coeff 0‖) * max 1 (‖p.coeff k‖ / ‖p.coeff 0‖)) ∨
      (∃ j ∈ Finset.Ico 2 n,
        (1 / ‖lam‖) * ‖1 / lam + p.coeff 1 / p.coeff 0‖ ≤ max 1 (‖p.coeff j‖ / ‖p.coeff 0‖)) := by
  have hn_pos : 1 ≤ n := hdeg ▸ pos_natDegree_of_monic_of_isRoot hp hroot
  have hlam_ne : lam ≠ 0 := ne_zero_of_isRoot_of_coeff_zero_ne_zero hc0 hroot
  let q := normalizedReciprocalPoly p
  have hq_monic : q.Monic := monic_normalizedReciprocalPoly hc0
  have hq_deg : q.natDegree = n := (natDegree_normalizedReciprocalPoly hc0).trans hdeg
  have hq_root : q.IsRoot lam⁻¹ := (isRoot_inv_normalizedReciprocalPoly_iff hc0 hlam_ne).mpr hroot
  have hq0 : ‖q.coeff 0‖ = 1 / ‖p.coeff 0‖ := by
    rw [coeff_zero_normalizedReciprocalPoly hp, norm_inv, one_div]
  have hqn1 : q.coeff (n - 1) = p.coeff 1 / p.coeff 0 := by
    have hle : n - 1 ≤ p.natDegree := by omega
    rw [coeff_normalizedReciprocalPoly_of_le p hle]
    have hsub : p.natDegree - (n - 1) = 1 := by omega
    rw [hsub]
  have hqm : ∀ m ∈ Finset.Ico 1 (n - 1), ‖q.coeff m‖ = ‖p.coeff (n - m)‖ / ‖p.coeff 0‖ := by
    intro m hm
    have hm_bounds := Finset.mem_Ico.mp hm
    have hm_le : m ≤ p.natDegree := by omega
    rw [coeff_normalizedReciprocalPoly_of_le p hm_le, hdeg, norm_div]
  have hsq : ‖lam⁻¹‖ ^ 2 = 1 / ‖lam‖ ^ 2 := by
    rw [norm_inv, inv_pow, one_div]
  rcases nonArch_brauer_poly_col_bound hq_monic hq_deg hq_root with h1 | h2 | h3 | h4
  · left
    obtain ⟨m, hm, hineq⟩ := h1
    have hm_bounds := Finset.mem_Ico.mp hm
    rw [hsq, hq0, hqm m hm] at hineq
    exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hineq⟩
  · right
    left
    rw [norm_inv, ← one_div ‖lam‖, ← one_div lam, hqn1, hq0] at h2
    exact h2
  · right
    right
    left
    obtain ⟨m, hm, r, hr, hmr, hineq⟩ := h3
    have hm_bounds := Finset.mem_Ico.mp hm
    have hr_bounds := Finset.mem_Ico.mp hr
    rw [hsq, hqm m hm, hqm r hr] at hineq
    exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      n - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, hineq⟩
  · right
    right
    right
    obtain ⟨m, hm, hineq⟩ := h4
    have hm_bounds := Finset.mem_Ico.mp hm
    rw [norm_inv, ← one_div ‖lam‖, ← one_div lam, hqn1, hqm m hm] at hineq
    exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hineq⟩

end PolynomialZeroBounds

/-! ### 3. Improvement Over Nica–Sprague Disks and Equivalence with Li–Li Nonsingularity -/

section RefinementAndEquivalence

/-- Every non-Archimedean Brauer row oval `nonArchRowOval A j k` is contained in the union
`nonArchRowDisk A j ∪ nonArchRowDisk A k`. -/
theorem nonArchRowOval_subset_nonArchRowDisk_union {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup K] (A : Matrix ι ι K) (j k : ι) :
    nonArchRowOval A j k ⊆ nonArchRowDisk A j ∪ nonArchRowDisk A k := by
  intro z hz
  by_contra hnot
  rw [Set.mem_union, not_or, mem_nonArchRowDisk_iff, mem_nonArchRowDisk_iff, not_le, not_le] at hnot
  rw [mem_nonArchRowOval_iff] at hz
  exact hz.not_gt (mul_lt_mul'' hnot.1 hnot.2 (offDiagRowMax_nonneg A j) (offDiagRowMax_nonneg A k))

/-- Every non-Archimedean Brauer column oval `nonArchColOval A j k` is contained in
`nonArchColDisk A j ∪ nonArchColDisk A k`. -/
theorem nonArchColOval_subset_nonArchColDisk_union {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup K] (A : Matrix ι ι K) (j k : ι) :
    nonArchColOval A j k ⊆ nonArchColDisk A j ∪ nonArchColDisk A k := by
  rw [nonArchColOval_eq_transpose, nonArchColDisk_eq_transpose, nonArchColDisk_eq_transpose]
  exact nonArchRowOval_subset_nonArchRowDisk_union Aᵀ j k

/-- The union of `nonArchRowOval A j k` over all `j ≠ k` is contained in the union of
`nonArchRowDisk A j`. -/
theorem iUnion_nonArchRowOval_subset_iUnion_nonArchRowDisk {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [SeminormedAddCommGroup K] (A : Matrix ι ι K) :
    (⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchRowOval A j k) ⊆ ⋃ j : ι, nonArchRowDisk A j :=
  Set.iUnion₂_subset fun j k ↦ Set.iUnion_subset fun _ _ hz ↦
    (nonArchRowOval_subset_nonArchRowDisk_union A j k hz).elim
      (fun hj ↦ Set.mem_iUnion.mpr ⟨j, hj⟩) fun hk ↦ Set.mem_iUnion.mpr ⟨k, hk⟩

/-- The union of `nonArchColOval A j k` over all `j ≠ k` is contained in the union of
`nonArchColDisk A j`. -/
theorem iUnion_nonArchColOval_subset_iUnion_nonArchColDisk {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [SeminormedAddCommGroup K] (A : Matrix ι ι K) :
    (⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchColOval A j k) ⊆ ⋃ j : ι, nonArchColDisk A j :=
  Set.iUnion₂_subset fun j k ↦ Set.iUnion_subset fun _ _ hz ↦
    (nonArchColOval_subset_nonArchColDisk_union A j k hz).elim
      (fun hj ↦ Set.mem_iUnion.mpr ⟨j, hj⟩) fun hk ↦ Set.mem_iUnion.mpr ⟨k, hk⟩

/-- Combined row and column oval-in-disk inclusion showing that the non-Archimedean Brauer oval
regions refine the Nica–Sprague disk regions. -/
theorem nonArch_brauer_subset_nicaSprague {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup K] (A : Matrix ι ι K) :
    ((⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchRowOval A j k) ⊆ ⋃ j : ι, nonArchRowDisk A j) ∧
      ((⋃ (j : ι) (k : ι) (_ : j ≠ k), nonArchColOval A j k) ⊆ ⋃ j : ι, nonArchColDisk A j) :=
  ⟨iUnion_nonArchRowOval_subset_iUnion_nonArchRowDisk A,
    iUnion_nonArchColOval_subset_iUnion_nonArchColDisk A⟩

/-- **Equivalence of Non-Archimedean Brauer row oval inclusion and Li–Li row nonsingularity**:
for any normed field `K` and any `n : ℕ`, eigenvalue inclusion in row Brauer ovals for all
$A \in \mathrm{M}_n(K)$ holds if and only if pairwise row dominance implies invertibility for all
$B \in \mathrm{M}_n(K)$. -/
theorem nonArch_brauer_row_iff_liLi_row (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K,
      matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), nonArchRowOval A j k) ↔
    (∀ B : Matrix (Fin n) (Fin n) K,
      (∀ j k : Fin n, j ≠ k → offDiagRowMax B j * offDiagRowMax B k < ‖B j j‖ * ‖B k k‖) →
        IsUnit B) := by
  refine ⟨fun hinc B hdom ↦ ?_, fun hunit A lam hlam ↦ ?_⟩
  · by_contra hnot
    have h0 : (0 : K) ∈ matrixSpectrum B := zero_mem_matrixSpectrum_iff_not_isUnit.mpr hnot
    have hmem := hinc B h0
    simp only [Set.mem_iUnion, mem_nonArchRowOval_iff, zero_sub, norm_neg] at hmem
    obtain ⟨j, k, hjk, hle⟩ := hmem
    exact (hdom j k hjk).not_ge hle
  · by_contra hnot
    simp only [Set.mem_iUnion, mem_nonArchRowOval_iff, not_exists, not_le] at hnot
    let B : Matrix (Fin n) (Fin n) K := lam • 1 - A
    have hnot_unit : ¬ IsUnit B :=
      zero_mem_matrixSpectrum_iff_not_isUnit.mp
        (mem_matrixSpectrum_iff_zero_mem_smul_one_sub.mp hlam)
    refine hnot_unit (hunit B fun j k hjk ↦ ?_)
    have hlt := hnot j k hjk
    have hbj : ‖B j j‖ = ‖lam - A j j‖ := by simp [B]
    have hbk : ‖B k k‖ = ‖lam - A k k‖ := by simp [B]
    rw [offDiagRowMax_smul_one_sub, offDiagRowMax_smul_one_sub, hbj, hbk]
    exact hlt

/-- **Equivalence of Non-Archimedean Brauer column oval inclusion and Li–Li column nonsingularity**:
for any normed field `K` and any `n : ℕ`, eigenvalue inclusion in column Brauer ovals for all
$A \in \mathrm{M}_n(K)$ holds if and only if pairwise column dominance implies invertibility for
all $B \in \mathrm{M}_n(K)$. -/
theorem nonArch_brauer_col_iff_liLi_col (K : Type*) [NormedField K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K,
      matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), nonArchColOval A j k) ↔
    (∀ B : Matrix (Fin n) (Fin n) K,
      (∀ j k : Fin n, j ≠ k → offDiagColMax B j * offDiagColMax B k < ‖B j j‖ * ‖B k k‖) →
        IsUnit B) := by
  have hrow := nonArch_brauer_row_iff_liLi_row K n
  refine ⟨fun hcol ↦ ?_, fun hcol_unit ↦ ?_⟩
  · have hrow_inc : ∀ A : Matrix (Fin n) (Fin n) K,
        matrixSpectrum A ⊆ ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), nonArchRowOval A j k := by
      intro A
      simpa [matrixSpectrum_transpose, nonArchColOval_eq_transpose] using hcol Aᵀ
    intro B hdom
    have hunit_tr : IsUnit Bᵀ := hrow.mp hrow_inc Bᵀ fun j k hjk ↦ by
      simpa [offDiagRowMax_transpose] using hdom j k hjk
    exact B.isUnit_iff_isUnit_det.mpr
      (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
  · have hrow_unit : ∀ B : Matrix (Fin n) (Fin n) K,
        (∀ j k : Fin n, j ≠ k → offDiagRowMax B j * offDiagRowMax B k < ‖B j j‖ * ‖B k k‖) →
          IsUnit B := by
      intro B hdom
      have hunit_tr : IsUnit Bᵀ := hcol_unit Bᵀ fun j k hjk ↦ by
        simpa [offDiagColMax_transpose] using hdom j k hjk
      exact B.isUnit_iff_isUnit_det.mpr
        (by simpa [Matrix.det_transpose] using Bᵀ.isUnit_iff_isUnit_det.mp hunit_tr)
    intro A
    simpa [matrixSpectrum_transpose, nonArchColOval_eq_transpose] using (hrow.mpr hrow_unit) Aᵀ

end RefinementAndEquivalence

end Papers.arxiv_2601_04228
