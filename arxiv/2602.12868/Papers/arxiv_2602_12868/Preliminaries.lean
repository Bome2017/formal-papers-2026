module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.Combinatorics.Discrepancy.ComplexSpencer
public import Papers.arxiv_2602_12868.HallClassIV

import PaperLib.Combinatorics.Discrepancy.VectorSpencer

/-!
# Preliminaries: Complex Spencer, Lp Banach--Mazur Distance, and Hadamard Bounds

Formalization of Section 1 (`lines 113–169`) and Section 2 (`\label{sechadamard}`,
`lines 192–239`) of Tomasz Kobos and Marin Varivoda, *A Complex Analogue of Spencer's Six
Standard Deviations Theorem and the Complex Banach--Mazur Distance* (`arXiv:2602.12868v1`),
in namespace `Papers.arxiv_2602_12868` (with the order-$16$ Hall Class IV construction and
bound formalized in `Papers.arxiv_2602_12868.HallClassIV` and re-exported via `public import`).

## Main declarations

- **Section 1 (Spencer, Hajela, complex Hadamard bounds, and Conjecture 1.2 → 1.3)**:
  - `Papers.arxiv_2602_12868.spencer_six_standard_deviations`
  - `Papers.arxiv_2602_12868.real_hadamard_parseval_sq`,
    `Papers.arxiv_2602_12868.real_hadamard_discrepancy_ge_sqrt` (`\eqref{parseval}`)
  - `Papers.arxiv_2602_12868.hajela_complex_sign_discrepancy` (Hajela real-sign complex bound)
  - `Papers.arxiv_2602_12868.complex_hadamard_parseval_sq`,
    `Papers.arxiv_2602_12868.complex_hadamard_discrepancy_ge_sqrt`,
    `Papers.arxiv_2602_12868.exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt`
  - `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt`,
    `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjecture_of_complexSpencerConjecture`
- **Section 2 (Hadamard $\ell_p$--$\ell_q$ bounds, Hall Class IV $16 \times 16$, Remark 2.2)**:
  - `Papers.arxiv_2602_12868.exists_complex_hadamard`: DFT complex Hadamard matrix existence.
  - `Papers.arxiv_2602_12868.complex_piLp_banachMazurDist_le`
  - `Papers.arxiv_2602_12868.real_piLp_banachMazurDist_le_of_isHadamard`: real Hadamard
    $\ell_p$--$\ell_q$ upper bound.
  - Re-exported from `Papers.arxiv_2602_12868.HallClassIV` via `public import`:
    `Papers.arxiv_2602_12868.sylvesterHadamardEight`,
    `Papers.arxiv_2602_12868.sylvesterHadamardEight_apply`,
    `Papers.arxiv_2602_12868.hallClassIVPerm`,
    `Papers.arxiv_2602_12868.hallClassIVPerm_def`,
    `Papers.arxiv_2602_12868.hallClassIVMatrix`,
    `Papers.arxiv_2602_12868.hallClassIVMatrix_apply`,
    `Papers.arxiv_2602_12868.isHadamard_hallClassIVMatrix`,
    `Papers.arxiv_2602_12868.banachMazurDist_real_l1_linfty_sixteen_le` (Hall Class IV
    $16 \times 16$ matrix and
    $d_{BM}(\ell_1^{16}(\mathbb{R}), \ell_\infty^{16}(\mathbb{R})) \le 7 / 2$).
  - Remark 2.2 (in `Papers.arxiv_2602_12868`):
    `exists_unimodular_mulVec_unimodular_of_complexBanachMazurL1LInfConjectureAt`,
    `Papers.arxiv_2602_12868.exists_unimodular_dft_mulVec_unimodular`,
    `Papers.arxiv_2602_12868.exists_unimodular_dftOneBased_mulVec_unimodular`.

## Source correspondence

- Section 1 (`lines 113–123`): `spencer_six_standard_deviations`,
  `real_hadamard_parseval_sq`, `real_hadamard_discrepancy_ge_sqrt` (`\eqref{parseval}`).
- Section 1 (`line 129`): `hajela_complex_sign_discrepancy` (Hajela 1992).
- Section 1 (`lines 133–138`): `Discrepancy.ComplexSpencerConjectureAt`,
  `complex_hadamard_parseval_sq`, `complex_hadamard_discrepancy_ge_sqrt`,
  `exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt`.
- Section 1 (`lines 151–169`):
  `complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt`,
  `complexBanachMazurL1LInfConjecture_of_complexSpencerConjecture`.
- Section 2 (`\label{sechadamard}`, `lines 195–227`): `exists_complex_hadamard`,
  `complex_piLp_banachMazurDist_le`.
- Section 2 (`line 229`): `real_piLp_banachMazurDist_le_of_isHadamard`, together with
  `hallClassIVMatrix`, `isHadamard_hallClassIVMatrix`, and
  `banachMazurDist_real_l1_linfty_sixteen_le` in `Papers.arxiv_2602_12868.HallClassIV`.
- Section 2 (`lines 234–238`, Remark 2.2):
  `exists_unimodular_mulVec_unimodular_of_complexBanachMazurL1LInfConjectureAt`,
  `exists_unimodular_dft_mulVec_unimodular`, `exists_unimodular_dftOneBased_mulVec_unimodular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12868

open scoped ENNReal Matrix

/-! ### Section 1: Spencer's Theorem, Hajela's Bound, and Complex Spencer Implies ℓ₁–ℓ_∞ -/

section SectionOne

/-- **Spencer's Six Standard Deviations Theorem**: for every $n \ge 1$ and every real matrix
$a : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{R}$ with $|a_{i,j}| \le 1$, there exists a
sign vector $x \in \{-1, 1\}^n$ such that $|\langle x, a_i \rangle| \le 6\sqrt{n}$ for every
$i \in \mathrm{Fin}\,n$. -/
theorem spencer_six_standard_deviations {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j, |a i j| ≤ 1) :
    ∃ x : Fin n → ℝ, Discrepancy.IsSignVector x ∧ ∀ i, |∑ j, x j * a i j| ≤ 6 * √n :=
  Discrepancy.spencer_six_standard_deviations hn a ha

/-- **Parseval identity for real Hadamard matrices**: for any $n \times n$ real Hadamard matrix
$H$ and any sign vector $x \in \{-1, 1\}^n$,
$\sum_i \bigl(\sum_j x_j H_{i,j}\bigr)^2 = n^2$. -/
theorem real_hadamard_parseval_sq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHadamard)
    {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) :
    ∑ i : Fin n, (∑ j : Fin n, x j * H i j) ^ 2 = (n : ℝ) ^ 2 := by
  simpa using Discrepancy.sum_sq_eq_hadamard_real hH hx

/-- **Unconditional real Hadamard discrepancy lower bound**: for $n \ge 1$, any real Hadamard matrix
$H \in M_n(\mathbb{R})$, and any sign vector $x \in \{-1, 1\}^n$, there exists a row $i$ with
$\sqrt{n} \le \bigl|\sum_j x_j H_{i,j}\bigr|$. -/
theorem real_hadamard_discrepancy_ge_sqrt {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHadamard) {x : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) :
    ∃ i : Fin n, √(n : ℝ) ≤ |∑ j : Fin n, x j * H i j| :=
  Discrepancy.hadamard_discrepancy_ge_sqrt hn hH hx

/-- **Hajela's real-sign complex vector balancing bound**: for every $n \in \mathbb{N}$ and every
complex matrix $a : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{C}$ with $\|a_{i,j}\| \le 1$,
there exists a real sign vector $x \in \{-1, 1\}^n$ satisfying
$\bigl\|\sum_j x_j \overline{a_{i,j}}\bigr\| \le 12\sqrt{n}$ for every $i \in \mathrm{Fin}\,n$. -/
theorem hajela_complex_sign_discrepancy {n : ℕ} (a : Fin n → Fin n → ℂ)
    (ha : ∀ i j, ‖a i j‖ ≤ 1) :
    ∃ x : Fin n → ℝ, Discrepancy.IsSignVector x ∧
      ∀ i : Fin n, ‖∑ j : Fin n, (x j : ℂ) * star (a i j)‖ ≤ 12 * √n :=
  Discrepancy.hajela_complex_sign_discrepancy_le a ha

/-- **Parseval identity for complex Hadamard matrices**: for any complex Hadamard matrix
$H \in M_n(\mathbb{C})$ and any unimodular vector $x \in \mathbb{C}^n$,
$\sum_i \bigl\|\sum_j x_j \overline{H_{i,j}}\bigr\|^2 = n^2$. -/
theorem complex_hadamard_parseval_sq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard)
    {x : Fin n → ℂ} (hx : ∀ j, ‖x j‖ = 1) :
    ∑ i : Fin n, ‖∑ j : Fin n, x j * star (H i j)‖ ^ 2 = (n : ℝ) ^ 2 := by
  simpa using Discrepancy.sum_norm_sq_eq_hadamard_complex hH hx

/-- **Unconditional complex Hadamard discrepancy lower bound**: for $n \ge 1$, any complex Hadamard
matrix $H \in M_n(\mathbb{C})$, and any unimodular vector $x \in \mathbb{C}^n$, there exists a
row $i$ with $\sqrt{n} \le \bigl\|\sum_j x_j \overline{H_{i,j}}\bigr\|$. -/
theorem complex_hadamard_discrepancy_ge_sqrt {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) {x : Fin n → ℂ}
    (hx : ∀ j, ‖x j‖ = 1) :
    ∃ i : Fin n, √(n : ℝ) ≤ ‖∑ j : Fin n, x j * star (H i j)‖ :=
  Discrepancy.hadamard_complex_discrepancy_ge_sqrt hn hH hx

/-- **Tightness of the Complex Spencer Conjecture on complex Hadamard matrices**: assuming
`Discrepancy.ComplexSpencerConjectureAt n` for $n \ge 1$, every complex $n \times n$ Hadamard
matrix admits a unimodular vector with discrepancy at most $\sqrt{n}$ on all rows and exact
equality $\sqrt{n}$ on at least one row. -/
theorem exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt {n : ℕ} (hn : 1 ≤ n)
    (h : Discrepancy.ComplexSpencerConjectureAt n) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHadamard) :
    ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ (∀ i, ‖∑ j, x j * star (H i j)‖ ≤ √n) ∧
      ∃ i, ‖∑ j, x j * star (H i j)‖ = √n :=
  Discrepancy.exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt hn h hH

/-- **Complex Spencer implies the complex $\ell_1$--$\ell_\infty$ Banach--Mazur conjecture at
dimension $n$**: if `Discrepancy.ComplexSpencerConjectureAt n` holds, then
$d_{BM}(\ell_1^n(\mathbb{C}), \ell_\infty^n(\mathbb{C})) = \sqrt{n}$ whenever $n \ge 1$. -/
theorem complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt {n : ℕ}
    (h : Discrepancy.ComplexSpencerConjectureAt n) :
    TauCeti.ComplexBanachMazurL1LInfConjectureAt n := by
  rw [TauCeti.complexBanachMazurL1LInfConjectureAt_iff]
  intro hn
  have hup :
      TauCeti.banachMazurDist ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) (PiLp ∞ (fun _ : Fin n ↦ ℂ)) ≤
        √n := by
    rw [TauCeti.banachMazurDist_comm]
    have hle := TauCeti.banachMazurDist_complex_piLp_le n hn ∞ 1 one_le_two le_top
    have hexp : max (1 / 2 - ((∞ : ℝ≥0∞)⁻¹).toReal) (((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2) = 1 / 2 := by
      norm_num
    rwa [hexp, ← Real.sqrt_eq_rpow] at hle
  have hlow :
      √n ≤ TauCeti.banachMazurDist ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))
        (PiLp ∞ (fun _ : Fin n ↦ ℂ)) := by
    have hne : Nonempty (PiLp 1 (fun _ : Fin n ↦ ℂ) ≃L[ℂ] PiLp ∞ (fun _ : Fin n ↦ ℂ)) :=
      ⟨PiLp.idCLE ℂ (Fin n) 1 ∞⟩
    rw [TauCeti.le_banachMazurDist_iff]
    intro T
    let M : ℝ := ‖(T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin n ↦ ℂ))‖
    let j₀ : Fin n := ⟨0, hn⟩
    let e₀ : PiLp 1 (fun _ : Fin n ↦ ℂ) := PiLp.single 1 j₀ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hTe₀_ne : T e₀ ≠ 0 := by
      intro h0
      have he0 : e₀ = 0 := T.injective (h0.trans (map_zero T).symm)
      rw [he0, norm_zero] at he₀_norm
      exact one_ne_zero he₀_norm.symm
    have hM_pos : 0 < M := by
      have hpos : 0 < ‖T e₀‖ := norm_pos_iff.mpr hTe₀_ne
      have hle := (T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin n ↦ ℂ)).le_opNorm e₀
      rw [he₀_norm, mul_one] at hle
      exact hpos.trans_le hle
    let a : Fin n → Fin n → ℂ := fun i j ↦ (M : ℂ)⁻¹ * T (PiLp.single 1 j 1) i
    have ha : ∀ i j, ‖a i j‖ ≤ 1 := fun i j ↦ by
      have hcoord : ‖T (PiLp.single 1 j 1) i‖ ≤ ‖T (PiLp.single 1 j 1)‖ :=
        PiLp.norm_apply_le _ i
      have hop : ‖T (PiLp.single 1 j 1)‖ ≤ M := by
        have hle := (T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin n ↦ ℂ)).le_opNorm
          (PiLp.single 1 j (1 : ℂ))
        simpa using hle
      rw [show a i j = (M : ℂ)⁻¹ * T (PiLp.single 1 j 1) i from rfl, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
      calc M⁻¹ * ‖T (PiLp.single 1 j 1) i‖
          ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hcoord.trans hop) (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    obtain ⟨x, hx, hbound⟩ := Discrepancy.complexSpencerConjectureAt_iff.mp h a ha
    let y : PiLp 1 (fun _ : Fin n ↦ ℂ) := WithLp.toLp 1 fun j ↦ star (x j)
    have hy_decomp : y = ∑ j : Fin n, star (x j) • (PiLp.single 1 j (1 : ℂ)) := by
      ext k
      simp only [y, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hTy_coord (i : Fin n) :
        (T y) i = (M : ℂ) * star (∑ j : Fin n, x j * star (a i j)) := by
      have hTy_sum : T y = ∑ j : Fin n, star (x j) • T (PiLp.single 1 j (1 : ℂ)) := by
        conv_lhs => rw [hy_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
      have hcoord : (T y) i = ∑ j : Fin n, star (x j) * T (PiLp.single 1 j (1 : ℂ)) i := by
        rw [hTy_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hcoord, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, star_star]
      dsimp only [a]
      have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
      rw [mul_assoc ((M : ℂ)⁻¹), ← mul_assoc (M : ℂ), mul_inv_cancel₀ hMC, one_mul, mul_comm]
    have hTy_norm : ‖T y‖ ≤ M * √n := by
      rw [PiLp.norm_eq_ciSup]
      refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg hM_pos.le (Real.sqrt_nonneg n))
      rw [hTy_coord i, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, norm_star]
      exact mul_le_mul_of_nonneg_left (hbound i) hM_pos.le
    have hy_norm : ‖y‖ = n := by
      rw [PiLp.norm_eq_of_L1]
      have hcoord (j : Fin n) : ‖y j‖ = 1 := by
        change ‖star (x j)‖ = 1
        rw [norm_star, hx j]
      simp [hcoord]
    have hmain : (n : ℝ) ≤
        ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ))‖ *
          (M * √n) := by
      calc (n : ℝ) = ‖y‖ := hy_norm.symm
        _ = ‖T.symm (T y)‖ := by rw [T.symm_apply_apply]
        _ ≤ ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ))‖ * ‖T y‖ :=
            (T.symm : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ)).le_opNorm _
        _ ≤ ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ))‖ *
              (M * √n) :=
            mul_le_mul_of_nonneg_left hTy_norm (norm_nonneg _)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hmul_le : √n * √n ≤
        (M * ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ))‖) *
          √n := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      calc (n : ℝ) ≤
          ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ))‖ *
            (M * √n) := hmain
        _ = (M * ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ))‖) *
              √n := by ring
    exact le_of_mul_le_mul_right hmul_le hsqrt_pos
  exact le_antisymm hup hlow

/-- **Global implication from the Complex Spencer Conjecture to the complex $\ell_1$--$\ell_\infty$
Banach--Mazur conjecture**: if `Discrepancy.ComplexSpencerConjecture` holds, then
`TauCeti.ComplexBanachMazurL1LInfConjecture` holds. -/
theorem complexBanachMazurL1LInfConjecture_of_complexSpencerConjecture
    (h : Discrepancy.ComplexSpencerConjecture) :
    TauCeti.ComplexBanachMazurL1LInfConjecture := by
  rw [TauCeti.complexBanachMazurL1LInfConjecture_iff]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [TauCeti.complexBanachMazurL1LInfConjectureAt_iff]
    intro h0
    exact absurd h0 (by omega)
  · exact complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt
      (Discrepancy.complexSpencerConjecture_iff.mp h n hn)

end SectionOne

/-! ### Section 2: Complex Hadamard Matrices, Lp Banach--Mazur Bounds, and Hall Class IV -/

section SectionTwo

/-- **Existence of complex Hadamard matrices in every positive dimension**: for every $n \ge 1$,
the 1-based DFT matrix `Matrix.dftMatrixOneBased n` is a complex $n \times n$ Hadamard matrix. -/
theorem exists_complex_hadamard {n : ℕ} (hn : 1 ≤ n) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHadamard :=
  ⟨Matrix.dftMatrixOneBased n, Matrix.isHadamard_dftMatrixOneBased n hn⟩

/-- **Complex $\ell_p$--$\ell_q$ Banach--Mazur upper bound**: for every
$n \ge 1$ and all $1 \le q \le 2 \le p \le \infty$,
$d_{BM}(\ell_p^n(\mathbb{C}), \ell_q^n(\mathbb{C})) \le
n^{\max\{1/2 - 1/p,\, 1/q - 1/2\}}$. -/
theorem complex_piLp_banachMazurDist_le {n : ℕ} (hn : 1 ≤ n) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p) :
    TauCeti.banachMazurDist ℂ (PiLp p (fun _ : Fin n ↦ ℂ)) (PiLp q (fun _ : Fin n ↦ ℂ)) ≤
      (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2) :=
  TauCeti.banachMazurDist_complex_piLp_le n hn p q hq2 h2p

/-- **Real Hadamard $\ell_p$--$\ell_q$ Banach--Mazur upper bound**: if $n \ge 1$ admits a real
$n \times n$ Hadamard matrix $H$, then for all $1 \le q \le 2 \le p \le \infty$,
$d_{BM}(\ell_p^n(\mathbb{R}), \ell_q^n(\mathbb{R})) \le
n^{\max\{1/2 - 1/p,\, 1/q - 1/2\}}$. -/
theorem real_piLp_banachMazurDist_le_of_isHadamard {n : ℕ} (hn : 1 ≤ n) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHadamard) :
    TauCeti.banachMazurDist ℝ (PiLp p (fun _ : Fin n ↦ ℝ)) (PiLp q (fun _ : Fin n ↦ ℝ)) ≤
      (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2) :=
  TauCeti.banachMazurDist_piLp_le_of_isHadamard ℝ hn p q hq2 h2p hH

/-! #### Remark 2.2: Conditional Unimodular Image Property and Unconditional DFT Witness -/

private lemma sum_norm_sq_hadamard_mulVec {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHadamard) (x : Fin n → ℂ) :
    ∑ i : Fin n, ‖∑ j : Fin n, H i j * x j‖ ^ 2 = (n : ℝ) * ∑ j : Fin n, ‖x j‖ ^ 2 := by
  have hmul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using Complex.mul_conj' z
  have hC : (∑ i : Fin n, (‖∑ j : Fin n, H i j * x j‖ ^ 2 : ℂ)) =
      (n : ℂ) * ∑ j : Fin n, (‖x j‖ ^ 2 : ℂ) := by
    calc (∑ i : Fin n, (‖∑ j : Fin n, H i j * x j‖ ^ 2 : ℂ))
        = ∑ i : Fin n, (∑ j₁ : Fin n, H i j₁ * x j₁) *
            star (∑ j₂ : Fin n, H i j₂ * x j₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.ofReal_pow, hmul_star]
      _ = ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (x j₁ * star (x j₂)) * (star (H i j₂) * H i j₁) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [star_mul]; ring
      _ = ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (x j₁ * star (x j₂)) * ((Hᴴ * H) j₂ j₁) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
      _ = ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (x j₁ * star (x j₂)) * (if j₂ = j₁ then (n : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [hH.conjTranspose_mul, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin,
            smul_eq_mul]
          split_ifs <;> simp
      _ = ∑ j₁ : Fin n, (x j₁ * star (x j₁)) * (n : ℂ) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          simp
      _ = (n : ℂ) * ∑ j : Fin n, (‖x j‖ ^ 2 : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hmul_star, mul_comm, Complex.ofReal_pow]
  have hre := congrArg Complex.re hC
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re] using hre

private lemma exists_unit_ball_max_norm_piLpCLM {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ x₀ : PiLp ∞ (fun _ : Fin n ↦ ℂ),
      ‖x₀‖ ≤ 1 ∧ ‖Matrix.piLpCLM ℂ ∞ 1 B‖ ≤ ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ := by
  have hfindim : FiniteDimensional ℂ (PiLp ∞ (fun _ : Fin n ↦ ℂ)) :=
    (PiLp.continuousLinearEquiv ∞ ℂ (fun _ : Fin n ↦ ℂ)).symm.toLinearEquiv.finiteDimensional
  have hproper : ProperSpace (PiLp ∞ (fun _ : Fin n ↦ ℂ)) := FiniteDimensional.proper ℂ _
  have hK : IsCompact (Metric.closedBall (0 : PiLp ∞ (fun _ : Fin n ↦ ℂ)) 1) :=
    isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : PiLp ∞ (fun _ : Fin n ↦ ℂ)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    hK.exists_isMaxOn hne (continuous_norm.comp (Matrix.piLpCLM ℂ ∞ 1 B).continuous).continuousOn
  refine ⟨x₀, by simpa using hx₀_mem, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz; simp
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : PiLp ∞ (fun _ : Fin n ↦ ℂ) := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hu_mem : u ∈ Metric.closedBall (0 : PiLp ∞ (fun _ : Fin n ↦ ℂ)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [u]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn),
        inv_mul_cancel₀ hzn.ne']
    have hu_le : ‖Matrix.piLpCLM ℂ ∞ 1 B u‖ ≤ ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ := hx₀_max hu_mem
    have hmap : Matrix.piLpCLM ℂ ∞ 1 B u = ((‖z‖⁻¹ : ℝ) : ℂ) • Matrix.piLpCLM ℂ ∞ 1 B z :=
      map_smul _ _ _
    rw [hmap, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hzn)] at hu_le
    calc ‖Matrix.piLpCLM ℂ ∞ 1 B z‖
        = ‖z‖ * (‖z‖⁻¹ * ‖Matrix.piLpCLM ℂ ∞ 1 B z‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hzn.ne', one_mul]
      _ ≤ ‖z‖ * ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ := mul_le_mul_of_nonneg_left hu_le hzn.le
      _ = ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ * ‖z‖ := mul_comm _ _

private lemma eq_inv_sqrt_of_sum_eq_sqrt_of_sum_sq_eq_one {n : ℕ} (hn : 1 ≤ n)
    {r : Fin n → ℝ} (hr_sum : ∑ i, r i = √(n : ℝ)) (hr_sq : ∑ i, r i ^ 2 = 1) (i : Fin n) :
    r i = (√(n : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar : ∑ k : Fin n, (r k - (√(n : ℝ))⁻¹) ^ 2 = 0 := by
    have hexp : ∑ k : Fin n, (r k - (√(n : ℝ))⁻¹) ^ 2 =
        (∑ k : Fin n, r k ^ 2) - 2 * (√(n : ℝ))⁻¹ * (∑ k : Fin n, r k) +
          (n : ℝ) * ((√(n : ℝ))⁻¹) ^ 2 := by
      have hterm (k : Fin n) : (r k - (√(n : ℝ))⁻¹) ^ 2 =
          r k ^ 2 - 2 * (√(n : ℝ))⁻¹ * r k + ((√(n : ℝ))⁻¹) ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hr_sq, hr_sum]
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq_sqrt : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn_pos.le
    field_simp [hsqrt_ne]
    linarith [hsq_sqrt]
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ (r k - (√(n : ℝ))⁻¹) ^ 2 := fun _ _ ↦ sq_nonneg _
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hvar i
    (Finset.mem_univ i)))

/-- **Remark 2.2 (conditional unimodular mapping property for complex Hadamard matrices)**:
assuming `TauCeti.ComplexBanachMazurL1LInfConjectureAt n` for $n \ge 1$, every complex
$n \times n$ Hadamard matrix $H$ admits a unimodular vector $x \in \mathbb{C}^n$ such that
$\frac{1}{\sqrt{n}} H x$ is also unimodular. -/
theorem exists_unimodular_mulVec_unimodular_of_complexBanachMazurL1LInfConjectureAt
    {n : ℕ} (hn : 1 ≤ n) (h : TauCeti.ComplexBanachMazurL1LInfConjectureAt n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) :
    ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧
      ∀ i, ‖((√(n : ℝ) : ℂ)⁻¹) * ∑ j, H i j * x j‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M : Matrix (Fin n) (Fin n) ℂ := Hᴴ
  have hM : M.IsHadamard := hH.conjTranspose
  let B : Matrix (Fin n) (Fin n) ℂ := (n : ℂ)⁻¹ • H
  have hMB : M * B = 1 := by
    dsimp only [B]
    have hMH : Mᴴ = H := Matrix.conjTranspose_conjTranspose H
    rw [Matrix.mul_smul, ← hMH, hM.mul_conjTranspose, Fintype.card_fin, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul]
  have hBM : B * M = 1 := by
    dsimp only [B]
    have hMH : Mᴴ = H := Matrix.conjTranspose_conjTranspose H
    rw [Matrix.smul_mul, ← hMH, hM.conjTranspose_mul, Fintype.card_fin, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul]
  let T := Matrix.piLpCLE_of_mul_eq_one ℂ 1 ∞ M B hMB hBM
  have hdist : TauCeti.banachMazurDist ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))
      (PiLp ∞ (fun _ : Fin n ↦ ℂ)) = √n :=
    (TauCeti.complexBanachMazurL1LInfConjectureAt_iff n).1 h hn
  have hT_le : ‖(T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin n ↦ ℂ))‖ ≤ 1 := by
    rw [show (T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin n ↦ ℂ)) =
      Matrix.piLpCLM ℂ 1 ∞ M from Matrix.coe_piLpCLE_of_mul_eq_one 1 ∞ M B hMB hBM]
    exact Matrix.opNorm_piLpCLM_one_top_le M zero_le_one fun i j ↦
      (Discrepancy.isHadamard_complex_norm_eq_one hM i j).le
  have hB_ge : √n ≤ ‖Matrix.piLpCLM ℂ ∞ 1 B‖ := by
    have hbm := TauCeti.banachMazurDist_le T
    rw [hdist, Matrix.piLpCLE_of_mul_eq_one_symm, Matrix.coe_piLpCLE_of_mul_eq_one] at hbm
    calc √(n : ℝ)
        ≤ ‖(T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin n ↦ ℂ))‖ *
            ‖Matrix.piLpCLM ℂ ∞ 1 B‖ := hbm
      _ ≤ 1 * ‖Matrix.piLpCLM ℂ ∞ 1 B‖ := mul_le_mul_of_nonneg_right hT_le (norm_nonneg _)
      _ = ‖Matrix.piLpCLM ℂ ∞ 1 B‖ := one_mul _
  have hB_sq (x : Fin n → ℂ) :
      ∑ i : Fin n, ‖(B *ᵥ x) i‖ ^ 2 = (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2 := by
    have hcoord (i : Fin n) :
        ‖(B *ᵥ x) i‖ ^ 2 = (n : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin n, H i j * x j‖ ^ 2 := by
      have hmul_eq : (B *ᵥ x) i = (n : ℂ)⁻¹ * ∑ j : Fin n, H i j * x j := by
        dsimp only [B, Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
      rw [hmul_eq, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    simp_rw [hcoord, ← Finset.mul_sum, sum_norm_sq_hadamard_mulVec hH x]
    field_simp [hn_pos.ne']
  have hB_bound (x : PiLp ∞ (fun _ : Fin n ↦ ℂ)) :
      ‖Matrix.piLpCLM ℂ ∞ 1 B x‖ ≤ √(∑ j : Fin n, ‖x j‖ ^ 2) := by
    let Bx : PiLp 1 (fun _ : Fin n ↦ ℂ) := Matrix.piLpCLM ℂ ∞ 1 B x
    have h2 : ∑ i : Fin n, ‖Bx i‖ ≤ √(n : ℝ) * √(∑ i : Fin n, ‖Bx i‖ ^ 2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) fun i ↦ ‖Bx i‖
    have h3 : √(∑ i : Fin n, ‖Bx i‖ ^ 2) = √((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2) := by
      have hsum : ∑ i : Fin n, ‖Bx i‖ ^ 2 = (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2 := by
        simpa [Bx, Matrix.piLpCLM_def] using hB_sq (WithLp.ofLp x)
      rw [hsum]
    rw [PiLp.norm_eq_of_L1]
    calc ∑ i : Fin n, ‖Bx i‖ ≤ √(n : ℝ) * √(∑ i : Fin n, ‖Bx i‖ ^ 2) := h2
      _ = √(n : ℝ) * √((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2) := by rw [h3]
      _ = √((n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2)) := by rw [Real.sqrt_mul hn_pos.le]
      _ = √(∑ j : Fin n, ‖x j‖ ^ 2) := by
          congr 1; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hsum_le_n (x : PiLp ∞ (fun _ : Fin n ↦ ℂ)) (hx : ‖x‖ ≤ 1) :
      ∑ j : Fin n, ‖x j‖ ^ 2 ≤ (n : ℝ) := by
    calc ∑ j : Fin n, ‖x j‖ ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hj : ‖x j‖ ≤ 1 := (PiLp.norm_apply_le x j).trans hx
          nlinarith [norm_nonneg (x j)]
      _ = (n : ℝ) := by simp
  obtain ⟨x₀, hx₀_norm, hB_le_x₀⟩ := exists_unit_ball_max_norm_piLpCLM B
  have hsqrt_chain :
      √(n : ℝ) ≤ ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ ∧
        ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ ≤ √(∑ j : Fin n, ‖x₀ j‖ ^ 2) ∧
        √(∑ j : Fin n, ‖x₀ j‖ ^ 2) ≤ √(n : ℝ) :=
    ⟨hB_ge.trans hB_le_x₀, hB_bound x₀, Real.sqrt_le_sqrt (hsum_le_n x₀ hx₀_norm)⟩
  have hx₀_l1_eq : ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ = √(n : ℝ) :=
    le_antisymm (hsqrt_chain.2.1.trans hsqrt_chain.2.2) hsqrt_chain.1
  have hsum_sq_eq : ∑ j : Fin n, ‖x₀ j‖ ^ 2 = (n : ℝ) := by
    have hsq1 : √(∑ j : Fin n, ‖x₀ j‖ ^ 2) = √(n : ℝ) :=
      le_antisymm hsqrt_chain.2.2 (hsqrt_chain.1.trans hsqrt_chain.2.1)
    have hsq2 := congrArg (fun t : ℝ ↦ t ^ 2) hsq1
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hn_pos.le] at hsq2
  have hx₀_unit : ∀ j : Fin n, ‖x₀ j‖ = 1 := fun j ↦ by
    refine le_antisymm ((PiLp.norm_apply_le x₀ j).trans hx₀_norm) ?_
    by_contra! hj_lt
    have hj_sq_lt : ‖x₀ j‖ ^ 2 < 1 := by
      have : ‖x₀ j‖ * ‖x₀ j‖ < 1 * 1 := mul_lt_mul'' hj_lt hj_lt (norm_nonneg _) (norm_nonneg _)
      simpa [sq] using this
    have hk_sq_le (k : Fin n) : ‖x₀ k‖ ^ 2 ≤ 1 := by
      have hk := (PiLp.norm_apply_le x₀ k).trans hx₀_norm
      nlinarith [norm_nonneg (x₀ k)]
    have hlt_sum : ∑ k : Fin n, ‖x₀ k‖ ^ 2 < ∑ _k : Fin n, (1 : ℝ) :=
      Finset.sum_lt_sum (fun k _ ↦ hk_sq_le k) ⟨j, Finset.mem_univ j, hj_sq_lt⟩
    rw [hsum_sq_eq] at hlt_sum; simp at hlt_sum
  let r : Fin n → ℝ := fun i ↦ ‖(B *ᵥ WithLp.ofLp x₀) i‖
  have hr_sum : ∑ i : Fin n, r i = √(n : ℝ) := by
    have h1 : ∑ i : Fin n, r i = ‖Matrix.piLpCLM ℂ ∞ 1 B x₀‖ := by rw [PiLp.norm_eq_of_L1]; rfl
    rw [h1, hx₀_l1_eq]
  have hr_sq_sum : ∑ i : Fin n, r i ^ 2 = 1 := by
    have h := hB_sq (WithLp.ofLp x₀)
    change ∑ i : Fin n, r i ^ 2 = (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x₀ j‖ ^ 2 at h
    rw [h, hsum_sq_eq, inv_mul_cancel₀ hn_pos.ne']
  have hr_eq := eq_inv_sqrt_of_sum_eq_sqrt_of_sum_sq_eq_one hn hr_sum hr_sq_sum
  refine ⟨WithLp.ofLp x₀, hx₀_unit, fun i ↦ ?_⟩
  have hscaled : ((√(n : ℝ) : ℂ)⁻¹) * ∑ j : Fin n, H i j * x₀ j =
      ((√(n : ℝ) : ℝ) : ℂ) * (B *ᵥ WithLp.ofLp x₀) i := by
    have hB_coord : (B *ᵥ WithLp.ofLp x₀) i = (n : ℂ)⁻¹ * ∑ j : Fin n, H i j * x₀ j := by
      dsimp only [B, Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
    rw [hB_coord, ← mul_assoc]; congr 1
    have hsqrt_ne : (√(n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq : (√(n : ℝ) : ℂ) * (√(n : ℝ) : ℂ) = (n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
    calc ((√(n : ℝ) : ℂ)⁻¹)
        = (√(n : ℝ) : ℂ) * ((√(n : ℝ) : ℂ) * (√(n : ℝ) : ℂ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
      _ = (√(n : ℝ) : ℂ) * (n : ℂ)⁻¹ := by rw [hsq]
  rw [hscaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
  change √(n : ℝ) * r i = 1
  rw [hr_eq i, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne']

/-- **Remark 2.2 (unconditional explicit Gauss-sum witness for the DFT matrix)**: for every
$n \ge 1$, the unimodular vector $x_k = \exp\bigl(\pi i \frac{k(k+n)}{n}\bigr)$ satisfies
$\bigl\|\frac{1}{\sqrt{n}} F_n x\bigr\|_j = 1$ for every $j \in \mathrm{Fin}\,n$, where $F_n$ is
`Matrix.dftHadamardMatrix n`. -/
theorem exists_unimodular_dft_mulVec_unimodular {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧
      ∀ i, ‖((√(n : ℝ) : ℂ)⁻¹) * ∑ j, Matrix.dftHadamardMatrix n i j * x j‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℤ → ℂ := fun m ↦
    Complex.exp (Complex.I * Real.pi * ((m : ℂ) * ((m : ℂ) + (n : ℂ))) / (n : ℂ))
  have hf_norm (m : ℤ) : ‖f m‖ = 1 := by
    have harg : Complex.I * Real.pi * ((m : ℂ) * ((m : ℂ) + (n : ℂ))) / (n : ℂ) =
        ((Real.pi * ((m : ℝ) * ((m : ℝ) + (n : ℝ))) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show f m = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have hf_shift_n (m : ℤ) : f (m + n) = f m := by
    have hdiff :
        Complex.I * Real.pi * (((m + n : ℤ) : ℂ) * (((m + n : ℤ) : ℂ) + (n : ℂ))) / (n : ℂ) =
          ((m + n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            Complex.I * Real.pi * ((m : ℂ) * ((m : ℂ) + (n : ℂ))) / (n : ℂ) := by
      push_cast
      field_simp [hn_ne]
      ring
    dsimp only [f]
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hf_add_dft (i k : Fin n) :
      Matrix.dftHadamardMatrix n i k * f k = star (f i) * f ((k.1 : ℤ) + (i.1 : ℤ)) := by
    have hunit : f i * star (f i) = 1 := by
      simpa [hf_norm i] using Complex.mul_conj' (f i)
    have hmul_f : f i * (Matrix.dftHadamardMatrix n i k * f k) = f ((k.1 : ℤ) + (i.1 : ℤ)) := by
      rw [Matrix.dftHadamardMatrix_apply]
      dsimp only [f]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Matrix.dftHadamardMatrix n i k * f k
        = (star (f i) * f i) * (Matrix.dftHadamardMatrix n i k * f k) := by
          rw [mul_comm (star (f i)) (f i), hunit, one_mul]
      _ = star (f i) * (f i * (Matrix.dftHadamardMatrix n i k * f k)) := by ring
      _ = star (f i) * f ((k.1 : ℤ) + (i.1 : ℤ)) := by rw [hmul_f]
  let x : Fin n → ℂ := fun k ↦ f k.1
  have hx : ∀ j, ‖x j‖ = 1 := fun j ↦ hf_norm j.1
  have hnorm_const (i : Fin n) :
      ‖∑ j : Fin n, Matrix.dftHadamardMatrix n i j * x j‖ = ‖∑ j : Fin n, x j‖ := by
    have hsum_eq : ∑ j : Fin n, Matrix.dftHadamardMatrix n i j * x j =
        star (f i) * ∑ j : Fin n, x j := by
      have h1 : ∑ j : Fin n, Matrix.dftHadamardMatrix n i j * x j =
          star (f i) * ∑ j : Fin n, f ((j.1 : ℤ) + (i.1 : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact hf_add_dft i j
      have hmod (j : Fin n) : f ((j.1 : ℤ) + (i.1 : ℤ)) = x (j + i) := by
        dsimp only [x]
        by_cases hsum_lt : j.1 + i.1 < n
        · have hval : ((j + i : Fin n) : ℕ) = j.1 + i.1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt hsum_lt]
          rw [hval]
          push_cast
          rfl
        · have hge : n ≤ j.1 + i.1 := Nat.le_of_not_lt hsum_lt
          have hval : ((j + i : Fin n) : ℕ) = j.1 + i.1 - n := by
            rw [Fin.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          have hint : ((j.1 : ℤ) + (i.1 : ℤ)) = ((j + i : Fin n).1 : ℤ) + (n : ℤ) := by
            rw [hval]
            omega
          rw [hint, hf_shift_n]
      simp_rw [hmod] at h1
      have : NeZero n := ⟨by omega⟩
      have hperm : ∑ j : Fin n, x (j + i) = ∑ j : Fin n, x j :=
        Fintype.sum_equiv (Equiv.addRight i) (fun j ↦ x (j + i)) x fun _ ↦ rfl
      rw [h1, hperm]
    rw [hsum_eq, norm_mul, norm_star, hf_norm i, one_mul]
  have hparseval := sum_norm_sq_hadamard_mulVec (Matrix.isHadamard_dftHadamardMatrix n hn) x
  have hsum_sq_rhs : (n : ℝ) * ∑ j : Fin n, ‖x j‖ ^ 2 = (n : ℝ) ^ 2 := by
    have hx_sq (j : Fin n) : ‖x j‖ ^ 2 = 1 := by rw [hx j, one_pow]
    simp [hx_sq, sq]
  have hsum_sq_lhs :
      ∑ i : Fin n, ‖∑ j : Fin n, Matrix.dftHadamardMatrix n i j * x j‖ ^ 2 =
        (n : ℝ) * ‖∑ j : Fin n, x j‖ ^ 2 := by
    simp_rw [hnorm_const]
    simp
  rw [hsum_sq_lhs, hsum_sq_rhs, sq (n : ℝ)] at hparseval
  have hnorm_sq : ‖∑ j : Fin n, x j‖ ^ 2 = (n : ℝ) := mul_left_cancel₀ hn_pos.ne' hparseval
  have hnorm_sum : ‖∑ j : Fin n, x j‖ = √(n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  refine ⟨x, hx, fun i ↦ ?_⟩
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    hnorm_const i, hnorm_sum, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne']

/-- **Remark 2.2 (1-based DFT witness)**: for every $n \ge 1$, the 1-based DFT matrix
`Matrix.dftMatrixOneBased n` admits a unimodular vector $x \in \mathbb{C}^n$ such that
$\frac{1}{\sqrt{n}} F_n x$ is also unimodular. -/
theorem exists_unimodular_dftOneBased_mulVec_unimodular {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧
      ∀ i, ‖((√(n : ℝ) : ℂ)⁻¹) * ∑ j, Matrix.dftMatrixOneBased n i j * x j‖ = 1 := by
  obtain ⟨x, hx, hfx⟩ := exists_unimodular_dft_mulVec_unimodular hn
  let x' : Fin n → ℂ := fun j ↦ x (finRotate n j)
  refine ⟨x', fun j ↦ hx (finRotate n j), fun i ↦ ?_⟩
  have hsum :
      ∑ j : Fin n, Matrix.dftMatrixOneBased n i j * x' j =
        ∑ k : Fin n, Matrix.dftHadamardMatrix n (finRotate n i) k * x k := by
    have hentry (j : Fin n) :
        Matrix.dftMatrixOneBased n i j =
          Matrix.dftHadamardMatrix n (finRotate n i) (finRotate n j) := by
      rw [Matrix.dftMatrixOneBased_apply, Matrix.dftHadamardMatrix_apply]
      obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hrot (z : Fin n) : ((finRotate n z).1 : ℤ) ≡ ((z.1 + 1 : ℕ) : ℤ) [ZMOD n] := by
        subst hm₀
        rw [coe_finRotate]
        split_ifs with hz
        · subst hz
          rw [Fin.val_last]
          change (0 : ℤ) ≡ ((m₀ + 1 : ℕ) : ℤ) [ZMOD (m₀ + 1 : ℕ)]
          exact (Int.modEq_zero_iff_dvd.2 ⟨1, by ring⟩).symm
        · rfl
      have hmul := (hrot i).mul (hrot j)
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmul
      have hmC : (((i.1 + 1 : ℕ) : ℂ) * ((j.1 + 1 : ℕ) : ℂ)) -
          ((finRotate n i).1 : ℂ) * ((finRotate n j).1 : ℂ) = (n : ℂ) * (m : ℂ) := by
        exact_mod_cast hm
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub :
          2 * Real.pi * Complex.I * (((i.1 + 1 : ℕ) : ℂ) * ((j.1 + 1 : ℕ) : ℂ)) / (n : ℂ) -
            2 * Real.pi * Complex.I *
              (((finRotate n i).1 : ℂ) * ((finRotate n j).1 : ℂ)) / (n : ℂ) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [div_sub_div_same, ← mul_sub, hmC]
        field_simp [hne]
      rw [sub_eq_iff_eq_add'.1 hsub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [hentry]
    exact Fintype.sum_equiv (finRotate n)
      (fun j ↦ Matrix.dftHadamardMatrix n (finRotate n i) (finRotate n j) * x (finRotate n j))
      (fun k ↦ Matrix.dftHadamardMatrix n (finRotate n i) k * x k)
      fun _ ↦ rfl
  rw [hsum]
  exact hfx (finRotate n i)

end SectionTwo

end Papers.arxiv_2602_12868
