module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Harold Nieuwboer, Akshay
   Ramachandran, Michael Walter, "Robustness of Hidden-Variable Theories and Matrix Scaling",
   arXiv:2609.14519 (v1), https://arxiv.org/abs/2609.14519v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14519.TransportationRounding
public import Papers.arxiv_2609_14519.Limitations
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative and Polynomial Robustness of Hidden-Variable Theories

This module establishes the quantitative and polynomial robustness results of Section 4 and
Section 1 of Malavolta, Nieuwboer, Ramachandran, and Walter, *Robustness of Hidden-Variable
Theories and Matrix Scaling* (`arXiv:2609.14519v1`):

1. **Quantitative and polynomial robustness of the capped Schrödinger theory
   (`cappedSchrodingerJoint_quantitative_robust`, `isRobust_cappedSchrodingerTheory`,
   `cappedSchrodingerTheory_satisfies_axioms`)**: Combining Pinsker-type strong convexity of
   relative entropy on $\mathcal{C}(\rho, U)$ with cycle-canceling transportation rounding and
   relative-entropy stability from `TransportationRounding` to establish
   $$\|P_{\mathrm{CST}}(\rho, U) - P_{\mathrm{CST}}(\tilde\rho, \tilde U)\|_{\max}
     \le \frac{1}{2}\|P_{\mathrm{CST}}(\rho, U) - P_{\mathrm{CST}}(\tilde\rho, \tilde U)\|_1
     \le 5 N \delta^{1/8},$$
   concluding that $S_{\mathrm{CST}}$ satisfies Symmetry, Indifference, Robustness, and
   Distributional Product Commutativity, while failing Decomposition Invariance, Product
   Commutativity, Distributional Commutativity, and Commutativity.
2. **Robustness and axiom summary for the product theory (`isRobust_productTheory`,
   `productTheory_satisfies_axioms`)**: Proving polynomial robustness of `productTheory` and
   recording its five-axiom profile from the comparison table.

## Main declarations

- `Papers.arxiv_2609_14519.cappedSchrodingerJoint_quantitative_robust`
- `Papers.arxiv_2609_14519.isRobust_cappedSchrodingerTheory`
- `Papers.arxiv_2609_14519.cappedSchrodingerTheory_satisfies_axioms`
- `Papers.arxiv_2609_14519.not_isDecompositionInvariant_cappedSchrodingerTheory`
- `Papers.arxiv_2609_14519.not_isProductCommutative_cappedSchrodingerTheory`
- `Papers.arxiv_2609_14519.not_isDistributionalCommutative_cappedSchrodingerTheory`
- `Papers.arxiv_2609_14519.not_isCommutative_cappedSchrodingerTheory`
- `Papers.arxiv_2609_14519.isRobust_productTheory`
- `Papers.arxiv_2609_14519.productTheory_satisfies_axioms`

## Source correspondence

- `draft.tex` (`arXiv:2609.14519v1`):
  - `\label{thm:cst quantitative robustness}`: `cappedSchrodingerJoint_quantitative_robust`
  - `\label{thm:yay}`: `isRobust_cappedSchrodingerTheory`,
    `cappedSchrodingerTheory_satisfies_axioms`
  - `\label{sec:hiddenv}`, `\label{tab:comparison}`: `isRobust_productTheory`,
    `productTheory_satisfies_axioms`,
    `not_isDecompositionInvariant_cappedSchrodingerTheory`,
    `not_isProductCommutative_cappedSchrodingerTheory`,
    `not_isDistributionalCommutative_cappedSchrodingerTheory`,
    `not_isCommutative_cappedSchrodingerTheory`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14519

open Finset Matrix
open scoped BigOperators ComplexOrder

/-! ### Perturbation bounds for Born marginals and capacity matrices -/

section PerturbationBounds

private lemma maxNorm_sub_le_half_l1Norm_of_sum_eq {N : ℕ} [NeZero N]
    {P P' : Matrix (Fin N) (Fin N) ℝ}
    (hsum : ∑ j : Fin N, ∑ i : Fin N, P j i = ∑ j : Fin N, ∑ i : Fin N, P' j i) :
    maxNorm (P - P') ≤ (1 / 2 : ℝ) * l1Norm (P - P') := by
  classical
  refine maxNorm_le fun j₀ i₀ ↦ ?_
  rw [Real.norm_eq_abs, Matrix.sub_apply]
  let D : Fin N × Fin N → ℝ := fun k ↦ P k.1 k.2 - P' k.1 k.2
  have hD0 : ∑ k : Fin N × Fin N, D k = 0 := by
    rw [Fintype.sum_prod_type]; simp only [D, Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit : ∑ k : Fin N × Fin N, |D k| =
      |D (j₀, i₀)| + ∑ k ∈ Finset.univ.erase (j₀, i₀), |D k| :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ |D k|) (Finset.mem_univ (j₀, i₀))).symm
  have hrest : |D (j₀, i₀)| ≤ ∑ k ∈ Finset.univ.erase (j₀, i₀), |D k| := by
    have heq : D (j₀, i₀) = -∑ k ∈ Finset.univ.erase (j₀, i₀), D k := by
      have hadd := Finset.add_sum_erase Finset.univ D (Finset.mem_univ (j₀, i₀)); linarith
    rw [heq, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
  have hl1 : l1Norm (P - P') = ∑ k : Fin N × Fin N, |D k| := by rw [Fintype.sum_prod_type]; rfl
  dsimp [D] at hsplit hrest; linarith

private lemma bornMarginal_le_one {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (i : Fin N) : bornMarginal ρ i ≤ 1 := by
  rw [← sum_bornMarginal hρ]
  exact Finset.single_le_sum (fun k _ ↦ bornMarginal_nonneg hρ.posSemidef k) (Finset.mem_univ i)

private lemma re_mul_conjTranspose_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (j k : Fin N) :
    (A j k * Aᴴ k j).re = ‖A j k‖ ^ 2 := by
  have h := congrArg Complex.re (Complex.mul_conj (A j k))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h; exact h

private lemma unitary_row_sq_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j : Fin N) :
    ∑ k : Fin N, ‖U j k‖ ^ 2 = 1 := by
  have hre := congrArg Complex.re
    (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) j) j)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
    Complex.re_sum, Complex.one_re] at hre
  exact (Finset.sum_congr rfl fun k _ ↦ (re_mul_conjTranspose_self U j k).symm).trans hre

private lemma norm_unitary_entry_le_one {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j i : Fin N) : ‖U j i‖ ≤ 1 := by
  have hsq : ‖U j i‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k : Fin N ↦ ‖U j k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq (unitary_row_sq_sum hU j)
  nlinarith [norm_nonneg (U j i)]

private lemma posSemidef_factor {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.PosSemidef) :
    ∃ R : Matrix (Fin N) (Fin N) ℂ, ρ = R * Rᴴ := by
  let U : Matrix (Fin N) (Fin N) ℂ := hρ.1.eigenvectorUnitary
  refine ⟨U * Matrix.diagonal fun i ↦ (Real.sqrt (hρ.1.eigenvalues i) : ℂ), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  have hspec : ρ = U * Matrix.diagonal (Complex.ofReal ∘ hρ.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.1.spectral_theorem
  refine hspec.trans ?_; congr 2; ext i j
  simp [Matrix.diagonal_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]

private lemma norm_density_mul_unitary_entry_le_one {N : ℕ}
    {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j i : Fin N) :
    ‖(U * ρ) j i‖ ≤ 1 := by
  obtain ⟨R, rfl⟩ := posSemidef_factor hρ.posSemidef
  have hUρ := isDensityMatrix_conj_unitary hρ hU
  have hcs : ‖(U * (R * Rᴴ)) j i‖ ^ 2 ≤
      bornMarginal (U * (R * Rᴴ) * Uᴴ) j * bornMarginal (R * Rᴴ) i := by
    rw [show (U * (R * Rᴴ)) j i = ∑ k : Fin N, (U * R) j k * star (R i k) by
        rw [← Matrix.mul_assoc, Matrix.mul_apply]; rfl,
      show bornMarginal (U * (R * Rᴴ) * Uᴴ) j = ∑ k : Fin N, ‖(U * R) j k‖ ^ 2 by
        rw [show U * (R * Rᴴ) * Uᴴ = (U * R) * (U * R)ᴴ by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
          bornMarginal_apply, Matrix.mul_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ re_mul_conjTranspose_self (U * R) j k,
      show bornMarginal (R * Rᴴ) i = ∑ k : Fin N, ‖star (R i k)‖ ^ 2 by
        rw [bornMarginal_apply, Matrix.mul_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_star]; exact re_mul_conjTranspose_self R i k]
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).2
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _))).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k ↦ ‖(U * R) j k‖) (fun k ↦ ‖star (R i k)‖))
  have hq1 := bornMarginal_le_one hUρ j; have hp1 := bornMarginal_le_one hρ i
  have hp0 := bornMarginal_nonneg hρ.posSemidef i
  nlinarith [norm_nonneg ((U * (R * Rᴴ)) j i)]

private lemma abs_bornMarginal_conj_sub_le {N : ℕ} [NeZero N]
    {ρ ρ' U U' : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {δ : ℝ} (hρ_dist : maxNorm (ρ - ρ') ≤ δ) (hU_dist : maxNorm (U - U') ≤ δ)
    (j : Fin N) :
    |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j| ≤ 3 * (N : ℝ) * δ := by
  have hsplit : U * ρ * Uᴴ - U' * ρ' * U'ᴴ =
      (U - U') * (ρ * Uᴴ) + U' * (ρ - ρ') * Uᴴ + (U' * ρ') * (Uᴴ - U'ᴴ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hre_le : |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j| ≤
      ‖(U * ρ * Uᴴ - U' * ρ' * U'ᴴ) j j‖ := by
    rw [bornMarginal_apply, bornMarginal_apply, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have ht1 : ‖((U - U') * (ρ * Uᴴ)) j j‖ ≤ (N : ℝ) * δ := by
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin N, ‖(U - U') j k * (ρ * Uᴴ) k j‖
        ≤ ∑ _k : Fin N, δ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]
          have h1 : ‖(U - U') j k‖ ≤ δ := (norm_entry_le_maxNorm (U - U') j k).trans hU_dist
          have h2 : ‖(ρ * Uᴴ) k j‖ ≤ 1 := by
            have hmat : (U * ρ)ᴴ = ρ * Uᴴ := by
              rw [Matrix.conjTranspose_mul, hρ.posSemidef.1.eq]
            have hentry : (ρ * Uᴴ) k j = star ((U * ρ) j k) := by rw [← hmat]; rfl
            rw [hentry, norm_star]; exact norm_density_mul_unitary_entry_le_one hρ hU j k
          nlinarith [norm_nonneg ((U - U') j k), norm_nonneg ((ρ * Uᴴ) k j)]
      _ = (N : ℝ) * δ := by simp
  have ht2 : ‖(U' * (ρ - ρ') * Uᴴ) j j‖ ≤ (N : ℝ) * δ := by
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
    have hrow : ∑ k : Fin N, ‖(U' * (ρ - ρ')) j k * Uᴴ k j‖ ≤
        δ * ∑ k : Fin N, ∑ l : Fin N, ‖U' j l‖ * ‖U j k‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, norm_star, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [norm_mul]
      have hΔ : ‖(ρ - ρ') l k‖ ≤ δ := (norm_entry_le_maxNorm (ρ - ρ') l k).trans hρ_dist
      calc ‖U' j l‖ * ‖(ρ - ρ') l k‖ * ‖U j k‖
          ≤ ‖U' j l‖ * δ * ‖U j k‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΔ (norm_nonneg _)) (norm_nonneg _)
        _ = δ * (‖U' j l‖ * ‖U j k‖) := by ring
    have h1d (V : Matrix (Fin N) (Fin N) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ) :
        (∑ l : Fin N, ‖V j l‖) ^ 2 ≤ (N : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun l ↦ ‖V j l‖) (fun _ ↦ (1 : ℝ))
      simpa [unitary_row_sq_sum hV j] using hcs
    have hsum_le : ∑ k : Fin N, ∑ l : Fin N, ‖U' j l‖ * ‖U j k‖ ≤ (N : ℝ) := by
      rw [Finset.sum_comm, ← Finset.sum_mul_sum]
      have hsq : ((∑ l : Fin N, ‖U' j l‖) * (∑ k : Fin N, ‖U j k‖)) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [mul_pow, sq (N : ℝ)]
        exact mul_le_mul (h1d U' hU') (h1d U hU) (sq_nonneg _) (Nat.cast_nonneg N)
      have hnonneg : 0 ≤ (∑ l : Fin N, ‖U' j l‖) * (∑ k : Fin N, ‖U j k‖) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      exact (sq_le_sq₀ hnonneg (Nat.cast_nonneg N)).mp hsq
    have hδ0 : 0 ≤ δ := (maxNorm_nonneg (ρ - ρ')).trans hρ_dist
    exact hrow.trans ((mul_le_mul_of_nonneg_left hsum_le hδ0).trans_eq (mul_comm _ _))
  have ht3 : ‖((U' * ρ') * (Uᴴ - U'ᴴ)) j j‖ ≤ (N : ℝ) * δ := by
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin N, ‖(U' * ρ') j k * (Uᴴ - U'ᴴ) k j‖
        ≤ ∑ _k : Fin N, δ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]
          have h1 : ‖(U' * ρ') j k‖ ≤ 1 := norm_density_mul_unitary_entry_le_one hρ' hU' j k
          have h2 : ‖(Uᴴ - U'ᴴ) k j‖ ≤ δ := by
            rw [← Matrix.conjTranspose_sub, Matrix.conjTranspose_apply, norm_star]
            exact (norm_entry_le_maxNorm (U - U') j k).trans hU_dist
          nlinarith [norm_nonneg ((U' * ρ') j k), norm_nonneg ((Uᴴ - U'ᴴ) k j)]
      _ = (N : ℝ) * δ := by simp
  have hnorm_tri : ‖(U * ρ * Uᴴ - U' * ρ' * U'ᴴ) j j‖ ≤ 3 * (N : ℝ) * δ := by
    rw [hsplit]
    have h1 := norm_add_le (((U - U') * (ρ * Uᴴ) + U' * (ρ - ρ') * Uᴴ) j j)
      (((U' * ρ') * (Uᴴ - U'ᴴ)) j j)
    have h2 := norm_add_le (((U - U') * (ρ * Uᴴ)) j j) ((U' * (ρ - ρ') * Uᴴ) j j)
    simp only [Matrix.add_apply] at h1 ⊢; linarith
  exact hre_le.trans hnorm_tri

private lemma abs_sqrt_sub_sqrt_le_sqrt_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm (Real.sqrt a), abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
  have hprod : b ≤ Real.sqrt a * Real.sqrt b := by
    have : b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
    nlinarith [Real.sqrt_le_sqrt hab, Real.sqrt_nonneg b]
  have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a - b := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact (Real.sqrt_sq (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))).symm.trans_le
    (Real.sqrt_le_sqrt hsq)

private lemma l1Norm_capacityMatrix_sub_le {N : ℕ} [NeZero N]
    {ρ ρ' U U' : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hNδ1 : (N : ℝ) * δ ≤ 1)
    (hρ_dist : maxNorm (ρ - ρ') ≤ δ) (hU_dist : maxNorm (U - U') ≤ δ) :
    l1Norm (capacityMatrix ρ U - capacityMatrix ρ' U') ≤
      6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hUρ := isDensityMatrix_conj_unitary hρ hU
  have hU'ρ' := isDensityMatrix_conj_unitary hρ' hU'
  have hp_entry : ∀ i : Fin N, |bornMarginal ρ i - bornMarginal ρ' i| ≤ δ := by
    intro i; rw [bornMarginal_apply, bornMarginal_apply, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((norm_entry_le_maxNorm (ρ - ρ') i i).trans hρ_dist)
  have hq_entry : ∀ j : Fin N,
      |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j| ≤ 3 * (N : ℝ) * δ :=
    abs_bornMarginal_conj_sub_le hρ hρ' hU hU' hρ_dist hU_dist
  have hC_entry : ∀ j i : Fin N,
      |capacityMatrix ρ U j i - capacityMatrix ρ' U' j i| ≤ 6 * Real.sqrt ((N : ℝ) * δ) := by
    intro j i
    let p := bornMarginal ρ; let p' := bornMarginal ρ'
    let q := bornMarginal (U * ρ * Uᴴ); let q' := bornMarginal (U' * ρ' * U'ᴴ)
    have hsplit : capacityMatrix ρ U j i - capacityMatrix ρ' U' j i =
        2 * ((‖U j i‖ - ‖U' j i‖) * Real.sqrt (q j * p i) +
          ‖U' j i‖ * (Real.sqrt (q j * p i) - Real.sqrt (q' j * p' i))) := by
      simp only [capacityMatrix_apply]; ring
    have hU_diff : |‖U j i‖ - ‖U' j i‖| ≤ δ :=
      (abs_norm_sub_norm_le _ _).trans ((norm_entry_le_maxNorm (U - U') j i).trans hU_dist)
    have hqp_sqrt_le : Real.sqrt (q j * p i) ≤ 1 := by
      have hq1 := bornMarginal_le_one hUρ j; have hp1 := bornMarginal_le_one hρ i
      have hp0 := bornMarginal_nonneg hρ.posSemidef i
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
    have hqp_diff : |q j * p i - q' j * p' i| ≤ 4 * (N : ℝ) * δ := by
      rw [show q j * p i - q' j * p' i = (q j - q' j) * p i + q' j * (p i - p' i) by ring]
      have h1 : |(q j - q' j) * p i| ≤ 3 * (N : ℝ) * δ := by
        have hp0 : 0 ≤ p i := bornMarginal_nonneg hρ.posSemidef i
        rw [abs_mul, abs_of_nonneg hp0]
        exact (mul_le_mul_of_nonneg_right (hq_entry j) hp0).trans
          (mul_le_of_le_one_right (by positivity) (bornMarginal_le_one hρ i))
      have h2 : |q' j * (p i - p' i)| ≤ (N : ℝ) * δ := by
        have hq0 : 0 ≤ q' j := bornMarginal_nonneg hU'ρ'.posSemidef j
        rw [abs_mul, abs_of_nonneg hq0]
        exact (mul_le_mul_of_nonneg_left (hp_entry i) hq0).trans
          (mul_le_mul_of_nonneg_right ((bornMarginal_le_one hU'ρ' j).trans hN1) (by positivity))
      exact (abs_add_le _ _).trans (by linarith)
    have hsqrt_diff : |Real.sqrt (q j * p i) - Real.sqrt (q' j * p' i)| ≤
        2 * Real.sqrt ((N : ℝ) * δ) := by
      calc |Real.sqrt (q j * p i) - Real.sqrt (q' j * p' i)|
          ≤ Real.sqrt |q j * p i - q' j * p' i| :=
            abs_sqrt_sub_sqrt_le_sqrt_abs
              (mul_nonneg (bornMarginal_nonneg hUρ.posSemidef j)
                (bornMarginal_nonneg hρ.posSemidef i))
              (mul_nonneg (bornMarginal_nonneg hU'ρ'.posSemidef j)
                (bornMarginal_nonneg hρ'.posSemidef i))
        _ ≤ Real.sqrt (4 * ((N : ℝ) * δ)) := by rw [← mul_assoc]; exact Real.sqrt_le_sqrt hqp_diff
        _ = 2 * Real.sqrt ((N : ℝ) * δ) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hδ_le_sqrt : δ ≤ Real.sqrt ((N : ℝ) * δ) := by
      have hsq : δ ^ 2 ≤ (N : ℝ) * δ := by nlinarith
      exact (Real.sqrt_sq hδ_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hterm1 : |(‖U j i‖ - ‖U' j i‖) * Real.sqrt (q j * p i)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; nlinarith [Real.sqrt_nonneg (q j * p i)]
    have hterm2 : |‖U' j i‖ * (Real.sqrt (q j * p i) - Real.sqrt (q' j * p' i))| ≤
        2 * Real.sqrt ((N : ℝ) * δ) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      nlinarith [norm_unitary_entry_le_one hU' j i, norm_nonneg (U' j i),
        abs_nonneg (Real.sqrt (q j * p i) - Real.sqrt (q' j * p' i))]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)).trans (by linarith)
  calc l1Norm (capacityMatrix ρ U - capacityMatrix ρ' U')
      ≤ ∑ _j : Fin N, ∑ _i : Fin N, 6 * Real.sqrt ((N : ℝ) * δ) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hC_entry j i
    _ = 6 * ((N : ℝ) ^ 2 * Real.sqrt (N : ℝ)) * Real.sqrt δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul hN_pos.le]; ring
    _ = 6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ := by
        have hpow : (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) = (N : ℝ) ^ ((5 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; norm_num
        rw [hpow]

end PerturbationBounds

/-! ### Quantitative and polynomial robustness of the capped Schrödinger theory -/

section CappedRobustness

private lemma exists_rounded_cstPolytope {N : ℕ}
    {ρ ρ' U U' : Matrix (Fin N) (Fin N) ℂ}
    (hρ' : ρ'.IsDensityMatrix) (hU' : U' ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ cstPolytope ρ U)
    {errMarg errCap : ℝ}
    (hp_err : ∑ i : Fin N, |bornMarginal ρ i - bornMarginal ρ' i| ≤ errMarg)
    (hq_err : ∑ j : Fin N,
      |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j| ≤ errMarg)
    (hC_err : l1Norm (capacityMatrix ρ U - capacityMatrix ρ' U') ≤ errCap) :
    ∃ Q' ∈ cstPolytope ρ' U',
      l1Norm (Q' - P) ≤ (N : ℝ) * (2 * errMarg + 2 * errCap) + errCap := by
  obtain ⟨hP0, hPmarg, hPcap⟩ := mem_cstPolytope.mp hP
  obtain ⟨hProw, hPcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hPmarg
  let C := capacityMatrix ρ U; let C' := capacityMatrix ρ' U'
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j i ↦ min (P j i) (C' j i)
  have hMP_entry : ∀ j i : Fin N, |M j i - P j i| ≤ |C j i - C' j i| := by
    intro j i; dsimp [M]
    rcases le_total (P j i) (C' j i) with hle | hge
    · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
      exact (sub_le_sub_right (hPcap j i) _).trans (le_abs_self _)
  have hMP_l1 : l1Norm (M - P) ≤ errCap :=
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hMP_entry j i).trans hC_err
  obtain ⟨Q', hQ', hQ'M⟩ := exists_mem_cappedTransportPolytope_l1Norm_le
    (nonempty_cstPolytope hρ' hU')
    (fun j i ↦ le_min (hP0 j i) (capacityMatrix_nonneg ρ' U' j i))
    (fun _ _ ↦ min_le_right _ _)
  refine ⟨Q', hQ', ?_⟩
  have hcol_M : ∑ i : Fin N, |∑ j : Fin N, M j i - bornMarginal ρ' i| ≤ errCap + errMarg := by
    calc ∑ i : Fin N, |∑ j : Fin N, M j i - bornMarginal ρ' i|
        ≤ ∑ i : Fin N,
            ((∑ j : Fin N, |M j i - P j i|) + |bornMarginal ρ i - bornMarginal ρ' i|) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [show ∑ j : Fin N, M j i - bornMarginal ρ' i =
                (∑ j : Fin N, (M j i - P j i)) + (bornMarginal ρ i - bornMarginal ρ' i) by
              rw [Finset.sum_sub_distrib, hPcol i]; ring]
            exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
      _ = l1Norm (M - P) + ∑ i : Fin N, |bornMarginal ρ i - bornMarginal ρ' i| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]; rfl
      _ ≤ errCap + errMarg := add_le_add hMP_l1 hp_err
  have hrow_M : ∑ j : Fin N, |∑ i : Fin N, M j i - bornMarginal (U' * ρ' * U'ᴴ) j| ≤
      errCap + errMarg := by
    calc ∑ j : Fin N, |∑ i : Fin N, M j i - bornMarginal (U' * ρ' * U'ᴴ) j|
        ≤ ∑ j : Fin N, ((∑ i : Fin N, |M j i - P j i|) +
            |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j|) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [show ∑ i : Fin N, M j i - bornMarginal (U' * ρ' * U'ᴴ) j =
                (∑ i : Fin N, (M j i - P j i)) +
                  (bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j) by
              rw [Finset.sum_sub_distrib, hProw j]; ring]
            exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
      _ = l1Norm (M - P) +
            ∑ j : Fin N, |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j| :=
          Finset.sum_add_distrib
      _ ≤ errCap + errMarg := add_le_add hMP_l1 hq_err
  calc l1Norm (Q' - P) ≤ l1Norm (Q' - M) + l1Norm (M - P) := l1Norm_triangle Q' M P
    _ ≤ (N : ℝ) * ((errCap + errMarg) + (errCap + errMarg)) + errCap :=
        add_le_add (hQ'M.trans (mul_le_mul_of_nonneg_left
          (add_le_add hcol_M hrow_M) (Nat.cast_nonneg N))) hMP_l1
    _ = (N : ℝ) * (2 * errMarg + 2 * errCap) + errCap := by ring

private lemma relEntropy_sub_le_of_approx {N : ℕ} [NeZero N]
    {ρ ρ' U U' : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {P P' Q Q' : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ cstPolytope ρ U) (hP' : P' ∈ cstPolytope ρ' U')
    (hQ : Q ∈ cstPolytope ρ U) (hQ' : Q' ∈ cstPolytope ρ' U')
    (hP'_min : IsMinOn (Matrix.relEntropy · (capacityMatrix ρ' U')) (cstPolytope ρ' U') P')
    {δ : ℝ} (hδ_pos : 0 < δ) (hNu_lt : (N : ℝ) * δ ^ ((1 : ℝ) / 8) < 1 / 5)
    (hC_l1 : l1Norm (capacityMatrix ρ U - capacityMatrix ρ' U') ≤
      6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ)
    (hQP' : l1Norm (Q - P') ≤ 20 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ)
    (hQ'P : l1Norm (Q' - P) ≤ 20 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ) :
    Matrix.relEntropy Q (capacityMatrix ρ U) - Matrix.relEntropy P (capacityMatrix ρ U) ≤
      10 * (N : ℝ) ^ 2 * δ ^ ((1 : ℝ) / 4) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let u : ℝ := δ ^ ((1 : ℝ) / 8)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hδ_pos _
  have hδ_eq : δ = u ^ 8 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; norm_num
  have hsqrtδ_eq : Real.sqrt δ = u ^ 4 := by
    rw [hδ_eq, show u ^ 8 = (u ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hu_pos.le 4)]
  have hfourthδ_eq : δ ^ ((1 : ℝ) / 4) = u ^ 2 := by
    rw [hδ_eq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
  have hsqrt_round : ∀ {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ},
      l1Norm (M₁ - M₂) ≤ 20 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ →
      Real.sqrt (l1Norm (M₁ - M₂)) ≤ Real.sqrt 20 * (N : ℝ) ^ ((7 : ℝ) / 4) * u ^ 2 := by
    intro M₁ M₂ hM
    calc Real.sqrt (l1Norm (M₁ - M₂))
        ≤ Real.sqrt (20 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ) := Real.sqrt_le_sqrt hM
      _ = Real.sqrt 20 * Real.sqrt ((N : ℝ) ^ ((7 : ℝ) / 2)) * Real.sqrt (Real.sqrt δ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt 20 * (N : ℝ) ^ ((7 : ℝ) / 4) * u ^ 2 := by
          congr 1
          · congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
          · rw [hsqrtδ_eq, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg u)]
  have hN_pow2 : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((7 : ℝ) / 4) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add hN_pos, show (1 : ℝ) / 4 + (7 : ℝ) / 4 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have h2κ_le : 2 * (6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ) ≤
      (12 / 25 : ℝ) * ((N : ℝ) ^ 2 * δ ^ ((1 : ℝ) / 4)) := by
    have hN12 : (N : ℝ) ^ ((5 : ℝ) / 2) = (N : ℝ) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; norm_num
    have hN12_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (N : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [hN12, hsqrtδ_eq, hfourthδ_eq]
    have hNu2 : ((N : ℝ) * u) ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ (by positivity) hNu_lt.le 2
    have hsmall : (N : ℝ) ^ ((1 : ℝ) / 2) * u ^ 2 ≤ (1 / 5) ^ 2 :=
      (mul_le_mul_of_nonneg_right hN12_le (sq_nonneg u)).trans
        (by linarith [show (N : ℝ) ^ 2 * u ^ 2 = ((N : ℝ) * u) ^ 2 by ring])
    rw [show 2 * (6 * ((N : ℝ) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * u ^ 4) =
        12 * ((N : ℝ) ^ 2 * u ^ 2) * ((N : ℝ) ^ ((1 : ℝ) / 2) * u ^ 2) by ring]
    nlinarith [sq_nonneg (N : ℝ), sq_nonneg u]
  have hconst : 2 * ((2 * Real.sqrt 2 / Real.exp 1) * Real.sqrt 20) + 12 / 25 ≤ 10 := by
    have hsqrt_prod : Real.sqrt 2 * Real.sqrt 20 = 2 * Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 20 = 2 ^ 2 * 10 by norm_num,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
    have hsqrt10 : Real.sqrt 10 ≤ 317 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 317 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hexp : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hdiv : 8 * Real.sqrt 10 / Real.exp 1 ≤ 8 * (317 / 100) / (27 / 10) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hexp.le
    have hrew : 2 * ((2 * Real.sqrt 2 / Real.exp 1) * Real.sqrt 20) + 12 / 25 =
        8 * Real.sqrt 10 / Real.exp 1 + 12 / 25 := by
      calc 2 * ((2 * Real.sqrt 2 / Real.exp 1) * Real.sqrt 20) + 12 / 25
          = 4 * (Real.sqrt 2 * Real.sqrt 20) / Real.exp 1 + 12 / 25 := by ring
        _ = 8 * Real.sqrt 10 / Real.exp 1 + 12 / 25 := by rw [hsqrt_prod]; ring
    linarith
  have hlead : 2 * ((2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        (Real.sqrt 20 * (N : ℝ) ^ ((7 : ℝ) / 4) * u ^ 2)) =
      2 * ((2 * Real.sqrt 2 / Real.exp 1) * Real.sqrt 20) *
        ((N : ℝ) ^ 2 * δ ^ ((1 : ℝ) / 4)) := by
    rw [hfourthδ_eq]
    calc 2 * ((2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (Real.sqrt 20 * (N : ℝ) ^ ((7 : ℝ) / 4) * u ^ 2))
        = 2 * ((2 * Real.sqrt 2 / Real.exp 1) * Real.sqrt 20) *
            ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((7 : ℝ) / 4)) * u ^ 2 := by ring
      _ = 2 * ((2 * Real.sqrt 2 / Real.exp 1) * Real.sqrt 20) * ((N : ℝ) ^ 2 * u ^ 2) := by
          rw [hN_pow2]; ring
  have h1_le : Matrix.relEntropy Q (capacityMatrix ρ U) -
      Matrix.relEntropy P' (capacityMatrix ρ' U') ≤
      (2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        (Real.sqrt 20 * (N : ℝ) ^ ((7 : ℝ) / 4) * u ^ 2) +
      6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ := by
    have h := (le_abs_self _).trans (abs_relEntropy_sub_relEntropy_le hρ hU hQ hP')
    have hm := mul_le_mul_of_nonneg_left (hsqrt_round hQP')
      (by positivity : 0 ≤ (2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  have h3_le : Matrix.relEntropy Q' (capacityMatrix ρ' U') -
      Matrix.relEntropy P (capacityMatrix ρ U) ≤
      (2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        (Real.sqrt 20 * (N : ℝ) ^ ((7 : ℝ) / 4) * u ^ 2) +
      6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ := by
    have h := (le_abs_self _).trans (abs_relEntropy_sub_relEntropy_le hρ' hU' hQ' hP)
    rw [l1Norm_sub_comm (capacityMatrix ρ' U')] at h
    have hm := mul_le_mul_of_nonneg_left (hsqrt_round hQ'P)
      (by positivity : 0 ≤ (2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  have hmid : Matrix.relEntropy P' (capacityMatrix ρ' U') -
      Matrix.relEntropy Q' (capacityMatrix ρ' U') ≤ 0 := by
    linarith [isMinOn_iff.mp hP'_min Q' hQ']
  have hsum_le : Matrix.relEntropy Q (capacityMatrix ρ U) -
      Matrix.relEntropy P (capacityMatrix ρ U) ≤
      2 * ((2 * Real.sqrt 2 / Real.exp 1) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        (Real.sqrt 20 * (N : ℝ) ^ ((7 : ℝ) / 4) * u ^ 2)) +
      2 * (6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ) := by
    have hsp :
        Matrix.relEntropy Q (capacityMatrix ρ U) - Matrix.relEntropy P (capacityMatrix ρ U) =
          (Matrix.relEntropy Q (capacityMatrix ρ U) -
            Matrix.relEntropy P' (capacityMatrix ρ' U')) +
          (Matrix.relEntropy P' (capacityMatrix ρ' U') -
            Matrix.relEntropy Q' (capacityMatrix ρ' U')) +
          (Matrix.relEntropy Q' (capacityMatrix ρ' U') -
            Matrix.relEntropy P (capacityMatrix ρ U)) := by
      ring
    linarith
  rw [hlead] at hsum_le
  calc Matrix.relEntropy Q (capacityMatrix ρ U) - Matrix.relEntropy P (capacityMatrix ρ U)
      ≤ (2 * ((2 * Real.sqrt 2 / Real.exp 1) * Real.sqrt 20) + 12 / 25) *
          ((N : ℝ) ^ 2 * δ ^ ((1 : ℝ) / 4)) := by linarith
    _ ≤ 10 * ((N : ℝ) ^ 2 * δ ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 10 * (N : ℝ) ^ 2 * δ ^ ((1 : ℝ) / 4) := by ring

/-- Quantitative Hölder robustness of $P_{\mathrm{CST}}(\rho, U)$ in both $\rho$ and $U$: whenever
$\|\rho - \rho'\|_{\max} \le \delta$ and $\|U - U'\|_{\max} \le \delta$, both the max-norm and
total-variation distances between $P_{\mathrm{CST}}(\rho, U)$ and $P_{\mathrm{CST}}(\rho', U')$ are
bounded by $5 N \delta^{1/8}$. -/
theorem cappedSchrodingerJoint_quantitative_robust {N : ℕ} [NeZero N]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {ρ ρ' U U' : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hρ_dist : maxNorm (ρ - ρ') ≤ δ) (hU_dist : maxNorm (U - U') ≤ δ) :
    maxNorm (cappedSchrodingerJoint ρ U - cappedSchrodingerJoint ρ' U') ≤
      (1 / 2 : ℝ) * l1Norm (cappedSchrodingerJoint ρ U - cappedSchrodingerJoint ρ' U') ∧
    (1 / 2 : ℝ) * l1Norm (cappedSchrodingerJoint ρ U - cappedSchrodingerJoint ρ' U') ≤
      5 * (N : ℝ) * δ ^ ((1 : ℝ) / 8) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hρ_eq : ρ = ρ' := Matrix.ext fun j i ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <|
      (norm_entry_le_maxNorm (ρ - ρ') j i).trans hρ_dist
    have hU_eq : U = U' := Matrix.ext fun j i ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <|
      (norm_entry_le_maxNorm (U - U') j i).trans hU_dist
    subst hρ_eq hU_eq
    have hmax0 : maxNorm (cappedSchrodingerJoint ρ U - cappedSchrodingerJoint ρ U) = 0 :=
      le_antisymm (maxNorm_le fun _ _ ↦ by simp) (maxNorm_nonneg _)
    have hl10 : l1Norm (cappedSchrodingerJoint ρ U - cappedSchrodingerJoint ρ U) = 0 := by
      simp [l1Norm_def]
    rw [hmax0, hl10]; simp
  have hP_mem_orig := cappedSchrodingerJoint_mem_cstPolytope hρ hU
  have hP'_mem_orig := cappedSchrodingerJoint_mem_cstPolytope hρ' hU'
  have hP_min_orig := cappedSchrodingerJoint_isMinOn_capacityMatrix hρ hU
  have hP'_min_orig := cappedSchrodingerJoint_isMinOn_capacityMatrix hρ' hU'
  generalize cappedSchrodingerJoint ρ U = P at hP_mem_orig hP_min_orig ⊢
  generalize cappedSchrodingerJoint ρ' U' = P' at hP'_mem_orig hP'_min_orig ⊢
  obtain ⟨hP0, hPmarg, _⟩ := mem_cstPolytope.mp hP_mem_orig
  obtain ⟨hP'0, hP'marg, _⟩ := mem_cstPolytope.mp hP'_mem_orig
  have hP_sum : ∑ j : Fin N, ∑ i : Fin N, P j i = 1 := by
    rw [Finset.sum_comm (f := fun j i ↦ P j i)]
    simp_rw [((Matrix.hasMarginals_def _ _ _).mp hPmarg).2]; exact sum_bornMarginal hρ
  have hP'_sum : ∑ j : Fin N, ∑ i : Fin N, P' j i = 1 := by
    rw [Finset.sum_comm (f := fun j i ↦ P' j i)]
    simp_rw [((Matrix.hasMarginals_def _ _ _).mp hP'marg).2]; exact sum_bornMarginal hρ'
  refine ⟨maxNorm_sub_le_half_l1Norm_of_sum_eq (hP_sum.trans hP'_sum.symm), ?_⟩
  by_cases htriv : 1 ≤ 5 * (N : ℝ) * δ ^ ((1 : ℝ) / 8)
  · have htri := l1Norm_triangle P 0 P'
    have hl1P : l1Norm (P - 0) = 1 := by
      rw [sub_zero, l1Norm_def]; simp_rw [fun j i ↦ abs_of_nonneg (hP0 j i)]; exact hP_sum
    have hl1P' : l1Norm (0 - P') = 1 := by
      rw [zero_sub, l1Norm_def]
      simp_rw [Matrix.neg_apply, abs_neg, fun j i ↦ abs_of_nonneg (hP'0 j i)]; exact hP'_sum
    linarith
  push Not at htriv
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let u : ℝ := δ ^ ((1 : ℝ) / 8)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hδ_pos _
  have hNu_lt : (N : ℝ) * u < 1 / 5 := by linarith
  have hu_lt_one : u < 1 := by nlinarith
  have hδ_eq : δ = u ^ 8 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; norm_num
  have hsqrtδ_eq : Real.sqrt δ = u ^ 4 := by
    rw [hδ_eq, show u ^ 8 = (u ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hu_pos.le 4)]
  have hfourthδ_eq : δ ^ ((1 : ℝ) / 4) = u ^ 2 := by
    rw [hδ_eq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
  have hNδ1 : (N : ℝ) * δ ≤ 1 := by
    rw [hδ_eq, show (N : ℝ) * u ^ 8 = ((N : ℝ) * u) * u ^ 7 by ring]
    have hu7 : u ^ 7 ≤ 1 := (pow_le_pow_left₀ hu_pos.le hu_lt_one.le 7).trans_eq (one_pow 7)
    nlinarith [pow_nonneg hu_pos.le 7]
  have hp_l1 : ∑ i : Fin N, |bornMarginal ρ i - bornMarginal ρ' i| ≤ Real.sqrt δ := by
    have hu3 : u ^ 3 ≤ 1 := (pow_le_pow_left₀ hu_pos.le hu_lt_one.le 3).trans_eq (one_pow 3)
    calc ∑ i : Fin N, |bornMarginal ρ i - bornMarginal ρ' i|
        ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ ↦ by
          rw [bornMarginal_apply, bornMarginal_apply, ← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans
            ((norm_entry_le_maxNorm (ρ - ρ') i i).trans hρ_dist)
      _ = ((N : ℝ) * u) * u ^ 3 * u ^ 4 := by simp [hδ_eq]; ring
      _ ≤ (1 / 5) * 1 * u ^ 4 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hNu_lt.le hu3 (pow_nonneg hu_pos.le 3) (by norm_num))
            (pow_nonneg hu_pos.le 4)
      _ ≤ Real.sqrt δ := by rw [hsqrtδ_eq]; linarith [pow_nonneg hu_pos.le 4]
  have hq_l1 : ∑ j : Fin N,
      |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j| ≤ Real.sqrt δ := by
    have hNu2 : ((N : ℝ) * u) ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ (by positivity) hNu_lt.le 2
    have hu2 : u ^ 2 ≤ 1 := (pow_le_pow_left₀ hu_pos.le hu_lt_one.le 2).trans_eq (one_pow 2)
    calc ∑ j : Fin N, |bornMarginal (U * ρ * Uᴴ) j - bornMarginal (U' * ρ' * U'ᴴ) j|
        ≤ ∑ _j : Fin N, 3 * (N : ℝ) * δ :=
          Finset.sum_le_sum fun j _ ↦ abs_bornMarginal_conj_sub_le hρ hρ' hU hU' hρ_dist hU_dist j
      _ = 3 * ((N : ℝ) * u) ^ 2 * u ^ 2 * u ^ 4 := by simp [hδ_eq]; ring
      _ ≤ 3 * (1 / 5) ^ 2 * 1 * u ^ 4 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hu2 (sq_nonneg u) (by norm_num))
            (pow_nonneg hu_pos.le 4)
      _ ≤ Real.sqrt δ := by rw [hsqrtδ_eq]; linarith [pow_nonneg hu_pos.le 4]
  let κ : ℝ := 6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ
  have hC_l1 : l1Norm (capacityMatrix ρ U - capacityMatrix ρ' U') ≤ κ :=
    l1Norm_capacityMatrix_sub_le hρ hρ' hU hU' hδ_pos hNδ1 hρ_dist hU_dist
  have hN_pow_ge : ∀ {a b : ℝ}, a ≤ b → (N : ℝ) ^ a ≤ (N : ℝ) ^ b := fun hab ↦
    Real.rpow_le_rpow_of_exponent_le hN1 hab
  obtain ⟨Q', hQ'_mem, hQ'P⟩ := exists_rounded_cstPolytope
    (errMarg := Real.sqrt δ) (errCap := κ) hρ' hU' hP_mem_orig hp_l1 hq_l1 hC_l1
  obtain ⟨Q, hQ_mem, hQP'⟩ := exists_rounded_cstPolytope
    (errMarg := Real.sqrt δ) (errCap := κ) hρ hU hP'_mem_orig
    (by simp_rw [abs_sub_comm]; exact hp_l1)
    (by simp_rw [abs_sub_comm]; exact hq_l1)
    (by rw [l1Norm_sub_comm]; exact hC_l1)
  have hround_bound : (N : ℝ) * (2 * Real.sqrt δ + 2 * κ) + κ ≤
      20 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ := by
    have hN0 : (1 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 2) := by
      simpa using hN_pow_ge (a := 0) (b := (5 : ℝ) / 2) (by norm_num)
    have hN52 : (N : ℝ) ^ ((5 : ℝ) / 2) ≤ (N : ℝ) ^ ((7 : ℝ) / 2) := hN_pow_ge (by norm_num)
    have hN1_52 : (N : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 2) = (N : ℝ) ^ ((7 : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hN_pos]; norm_num
    dsimp [κ]
    have hinner : 2 * Real.sqrt δ + 2 * (6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ) ≤
        14 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
    calc (N : ℝ) * (2 * Real.sqrt δ + 2 * (6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ)) +
          6 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ
        ≤ (N : ℝ) * (14 * (N : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt δ) +
            6 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
      _ = 20 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ := by rw [← hN1_52]; ring
  have hkl_diff := relEntropy_sub_le_of_approx hρ hρ' hU hU' hP_mem_orig hP'_mem_orig
    hQ_mem hQ'_mem hP'_min_orig hδ_pos hNu_lt hC_l1
    (hQP'.trans hround_bound) (hQ'P.trans hround_bound)
  obtain ⟨hQ0, hQmarg, _⟩ := mem_cstPolytope.mp hQ_mem
  have hQ_sum : ∑ j : Fin N, ∑ i : Fin N, Q j i = 1 := by
    rw [Finset.sum_comm (f := fun j i ↦ Q j i)]
    simp_rw [((Matrix.hasMarginals_def _ _ _).mp hQmarg).2]; exact sum_bornMarginal hρ
  generalize capacityMatrix ρ U = C at hP_min_orig hkl_diff
  have hPQ_tri : l1Norm (P - P') ≤ l1Norm (P - Q) + l1Norm (Q - P') := l1Norm_triangle P Q P'
  have hdPQ_nonneg : 0 ≤ l1Norm (P - Q) := l1Norm_nonneg (P - Q)
  have hstrong_t : ∀ {t : ℝ}, 0 < t → t < 1 →
      ((1 - t) / 2) * l1Norm (P - Q) ^ 2 ≤ Matrix.relEntropy Q C - Matrix.relEntropy P C := by
    intro t ht0 ht1
    have hmin_t := isMinOn_iff.mp hP_min_orig ((1 - t) • P + t • Q)
      (convex_cstPolytope ρ U hP_mem_orig hQ_mem (sub_nonneg.mpr ht1.le) ht0.le
        (sub_add_cancel 1 t))
    have hsc := relEntropy_strongConvexOn C hP0 hQ0 hP_sum hQ_sum ht0 ht1
    have hmul_t : t * (((1 - t) / 2) * l1Norm (P - Q) ^ 2) ≤
        t * (Matrix.relEntropy Q C - Matrix.relEntropy P C) := by
      calc t * (((1 - t) / 2) * l1Norm (P - Q) ^ 2)
          = ((1 - t) * t / 2) * l1Norm (P - Q) ^ 2 := by ring
        _ ≤ (1 - t) * Matrix.relEntropy P C + t * Matrix.relEntropy Q C -
              Matrix.relEntropy ((1 - t) • P + t • Q) C := hsc
        _ ≤ (1 - t) * Matrix.relEntropy P C + t * Matrix.relEntropy Q C -
              Matrix.relEntropy P C := by linarith
        _ = t * (Matrix.relEntropy Q C - Matrix.relEntropy P C) := by ring
    exact le_of_mul_le_mul_left hmul_t ht0
  generalize l1Norm (P - Q) = dPQ at hPQ_tri hdPQ_nonneg hstrong_t
  generalize Matrix.relEntropy Q C = klQ at hkl_diff hstrong_t
  generalize Matrix.relEntropy P C = klP at hkl_diff hstrong_t
  have hhalf_sq : (1 / 2 : ℝ) * dPQ ^ 2 ≤ klQ - klP := by
    by_contra hlt; push Not at hlt
    let c₀ : ℝ := (1 / 2 : ℝ) * dPQ ^ 2; let d₀ : ℝ := klQ - klP
    have hc₀_nonneg : 0 ≤ c₀ := by dsimp [c₀]; positivity
    have hcd : 0 < c₀ - d₀ := by dsimp [c₀, d₀]; linarith
    let t₀ : ℝ := min (1 / 2 : ℝ) ((c₀ - d₀) / (2 * c₀ + 1))
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hcd (by linarith))
    have hst := hstrong_t ht₀_pos (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hmul_t₀ : t₀ * (2 * c₀ + 1) ≤ c₀ - d₀ :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hrel_t₀ : ((1 - t₀) / 2) * dPQ ^ 2 = c₀ - t₀ * c₀ := by dsimp [c₀]; ring
    nlinarith
  have hPQ_le : dPQ ≤ Real.sqrt 20 * (N : ℝ) * u := by
    have hsq : dPQ ^ 2 ≤ (Real.sqrt 20 * (N : ℝ) * u) ^ 2 := by
      calc dPQ ^ 2 ≤ 2 * (klQ - klP) := by linarith
        _ ≤ 2 * (10 * (N : ℝ) ^ 2 * δ ^ ((1 : ℝ) / 4)) := by linarith
        _ = 20 * (N : ℝ) ^ 2 * u ^ 2 := by rw [hfourthδ_eq]; ring
        _ = (Real.sqrt 20 * (N : ℝ) * u) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_le_sq₀ hdPQ_nonneg (by positivity)).mp hsq
  have hQP'_tail : l1Norm (Q - P') ≤ (4 / 25 : ℝ) * (N : ℝ) * u := by
    have hN72 : (N : ℝ) ^ ((7 : ℝ) / 2) = (N : ℝ) ^ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hN_pos]; norm_num
    have hN12_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]; exact hN_pow_ge (by norm_num)
    have hNu3 : ((N : ℝ) * u) ^ 3 ≤ (1 / 5) ^ 3 := pow_le_pow_left₀ (by positivity) hNu_lt.le 3
    calc l1Norm (Q - P') ≤ 20 * (N : ℝ) ^ ((7 : ℝ) / 2) * Real.sqrt δ := hQP'.trans hround_bound
      _ = 20 * ((N : ℝ) * u) ^ 3 * ((N : ℝ) ^ ((1 : ℝ) / 2) * u) := by
          rw [hN72, hsqrtδ_eq]; ring
      _ ≤ 20 * (1 / 5) ^ 3 * ((N : ℝ) * u) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hN12_le hu_pos.le)
            (by positivity) (by positivity)
      _ = (4 / 25 : ℝ) * (N : ℝ) * u := by ring
  have hsqrt20_le : Real.sqrt 20 ≤ 9 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hl1_final : l1Norm (P - P') ≤ 10 * (N : ℝ) * u := by
    calc l1Norm (P - P') ≤ dPQ + l1Norm (Q - P') := hPQ_tri
      _ ≤ Real.sqrt 20 * (N : ℝ) * u + (4 / 25 : ℝ) * (N : ℝ) * u :=
          add_le_add hPQ_le hQP'_tail
      _ = (Real.sqrt 20 + 4 / 25) * ((N : ℝ) * u) := by ring
      _ ≤ 10 * ((N : ℝ) * u) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 10 * (N : ℝ) * u := by ring
  change l1Norm (P - P') ≤ 10 * (N : ℝ) * δ ^ ((1 : ℝ) / 8) at hl1_final; linarith

/-- The capped Schrödinger hidden-variable theory $S_{\mathrm{CST}}$ satisfies polynomial
robustness (`IsRobust`). -/
theorem isRobust_cappedSchrodingerTheory : IsRobust cappedSchrodingerTheory := by
  intro r hr
  refine ⟨Polynomial.C (5 ^ 8) * Polynomial.X ^ 8 * r ^ 8, ?_, ?_⟩
  · intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < r.eval (N : ℝ) := hr N hN
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    positivity
  · intro N _ ρ₀ ρ₁ U₀ U₁ hρ₀ hρ₁ hU₀ hU₁ hρ_dist hU_dist
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hr_pos : 0 < r.eval (N : ℝ) := hr N hN1
    let s : Polynomial ℝ := Polynomial.C (5 ^ 8) * Polynomial.X ^ 8 * r ^ 8
    have hs_eq : s.eval (N : ℝ) = (5 * (N : ℝ) * r.eval (N : ℝ)) ^ 8 := by
      simp only [s, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hs_pos : 0 < s.eval (N : ℝ) := by rw [hs_eq]; positivity
    let δ : ℝ := (s.eval (N : ℝ))⁻¹
    have hrob := cappedSchrodingerJoint_quantitative_robust (inv_nonneg.mpr hs_pos.le)
      hρ₀ hρ₁ hU₀ hU₁ hρ_dist hU_dist
    rw [cappedSchrodingerTheory_jointDist hρ₀ hU₀, cappedSchrodingerTheory_jointDist hρ₁ hU₁]
    have hδ_rpow : δ ^ ((1 : ℝ) / 8) = (5 * (N : ℝ) * r.eval (N : ℝ))⁻¹ := by
      have hbase_pos : 0 < (5 * (N : ℝ) * r.eval (N : ℝ))⁻¹ := by positivity
      have hδ_pow : δ = ((5 * (N : ℝ) * r.eval (N : ℝ))⁻¹) ^ (8 : ℝ) := by
        dsimp [δ]; rw [hs_eq, ← inv_pow, ← Real.rpow_natCast]; norm_num
      rw [hδ_pow, ← Real.rpow_mul hbase_pos.le]; norm_num
    have hcancel : 5 * (N : ℝ) * δ ^ ((1 : ℝ) / 8) = (r.eval (N : ℝ))⁻¹ := by
      rw [hδ_rpow]; field_simp [hN_pos.ne', hr_pos.ne']
    linarith [hrob.1, hrob.2]

/-- The capped Schrödinger theory $S_{\mathrm{CST}}$ simultaneously satisfies Symmetry,
Indifference, Robustness, and Distributional Product Commutativity. -/
theorem cappedSchrodingerTheory_satisfies_axioms :
    IsSymmetric cappedSchrodingerTheory ∧
    IsIndifferent cappedSchrodingerTheory ∧
    IsRobust cappedSchrodingerTheory ∧
    IsDistributionalProductCommutative cappedSchrodingerTheory :=
  ⟨isSymmetric_cappedSchrodingerTheory,
   isIndifferent_cappedSchrodingerTheory,
   isRobust_cappedSchrodingerTheory,
   isDistributionalProductCommutative_cappedSchrodingerTheory⟩

end CappedRobustness

/-! ### Robustness and axiom profile of the product theory -/

section ProductTheoryRobustness

/-- The product hidden-variable theory satisfies polynomial robustness. -/
theorem isRobust_productTheory : IsRobust productTheory := by
  intro r hr
  refine ⟨Polynomial.C 4 * Polynomial.X * r, ?_, ?_⟩
  · intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hr_pos : 0 < r.eval (N : ℝ) := hr N hN
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    positivity
  · intro N _ ρ₀ ρ₁ U₀ U₁ hρ₀ hρ₁ hU₀ hU₁ hρ_dist hU_dist
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hN1_cast : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hr_pos : 0 < r.eval (N : ℝ) := hr N hN1
    let s : Polynomial ℝ := Polynomial.C 4 * Polynomial.X * r
    have hs_eq : s.eval (N : ℝ) = 4 * (N : ℝ) * r.eval (N : ℝ) := by
      simp [s]
    let δ : ℝ := (s.eval (N : ℝ))⁻¹
    have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; rw [hs_eq]; positivity
    have hU₁ρ₁ := isDensityMatrix_conj_unitary hρ₁ hU₁
    refine maxNorm_le fun j i ↦ ?_
    rw [Real.norm_eq_abs, Matrix.sub_apply]
    have hjoint (ρ U : Matrix (Fin N) (Fin N) ℂ) :
        productTheory.jointDist N ρ U j i = bornMarginal (U * ρ * Uᴴ) j * bornMarginal ρ i := by
      rw [HiddenVariableTheory.jointDist_apply]; rfl
    rw [hjoint, hjoint]
    let p₀ := bornMarginal ρ₀; let p₁ := bornMarginal ρ₁
    let q₀ := bornMarginal (U₀ * ρ₀ * U₀ᴴ); let q₁ := bornMarginal (U₁ * ρ₁ * U₁ᴴ)
    have hp_diff : |p₀ i - p₁ i| ≤ δ := by
      dsimp only [p₀, p₁]
      rw [bornMarginal_apply, bornMarginal_apply, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans ((norm_entry_le_maxNorm (ρ₀ - ρ₁) i i).trans hρ_dist)
    have hq_diff : |q₀ j - q₁ j| ≤ 3 * (N : ℝ) * δ :=
      abs_bornMarginal_conj_sub_le hρ₀ hρ₁ hU₀ hU₁ hρ_dist hU_dist j
    have h1 : |(q₀ j - q₁ j) * p₀ i| ≤ 3 * (N : ℝ) * δ := by
      have hp0 : 0 ≤ p₀ i := bornMarginal_nonneg hρ₀.posSemidef i
      rw [abs_mul, abs_of_nonneg hp0]
      exact (mul_le_mul_of_nonneg_right hq_diff hp0).trans
        (mul_le_of_le_one_right (by positivity) (bornMarginal_le_one hρ₀ i))
    have h2 : |q₁ j * (p₀ i - p₁ i)| ≤ (N : ℝ) * δ := by
      have hq0 : 0 ≤ q₁ j := bornMarginal_nonneg hU₁ρ₁.posSemidef j
      rw [abs_mul, abs_of_nonneg hq0]
      exact (mul_le_mul_of_nonneg_left hp_diff hq0).trans
        (mul_le_mul_of_nonneg_right ((bornMarginal_le_one hU₁ρ₁ j).trans hN1_cast) hδ_nonneg)
    have hcancel : 4 * (N : ℝ) * δ = (r.eval (N : ℝ))⁻¹ := by
      dsimp [δ]; rw [hs_eq]; field_simp [hN_pos.ne', hr_pos.ne']
    calc |q₀ j * p₀ i - q₁ j * p₁ i|
        = |(q₀ j - q₁ j) * p₀ i + q₁ j * (p₀ i - p₁ i)| := by congr 1; ring
      _ ≤ |(q₀ j - q₁ j) * p₀ i| + |q₁ j * (p₀ i - p₁ i)| := abs_add_le _ _
      _ ≤ 4 * (N : ℝ) * δ := by linarith
      _ = (r.eval (N : ℝ))⁻¹ := hcancel

/-- Five-axiom profile of `productTheory`: it satisfies Symmetry, Robustness, Decomposition
Invariance, and Commutativity, and fails Indifference. -/
theorem productTheory_satisfies_axioms :
    IsSymmetric productTheory ∧
    ¬ IsIndifferent productTheory ∧
    IsRobust productTheory ∧
    IsDecompositionInvariant productTheory ∧
    IsCommutative productTheory :=
  ⟨isSymmetric_productTheory,
   not_isIndifferent_productTheory,
   isRobust_productTheory,
   isDecompositionInvariant_productTheory,
   isCommutative_productTheory⟩

/-- The capped Schrödinger theory does not satisfy decomposition invariance. -/
theorem not_isDecompositionInvariant_cappedSchrodingerTheory :
    ¬ IsDecompositionInvariant cappedSchrodingerTheory :=
  fun h ↦ not_indifferent_and_decompositionInvariant cappedSchrodingerTheory
    ⟨isIndifferent_cappedSchrodingerTheory, h⟩

/-- The capped Schrödinger theory does not satisfy strong product commutativity. -/
theorem not_isProductCommutative_cappedSchrodingerTheory :
    ¬ IsProductCommutative cappedSchrodingerTheory :=
  fun h ↦ not_indifferent_and_productCommutative cappedSchrodingerTheory
    ⟨isIndifferent_cappedSchrodingerTheory, h⟩

/-- The capped Schrödinger theory does not satisfy distributional commutativity. -/
theorem not_isDistributionalCommutative_cappedSchrodingerTheory :
    ¬ IsDistributionalCommutative cappedSchrodingerTheory :=
  fun h ↦ not_indifferent_and_distributionalCommutative cappedSchrodingerTheory
    ⟨isIndifferent_cappedSchrodingerTheory, h⟩

/-- The capped Schrödinger theory does not satisfy transition-matrix commutativity. -/
theorem not_isCommutative_cappedSchrodingerTheory :
    ¬ IsCommutative cappedSchrodingerTheory :=
  fun h ↦ not_isProductCommutative_cappedSchrodingerTheory h.isProductCommutative

end ProductTheoryRobustness

end Papers.arxiv_2609_14519
