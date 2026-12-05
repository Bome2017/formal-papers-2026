module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2610_04776.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.RandomMatrix.QuadraticFormTrace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Hadamard Quartic Deterministic Equivalent (Section 3 Lemma 2 and Appendix A)

This module formalizes Section 3 Lemma 2 and Appendix A of Li, Adve, Bahceci, and Ahmed
(`arXiv:2610.04776v1`) under standard Lean axioms over arbitrary finite index types `ι`
and dimension sequences `ι : ℕ → Type*`:

* Algebraic trace and quartic reductions linking both the Lemma 2 quadratic-Hadamard form
  `xᴴ B^{1/2} (A ⊙ (B^{1/2} x xᴴ B^{1/2})) B^{1/2} x` and the `QN_{4,u}` form
  `yᴴ (A ⊙ (y yᴴ)) y` (`y = B^{1/2} x`, Eq. (500)) to `(N⁻¹ : ℂ) ^ 2 * ∑ i, a_i ‖b_i‖ ^ 4`
  (`b = √N B^{1/2} x`) and `(2 / N ^ 2) * (tr (B (A ⊙ B))).re`.
* Proper complex Gaussian law `b ~ CN(0, B)` for `x ~ CN(0, N⁻¹ I)` (`B.PosSemidef`),
  kurtosis identity `E[(‖b_i‖ ^ 4 - 2 d_i ^ 2) ^ 2] = 20 d_i ^ 4` (`d_i = (B i i).re`), and
  Cauchy–Schwarz `L²` variance bound `E[Δ_N ^ 2] ≤ 20 C / N ^ 2` without coordinate
  independence, including an operator-norm specialization via `Matrix.norm_apply_le_l2_opNorm`.
* Chebyshev + Borel–Cantelli almost-sure convergence for both the Appendix A rate schedule
  `ε_n = N_n ^ (-k)` (`k ∈ (0, 1/2)`, `Summable (fun n ↦ ((N_n : ℝ) ^ (2 - 2 * k))⁻¹)`) and
  general summable inverse-square dimension schedules `Summable (fun n ↦ ((N_n : ℝ) ^ 2)⁻¹)`,
  along with a `Fin (n + 1)` corollary and non-vacuity witness.

## Main declarations

* `Papers.arxiv_2610_04776.sandwiched_quartic_hadamard_eq_vecMulVec`,
  `Papers.arxiv_2610_04776.quartic_hadamard_eq_vecMulVec`,
  `Papers.arxiv_2610_04776.quartic_hadamard_vecMulVec_eq_sum`,
  `Papers.arxiv_2610_04776.quartic_hadamard_eq_sum`,
  `Papers.arxiv_2610_04776.trace_mul_hadamard_diagonal_eq_sum`,
  `Papers.arxiv_2610_04776.hadamard_quartic_sub_trace_eq`,
  `Papers.arxiv_2610_04776.hadamard_quartic_vecMulVec_sub_trace_eq`: algebraic quartic and
  trace reductions for Lemma 2 and `QN_{4,u}` (Eq. (500)).
* `Papers.arxiv_2610_04776.hasLaw_sqrt_card_smul_sqrt_mulVec`,
  `Papers.arxiv_2610_04776.integral_norm_pow_four_sub_two_diag_sq_sq`,
  `Papers.arxiv_2610_04776.integral_hadamard_quartic_gap_sq_le_sum`,
  `Papers.arxiv_2610_04776.integral_hadamard_quartic_gap_sq_le`,
  `Papers.arxiv_2610_04776.integral_hadamard_quartic_gap_sq_le_of_opNorm`: Gaussian kurtosis
  and Cauchy–Schwarz `L²` variance bounds without coordinate independence.
* `Papers.arxiv_2610_04776.tendsto_ae_hadamard_quartic_sub_trace_of_rate`,
  `Papers.arxiv_2610_04776.tendsto_ae_hadamard_quartic_sub_trace`,
  `Papers.arxiv_2610_04776.tendsto_ae_hadamard_quartic_vecMulVec_sub_trace`,
  `Papers.arxiv_2610_04776.tendsto_ae_hadamard_quartic_sub_trace_opNorm`,
  `Papers.arxiv_2610_04776.tendsto_ae_hadamard_quartic_sub_trace_nat`,
  `Papers.arxiv_2610_04776.exists_hadamard_quartic_witness`: Borel–Cantelli almost-sure
  convergence and non-vacuity witness.

## Source correspondence

* `GC2026_FINAL_Oct2.tex`:
  - Section 3 Lemma 2 (L436–445) and `QN_{4,u}` (Eq. `\label{eq:QN4u}`, L497–505).
  - Appendix A (`\label{appendix:lemma_2}`, L735–770): gap decomposition, fourth/eighth
    complex Gaussian moments, Cauchy–Schwarz variance bound, Chebyshev inequality, and
    Borel–Cantelli convergence.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_04776

section AlgebraicIdentities

/-- Hadamard product with a diagonal matrix collapses to a diagonal matrix. -/
theorem diagonal_hadamard {ι : Type*} [DecidableEq ι] (d : ι → ℂ) (M : Matrix ι ι ℂ) :
    Matrix.diagonal d ⊙ M = Matrix.diagonal (fun i ↦ d i * M i i) := by
  ext i j
  rw [Matrix.hadamard_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Conjugating `vecMulVec x (star x)` by a Hermitian matrix `S` gives
`vecMulVec (S *ᵥ x) (star (S *ᵥ x))`. -/
theorem isHermitian_mul_vecMulVec_mul {ι : Type*} [Fintype ι] {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (x : ι → ℂ) :
    S * Matrix.vecMulVec x (star x) * S = Matrix.vecMulVec (S *ᵥ x) (star (S *ᵥ x)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, Complex.star_def, map_sum, map_mul]
  calc
    ∑ k, (∑ l, S i l * (x l * starRingEnd ℂ (x k))) * S k j
        = ∑ l, ∑ k, S i l * x l * (starRingEnd ℂ (S j k) * starRingEnd ℂ (x k)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hkj : S k j = starRingEnd ℂ (S j k) := (congrFun (congrFun hS.eq k) j).symm
          rw [hkj]; ring
    _ = (∑ l, S i l * x l) * ∑ k, starRingEnd ℂ (S j k) * starRingEnd ℂ (x k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]

private lemma star_dotProduct_isHermitian_mulVec {ι : Type*} [Fintype ι] {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (x v : ι → ℂ) :
    star x ⬝ᵥ (S *ᵥ v) = star (S *ᵥ x) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : S i j = starRingEnd ℂ (S j i) := (congrFun (congrFun hS.eq i) j).symm
  rw [hij]; ring

/-- General Hermitian sandwich reduction linking `xᴴ S (A ⊙ (S x xᴴ S)) S x` to
`(S x)ᴴ (A ⊙ ((S x) (S x)ᴴ)) (S x)`. -/
theorem sandwiched_quartic_hadamard_eq_vecMulVec {ι : Type*} [Fintype ι] {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((S * (A ⊙ (S * Matrix.vecMulVec x (star x) * S)) * S) *ᵥ x) =
      star (S *ᵥ x) ⬝ᵥ
        ((A ⊙ Matrix.vecMulVec (S *ᵥ x) (star (S *ᵥ x))) *ᵥ (S *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    star_dotProduct_isHermitian_mulVec hS, isHermitian_mul_vecMulVec_mul hS]

/-- Equivalence between the Lemma 2 quadratic-Hadamard expression and the `QN_{4,u}`
`vecMulVec (CFC.sqrt B *ᵥ x)` expression (Eq. (500)) for diagonal `A = Matrix.diagonal d`. -/
theorem quartic_hadamard_eq_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (B : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((CFC.sqrt B *
        (Matrix.diagonal d ⊙ (CFC.sqrt B * Matrix.vecMulVec x (star x) * CFC.sqrt B)) *
        CFC.sqrt B) *ᵥ x) =
      star (CFC.sqrt B *ᵥ x) ⬝ᵥ
        ((Matrix.diagonal d ⊙ Matrix.vecMulVec (CFC.sqrt B *ᵥ x) (star (CFC.sqrt B *ᵥ x))) *ᵥ
          (CFC.sqrt B *ᵥ x)) :=
  sandwiched_quartic_hadamard_eq_vecMulVec
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian (Matrix.diagonal d) x

/-- Diagonal-Hadamard quartic identity for an arbitrary diagonal vector `d` and vector `y`. -/
theorem quartic_hadamard_diagonal_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d y : ι → ℂ) :
    star y ⬝ᵥ ((Matrix.diagonal d ⊙ Matrix.vecMulVec y (star y)) *ᵥ y) =
      ∑ i, d i * ((‖y i‖ ^ 4 : ℝ) : ℂ) := by
  rw [diagonal_hadamard]
  simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : y i * starRingEnd ℂ (y i) = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    starRingEnd ℂ (y i) * (d i * (y i * starRingEnd ℂ (y i)) * y i)
        = d i * ((y i * starRingEnd ℂ (y i)) * (y i * starRingEnd ℂ (y i))) := by ring
    _ = d i * (((‖y i‖ ^ 2 : ℝ) : ℂ) * ((‖y i‖ ^ 2 : ℝ) : ℂ)) := by rw [hsq]
    _ = d i * ((‖y i‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring

/-- Scaling identity relating `vecMulVec (CFC.sqrt B *ᵥ x)` quartic form to `b = √N (B^{1/2} x)`.
-/
theorem quartic_hadamard_vecMulVec_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (B : Matrix ι ι ℂ) (x : ι → ℂ) :
    star (CFC.sqrt B *ᵥ x) ⬝ᵥ
        ((Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙
          Matrix.vecMulVec (CFC.sqrt B *ᵥ x) (star (CFC.sqrt B *ᵥ x))) *ᵥ (CFC.sqrt B *ᵥ x)) =
      ((Fintype.card ι : ℝ)⁻¹ : ℂ) ^ 2 *
        ∑ i, (a i : ℂ) *
          ((‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ x)) i‖ ^ 4 : ℝ) : ℂ) := by
  rw [quartic_hadamard_diagonal_vecMulVec]
  by_cases hN : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
    simp
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    have h4 : Real.sqrt (Fintype.card ι : ℝ) ^ 4 = (Fintype.card ι : ℝ) ^ 2 := by
      calc
        Real.sqrt (Fintype.card ι : ℝ) ^ 4
            = (Real.sqrt (Fintype.card ι : ℝ) ^ 2) ^ 2 := by ring
        _ = (Fintype.card ι : ℝ) ^ 2 := by rw [Real.sq_sqrt hpos.le]
    rw [h4]
    push_cast
    have hNc : ((Fintype.card ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp [hNc]

/-- Lemma 2 algebraic reduction: the quadratic-Hadamard expression equals `(N⁻¹)² ∑ a_i ‖b_i‖⁴`.
-/
theorem quartic_hadamard_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (B : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((CFC.sqrt B *
        (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙
          (CFC.sqrt B * Matrix.vecMulVec x (star x) * CFC.sqrt B)) * CFC.sqrt B) *ᵥ x) =
      ((Fintype.card ι : ℝ)⁻¹ : ℂ) ^ 2 *
        ∑ i, (a i : ℂ) *
          ((‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ x)) i‖ ^ 4 : ℝ) : ℂ) := by
  rw [quartic_hadamard_eq_vecMulVec, quartic_hadamard_vecMulVec_eq_sum]

/-- Complex trace identity for `B * (A ⊙ B)` with real diagonal `A` and PSD `B`. -/
theorem trace_mul_hadamard_diagonal_eq_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    (B * (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙ B)).trace =
      ((∑ i, a i * ((B i i).re) ^ 2 : ℝ) : ℂ) := by
  rw [diagonal_hadamard, Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have him : (B i i).im = 0 := by
    have h := congrArg Complex.im (hB.isHermitian.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hBii : B i i = ((B i i).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hBii, Complex.ofReal_re]; ring

/-- Normalized trace identity:
`(2 / N²) * (tr (B * (A ⊙ B))).re = (1 / N²) * ∑ i, 2 * a_i * ((B i i).re)²`. -/
theorem trace_mul_hadamard_diagonal_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    (2 / (Fintype.card ι : ℝ) ^ 2) *
        ((B * (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙ B)).trace).re =
      (1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, 2 * a i * ((B i i).re) ^ 2 := by
  rw [trace_mul_hadamard_diagonal_eq_complex a hB, Complex.ofReal_re, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact real-cast gap decomposition for the Lemma 2 difference (Appendix A Eq. (738)). -/
theorem hadamard_quartic_sub_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (x : ι → ℂ) :
    star x ⬝ᵥ ((CFC.sqrt B *
        (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙
          (CFC.sqrt B * Matrix.vecMulVec x (star x) * CFC.sqrt B)) * CFC.sqrt B) *ᵥ x) -
      (2 / ((Fintype.card ι : ℝ) : ℂ) ^ 2) *
        (B * (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙ B)).trace =
      (((1 / (Fintype.card ι : ℝ) ^ 2) *
        ∑ i, a i *
          (‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ x)) i‖ ^ 4 -
            2 * ((B i i).re) ^ 2) : ℝ) : ℂ) := by
  rw [quartic_hadamard_eq_sum, trace_mul_hadamard_diagonal_eq_complex a hB]
  push_cast
  simp only [one_div, inv_pow, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact real-cast gap decomposition for the `vecMulVec (CFC.sqrt B *ᵥ x)` difference
(Eq. (500)). -/
theorem hadamard_quartic_vecMulVec_sub_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (x : ι → ℂ) :
    star (CFC.sqrt B *ᵥ x) ⬝ᵥ
        ((Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙
          Matrix.vecMulVec (CFC.sqrt B *ᵥ x) (star (CFC.sqrt B *ᵥ x))) *ᵥ (CFC.sqrt B *ᵥ x)) -
      (2 / ((Fintype.card ι : ℝ) : ℂ) ^ 2) *
        (B * (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙ B)).trace =
      (((1 / (Fintype.card ι : ℝ) ^ 2) *
        ∑ i, a i *
          (‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ x)) i‖ ^ 4 -
            2 * ((B i i).re) ^ 2) : ℝ) : ℂ) := by
  rw [← quartic_hadamard_eq_vecMulVec, hadamard_quartic_sub_trace_eq a hB x]

/-- Bridge between `clusterBlockDiag` of `diagonalGainMatrix` from `SystemModel` and a single
`Matrix.diagonal` on `Fin M × ↥C`. -/
theorem clusterBlockDiag_diagonalGainMatrix {R : Type*} [DecidableEq R] (M : ℕ)
    (C : Finset R) (κ : R → ℝ) :
    clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M) =
      Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) := by
  ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
  by_cases hr : r₁ = r₂
  · subst hr
    by_cases hm : m₁ = m₂
    · subst hm; simp [clusterBlockDiag_apply_same, diagonalGainMatrix_apply_same]
    · have hne : (m₁, r₁) ≠ (m₂, r₁) := fun h ↦ hm (congrArg Prod.fst h)
      simp [clusterBlockDiag_apply_same, diagonalGainMatrix_apply_ne _ _ hm, hne]
  · have hne : (m₁, r₁) ≠ (m₂, r₂) := fun h ↦ hr (congrArg Prod.snd h)
    simp [clusterBlockDiag_apply_ne _ _ _ _ hr, hne]

/-- Bridge relating the cluster block-diagonal trace in `qn4DE` (`SystemModel`) to the flattened
`(B * (A ⊙ B)).trace` form on `Fin M × ↥C`. -/
theorem trace_clusterBlockDiag_mul_hadamard_diagonalGainMatrix {R : Type*} [DecidableEq R]
    (M : ℕ) (C : Finset R) (κ : R → ℝ) (Ψ : R → Matrix (Fin M) (Fin M) ℂ) :
    ((clusterBlockDiag C Ψ *
        (Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙
          clusterBlockDiag C Ψ)).trace).re =
      ∑ r ∈ C, ((Ψ r * (diagonalGainMatrix (κ r) M ⊙ Ψ r)).trace).re := by
  rw [← clusterBlockDiag_diagonalGainMatrix M C κ, ← clusterBlockDiag_hadamard,
    ← clusterBlockDiag_mul, clusterBlockDiag_trace, Complex.re_sum]

end AlgebraicIdentities

section GaussianKurtosis

/-- Affine transformation of `X ~ CN(0, N⁻¹ I)` yields `b = √N (B^{1/2} X) ~ CN(0, B)`. -/
theorem hasLaw_sqrt_card_smul_sqrt_mulVec {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {X : Ω → ι → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : ι → ℂ)
      (((Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ))) P) :
    HasLaw (fun ω ↦ (Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ X ω))
      (properComplexGaussianMeasure (0 : ι → ℂ) B) P := by
  have hcov_one : (((Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    have hc : (0 : ℂ) ≤ ((Fintype.card ι : ℝ)⁻¹ : ℂ) := by
      rw [RCLike.nonneg_iff]; simp
    exact Matrix.PosSemidef.one.smul hc
  let L : Matrix ι ι ℂ := (Real.sqrt (Fintype.card ι : ℝ) : ℂ) • CFC.sqrt B
  have haff := hX.affine_properComplexGaussianMeasure hcov_one L 0
  have hherm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hcov : L * (((Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ)) * Lᴴ = B := by
    by_cases hN : Fintype.card ι = 0
    · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
      ext i j; exact hempty.elim i
    · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      dsimp only [L]
      simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hherm.eq, hsq]
      have hcoef : (Real.sqrt (Fintype.card ι : ℝ) : ℂ) *
          (((Fintype.card ι : ℝ)⁻¹ : ℂ) * (Real.sqrt (Fintype.card ι : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_left_comm, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
      rw [hcoef, one_smul]
  have hfun : (fun ω ↦ L *ᵥ X ω + 0) =
      fun ω ↦ (Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ X ω) := by
    ext ω i; simp [L, Matrix.smul_mulVec]
  rw [hfun, Matrix.mulVec_zero, add_zero, hcov] at haff
  exact haff

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma memLp_four_sq_norm_of_memLp_eight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 8 P) :
    MemLp (fun ω ↦ ‖f ω‖ ^ 2) 4 P := by
  let : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa only [sq] using hf.norm.fun_mul hf.norm

/-- Every coordinate of `b ~ CN(0, B)` belongs to `L⁸(P)`. -/
theorem memLp_eight_eval_of_hasLaw_properComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} {b : Ω → ι → ℂ}
    (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) (i : ι) :
    MemLp (fun ω ↦ b ω i) 8 P :=
  (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hb.aemeasurable).mp
    (hb.map_eq ▸ memLp_apply_properComplexGaussianMeasure 0 B i 8 (by norm_num))

/-- `‖b i‖ ^ 4 - c` belongs to `L²(P)` whenever `b ~ CN(0, B)` on a probability space. -/
theorem memLp_two_norm_pow_four_sub_of_hasLaw_properComplexGaussian {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} {b : Ω → ι → ℂ}
    (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) (i : ι) (c : ℝ) :
    MemLp (fun ω ↦ ‖b ω i‖ ^ 4 - c) 2 P := by
  have h4 := memLp_four_sq_norm_of_memLp_eight
    (memLp_eight_eval_of_hasLaw_properComplexGaussian hb i)
  have hpow4 : MemLp (fun ω ↦ ‖b ω i‖ ^ 4) 2 P := by
    simpa only [show ∀ ω, ‖b ω i‖ ^ 2 * ‖b ω i‖ ^ 2 = ‖b ω i‖ ^ 4 by intro ω; ring] using
      memLp_two_mul_of_memLp_four h4 h4
  exact hpow4.sub (memLp_const c)

/-- Fourth moment `E[‖b i‖⁴] = 2 ((B i i).re)²` under `b ~ CN(0, B)`. -/
theorem integral_norm_pow_four_of_hasLaw_properComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (hB : B.PosSemidef)
    {b : Ω → ι → ℂ} (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) (i : ι) :
    ∫ ω, ‖b ω i‖ ^ 4 ∂P = 2 * ((B i i).re) ^ 2 := by
  have hI := (integral_map hb.aemeasurable
    (by fun_prop : Continuous fun z : ι → ℂ ↦ ‖z i‖ ^ 4).aestronglyMeasurable).symm
  rw [hb.map_eq] at hI
  change ∫ ω, (fun z : ι → ℂ ↦ ‖z i‖ ^ 4) (b ω) ∂P = 2 * ((B i i).re) ^ 2
  rw [hI, integral_norm_pow_four_properComplexGaussianMeasure hB i]

/-- Eighth moment `E[‖b i‖⁸] = 24 ((B i i).re)⁴` under `b ~ CN(0, B)`. -/
theorem integral_norm_pow_eight_of_hasLaw_properComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (hB : B.PosSemidef)
    {b : Ω → ι → ℂ} (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) (i : ι) :
    ∫ ω, ‖b ω i‖ ^ 8 ∂P = 24 * ((B i i).re) ^ 4 := by
  have hI := (integral_map hb.aemeasurable
    (by fun_prop : Continuous fun z : ι → ℂ ↦ ‖z i‖ ^ 8).aestronglyMeasurable).symm
  rw [hb.map_eq] at hI
  change ∫ ω, (fun z : ι → ℂ ↦ ‖z i‖ ^ 8) (b ω) ∂P = 24 * ((B i i).re) ^ 4
  rw [hI, integral_norm_pow_eight_properComplexGaussianMeasure hB i]

/-- Kurtosis identity `E[(‖b i‖⁴ - 2 d_i²)²] = 20 d_i⁴` (Appendix A L740). -/
theorem integral_norm_pow_four_sub_two_diag_sq_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {b : Ω → ι → ℂ}
    (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) (i : ι) :
    ∫ ω, (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2) ^ 2 ∂P = 20 * ((B i i).re) ^ 4 := by
  set d : ℝ := (B i i).re
  have hmem4 : MemLp (fun ω ↦ ‖b ω i‖ ^ 4) 2 P := by
    have h4 := memLp_four_sq_norm_of_memLp_eight
      (memLp_eight_eval_of_hasLaw_properComplexGaussian hb i)
    simpa only [show ∀ ω, ‖b ω i‖ ^ 2 * ‖b ω i‖ ^ 2 = ‖b ω i‖ ^ 4 by intro ω; ring] using
      memLp_two_mul_of_memLp_four h4 h4
  have hint4 : Integrable (fun ω ↦ ‖b ω i‖ ^ 4) P := hmem4.integrable (by norm_num)
  have hint8 : Integrable (fun ω ↦ ‖b ω i‖ ^ 8) P := by
    have hsq := (memLp_two_iff_integrable_sq_norm hmem4.aestronglyMeasurable).1 hmem4
    refine hsq.congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring
  have hexp : (fun ω ↦ (‖b ω i‖ ^ 4 - 2 * d ^ 2) ^ 2) =
      fun ω ↦ ‖b ω i‖ ^ 8 - 4 * d ^ 2 * ‖b ω i‖ ^ 4 + 4 * d ^ 4 := by
    ext ω; ring
  have hint12 : Integrable (fun ω ↦ ‖b ω i‖ ^ 8 - 4 * d ^ 2 * ‖b ω i‖ ^ 4) P :=
    hint8.sub (hint4.const_mul (4 * d ^ 2))
  rw [hexp, integral_add hint12 (integrable_const _), integral_sub hint8 (hint4.const_mul _),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_norm_pow_eight_of_hasLaw_properComplexGaussian hB hb i,
    integral_norm_pow_four_of_hasLaw_properComplexGaussian hB hb i]
  dsimp only [d]; ring

/-- Scaled coordinate variance `E[(a_i (‖b i‖⁴ - 2 d_i²))²] = 20 a_i² d_i⁴` (Appendix A L740). -/
theorem integral_mul_norm_pow_four_sub_two_diag_sq_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {b : Ω → ι → ℂ}
    (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) (i : ι) :
    ∫ ω, (a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 ∂P =
      20 * a i ^ 2 * ((B i i).re) ^ 4 := by
  have heq : (fun ω ↦ (a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2) =
      fun ω ↦ a i ^ 2 * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2) ^ 2 := by
    ext ω; ring
  rw [heq, integral_const_mul, integral_norm_pow_four_sub_two_diag_sq_sq hB hb i]
  ring

end GaussianKurtosis

section VarianceBound

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The Hadamard quartic gap lies in `L²(P)` whenever `b ~ CN(0, B)`. -/
theorem memLp_two_hadamard_quartic_gap {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℂ)
    {b : Ω → ι → ℂ} (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) :
    MemLp (fun ω ↦ (1 / (Fintype.card ι : ℝ) ^ 2) *
      ∑ i, a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) 2 P := by
  have hsum : MemLp (fun ω ↦ ∑ i : ι, a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) 2 P :=
    memLp_finset_sum_fun Finset.univ fun i _ ↦
      (memLp_two_norm_pow_four_sub_of_hasLaw_properComplexGaussian hb i _).const_mul (a i)
  exact hsum.const_mul (1 / (Fintype.card ι : ℝ) ^ 2)

/-- The squared Hadamard quartic gap is Bochner integrable whenever `b ~ CN(0, B)`. -/
theorem integrable_sq_hadamard_quartic_gap {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (B : Matrix ι ι ℂ)
    {b : Ω → ι → ℂ} (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) :
    Integrable (fun ω ↦ ((1 / (Fintype.card ι : ℝ) ^ 2) *
      ∑ i, a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2) P := by
  have hmem := memLp_two_hadamard_quartic_gap a B hb
  have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  refine hsq.congr (.of_forall fun ω ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, sq_abs]

/-- Cauchy–Schwarz variance bound without coordinate independence (Appendix A Eq. (743)):
`E[Δ_N²] ≤ (1 / N³) ∑ i, 20 a_i² d_i⁴`. -/
theorem integral_hadamard_quartic_gap_sq_le_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {b : Ω → ι → ℂ}
    (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) :
    ∫ ω, ((1 / (Fintype.card ι : ℝ) ^ 2) *
        ∑ i, a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 ∂P ≤
      (1 / (Fintype.card ι : ℝ) ^ 3) * ∑ i, 20 * a i ^ 2 * ((B i i).re) ^ 4 := by
  by_cases hN : Fintype.card ι = 0
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
    simp
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let ξ : ι → Ω → ℝ := fun i ω ↦ a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)
    have hmem_ξ (i : ι) : MemLp (ξ i) 2 P :=
      (memLp_two_norm_pow_four_sub_of_hasLaw_properComplexGaussian hb i _).const_mul (a i)
    have hint_ξ (i : ι) : Integrable (fun ω ↦ (ξ i ω) ^ 2) P := by
      have hsq := (memLp_two_iff_integrable_sq_norm (hmem_ξ i).aestronglyMeasurable).1 (hmem_ξ i)
      refine hsq.congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, sq_abs]
    have hpt : ∀ ω, ((1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ξ i ω) ^ 2 ≤
        (1 / (Fintype.card ι : ℝ) ^ 3) * ∑ i, (ξ i ω) ^ 2 := fun ω ↦ by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i ↦ ξ i ω)
      rw [Finset.card_univ] at hcs
      calc
        ((1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ξ i ω) ^ 2
            = (1 / (Fintype.card ι : ℝ) ^ 4) * (∑ i, ξ i ω) ^ 2 := by ring
        _ ≤ (1 / (Fintype.card ι : ℝ) ^ 4) * ((Fintype.card ι : ℝ) * ∑ i, (ξ i ω) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (Fintype.card ι : ℝ) ^ 3) * ∑ i, (ξ i ω) ^ 2 := by field_simp [hpos.ne']
    have hint_rhs : Integrable (fun ω ↦ (1 / (Fintype.card ι : ℝ) ^ 3) * ∑ i, (ξ i ω) ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_ξ i).const_mul _
    refine (integral_mono (integrable_sq_hadamard_quartic_gap a B hb) hint_rhs hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_ξ i]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      integral_mul_norm_pow_four_sub_two_diag_sq_sq a hB hb i

/-- Uniform `L²` variance bound `E[Δ_N²] ≤ 20 C / N²` whenever `∀ i, a_i² d_i⁴ ≤ C`
(Appendix A Eq. (749)). -/
theorem integral_hadamard_quartic_gap_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ) {B : Matrix ι ι ℂ}
    (hB : B.PosSemidef) {b : Ω → ι → ℂ}
    (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) {C : ℝ}
    (hC : ∀ i, a i ^ 2 * ((B i i).re) ^ 4 ≤ C) :
    ∫ ω, ((1 / (Fintype.card ι : ℝ) ^ 2) *
        ∑ i, a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 ∂P ≤
      20 * C / (Fintype.card ι : ℝ) ^ 2 := by
  refine (integral_hadamard_quartic_gap_sq_le_sum a hB hb).trans ?_
  by_cases hN : Fintype.card ι = 0
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN
    simp
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : ∑ i : ι, 20 * a i ^ 2 * ((B i i).re) ^ 4 ≤ ∑ _i : ι, 20 * C :=
      Finset.sum_le_sum fun i _ ↦ by linarith [hC i]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    field_simp [hpos.ne']

/-- Direct `L²` norm bound on the Lemma 2 complex difference for `X ~ CN(0, N⁻¹ I)`. -/
theorem integral_norm_hadamard_quartic_sub_trace_sq_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {X : Ω → ι → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : ι → ℂ)
      (((Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ))) P) {C : ℝ}
    (hC : ∀ i, a i ^ 2 * ((B i i).re) ^ 4 ≤ C) :
    ∫ ω, ‖star (X ω) ⬝ᵥ ((CFC.sqrt B *
        (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙
          (CFC.sqrt B * Matrix.vecMulVec (X ω) (star (X ω)) * CFC.sqrt B)) * CFC.sqrt B) *ᵥ
        X ω) -
      (2 / ((Fintype.card ι : ℝ) : ℂ) ^ 2) *
        (B * (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙ B)).trace‖ ^ 2 ∂P ≤
      20 * C / (Fintype.card ι : ℝ) ^ 2 := by
  have hb := hasLaw_sqrt_card_smul_sqrt_mulVec hB hX
  have heq : (fun ω ↦ ‖star (X ω) ⬝ᵥ ((CFC.sqrt B *
        (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙
          (CFC.sqrt B * Matrix.vecMulVec (X ω) (star (X ω)) * CFC.sqrt B)) * CFC.sqrt B) *ᵥ
        X ω) -
      (2 / ((Fintype.card ι : ℝ) : ℂ) ^ 2) *
        (B * (Matrix.diagonal (fun i ↦ (a i : ℂ)) ⊙ B)).trace‖ ^ 2) =
      fun ω ↦ ((1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, a i *
        (‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ X ω)) i‖ ^ 4 -
          2 * ((B i i).re) ^ 2)) ^ 2 := by
    ext ω
    rw [hadamard_quartic_sub_trace_eq a hB (X ω), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact integral_hadamard_quartic_gap_sq_le a hB hb hC

open scoped Matrix.Norms.L2Operator in
/-- Entrywise bound `a_i² ((B i i).re)⁴ ≤ K_A² K_B⁴` from spectral-norm bounds on `A` and `B`. -/
theorem sq_mul_re_diag_pow_four_le_of_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {KA KB : ℝ}
    (hA_op : ‖Matrix.diagonal (fun i ↦ (a i : ℂ))‖ ≤ KA) (hB_op : ‖B‖ ≤ KB) (i : ι) :
    a i ^ 2 * ((B i i).re) ^ 4 ≤ KA ^ 2 * KB ^ 4 := by
  have ha_abs : |a i| ≤ KA := by
    have h1 := Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal (fun j ↦ (a j : ℂ))) i i
    simpa [Matrix.diagonal_apply_eq, Complex.norm_real] using h1.trans hA_op
  have ha_sq : a i ^ 2 ≤ KA ^ 2 := by
    rw [← sq_abs (a i)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
  have hre_nn : 0 ≤ (B i i).re := (RCLike.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  have hre_le : (B i i).re ≤ KB :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm (B i i))).trans
      ((Matrix.norm_apply_le_l2_opNorm B i i).trans hB_op)
  exact mul_le_mul ha_sq (pow_le_pow_left₀ hre_nn hre_le 4) (pow_nonneg hre_nn 4) (sq_nonneg KA)

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm specialization of `integral_hadamard_quartic_gap_sq_le` with `C = K_A² K_B⁴`. -/
theorem integral_hadamard_quartic_gap_sq_le_of_opNorm {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {b : Ω → ι → ℂ}
    (hb : HasLaw b (properComplexGaussianMeasure (0 : ι → ℂ) B) P) {KA KB : ℝ}
    (hA_op : ‖Matrix.diagonal (fun i ↦ (a i : ℂ))‖ ≤ KA) (hB_op : ‖B‖ ≤ KB) :
    ∫ ω, ((1 / (Fintype.card ι : ℝ) ^ 2) *
        ∑ i, a i * (‖b ω i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 ∂P ≤
      20 * (KA ^ 2 * KB ^ 4) / (Fintype.card ι : ℝ) ^ 2 :=
  integral_hadamard_quartic_gap_sq_le a hB hb
    (sq_mul_re_diag_pow_four_le_of_l2_opNorm a hB hA_op hB_op)

end VarianceBound

section AlmostSureConvergence

private lemma tendsto_rpow_neg_of_summable_rpow_inv {N : ℕ → ℝ} {k : ℝ} (hk0 : 0 < k)
    (hk1 : k < 1 / 2) (hN : ∀ n, 0 < N n) (hsum : Summable (fun n ↦ (N n ^ (2 - 2 * k))⁻¹)) :
    Tendsto (fun n ↦ N n ^ (-k)) atTop (𝓝 0) := by
  have h2k : 0 < 2 - 2 * k := by linarith
  have hp : 0 < k / (2 - 2 * k) := div_pos hk0 h2k
  have heq : (fun n ↦ N n ^ (-k)) = fun n ↦ ((N n ^ (2 - 2 * k))⁻¹) ^ (k / (2 - 2 * k)) := by
    ext n
    rw [← Real.rpow_neg (hN n).le, ← Real.rpow_mul (hN n).le]
    have hexp : -(2 - 2 * k) * (k / (2 - 2 * k)) = -k := by
      rw [neg_mul, mul_comm (2 - 2 * k), div_mul_cancel₀ _ h2k.ne']
    rw [hexp]
  rw [heq]
  have hcont : Continuous (fun y : ℝ ↦ y ^ (k / (2 - 2 * k))) := Real.continuous_rpow_const hp.le
  simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using
    hcont.continuousAt.tendsto.comp hsum.tendsto_atTop_zero

private lemma eventually_lt_abs_of_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Δ : ℕ → Ω → ℝ} {ε : ℕ → ℝ}
    (hsum : Summable (fun n ↦ P.real {ω | ε n ≤ |Δ n ω|})) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Δ n ω| < ε n := by
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup (fun n ↦ {ω | ε n ≤ |Δ n ω|}) atTop := by
    rw [ae_iff]
    simpa [Set.compl_ofPred] using measure_limsup_eq_zero_of_summable_measureReal hsum
  filter_upwards [hae] with ω hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists, Set.mem_ofPred_eq, not_le] at hω
  exact eventually_atTop.mpr hω

private lemma measureReal_hadamard_quartic_gap_ge_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {X : Ω → ι → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : ι → ℂ)
      (((Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ))) P) {C ε : ℝ} (hε : 0 < ε)
    (hC : ∀ i, a i ^ 2 * ((B i i).re) ^ 4 ≤ C) :
    P.real {ω | ε ≤ |(1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, a i *
        (‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ X ω)) i‖ ^ 4 -
          2 * ((B i i).re) ^ 2)|} ≤
      (20 * C / (Fintype.card ι : ℝ) ^ 2) / ε ^ 2 := by
  have hb_law := hasLaw_sqrt_card_smul_sqrt_mulVec hB hX
  have hint := integrable_sq_hadamard_quartic_gap a B hb_law
  have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint (ε ^ 2)
  have hset :
      {ω | ε ^ 2 ≤ ((1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, a i *
          (‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ X ω)) i‖ ^ 4 -
            2 * ((B i i).re) ^ 2)) ^ 2} =
        {ω | ε ≤ |(1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, a i *
          (‖((Real.sqrt (Fintype.card ι : ℝ) : ℂ) • (CFC.sqrt B *ᵥ X ω)) i‖ ^ 4 -
            2 * ((B i i).re) ^ 2)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sq_le_sq, abs_of_pos hε]
  rw [hset] at hmk
  exact (le_div_iff₀' (pow_pos hε 2)).mpr
    (hmk.trans (integral_hadamard_quartic_gap_sq_le a hB hb_law hC))

/-- **Hadamard quartic trace convergence under the Appendix A rate schedule (Lemma 2).**
For `k ∈ (0, 1/2)` with `Summable (fun n ↦ ((N n : ℝ) ^ (2 - 2 * k))⁻¹)`, using
`ε_n = (N n) ^ (-k)`, Chebyshev's inequality `P(|Δ_n| ≥ ε_n) ≤ 20 C N_n^{2k-2}`, and
Borel–Cantelli yields almost-sure convergence to `0`. -/
theorem tendsto_ae_hadamard_quartic_sub_trace_of_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {X : ∀ n, Ω → ι n → ℂ} {a : ∀ n, ι n → ℝ}
    {B : ∀ n, Matrix (ι n) (ι n) ℂ} {C k : ℝ} (hk0 : 0 < k) (hk1 : k < 1 / 2)
    (hsum : Summable (fun n ↦ ((Fintype.card (ι n) : ℝ) ^ (2 - 2 * k))⁻¹))
    (hpos : ∀ n, 0 < Fintype.card (ι n)) (hB : ∀ n, (B n).PosSemidef)
    (hbound : ∀ n i, a n i ^ 2 * ((B n i i).re) ^ 4 ≤ C)
    (hX : ∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : ι n → ℂ)
      (((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) • (1 : Matrix (ι n) (ι n) ℂ))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (X n ω) ⬝ᵥ ((CFC.sqrt (B n) * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙
        (CFC.sqrt (B n) * Matrix.vecMulVec (X n ω) (star (X n ω)) * CFC.sqrt (B n))) *
        CFC.sqrt (B n)) *ᵥ X n ω) -
      (2 / ((Fintype.card (ι n) : ℝ) : ℂ) ^ 2) *
        (B n * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙ B n)).trace) atTop (𝓝 0) := by
  let Δ : ℕ → Ω → ℝ := fun n ω ↦ (1 / (Fintype.card (ι n) : ℝ) ^ 2) *
    ∑ i, a n i *
      (‖((Real.sqrt (Fintype.card (ι n) : ℝ) : ℂ) • (CFC.sqrt (B n) *ᵥ X n ω)) i‖ ^ 4 -
        2 * ((B n i i).re) ^ 2)
  have hN_pos (n : ℕ) : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr (hpos n)
  let ε : ℕ → ℝ := fun n ↦ (Fintype.card (ι n) : ℝ) ^ (-k)
  have hprob_summ : Summable (fun n ↦ P.real {ω | ε n ≤ |Δ n ω|}) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (hsum.mul_left (20 * C))
    have hε_pos : 0 < ε n := Real.rpow_pos_of_pos (hN_pos n) _
    have hdiv := measureReal_hadamard_quartic_gap_ge_le (a n) (hB n) (hX n) hε_pos (hbound n)
    refine hdiv.trans_eq ?_
    dsimp only [ε]
    rw [← Real.rpow_natCast (Fintype.card (ι n) : ℝ) 2,
      ← Real.rpow_natCast ((Fintype.card (ι n) : ℝ) ^ (-k)) 2,
      ← Real.rpow_mul (hN_pos n).le]
    have hmul_rpow : (Fintype.card (ι n) : ℝ) ^ ((2 : ℕ) : ℝ) *
        (Fintype.card (ι n) : ℝ) ^ (-k * ((2 : ℕ) : ℝ)) =
        (Fintype.card (ι n) : ℝ) ^ (2 - 2 * k) := by
      rw [← Real.rpow_add (hN_pos n)]
      congr 1; norm_num; ring
    rw [div_div, hmul_rpow, div_eq_mul_inv, mul_comm (20 * C)]
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_rpow_neg_of_summable_rpow_inv hk0 hk1 hN_pos hsum
  filter_upwards [eventually_lt_abs_of_summable hprob_summ] with ω hω
  have hΔ_lim : Tendsto (fun n ↦ Δ n ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_lim
      (.of_forall fun _ ↦ abs_nonneg _) (hω.mono fun _ h ↦ h.le)
  have hcast : Tendsto (fun n ↦ ((Δ n ω : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hΔ_lim
  exact hcast.congr fun n ↦ (hadamard_quartic_sub_trace_eq (a n) (hB n) (X n ω)).symm

/-- **Hadamard quartic trace convergence under summable inverse-square dimension schedules.**
Proves Lemma 2 for any dimension sequence satisfying `Summable (fun n ↦ ((Fintype.card (ι n) : ℝ)
^ 2)⁻¹)` using fixed tolerances `ε_m = (m + 1)⁻¹` and Borel–Cantelli. -/
theorem tendsto_ae_hadamard_quartic_sub_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {X : ∀ n, Ω → ι n → ℂ} {a : ∀ n, ι n → ℝ} {B : ∀ n, Matrix (ι n) (ι n) ℂ} {C : ℝ}
    (hd : Summable (fun n ↦ ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹))
    (hB : ∀ n, (B n).PosSemidef) (hbound : ∀ n i, a n i ^ 2 * ((B n i i).re) ^ 4 ≤ C)
    (hX : ∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : ι n → ℂ)
      (((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) • (1 : Matrix (ι n) (ι n) ℂ))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (X n ω) ⬝ᵥ ((CFC.sqrt (B n) * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙
        (CFC.sqrt (B n) * Matrix.vecMulVec (X n ω) (star (X n ω)) * CFC.sqrt (B n))) *
        CFC.sqrt (B n)) *ᵥ X n ω) -
      (2 / ((Fintype.card (ι n) : ℝ) : ℂ) ^ 2) *
        (B n * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙ B n)).trace) atTop (𝓝 0) := by
  let Δ : ℕ → Ω → ℝ := fun n ω ↦ (1 / (Fintype.card (ι n) : ℝ) ^ 2) *
    ∑ i, a n i *
      (‖((Real.sqrt (Fintype.card (ι n) : ℝ) : ℂ) • (CFC.sqrt (B n) *ᵥ X n ω)) i‖ ^ 4 -
        2 * ((B n i i).re) ^ 2)
  have hae_eps (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Δ n ω| < (m + 1 : ℝ)⁻¹ := by
    set ε : ℝ := (m + 1 : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    refine eventually_lt_abs_of_summable ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (hd.mul_left ((ε ^ 2)⁻¹ * (20 * max C 0)))
    by_cases hn : Fintype.card (ι n) = 0
    · have hempty : IsEmpty (ι n) := Fintype.card_eq_zero_iff.mp hn
      have hE_empty : {ω | ε ≤ |Δ n ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Δ,
          Finset.univ_eq_empty, Finset.sum_empty, mul_zero, abs_zero]
        exact hε
      rw [hE_empty, measureReal_empty]
      positivity
    · have hC_nn : 0 ≤ C := by
        obtain ⟨i0⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
        exact le_trans (mul_nonneg (sq_nonneg _) (pow_nonneg
          (RCLike.nonneg_iff.mp ((hB n).diag_nonneg (i := i0))).1 4)) (hbound n i0)
      have hdiv := measureReal_hadamard_quartic_gap_ge_le (a n) (hB n) (hX n) hε (hbound n)
      exact hdiv.trans_eq (by rw [max_eq_left hC_nn, div_eq_mul_inv, div_eq_mul_inv]; ring)
  filter_upwards [ae_all_iff.mpr hae_eps] with ω hω
  have hΔ_lim : Tendsto (fun n ↦ Δ n ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    rcases eventually_atTop.mp (hω m) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hN₀ n hn).trans (by simpa [one_div, Nat.cast_add, Nat.cast_one] using hm)
  have hcast : Tendsto (fun n ↦ ((Δ n ω : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hΔ_lim
  exact hcast.congr fun n ↦ (hadamard_quartic_sub_trace_eq (a n) (hB n) (X n ω)).symm

/-- `vecMulVec (CFC.sqrt (B n) *ᵥ X n ω)` specialization of
`tendsto_ae_hadamard_quartic_sub_trace` for `QN_{4,u}` (Eq. (500)). -/
theorem tendsto_ae_hadamard_quartic_vecMulVec_sub_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {X : ∀ n, Ω → ι n → ℂ} {a : ∀ n, ι n → ℝ}
    {B : ∀ n, Matrix (ι n) (ι n) ℂ} {C : ℝ}
    (hd : Summable (fun n ↦ ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹))
    (hB : ∀ n, (B n).PosSemidef) (hbound : ∀ n i, a n i ^ 2 * ((B n i i).re) ^ 4 ≤ C)
    (hX : ∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : ι n → ℂ)
      (((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) • (1 : Matrix (ι n) (ι n) ℂ))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (CFC.sqrt (B n) *ᵥ X n ω) ⬝ᵥ
        ((Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙
          Matrix.vecMulVec (CFC.sqrt (B n) *ᵥ X n ω) (star (CFC.sqrt (B n) *ᵥ X n ω))) *ᵥ
          (CFC.sqrt (B n) *ᵥ X n ω)) -
      (2 / ((Fintype.card (ι n) : ℝ) : ℂ) ^ 2) *
        (B n * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙ B n)).trace) atTop (𝓝 0) := by
  filter_upwards [tendsto_ae_hadamard_quartic_sub_trace hd hB hbound hX] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [quartic_hadamard_eq_vecMulVec (fun i ↦ (a n i : ℂ)) (B n) (X n ω)]

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm specialization of `tendsto_ae_hadamard_quartic_sub_trace` matching Lemma 2
(Section 3, L436–445). -/
theorem tendsto_ae_hadamard_quartic_sub_trace_opNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {X : ∀ n, Ω → ι n → ℂ} {a : ∀ n, ι n → ℝ}
    {B : ∀ n, Matrix (ι n) (ι n) ℂ} {KA KB : ℝ}
    (hd : Summable (fun n ↦ ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹))
    (hB : ∀ n, (B n).PosSemidef)
    (hA_op : ∀ n, ‖Matrix.diagonal (fun i ↦ (a n i : ℂ))‖ ≤ KA)
    (hB_op : ∀ n, ‖B n‖ ≤ KB)
    (hX : ∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : ι n → ℂ)
      (((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) • (1 : Matrix (ι n) (ι n) ℂ))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (X n ω) ⬝ᵥ ((CFC.sqrt (B n) * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙
        (CFC.sqrt (B n) * Matrix.vecMulVec (X n ω) (star (X n ω)) * CFC.sqrt (B n))) *
        CFC.sqrt (B n)) *ᵥ X n ω) -
      (2 / ((Fintype.card (ι n) : ℝ) : ℂ) ^ 2) *
        (B n * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙ B n)).trace) atTop (𝓝 0) :=
  tendsto_ae_hadamard_quartic_sub_trace hd hB
    (fun n ↦ sq_mul_re_diag_pow_four_le_of_l2_opNorm (a n) (hB n) (hA_op n) (hB_op n)) hX

open scoped Matrix.Norms.L2Operator in
/-- `Fin (n + 1)` specialization of `tendsto_ae_hadamard_quartic_sub_trace_opNorm`. -/
theorem tendsto_ae_hadamard_quartic_sub_trace_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → Fin (n + 1) → ℂ} {a : ∀ n, Fin (n + 1) → ℝ}
    {B : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {KA KB : ℝ}
    (hB : ∀ n, (B n).PosSemidef)
    (hA_op : ∀ n, ‖Matrix.diagonal (fun i ↦ (a n i : ℂ))‖ ≤ KA)
    (hB_op : ∀ n, ‖B n‖ ≤ KB)
    (hX : ∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ)
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (X n ω) ⬝ᵥ ((CFC.sqrt (B n) * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙
        (CFC.sqrt (B n) * Matrix.vecMulVec (X n ω) (star (X n ω)) * CFC.sqrt (B n))) *
        CFC.sqrt (B n)) *ᵥ X n ω) -
      (2 / (((n + 1 : ℕ) : ℝ) : ℂ) ^ 2) *
        (B n * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙ B n)).trace) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ ↦ ((Fintype.card (Fin (n + 1)) : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Fintype.card_fin, one_div, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr h2
  simpa only [Fintype.card_fin] using tendsto_ae_hadamard_quartic_sub_trace_opNorm
    (ι := fun n ↦ Fin (n + 1)) hsum hB hA_op hB_op
    (fun n ↦ by simpa only [Fintype.card_fin] using hX n)

open scoped Matrix.Norms.L2Operator in
/-- Non-vacuity witness for Lemma 2 on `Fin (n + 1)` with non-scalar positive diagonal `A n`
and non-scalar positive semidefinite `B n`. -/
theorem exists_hadamard_quartic_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ n, Ω → Fin (n + 1) → ℂ) (a : ∀ n, Fin (n + 1) → ℝ)
      (B : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      (∀ n i, 0 < a n i) ∧ (∀ n, (B n).PosSemidef) ∧
      (∀ n, ‖Matrix.diagonal (fun i ↦ (a n i : ℂ))‖ = 2) ∧ (∀ n, ‖B n‖ = 3) ∧
      (∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ)
        ((((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) P) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦
        star (X n ω) ⬝ᵥ ((CFC.sqrt (B n) * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙
          (CFC.sqrt (B n) * Matrix.vecMulVec (X n ω) (star (X n ω)) * CFC.sqrt (B n))) *
          CFC.sqrt (B n)) *ᵥ X n ω) -
        (2 / (((n + 1 : ℕ) : ℝ) : ℂ) ^ 2) *
          (B n * (Matrix.diagonal (fun i ↦ (a n i : ℂ)) ⊙ B n)).trace) atTop (𝓝 0) := by
  let Ω := ∀ n : ℕ, Fin (n + 1) → ℂ
  let μ : ∀ n : ℕ, Measure (Fin (n + 1) → ℂ) := fun n ↦
    properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ)
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
  let P : Measure Ω := Measure.infinitePi μ
  let X : ∀ n, Ω → Fin (n + 1) → ℂ := fun n ω ↦ ω n
  let a : ∀ n, Fin (n + 1) → ℝ := fun _ i ↦ if i.1 % 2 = 0 then 2 else 1
  let B : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ ↦
    Matrix.diagonal (fun i ↦ if i.1 % 2 = 0 then (3 : ℂ) else 2)
  have ha_pos : ∀ n i, 0 < a n i := fun _ i ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hB_psd : ∀ n, (B n).PosSemidef := fun _ ↦ by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> rw [RCLike.nonneg_iff] <;> exact ⟨by norm_num, by simp⟩
  have hA_op : ∀ n, ‖Matrix.diagonal (fun i ↦ (a n i : ℂ))‖ = 2 := fun n ↦ by
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hsup : Finset.univ.sup (fun i : Fin (n + 1) ↦ ‖(a n i : ℂ)‖₊) = 2 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · dsimp only [a]; split_ifs <;> norm_num
      · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin (n + 1))))
        simp [a]
    exact congrArg NNReal.toReal hsup
  have hB_op : ∀ n, ‖B n‖ = 3 := fun n ↦ by
    dsimp only [B]
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hsup : Finset.univ.sup (fun i : Fin (n + 1) ↦
        ‖if i.1 % 2 = 0 then (3 : ℂ) else 2‖₊) = 3 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · split_ifs <;> norm_num
      · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin (n + 1))))
        simp
    exact congrArg NNReal.toReal hsup
  have hlaw : ∀ n, HasLaw (X n) (μ n) P := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval μ n⟩
  exact ⟨Ω, inferInstance, P, inferInstance, X, a, B, ha_pos, hB_psd, hA_op, hB_op, hlaw,
    tendsto_ae_hadamard_quartic_sub_trace_nat hB_psd
      (fun n ↦ (hA_op n).le) (fun n ↦ (hB_op n).le) hlaw⟩

end AlmostSureConvergence

end Papers.arxiv_2610_04776
