module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianlong Lu, "The Type-I Seesaw as a
   Relativistic Fermionic Proximity Effect: Spectral Moments, EFT Consistency, and
   Sterile-Sector Reconstruction", arXiv:2609.00888 (v1), https://arxiv.org/abs/2609.00888.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00888.HankelPositivity
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Common Recurrence and Sterile-Sector Reconstruction

This module formalizes Section 6 (`eq:Sn`--`eq:aggregate-residue`) and the recurrence and
cross-residue covariance results of Appendix B of `arXiv:2609.00888v1` under standard Lean axioms:

1. **Anomalous residue representation and support polynomial (`eq:Sn`, `eq:Ppoly`)**:
   the complex-symmetric anomalous residues `anomalousResidue M Y i = M_i⁻¹ (y_i y_iᵀ)`, the
   support-point decomposition `A_n = ∑_i x_iⁿ S_i`, and the monic support polynomial
   `supportPolynomial x = ∏_{j=1}^K (t - x_j)`.
2. **Common annihilating recurrence and active-flavor covariance (Proposition 1,
   `eq:common-recurrence`, Appendix B)**: simultaneous annihilation of both `A_n` and `B_n` by
   `supportPolynomial x` whenever every coupled sterile state has `x_i ∈ Set.range x`, and
   active-flavor congruence/similarity invariance of scalar annihilating recurrences.
3. **Block matrix-pencil generalized eigenproblem and Vandermonde residue recovery (`eq:pencil`--
   `eq:residue-fit`)**: block-Vandermonde factorizations `H_0 = W_r W_rᴴ` and `H_1 = W_r Λ W_rᴴ`,
   characterization of generalized eigenvectors `H_1 v = λ H_0 v` under observability
   `Function.Injective W_r.mulVec`, inverse-square-root mass reconstruction `M_j = x_j^{-1/2}`,
   and unique Vandermonde recovery of Hermitian and complex-symmetric matrix residues.
4. **Normal--anomalous residue compatibility (`eq:isolated-residues`--`eq:aggregate-residue`,
   Appendix B)**: the isolated nondegenerate pole identity `S_i S_iᴴ = M_i² Tr(R_i) R_i` with its
   active-flavor unitary covariance, and the degenerate-cluster `2 × 2` block residue matrix
   `aggregateResidueMatrix` with its Nambu Gram decomposition, positive semidefiniteness, and
   multiplicity rank upper bound.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00888

open scoped Matrix ComplexOrder

/-! ### 1. Anomalous Residue Representation (`eq:Sn`) and Support Polynomial (`eq:Ppoly`) -/

section ResiduesAndPolynomial

variable {α ι : Type*}

/-- Complex-symmetric anomalous matrix residue `S_i = M_i⁻¹ (y_i y_iᵀ)` in the Stieltjes-like
representation of the lepton-number-violating moment tower (`eq:Sn`). -/
def anomalousResidue (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) : Matrix α α ℂ :=
  (((1 / M i : ℝ)) : ℂ) • Matrix.vecMulVec (Y.col i) (Y.col i)

/-- Definitional characterization of `anomalousResidue`. -/
theorem anomalousResidue_def (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) :
    anomalousResidue M Y i =
      (((1 / M i : ℝ)) : ℂ) • Matrix.vecMulVec (Y.col i) (Y.col i) :=
  rfl

/-- Entrywise formula for `anomalousResidue`. -/
@[simp, grind =]
theorem anomalousResidue_apply (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) (a b : α) :
    anomalousResidue M Y i a b = (((1 / M i : ℝ)) : ℂ) * Y a i * Y b i := by
  simp [anomalousResidue, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Every individual anomalous matrix residue is complex symmetric: `S_iᵀ = S_i` (`eq:Sn`). -/
theorem anomalousResidue_transpose (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) :
    (anomalousResidue M Y i)ᵀ = anomalousResidue M Y i := by
  ext a b
  simp only [Matrix.transpose_apply, anomalousResidue_apply]
  ring

/-- Representation of the anomalous moment tower on the Stieltjes support points `x_i = M_i⁻²`:
`A_n = ∑_i x_iⁿ S_i` (`eq:Sn`). -/
theorem anomalousMoment_eq_sum_support [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    anomalousMoment M Y n =
      ∑ i, (((supportPoint M i) ^ n : ℝ) : ℂ) • anomalousResidue M Y i := by
  ext a b
  simp only [anomalousMoment_apply, Matrix.sum_apply, Matrix.smul_apply, anomalousResidue_apply,
    supportPoint_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← pow_mul, one_div, one_div, inv_pow, ← mul_inv, pow_succ]

/-- Monic support polynomial `P(t) = ∏_{j=1}^K (t - x_j)` vanishing at the distinct visible
Stieltjes support points `x_1, …, x_K` (`eq:Ppoly`). -/
def supportPolynomial {K : ℕ} (x : Fin K → ℝ) : Polynomial ℝ :=
  ∏ j : Fin K, (Polynomial.X - Polynomial.C (x j))

/-- Definitional characterization of `supportPolynomial`. -/
theorem supportPolynomial_def {K : ℕ} (x : Fin K → ℝ) :
    supportPolynomial x = ∏ j : Fin K, (Polynomial.X - Polynomial.C (x j)) :=
  rfl

/-- The support polynomial `P(t) = ∏_{j=1}^K (t - x_j)` is monic (`eq:Ppoly`). -/
theorem supportPolynomial_monic {K : ℕ} (x : Fin K → ℝ) :
    (supportPolynomial x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (x j)

/-- The degree of `supportPolynomial x` equals the number of support points `K` (`eq:Ppoly`). -/
theorem supportPolynomial_natDegree {K : ℕ} (x : Fin K → ℝ) :
    (supportPolynomial x).natDegree = K := by
  rw [supportPolynomial_def,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (x j)]
  simp

/-- `supportPolynomial x` vanishes at every support point `x j` (`eq:Ppoly`). -/
theorem supportPolynomial_eval_eq_zero {K : ℕ} (x : Fin K → ℝ) (j : Fin K) :
    (supportPolynomial x).eval (x j) = 0 := by
  rw [supportPolynomial_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Coefficient expansion of `supportPolynomial x` evaluated at `t : ℝ` (`eq:Ppoly`). -/
theorem supportPolynomial_eval_eq_sum {K : ℕ} (x : Fin K → ℝ) (t : ℝ) :
    (supportPolynomial x).eval t =
      ∑ l ∈ Finset.range (K + 1), (supportPolynomial x).coeff l * t ^ l := by
  rw [Polynomial.eval_eq_sum_range']
  rw [supportPolynomial_natDegree]
  exact Nat.lt_succ_self K

end ResiduesAndPolynomial

/-! ### 2. Common Annihilating Recurrence (Proposition 1) and Appendix B Covariance -/

section CommonRecurrence

variable {α ι : Type*}

private lemma sum_support_annihilated_by_supportPolynomial [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (R : ι → Matrix α α ℂ)
    (hR0 : ∀ i, Y.col i = 0 → R i = 0)
    {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ i, Y.col i ≠ 0 → supportPoint M i ∈ Set.range x) (n : ℕ) :
    ∑ l ∈ Finset.range (K + 1),
      (((supportPolynomial x).coeff l : ℝ) : ℂ) •
        (∑ i, (((supportPoint M i) ^ (n + l) : ℝ) : ℂ) • R i) = 0 := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hy : Y.col i = 0
  · simp [hR0 i hy]
  · obtain ⟨j, hj⟩ := hx i hy
    have heval : (supportPolynomial x).eval (supportPoint M i) = 0 := by
      rw [← hj]
      exact supportPolynomial_eval_eq_zero x j
    have hterm :
        ∑ l ∈ Finset.range (K + 1),
          (((supportPolynomial x).coeff l : ℝ) : ℂ) •
            (((supportPoint M i) ^ (n + l) : ℝ) : ℂ) • R i =
          ((((supportPolynomial x).eval (supportPoint M i) *
            (supportPoint M i) ^ n : ℝ)) : ℂ) • R i := by
      rw [supportPolynomial_eval_eq_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      rw [pow_add]
      ring
    rw [hterm, heval, zero_mul, Complex.ofReal_zero, zero_smul]

/-- **Proposition 1 (anomalous tower)**: whenever every coupled sterile state (`Y.col i ≠ 0`) has
`supportPoint M i ∈ Set.range x`, the support polynomial annihilates the anomalous moment tower
`∑_{l=0}^K p_l A_{n+l} = 0` for all `n ≥ 0` (`eq:common-recurrence`). -/
theorem anomalousMoment_annihilated_by_supportPolynomial [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ i, Y.col i ≠ 0 → supportPoint M i ∈ Set.range x) (n : ℕ) :
    ∑ l ∈ Finset.range (K + 1),
      (((supportPolynomial x).coeff l : ℝ) : ℂ) • anomalousMoment M Y (n + l) = 0 := by
  simp_rw [anomalousMoment_eq_sum_support]
  refine sum_support_annihilated_by_supportPolynomial M Y (anomalousResidue M Y) (fun i hy ↦ ?_)
    hx n
  simp [anomalousResidue_def, hy]

/-- **Proposition 1 (normal tower)**: whenever every coupled sterile state (`Y.col i ≠ 0`) has
`supportPoint M i ∈ Set.range x`, the support polynomial annihilates the normal moment tower
`∑_{l=0}^K p_l B_{n+l} = 0` for all `n ≥ 0` (`eq:common-recurrence`). -/
theorem normalMoment_annihilated_by_supportPolynomial [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ i, Y.col i ≠ 0 → supportPoint M i ∈ Set.range x) (n : ℕ) :
    ∑ l ∈ Finset.range (K + 1),
      (((supportPolynomial x).coeff l : ℝ) : ℂ) • normalMoment M Y (n + l) = 0 := by
  simp_rw [normalMoment_eq_sum_support]
  refine sum_support_annihilated_by_supportPolynomial M Y (normalResidue M Y) (fun i hy ↦ ?_)
    hx n
  simp [normalResidue_def, hy]

/-- Active-flavor congruence covariance of scalar annihilating recurrences (`Appendix B`):
if `∑_{l=0}^K c_l A_{n+l} = 0`, then `∑_{l=0}^K c_l (V_Lᴴ A_{n+l} V_Lᵀ) = 0`. -/
theorem recurrence_conjTranspose_mul_transpose [Fintype α]
    (c : ℕ → ℂ) (A : ℕ → Matrix α α ℂ) (V_L : Matrix α α ℂ) (K n : ℕ)
    (hrec : ∑ l ∈ Finset.range (K + 1), c l • A (n + l) = 0) :
    ∑ l ∈ Finset.range (K + 1), c l • (V_Lᴴ * A (n + l) * V_Lᵀ) = 0 := by
  have hterm : ∀ l : ℕ,
      c l • (V_Lᴴ * A (n + l) * V_Lᵀ) = V_Lᴴ * (c l • A (n + l)) * V_Lᵀ := by
    intro l
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [Finset.sum_congr rfl (fun l _ ↦ hterm l), ← Matrix.sum_mul, ← Matrix.mul_sum, hrec,
    Matrix.mul_zero, Matrix.zero_mul]

/-- Active-flavor conjugate-congruence covariance of scalar annihilating recurrences (`Appendix B`):
if `∑_{l=0}^K c_l A_{n+l} = 0`, then `∑_{l=0}^K c_l (V_Lᴴ A_{n+l} V_L^*) = 0`. -/
theorem recurrence_conjTranspose_mul_map_star {β : Type*} [Fintype α]
    (c : ℕ → ℂ) (A : ℕ → Matrix α α ℂ) (V_L : Matrix α β ℂ) (K n : ℕ)
    (hrec : ∑ l ∈ Finset.range (K + 1), c l • A (n + l) = 0) :
    ∑ l ∈ Finset.range (K + 1), c l • (V_Lᴴ * A (n + l) * V_L.map star) = 0 := by
  have hterm : ∀ l : ℕ,
      c l • (V_Lᴴ * A (n + l) * V_L.map star) = V_Lᴴ * (c l • A (n + l)) * V_L.map star := by
    intro l
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [Finset.sum_congr rfl (fun l _ ↦ hterm l), ← Matrix.sum_mul, ← Matrix.mul_sum, hrec,
    Matrix.mul_zero, Matrix.zero_mul]

/-- Active-flavor similarity/congruence covariance of scalar annihilating recurrences
(`Appendix B`): if `∑_{l=0}^K c_l A_{n+l} = 0`, then `∑_{l=0}^K c_l (V_Lᴴ A_{n+l} V_L) = 0`. -/
theorem recurrence_conjTranspose_mul {β : Type*} [Fintype α]
    (c : ℕ → ℂ) (A : ℕ → Matrix α α ℂ) (V_L : Matrix α β ℂ) (K n : ℕ)
    (hrec : ∑ l ∈ Finset.range (K + 1), c l • A (n + l) = 0) :
    ∑ l ∈ Finset.range (K + 1), c l • (V_Lᴴ * A (n + l) * V_L) = 0 := by
  have hterm : ∀ l : ℕ,
      c l • (V_Lᴴ * A (n + l) * V_L) = V_Lᴴ * (c l • A (n + l)) * V_L := by
    intro l
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [Finset.sum_congr rfl (fun l _ ↦ hterm l), ← Matrix.sum_mul, ← Matrix.mul_sum, hrec,
    Matrix.mul_zero, Matrix.zero_mul]

/-- Under active-flavor rotation `Y ↦ V_Lᴴ * Y`, the transformed anomalous moment tower
`anomalousMoment M (V_Lᴴ * Y)` obeys the same support-polynomial recurrence (`Appendix B`). -/
theorem anomalousMoment_conjTranspose_mul_annihilated {β : Type*} [Fintype α] [Fintype ι]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ i, Y.col i ≠ 0 → supportPoint M i ∈ Set.range x) (n : ℕ) :
    ∑ l ∈ Finset.range (K + 1),
      (((supportPolynomial x).coeff l : ℝ) : ℂ) •
        anomalousMoment M (V_Lᴴ * Y) (n + l) = 0 := by
  simp_rw [anomalousMoment_conjTranspose_mul]
  exact recurrence_conjTranspose_mul_map_star _ _ V_L K n
    (anomalousMoment_annihilated_by_supportPolynomial M Y hx n)

/-- Under active-flavor rotation `Y ↦ V_Lᴴ * Y`, the transformed normal moment tower
`normalMoment M (V_Lᴴ * Y)` obeys the same support-polynomial recurrence (`Appendix B`). -/
theorem normalMoment_conjTranspose_mul_annihilated {β : Type*} [Fintype α] [Fintype ι]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ i, Y.col i ≠ 0 → supportPoint M i ∈ Set.range x) (n : ℕ) :
    ∑ l ∈ Finset.range (K + 1),
      (((supportPolynomial x).coeff l : ℝ) : ℂ) •
        normalMoment M (V_Lᴴ * Y) (n + l) = 0 := by
  simp_rw [normalMoment_conjTranspose_mul]
  exact recurrence_conjTranspose_mul _ _ V_L K n
    (normalMoment_annihilated_by_supportPolynomial M Y hx n)

end CommonRecurrence

/-! ### 3. Block Matrix-Pencil Generalized Eigenproblem and Vandermonde Fit
(`eq:pencil`--`eq:residue-fit`) -/

section MatrixPencilAndVandermonde

variable {α β ι : Type*}

/-- Unshifted block-Hankel matrix `H_0 = [B_{a+b}]_{a,b=0}^r` in the matrix pencil (`eq:pencil`). -/
def pencilH0 (B : ℕ → Matrix α α ℂ) (r : ℕ) :
    Matrix (Fin (r + 1) × α) (Fin (r + 1) × α) ℂ :=
  shiftedBlockHankel B r 0

/-- Definitional characterization of `pencilH0`. -/
theorem pencilH0_def (B : ℕ → Matrix α α ℂ) (r : ℕ) :
    pencilH0 B r = shiftedBlockHankel B r 0 :=
  rfl

/-- Entrywise formula for `pencilH0`. -/
@[simp, grind =]
theorem pencilH0_apply (B : ℕ → Matrix α α ℂ) (r : ℕ) (p q : Fin (r + 1) × α) :
    pencilH0 B r p q = B (p.1.val + q.1.val) p.2 q.2 := by
  simp [pencilH0]

/-- Shifted block-Hankel matrix `H_1 = [B_{a+b+1}]_{a,b=0}^r` in the matrix pencil (`eq:pencil`). -/
def pencilH1 (B : ℕ → Matrix α α ℂ) (r : ℕ) :
    Matrix (Fin (r + 1) × α) (Fin (r + 1) × α) ℂ :=
  shiftedBlockHankel B r 1

/-- Definitional characterization of `pencilH1`. -/
theorem pencilH1_def (B : ℕ → Matrix α α ℂ) (r : ℕ) :
    pencilH1 B r = shiftedBlockHankel B r 1 :=
  rfl

/-- Entrywise formula for `pencilH1`. -/
@[simp, grind =]
theorem pencilH1_apply (B : ℕ → Matrix α α ℂ) (r : ℕ) (p q : Fin (r + 1) × α) :
    pencilH1 B r p q = B (p.1.val + q.1.val + 1) p.2 q.2 :=
  rfl

/-- Sterile mass reconstructed from a positive support point `x > 0`: `M = x^{-1/2}`
(`eq:massrecon`). -/
def reconstructedMass (x : ℝ) : ℝ :=
  (Real.sqrt x)⁻¹

/-- Definitional characterization of `reconstructedMass`. -/
theorem reconstructedMass_def (x : ℝ) :
    reconstructedMass x = (Real.sqrt x)⁻¹ :=
  rfl

/-- A strictly positive support point `x > 0` yields a strictly positive reconstructed mass. -/
theorem reconstructedMass_pos {x : ℝ} (hx : 0 < x) :
    0 < reconstructedMass x :=
  inv_pos.mpr (Real.sqrt_pos.mpr hx)

/-- Applying `reconstructedMass` to `supportPoint M i = M_i⁻²` recovers `M_i` whenever `M_i > 0`
(`eq:massrecon`). -/
theorem reconstructedMass_supportPoint {M : ι → ℝ} {i : ι} (hM : 0 < M i) :
    reconstructedMass (supportPoint M i) = M i := by
  rw [reconstructedMass_def, supportPoint_def, Real.sqrt_sq (inv_nonneg.mpr hM.le), inv_inv]

/-- Squaring the inverse of `reconstructedMass x` recovers `x` whenever `0 ≤ x`. -/
theorem inv_sq_reconstructedMass {x : ℝ} (hx : 0 ≤ x) :
    (reconstructedMass x)⁻¹ ^ 2 = x := by
  rw [reconstructedMass_def, inv_inv, Real.sq_sqrt hx]

/-- Block-Vandermonde factor `W_r = [v_r(x_1) ⊗ L_1  ⋯  v_r(x_K) ⊗ L_K]` (`eq:Wr`) for
residue factorizations `R_j = L_j L_jᴴ`. -/
def blockVandermondeFactor {K : ℕ} (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ) (r : ℕ) :
    Matrix (Fin (r + 1) × α) (Fin K × β) ℂ :=
  Matrix.of fun p q ↦ (((x q.1) ^ p.1.val : ℝ) : ℂ) * L q.1 p.2 q.2

/-- Definitional characterization of `blockVandermondeFactor`. -/
theorem blockVandermondeFactor_def {K : ℕ} (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ) (r : ℕ) :
    blockVandermondeFactor x L r =
      Matrix.of fun p q ↦ (((x q.1) ^ p.1.val : ℝ) : ℂ) * L q.1 p.2 q.2 :=
  rfl

/-- Entrywise formula for `blockVandermondeFactor`. -/
@[simp, grind =]
theorem blockVandermondeFactor_apply {K : ℕ} (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ) (r : ℕ)
    (p : Fin (r + 1) × α) (q : Fin K × β) :
    blockVandermondeFactor x L r p q = (((x q.1) ^ p.1.val : ℝ) : ℂ) * L q.1 p.2 q.2 :=
  rfl

/-- Factorization `H_0 = W_r W_rᴴ` for a moment sequence `B_n = ∑_j x_jⁿ (L_j L_jᴴ)`
(`eq:pencil`, `eq:Wr`). -/
theorem pencilH0_eq_mul_conjTranspose [Fintype β] {K : ℕ} (B : ℕ → Matrix α α ℂ)
    (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ)
    (hB : ∀ n, B n = ∑ j : Fin K, (((x j) ^ n : ℝ) : ℂ) • (L j * (L j)ᴴ)) (r : ℕ) :
    pencilH0 B r = blockVandermondeFactor x L r * (blockVandermondeFactor x L r)ᴴ := by
  ext p p'
  simp only [pencilH0_apply, hB, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, blockVandermondeFactor_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal, Fintype.sum_prod_type, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hpow :
      (((x j) ^ (p.1.val + p'.1.val) : ℝ) : ℂ) =
      (((x j) ^ p.1.val : ℝ) : ℂ) * (((x j) ^ p'.1.val : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, pow_add]
  rw [hpow]
  ring

/-- Factorization `H_1 = W_r diag(x_1 I, …, x_K I) W_rᴴ` for a moment sequence
`B_n = ∑_j x_jⁿ (L_j L_jᴴ)` (`eq:pencil`, `eq:Wr`). -/
theorem pencilH1_eq_mul_diagonal_mul_conjTranspose [Fintype β] [DecidableEq β] {K : ℕ}
    (B : ℕ → Matrix α α ℂ) (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ)
    (hB : ∀ n, B n = ∑ j : Fin K, (((x j) ^ n : ℝ) : ℂ) • (L j * (L j)ᴴ)) (r : ℕ) :
    pencilH1 B r =
      blockVandermondeFactor x L r *
        Matrix.diagonal (fun q : Fin K × β ↦ (x q.1 : ℂ)) *
        (blockVandermondeFactor x L r)ᴴ := by
  ext p p'
  simp only [pencilH1_apply, hB, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, blockVandermondeFactor_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal, Fintype.sum_prod_type, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [Prod.mk.injEq, true_and]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      have hpow :
          (((x j) ^ (p.1.val + p'.1.val + 1) : ℝ) : ℂ) =
          (((x j) ^ p.1.val : ℝ) : ℂ) * (x j : ℂ) * (((x j) ^ p'.1.val : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, pow_add, pow_add, pow_one]
        congr 1
        ring
      rw [hpow]
      ring
    · intro b' _ hb'
      simp only [hb', ↓reduceIte, mul_zero]
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    simp only [Prod.mk.injEq, hj', false_and, ↓reduceIte, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma conjTranspose_mul_self_posDef_of_injective_mulVec
    {m n : Type*} [Fintype m] [Fintype n] {W : Matrix m n ℂ}
    (hinj : Function.Injective W.mulVec) :
    (Wᴴ * W).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · have hwc_ne : W *ᵥ c ≠ 0 := by
      intro h0
      exact hc (hinj (by simpa [Matrix.mulVec_zero] using h0))
    have hstar_vecMul : star c ᵥ* Wᴴ = star (W *ᵥ c) := by
      ext p
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have hdot :
        star c ⬝ᵥ ((Wᴴ * W) *ᵥ c) = ((∑ p : m, Complex.normSq ((W *ᵥ c) p) : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar_vecMul]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm ((starRingEnd ℂ) _),
        Complex.mul_conj, Complex.ofReal_sum]
    rw [hdot, Complex.pos_iff]
    refine ⟨?_, Complex.ofReal_im (∑ p : m, Complex.normSq ((W *ᵥ c) p))⟩
    rw [Complex.ofReal_re]
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hwc_ne
    exact Finset.sum_pos' (fun p _ ↦ Complex.normSq_nonneg _)
      ⟨p₀, Finset.mem_univ p₀, Complex.normSq_pos.mpr hp₀⟩

/-- **Generalized eigenproblem characterization (`eq:geneig`)**: under the observability condition
`Function.Injective W_r.mulVec` (`eq:observability`), a vector `v = W_r *ᵥ c` in the range of
`W_r` satisfies `H_1 v = λ H_0 v` if and only if `(W_rᴴ *ᵥ v)` is supported solely on indices
`(j, b)` with `x_j = λ`. -/
theorem pencilH1_mulVec_eq_iff [Fintype α] [Fintype β] {K : ℕ}
    (B : ℕ → Matrix α α ℂ) (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ)
    (hB : ∀ n, B n = ∑ j : Fin K, (((x j) ^ n : ℝ) : ℂ) • (L j * (L j)ᴴ)) (r : ℕ)
    (hobs : Function.Injective (blockVandermondeFactor x L r).mulVec)
    (c : Fin K × β → ℂ) (lam : ℝ) :
    let W := blockVandermondeFactor x L r
    pencilH1 B r *ᵥ (W *ᵥ c) = (lam : ℂ) • (pencilH0 B r *ᵥ (W *ᵥ c)) ↔
      ∀ q : Fin K × β, (Wᴴ *ᵥ (W *ᵥ c)) q ≠ 0 → x q.1 = lam := by
  classical
  dsimp only
  set W := blockVandermondeFactor x L r
  set D : Matrix (Fin K × β) (Fin K × β) ℂ :=
    Matrix.diagonal (fun q : Fin K × β ↦ (x q.1 : ℂ))
  have hH0 : pencilH0 B r = W * Wᴴ := pencilH0_eq_mul_conjTranspose B x L hB r
  have hH1 : pencilH1 B r = W * D * Wᴴ :=
    pencilH1_eq_mul_diagonal_mul_conjTranspose B x L hB r
  have hlhs : pencilH1 B r *ᵥ (W *ᵥ c) = W *ᵥ (D *ᵥ (Wᴴ *ᵥ (W *ᵥ c))) := by
    rw [hH1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hrhs : (lam : ℂ) • (pencilH0 B r *ᵥ (W *ᵥ c)) = W *ᵥ ((lam : ℂ) • (Wᴴ *ᵥ (W *ᵥ c))) := by
    rw [hH0, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  rw [hlhs, hrhs, hobs.eq_iff]
  constructor
  · intro heq q hq
    have hq_eq := congrFun heq q
    simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hq_eq
    have hcx : (x q.1 : ℂ) = (lam : ℂ) := mul_right_cancel₀ hq hq_eq
    exact Complex.ofReal_injective hcx
  · intro hsupp
    ext q
    simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hq : (Wᴴ *ᵥ (W *ᵥ c)) q = 0
    · simp [hq]
    · rw [hsupp q hq]

/-- Construction of generalized eigenvectors in `Ran(W_r)` for every coefficient vector `c`
supported on `{q | x q.1 = lam}`, establishing multiplicity equal to the block-column count at
support `lam` (`eq:geneig`). -/
theorem pencil_eigenvector_of_support [Fintype α] [Fintype β] [DecidableEq β] {K : ℕ}
    (B : ℕ → Matrix α α ℂ) (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ)
    (hB : ∀ n, B n = ∑ j : Fin K, (((x j) ^ n : ℝ) : ℂ) • (L j * (L j)ᴴ)) (r : ℕ)
    (hobs : Function.Injective (blockVandermondeFactor x L r).mulVec)
    {lam : ℝ} (c : Fin K × β → ℂ) (hc : ∀ q : Fin K × β, c q ≠ 0 → x q.1 = lam) :
    let W := blockVandermondeFactor x L r
    let v := W *ᵥ ((Wᴴ * W)⁻¹ *ᵥ c)
    pencilH1 B r *ᵥ v = (lam : ℂ) • (pencilH0 B r *ᵥ v) ∧ (v = 0 ↔ c = 0) := by
  dsimp only
  set W := blockVandermondeFactor x L r
  have hpos : (Wᴴ * W).PosDef := conjTranspose_mul_self_posDef_of_injective_mulVec hobs
  have hdet : IsUnit (Wᴴ * W).det := hpos.det_pos.ne'.isUnit
  have hmul_inv : (Wᴴ * W) * (Wᴴ * W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hW_cancel : Wᴴ *ᵥ (W *ᵥ ((Wᴴ * W)⁻¹ *ᵥ c)) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · have hiff := pencilH1_mulVec_eq_iff B x L hB r hobs ((Wᴴ * W)⁻¹ *ᵥ c) lam
    dsimp only at hiff
    rw [hiff]
    intro q hq
    rw [hW_cancel] at hq
    exact hc q hq
  · constructor
    · intro hv0
      have hv_inj : (Wᴴ * W)⁻¹ *ᵥ c = 0 := hobs (by simpa [Matrix.mulVec_zero] using hv0)
      have hc0 := congrArg ((Wᴴ * W) *ᵥ ·) hv_inj
      simpa [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] using hc0
    · intro hc0
      simp [hc0, Matrix.mulVec_zero]

/-- Any nontrivial generalized eigenvector `v = W_r *ᵥ c ≠ 0` of `(H_1, H_0)` has its eigenvalue
`lam` in the support set `Set.range x` (`eq:geneig`). -/
theorem pencil_eigenvalue_mem_range [Fintype α] [Fintype β] {K : ℕ}
    (B : ℕ → Matrix α α ℂ) (x : Fin K → ℝ) (L : Fin K → Matrix α β ℂ)
    (hB : ∀ n, B n = ∑ j : Fin K, (((x j) ^ n : ℝ) : ℂ) • (L j * (L j)ᴴ)) (r : ℕ)
    (hobs : Function.Injective (blockVandermondeFactor x L r).mulVec)
    {c : Fin K × β → ℂ} {lam : ℝ}
    (hv_ne : blockVandermondeFactor x L r *ᵥ c ≠ 0)
    (heig : pencilH1 B r *ᵥ (blockVandermondeFactor x L r *ᵥ c) =
      (lam : ℂ) • (pencilH0 B r *ᵥ (blockVandermondeFactor x L r *ᵥ c))) :
    lam ∈ Set.range x := by
  classical
  set W := blockVandermondeFactor x L r
  have hpos : (Wᴴ * W).PosDef := conjTranspose_mul_self_posDef_of_injective_mulVec hobs
  have hdet : IsUnit (Wᴴ * W).det := hpos.det_pos.ne'.isUnit
  have hinv_mul : (Wᴴ * W)⁻¹ * (Wᴴ * W) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hWz_ne : Wᴴ *ᵥ (W *ᵥ c) ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by
      have h1 := congrArg ((Wᴴ * W)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] using h1
    exact hv_ne (by simp [W, hc0, Matrix.mulVec_zero])
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hWz_ne
  have hiff := pencilH1_mulVec_eq_iff B x L hB r hobs c lam
  dsimp only at hiff
  exact ⟨q.1, hiff.mp heig q hq⟩

/-- **Unique Vandermonde residue recovery (`eq:residue-fit`)**: for pairwise distinct support
points (`Function.Injective x`), the first `K` moments uniquely determine the matrix residues. -/
theorem vandermonde_residue_unique {K : ℕ} {x : Fin K → ℝ} (hx : Function.Injective x)
    (R R' : Fin K → Matrix α α ℂ)
    (hfit : ∀ n : Fin K,
      ∑ j : Fin K, (((x j) ^ n.val : ℝ) : ℂ) • R j =
        ∑ j : Fin K, (((x j) ^ n.val : ℝ) : ℂ) • R' j) :
    R = R' := by
  funext j
  ext a b
  have hf : Function.Injective (fun k : Fin K ↦ (x k : ℂ)) :=
    Complex.ofReal_injective.comp hx
  have hfv : ∀ n : Fin K,
      (∑ k : Fin K, (R k a b - R' k a b) * (x k : ℂ) ^ n.val) = 0 := by
    intro n
    have hentry := congrFun (congrFun (hfit n) a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    have hrewrite :
        (∑ k : Fin K, (R k a b - R' k a b) * (x k : ℂ) ^ n.val) =
          (∑ k : Fin K, (((x k) ^ n.val : ℝ) : ℂ) * R k a b) -
            (∑ k : Fin K, (((x k) ^ n.val : ℝ) : ℂ) * R' k a b) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_pow]
      ring
    rw [hrewrite, hentry, sub_self]
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hfv
  exact sub_eq_zero.mp (congrFun hzero j)

/-- Hermitian preservation under Vandermonde residue recovery (`eq:residue-fit`): if the moments
`M_0, …, M_{K-1}` are Hermitian and `x` is injective, the recovered residues `R_j` are
automatically Hermitian (`R_jᴴ = R_j`). -/
theorem vandermonde_residue_isHermitian {K : ℕ} {x : Fin K → ℝ} (hx : Function.Injective x)
    (M : Fin K → Matrix α α ℂ) (R : Fin K → Matrix α α ℂ)
    (hM : ∀ n : Fin K, (M n).IsHermitian)
    (hfit : ∀ n : Fin K, M n = ∑ j : Fin K, (((x j) ^ n.val : ℝ) : ℂ) • R j) :
    ∀ j : Fin K, (R j).IsHermitian := by
  have huniq : R = fun j ↦ (R j)ᴴ := by
    refine vandermonde_residue_unique hx R (fun j ↦ (R j)ᴴ) fun n ↦ ?_
    have hct := congrArg Matrix.conjTranspose (hfit n)
    rw [(hM n).eq, hfit n, Matrix.conjTranspose_sum] at hct
    refine hct.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  intro j
  exact (congrFun huniq j).symm

/-- Complex-symmetry preservation under Vandermonde residue recovery (`eq:residue-fit`): if the
moments `M_0, …, M_{K-1}` are complex symmetric and `x` is injective, the recovered residues `S_j`
are automatically complex symmetric (`S_jᵀ = S_j`). -/
theorem vandermonde_residue_transpose {K : ℕ} {x : Fin K → ℝ} (hx : Function.Injective x)
    (M : Fin K → Matrix α α ℂ) (S : Fin K → Matrix α α ℂ)
    (hM : ∀ n : Fin K, (M n)ᵀ = M n)
    (hfit : ∀ n : Fin K, M n = ∑ j : Fin K, (((x j) ^ n.val : ℝ) : ℂ) • S j) :
    ∀ j : Fin K, (S j)ᵀ = S j := by
  have huniq : S = fun j ↦ (S j)ᵀ := by
    refine vandermonde_residue_unique hx S (fun j ↦ (S j)ᵀ) fun n ↦ ?_
    have htr := congrArg Matrix.transpose (hfit n)
    rw [hM n, hfit n, Matrix.transpose_sum] at htr
    refine htr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Matrix.transpose_smul]
  intro j
  exact (congrFun huniq j).symm

end MatrixPencilAndVandermonde

/-! ### 4. Normal--Anomalous Residue Compatibility
(`eq:isolated-residues`--`eq:aggregate-residue`, Appendix B) -/

section ResidueCompatibility

variable {α β ι ι_deg : Type*}

/-- **Isolated nondegenerate pole compatibility (`eq:cross-residue`)**: for an isolated sterile
state `i` with `R_i = M_i⁻² (y_i y_i†)` and `S_i = M_i⁻¹ (y_i y_iᵀ)`, the residues satisfy
`S_i S_iᴴ = M_i² Tr(R_i) R_i`. -/
theorem anomalousResidue_mul_conjTranspose [Fintype α]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) :
    anomalousResidue M Y i * (anomalousResidue M Y i)ᴴ =
      (((M i ^ 2 : ℝ) : ℂ) * (normalResidue M Y i).trace) • normalResidue M Y i := by
  by_cases hM : M i = 0
  · ext a b
    simp [hM, Matrix.mul_apply, Matrix.trace]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, anomalousResidue_apply,
      Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, normalResidue_apply, star_mul,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hreal :
        (((1 / M i : ℝ) : ℂ) * ((1 / M i : ℝ) : ℂ)) =
        ((M i ^ 2 : ℝ) : ℂ) * (((1 / (M i) ^ 2 : ℝ) : ℂ) * (((1 / (M i) ^ 2 : ℝ) : ℂ))) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      field_simp [hM]
    calc
      ((1 / M i : ℝ) : ℂ) * Y a i * Y c i *
          ((starRingEnd ℂ) (Y c i) * ((starRingEnd ℂ) (Y b i) * ((1 / M i : ℝ) : ℂ))) =
        (((1 / M i : ℝ) : ℂ) * ((1 / M i : ℝ) : ℂ)) *
          (Y c i * (starRingEnd ℂ) (Y c i) * Y a i * (starRingEnd ℂ) (Y b i)) := by ring
      _ = ((M i ^ 2 : ℝ) : ℂ) * (((1 / (M i) ^ 2 : ℝ) : ℂ) * (((1 / (M i) ^ 2 : ℝ) : ℂ))) *
          (Y c i * (starRingEnd ℂ) (Y c i) * Y a i * (starRingEnd ℂ) (Y b i)) := by rw [hreal]
      _ = ((M i ^ 2 : ℝ) : ℂ) * (((1 / (M i) ^ 2 : ℝ) : ℂ) * Y c i * (starRingEnd ℂ) (Y c i)) *
          (((1 / (M i) ^ 2 : ℝ) : ℂ) * Y a i * (starRingEnd ℂ) (Y b i)) := by ring

/-- Active-flavor transformation law for `normalResidue` under `Y ↦ V_Lᴴ * Y` (`Appendix B`). -/
theorem normalResidue_conjTranspose_mul [Fintype α]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) (i : ι) :
    normalResidue M (V_Lᴴ * Y) i = V_Lᴴ * normalResidue M Y i * V_L := by
  ext b₁ b₂
  simp only [normalResidue_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, star_star]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ by ring

/-- Active-flavor transformation law for `anomalousResidue` under `Y ↦ V_Lᴴ * Y` (`Appendix B`). -/
theorem anomalousResidue_conjTranspose_mul [Fintype α]
    (M : ι → ℝ) (V_L : Matrix α β ℂ) (Y : Matrix α ι ℂ) (i : ι) :
    anomalousResidue M (V_Lᴴ * Y) i = V_Lᴴ * anomalousResidue M Y i * V_L.map star := by
  ext b₁ b₂
  simp only [anomalousResidue_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ by ring

/-- Active-flavor unitary covariance of the isolated-pole identity `eq:cross-residue`
(`Appendix B`): under `Y ↦ V_Lᴴ * Y` with `V_L ∈ Matrix.unitaryGroup α ℂ`, both sides of
`S_i S_iᴴ = M_i² Tr(R_i) R_i` transform by the same unitary similarity `X ↦ V_Lᴴ * X * V_L`. -/
theorem cross_residue_unitary_covariance [Fintype α] [DecidableEq α]
    (M : ι → ℝ) {V_L : Matrix α α ℂ} (hV : V_L ∈ Matrix.unitaryGroup α ℂ)
    (Y : Matrix α ι ℂ) (i : ι) :
    anomalousResidue M (V_Lᴴ * Y) i * (anomalousResidue M (V_Lᴴ * Y) i)ᴴ =
      V_Lᴴ * (anomalousResidue M Y i * (anomalousResidue M Y i)ᴴ) * V_L ∧
    (((M i ^ 2 : ℝ) : ℂ) * (normalResidue M (V_Lᴴ * Y) i).trace) •
      normalResidue M (V_Lᴴ * Y) i =
      V_Lᴴ * ((((M i ^ 2 : ℝ) : ℂ) * (normalResidue M Y i).trace) • normalResidue M Y i) *
        V_L := by
  have hVV : V_L * V_Lᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  have hVstar : V_L.map star * (V_L.map star)ᴴ = 1 := by
    have hct : (V_L.map star)ᴴ = V_Lᵀ := by
      ext a b
      simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    rw [hct]
    have htr := congrArg Matrix.transpose hVV
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at htr
  constructor
  · rw [anomalousResidue_conjTranspose_mul]
    calc
      (V_Lᴴ * anomalousResidue M Y i * V_L.map star) *
          (V_Lᴴ * anomalousResidue M Y i * V_L.map star)ᴴ =
        V_Lᴴ * anomalousResidue M Y i * (V_L.map star * (V_L.map star)ᴴ) *
          (anomalousResidue M Y i)ᴴ * V_L := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = V_Lᴴ * (anomalousResidue M Y i * (anomalousResidue M Y i)ᴴ) * V_L := by
        rw [hVstar, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  · rw [normalResidue_conjTranspose_mul]
    have htr : (V_Lᴴ * normalResidue M Y i * V_L).trace = (normalResidue M Y i).trace := by
      rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
    rw [htr, Matrix.mul_smul, Matrix.smul_mul]

/-- Aggregate `2 × 2` block residue matrix
`ℛ_j(μ) = [[μ² R_j, μ S_j], [μ S_jᴴ, M_j² R_j*]]` (`eq:aggregate-residue`). -/
def aggregateResidueMatrix (R S : Matrix α α ℂ) (M μ : ℝ) :
    Matrix (α ⊕ α) (α ⊕ α) ℂ :=
  Matrix.fromBlocks (((μ ^ 2 : ℝ) : ℂ) • R) ((μ : ℂ) • S)
    ((μ : ℂ) • Sᴴ) (((M ^ 2 : ℝ) : ℂ) • R.map star)

/-- Definitional characterization of `aggregateResidueMatrix`. -/
theorem aggregateResidueMatrix_def (R S : Matrix α α ℂ) (M μ : ℝ) :
    aggregateResidueMatrix R S M μ =
      Matrix.fromBlocks (((μ ^ 2 : ℝ) : ℂ) • R) ((μ : ℂ) • S)
        ((μ : ℂ) • Sᴴ) (((M ^ 2 : ℝ) : ℂ) • R.map star) :=
  rfl

/-- Degenerate-cluster normal residue sum `R_x = ∑_{i ∈ x} R_i = M⁻² (Y Yᴴ)` (`eq:deg-residues`). -/
theorem sum_normalResidue_deg_eq_mul_conjTranspose [Fintype ι_deg]
    (Y : Matrix α ι_deg ℂ) (M₀ : ℝ) :
    ∑ i : ι_deg, normalResidue (fun _ ↦ M₀) Y i =
      (((1 / M₀ ^ 2 : ℝ) : ℂ)) • (Y * Yᴴ) := by
  ext a b
  simp only [Matrix.sum_apply, normalResidue_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Degenerate-cluster anomalous residue sum `S_x = ∑_{i ∈ x} S_i = M⁻¹ (Y Yᵀ)`
(`eq:deg-residues`). -/
theorem sum_anomalousResidue_deg_eq_mul_transpose [Fintype ι_deg]
    (Y : Matrix α ι_deg ℂ) (M₀ : ℝ) :
    ∑ i : ι_deg, anomalousResidue (fun _ ↦ M₀) Y i =
      (((1 / M₀ : ℝ) : ℂ)) • (Y * Yᵀ) := by
  ext a b
  simp only [Matrix.sum_apply, anomalousResidue_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Gram decomposition of the aggregate residue matrix (`eq:aggregate-residue`)**: for a
degenerate sterile cluster `ι_deg` at nonzero mass `M₀ ≠ 0`, `ℛ(μ)` equals the sum of rank-one
Nambu outer products `∑_{i ∈ ι_deg} z_i(μ) z_i(μ)†`. -/
theorem aggregateResidueMatrix_eq_sum_vecMulVec [Fintype ι_deg]
    (Y : Matrix α ι_deg ℂ) {M₀ : ℝ} (hM₀ : M₀ ≠ 0) (μ : ℝ) :
    aggregateResidueMatrix
        (∑ i : ι_deg, normalResidue (fun _ ↦ M₀) Y i)
        (∑ i : ι_deg, anomalousResidue (fun _ ↦ M₀) Y i) M₀ μ =
      ∑ i : ι_deg,
        Matrix.vecMulVec (nambuVec (fun _ ↦ M₀) Y μ i)
          (star (nambuVec (fun _ ↦ M₀) Y μ i)) := by
  ext u v
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      simp only [aggregateResidueMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
        Matrix.sum_apply, normalResidue_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        nambuVec_inl, star_mul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal :
          ((μ ^ 2 : ℝ) : ℂ) * (((1 / M₀ ^ 2 : ℝ) : ℂ)) =
          ((μ / M₀ : ℝ) : ℂ) * ((μ / M₀ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        ring
      calc
        ((μ ^ 2 : ℝ) : ℂ) * (((1 / M₀ ^ 2 : ℝ) : ℂ) * Y a i * (starRingEnd ℂ) (Y b i)) =
          (((μ ^ 2 : ℝ) : ℂ) * (((1 / M₀ ^ 2 : ℝ) : ℂ))) * Y a i * (starRingEnd ℂ) (Y b i) := by
          ring
        _ = (((μ / M₀ : ℝ) : ℂ) * ((μ / M₀ : ℝ) : ℂ)) * Y a i * (starRingEnd ℂ) (Y b i) := by
          rw [hreal]
        _ = ((μ / M₀ : ℝ) : ℂ) * Y a i * ((starRingEnd ℂ) (Y b i) * ((μ / M₀ : ℝ) : ℂ)) := by
          ring
    | inr b =>
      simp only [aggregateResidueMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        Matrix.sum_apply, anomalousResidue_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        nambuVec_inl, nambuVec_inr, star_star, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal : (μ : ℂ) * (((1 / M₀ : ℝ) : ℂ)) = ((μ / M₀ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        ring
      calc
        (μ : ℂ) * (((1 / M₀ : ℝ) : ℂ) * Y a i * Y b i) =
          ((μ : ℂ) * (((1 / M₀ : ℝ) : ℂ))) * Y a i * Y b i := by ring
        _ = ((μ / M₀ : ℝ) : ℂ) * Y a i * Y b i := by rw [hreal]
  | inr a =>
    cases v with
    | inl b =>
      simp only [aggregateResidueMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        Matrix.conjTranspose_apply, Matrix.sum_apply, anomalousResidue_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, nambuVec_inr, nambuVec_inl, star_sum, star_mul,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal : (μ : ℂ) * (((1 / M₀ : ℝ) : ℂ)) = ((μ / M₀ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        ring
      calc
        (μ : ℂ) * ((starRingEnd ℂ) (Y a i) *
            ((starRingEnd ℂ) (Y b i) * (((1 / M₀ : ℝ) : ℂ)))) =
          ((μ : ℂ) * (((1 / M₀ : ℝ) : ℂ))) *
            ((starRingEnd ℂ) (Y a i) * (starRingEnd ℂ) (Y b i)) := by ring
        _ = ((μ / M₀ : ℝ) : ℂ) * ((starRingEnd ℂ) (Y a i) * (starRingEnd ℂ) (Y b i)) := by
          rw [hreal]
        _ = (starRingEnd ℂ) (Y a i) * ((starRingEnd ℂ) (Y b i) * ((μ / M₀ : ℝ) : ℂ)) := by
          ring
    | inr b =>
      simp only [aggregateResidueMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.map_apply, Matrix.sum_apply, normalResidue_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, nambuVec_inr, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply,
        Complex.conj_ofReal, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal : ((M₀ ^ 2 : ℝ) : ℂ) * (((1 / M₀ ^ 2 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, mul_one_div_cancel (pow_ne_zero 2 hM₀), Complex.ofReal_one]
      calc
        ((M₀ ^ 2 : ℝ) : ℂ) *
            (((1 / M₀ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (Y a i) * Y b i) =
          (((M₀ ^ 2 : ℝ) : ℂ) * (((1 / M₀ ^ 2 : ℝ) : ℂ))) *
            ((starRingEnd ℂ) (Y a i) * Y b i) := by ring
        _ = (starRingEnd ℂ) (Y a i) * Y b i := by rw [hreal, one_mul]

/-- **Aggregate residue positivity (`eq:aggregate-residue`)**: for any degenerate sterile cluster
at `M₀ ≠ 0`, the `2 × 2` block matrix `ℛ(μ)` is positive semidefinite: `ℛ(μ) ⪰ 0`. -/
theorem aggregateResidueMatrix_posSemidef [Finite α] [Fintype ι_deg]
    (Y : Matrix α ι_deg ℂ) {M₀ : ℝ} (hM₀ : M₀ ≠ 0) (μ : ℝ) :
    (aggregateResidueMatrix
        (∑ i : ι_deg, normalResidue (fun _ ↦ M₀) Y i)
        (∑ i : ι_deg, anomalousResidue (fun _ ↦ M₀) Y i) M₀ μ).PosSemidef := by
  rw [aggregateResidueMatrix_eq_sum_vecMulVec Y hM₀ μ]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  exact Matrix.posSemidef_vecMulVec_self_star (nambuVec (fun _ ↦ M₀) Y μ i)

private lemma rank_sum_le {m n γ : Type*} [Fintype n] (s : Finset γ)
    (f : γ → Matrix m n ℂ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Aggregate residue multiplicity rank bound (`eq:aggregate-residue`)**: the rank of the
aggregate block matrix `ℛ(μ)` cannot exceed the sterile cluster multiplicity
`Fintype.card ι_deg`. -/
theorem aggregateResidueMatrix_rank_le [Fintype α] [Fintype ι_deg]
    (Y : Matrix α ι_deg ℂ) {M₀ : ℝ} (hM₀ : M₀ ≠ 0) (μ : ℝ) :
    (aggregateResidueMatrix
        (∑ i : ι_deg, normalResidue (fun _ ↦ M₀) Y i)
        (∑ i : ι_deg, anomalousResidue (fun _ ↦ M₀) Y i) M₀ μ).rank ≤
      Fintype.card ι_deg := by
  rw [aggregateResidueMatrix_eq_sum_vecMulVec Y hM₀ μ]
  refine (rank_sum_le Finset.univ _).trans ?_
  calc
    ∑ i : ι_deg,
        (Matrix.vecMulVec (nambuVec (fun _ ↦ M₀) Y μ i)
          (star (nambuVec (fun _ ↦ M₀) Y μ i))).rank ≤
      ∑ _i : ι_deg, 1 :=
        Finset.sum_le_sum fun i _ ↦ Matrix.rank_vecMulVec_le _ _
    _ = Fintype.card ι_deg := by simp

end ResidueCompatibility

end Papers.arxiv_2609_00888
