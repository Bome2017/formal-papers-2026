module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addison Ballif, Christino Tamon, Gabriel
   Tucker, "Controlling quantum state transfer in rooted products", arXiv:2609.14537 (v1),
   https://arxiv.org/abs/2609.14537. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2609_14537.ControllableSpectrum
public import Papers.arxiv_2609_14537.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Section 5 Spectral Bounds, Resolvent Interlacing, and Sharp Lemma 6 Repair

Formalizes the sound Section 5 results and sharp repair of Lemma 6 from Addison Ballif, Christino
Tamon, and Gabriel Tucker, *Controlling quantum state transfer in rooted products*
(`arXiv:2609.14537v1`):
- Spectral norm identity `‖A‖ = lambdaMax hA` and Claim 1 (`claim:bounded-norm`):
  `‖A(X^{(Y, r)})‖ ≤ ‖A(X)‖ + ‖A(Y)‖`.
- Valid upper bound of Claim 2 (`claim:matrix-inverse`): for any nonsingular Hermitian matrix `A`
  and any vertices `a, b`, `0 < lambdaMin hA` and `‖A⁻¹ b a‖ ≤ (lambdaMin hA)⁻¹`.
- Real partial-fraction resolvent `resolventReal`, strict monotonicity off `Sp(B)`, strict Cauchy
  interlacing for controllable `(B, r)`, the sharp repair of Lemma 6
  (`lemma:controllable-condition`),
  `min (lambdaMin hB) (lambdaMin (B \ r)) ≤ lambdaMin (X^{(Y, r)})` (plus the singleton `|W| = 1`
  case), and the resulting condition number bound.

All proofs use standard Lean axioms only inside `namespace Papers.arxiv_2609_14537`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace Papers.arxiv_2609_14537

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### 1. Spectral Norm, Rayleigh Quotient, and Claim 1 (`claim:bounded-norm`) -/

section SpectralNormAndClaim1

/-- For a Hermitian matrix `A` on a nonempty index type, the Euclidean operator norm equals the
largest eigenvalue modulus `lambdaMax hA`. -/
theorem l2_opNorm_eq_lambdaMax [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    ‖A‖ = lambdaMax hA := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def]
  apply le_antisymm
  · change ((Finset.univ.sup fun i : V ↦ ‖hA.eigenvalues i‖₊ : NNReal) : ℝ) ≤ lambdaMax hA
    have hle : Finset.univ.sup (fun i : V ↦ ‖hA.eigenvalues i‖₊) ≤
        ⟨lambdaMax hA, lambdaMax_nonneg hA⟩ := by
      refine Finset.sup_le fun i _ ↦ ?_
      change |hA.eigenvalues i| ≤ lambdaMax hA
      exact abs_eigenvalue_le_lambdaMax hA i
    exact NNReal.coe_le_coe.mpr hle
  · rw [lambdaMax_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hle : ‖hA.eigenvalues i‖₊ ≤ Finset.univ.sup (fun j : V ↦ ‖hA.eigenvalues j‖₊) :=
      Finset.le_sup (f := fun j : V ↦ ‖hA.eigenvalues j‖₊) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle

private lemma star_dotProduct_self_eq_sum_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma star_dotProduct_spectralProj_mulVec {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (μ : ℝ) (v : V → ℂ) :
    star v ⬝ᵥ (spectralProj hA μ *ᵥ v) =
      ((∑ i : V, ‖(spectralProj hA μ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star v ⬝ᵥ (spectralProj hA μ *ᵥ v) =
      star (spectralProj hA μ *ᵥ v) ⬝ᵥ (spectralProj hA μ *ᵥ v) := by
    calc
      star v ⬝ᵥ (spectralProj hA μ *ᵥ v)
        = star v ⬝ᵥ ((spectralProj hA μ * spectralProj hA μ) *ᵥ v) := by
            rw [spectralProj_mul_self]
      _ = star v ⬝ᵥ (spectralProj hA μ *ᵥ (spectralProj hA μ *ᵥ v)) := by
            rw [Matrix.mulVec_mulVec]
      _ = (star v ᵥ* spectralProj hA μ) ⬝ᵥ (spectralProj hA μ *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec]
      _ = star (spectralProj hA μ *ᵥ v) ⬝ᵥ (spectralProj hA μ *ᵥ v) := by
            rw [Matrix.star_mulVec, (spectralProj_isHermitian hA μ).eq]
  rw [h1, star_dotProduct_self_eq_sum_norm_sq]

/-- Rayleigh quotient bound for a Hermitian matrix:
`‖vᴴ A v‖ ≤ lambdaMax hA * ∑ i, ‖v i‖²`. -/
theorem norm_dotProduct_mulVec_le_lambdaMax [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (v : V → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ lambdaMax hA * ∑ i : V, ‖v i‖ ^ 2 := by
  have hdecomp : star v ⬝ᵥ (A *ᵥ v) =
      ∑ μ ∈ spectrumFinset hA, (μ : ℂ) * (star v ⬝ᵥ (spectralProj hA μ *ᵥ v)) := by
    conv_lhs => rw [← sum_smul_spectralProj_eq hA]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsum_norm :
      ∑ μ ∈ spectrumFinset hA, (∑ i : V, ‖(spectralProj hA μ *ᵥ v) i‖ ^ 2) =
        ∑ i : V, ‖v i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← star_dotProduct_self_eq_sum_norm_sq]
    calc
      ∑ μ ∈ spectrumFinset hA, ((∑ i : V, ‖(spectralProj hA μ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ)
        = ∑ μ ∈ spectrumFinset hA, star v ⬝ᵥ (spectralProj hA μ *ᵥ v) :=
            Finset.sum_congr rfl fun μ _ ↦ (star_dotProduct_spectralProj_mulVec hA μ v).symm
      _ = star v ⬝ᵥ ((∑ μ ∈ spectrumFinset hA, spectralProj hA μ) *ᵥ v) := by
            rw [Matrix.sum_mulVec, dotProduct_sum]
      _ = star v ⬝ᵥ v := by rw [sum_spectralProj_eq_one, Matrix.one_mulVec]
  rw [hdecomp]
  calc
    ‖∑ μ ∈ spectrumFinset hA, (μ : ℂ) * (star v ⬝ᵥ (spectralProj hA μ *ᵥ v))‖
      ≤ ∑ μ ∈ spectrumFinset hA, ‖(μ : ℂ) * (star v ⬝ᵥ (spectralProj hA μ *ᵥ v))‖ :=
          norm_sum_le _ _
    _ = ∑ μ ∈ spectrumFinset hA, |μ| * (∑ i : V, ‖(spectralProj hA μ *ᵥ v) i‖ ^ 2) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [star_dotProduct_spectralProj_mulVec, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          congr 1
          exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ ∑ μ ∈ spectrumFinset hA, lambdaMax hA * (∑ i : V, ‖(spectralProj hA μ *ᵥ v) i‖ ^ 2) := by
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hA).mp hμ
          exact mul_le_mul_of_nonneg_right (abs_eigenvalue_le_lambdaMax hA i)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = lambdaMax hA * ∑ i : V, ‖v i‖ ^ 2 := by rw [← Finset.mul_sum, hsum_norm]

/-- Claim 1 (`claim:bounded-norm`, eigenvalue form): the largest eigenvalue modulus of the rooted
product matrix `A(X^{(Y, r)})` satisfies `λ_max(X^{(Y, r)}) ≤ λ_max(X) + λ_max(Y)`. -/
theorem lambdaMax_rootedProductMatrix_le [Nonempty V] [Nonempty W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) :
    lambdaMax (rootedProductMatrix_isHermitian hA hB r) ≤ lambdaMax hA + lambdaMax hB := by
  let hM := rootedProductMatrix_isHermitian hA hB r
  rw [lambdaMax_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  let u : W × V → ℂ := ⇑(hM.eigenvectorBasis k)
  have hu_norm : ∑ p : W × V, ‖u p‖ ^ 2 = 1 := by
    have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    have hdot : star u ⬝ᵥ u = 1 := by
      simpa [u, dotProduct, mul_comm] using horth
    rw [star_dotProduct_self_eq_sum_norm_sq] at hdot
    exact Complex.ofReal_injective (by simpa using hdot)
  have heig_eq : star u ⬝ᵥ (rootedProductMatrix A B r *ᵥ u) = (hM.eigenvalues k : ℂ) := by
    have heig : rootedProductMatrix A B r *ᵥ u = (hM.eigenvalues k : ℂ) • u := by
      simpa [u, RCLike.real_smul_eq_coe_smul] using hM.mulVec_eigenvectorBasis k
    rw [heig, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_sum_norm_sq, hu_norm]
    simp
  have htermB :
      star u ⬝ᵥ ((B ⊗ₖ (1 : Matrix V V ℂ)) *ᵥ u) =
        ∑ v : V, star (fun w ↦ u (w, v)) ⬝ᵥ (B *ᵥ fun w ↦ u (w, v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp
  have htermA :
      star u ⬝ᵥ ((Matrix.single r r (1 : ℂ) ⊗ₖ A) *ᵥ u) =
        star (fun v ↦ u (r, v)) ⬝ᵥ (A *ᵥ fun v ↦ u (r, v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Matrix.single, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro w _ hwr; simp [Ne.symm hwr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro w _ hwr; exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w' _ ↦
        Finset.sum_eq_zero fun v' _ ↦ by simp [Ne.symm hwr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hB_bound : ‖star u ⬝ᵥ ((B ⊗ₖ (1 : Matrix V V ℂ)) *ᵥ u)‖ ≤ lambdaMax hB := by
    rw [htermB]
    calc
      ‖∑ v : V, star (fun w ↦ u (w, v)) ⬝ᵥ (B *ᵥ fun w ↦ u (w, v))‖
        ≤ ∑ v : V, ‖star (fun w ↦ u (w, v)) ⬝ᵥ (B *ᵥ fun w ↦ u (w, v))‖ := norm_sum_le _ _
      _ ≤ ∑ v : V, lambdaMax hB * ∑ w : W, ‖u (w, v)‖ ^ 2 :=
            Finset.sum_le_sum fun v _ ↦ norm_dotProduct_mulVec_le_lambdaMax hB _
      _ = lambdaMax hB * ∑ p : W × V, ‖u p‖ ^ 2 := by
            rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      _ = lambdaMax hB := by rw [hu_norm, mul_one]
  have hA_bound : ‖star u ⬝ᵥ ((Matrix.single r r (1 : ℂ) ⊗ₖ A) *ᵥ u)‖ ≤ lambdaMax hA := by
    rw [htermA]
    have hslice : ∑ v : V, ‖u (r, v)‖ ^ 2 ≤ 1 := by
      rw [← hu_norm, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun w ↦ ∑ v : V, ‖u (w, v)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    calc
      ‖star (fun v ↦ u (r, v)) ⬝ᵥ (A *ᵥ fun v ↦ u (r, v))‖
        ≤ lambdaMax hA * ∑ v : V, ‖u (r, v)‖ ^ 2 := norm_dotProduct_mulVec_le_lambdaMax hA _
      _ ≤ lambdaMax hA * 1 := mul_le_mul_of_nonneg_left hslice (lambdaMax_nonneg hA)
      _ = lambdaMax hA := mul_one _
  calc
    |hM.eigenvalues k| = ‖(hM.eigenvalues k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖star u ⬝ᵥ (rootedProductMatrix A B r *ᵥ u)‖ := by rw [heig_eq]
    _ = ‖star u ⬝ᵥ ((B ⊗ₖ (1 : Matrix V V ℂ)) *ᵥ u) +
          star u ⬝ᵥ ((Matrix.single r r (1 : ℂ) ⊗ₖ A) *ᵥ u)‖ := by
          rw [rootedProductMatrix_def, Matrix.add_mulVec, dotProduct_add]
    _ ≤ ‖star u ⬝ᵥ ((B ⊗ₖ (1 : Matrix V V ℂ)) *ᵥ u)‖ +
          ‖star u ⬝ᵥ ((Matrix.single r r (1 : ℂ) ⊗ₖ A) *ᵥ u)‖ := norm_add_le _ _
    _ ≤ lambdaMax hB + lambdaMax hA := add_le_add hB_bound hA_bound
    _ = lambdaMax hA + lambdaMax hB := add_comm _ _

/-- Claim 1 (`claim:bounded-norm`, operator-norm form): `‖A(X^{(Y, r)})‖ ≤ ‖A(X)‖ + ‖A(Y)‖`. -/
theorem l2_opNorm_rootedProductMatrix_le [Nonempty V] [Nonempty W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : W) :
    ‖rootedProductMatrix A B r‖ ≤ ‖A‖ + ‖B‖ := by
  rw [l2_opNorm_eq_lambdaMax (rootedProductMatrix_isHermitian hA hB r),
    l2_opNorm_eq_lambdaMax hA, l2_opNorm_eq_lambdaMax hB]
  exact lambdaMax_rootedProductMatrix_le hA hB r

end SpectralNormAndClaim1

/-! ### 2. Spectral Inverse and Claim 2 Valid Upper Bound (`claim:matrix-inverse`) -/

section SpectralInverseAndClaim2

/-- Every eigenvalue of a nonsingular Hermitian matrix is nonzero. -/
theorem eigenvalue_ne_zero_of_det_ne_zero {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) (i : V) : hA.eigenvalues i ≠ 0 := by
  intro h0
  have heig : A *ᵥ ⇑(hA.eigenvectorBasis i) = 0 := by
    have h := hA.mulVec_eigenvectorBasis i
    rw [h0, zero_smul] at h
    exact h
  have hv0 : (⇑(hA.eigenvectorBasis i) : V → ℂ) = 0 := by
    calc
      (⇑(hA.eigenvectorBasis i) : V → ℂ)
        = (1 : Matrix V V ℂ) *ᵥ ⇑(hA.eigenvectorBasis i) := (Matrix.one_mulVec _).symm
      _ = (A⁻¹ * A) *ᵥ ⇑(hA.eigenvectorBasis i) := by
            rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)]
      _ = A⁻¹ *ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis i)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [heig, Matrix.mulVec_zero]
  have hnorm := hA.eigenvectorBasis.orthonormal.1 i
  have hb0 : hA.eigenvectorBasis i = 0 := by ext j; exact congr_fun hv0 j
  rw [hb0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Zero is not in the spectrum of a nonsingular Hermitian matrix. -/
theorem zero_notMem_spectrumFinset_of_det_ne_zero {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) : (0 : ℝ) ∉ spectrumFinset hA := by
  rw [mem_spectrumFinset_iff]
  rintro ⟨i, hi⟩
  exact eigenvalue_ne_zero_of_det_ne_zero hA hdet i hi

/-- A nonsingular Hermitian matrix on a nonempty index type has strictly positive `lambdaMin`. -/
theorem lambdaMin_pos_of_det_ne_zero [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) : 0 < lambdaMin hA := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|)
  rw [lambdaMin_def, hi]
  exact abs_pos.mpr (eigenvalue_ne_zero_of_det_ne_zero hA hdet i)

/-- A Hermitian matrix with strictly positive `lambdaMin` is nonsingular. -/
theorem det_ne_zero_of_lambdaMin_pos [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (hpos : 0 < lambdaMin hA) : A.det ≠ 0 := by
  intro hdet0
  have h0 : A.charpoly.eval (0 : ℂ) = 0 := by
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar V (0 : ℂ) - A = -A := by
      ext i j; simp [Matrix.scalar_apply]
    rw [hmat, Matrix.det_neg, hdet0, mul_zero]
  rw [charpoly_eq_prod_eigenvalues hA, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, _, hi⟩ := h0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_eq_zero,
    Complex.ofReal_eq_zero] at hi
  have hle := lambdaMin_le_abs_eigenvalue hA i
  rw [hi, abs_zero] at hle
  linarith

/-- Spectral expansion of the inverse of a nonsingular Hermitian matrix:
`A⁻¹ = ∑ μ ∈ Sp(A), μ⁻¹ • E_μ`. -/
theorem inv_eq_sum_spectralProj {A : Matrix V V ℂ} (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    A⁻¹ = ∑ μ ∈ spectrumFinset hA, (μ : ℂ)⁻¹ • spectralProj hA μ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_sum]
  have hterm : ∀ μ ∈ spectrumFinset hA,
      A * ((μ : ℂ)⁻¹ • spectralProj hA μ) = spectralProj hA μ := by
    intro μ hμ
    obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hA).mp hμ
    have hne : (hA.eigenvalues i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (eigenvalue_ne_zero_of_det_ne_zero hA hdet i)
    rw [Matrix.mul_smul, mul_spectralProj, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [Finset.sum_congr rfl hterm, sum_spectralProj_eq_one]

/-- AM-GM entrywise bound on spectral projections:
`‖E_μ b a‖ ≤ ((E_μ b b).re + (E_μ a a).re) / 2`. -/
theorem norm_spectralProj_apply_le_avg_diag {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ)
    (b a : V) :
    ‖spectralProj hA μ b a‖ ≤ ((spectralProj hA μ b b).re + (spectralProj hA μ a a).re) / 2 := by
  rw [spectralProj_apply, spectralProj_diag_eq_sum_norm_sq, spectralProj_diag_eq_sum_norm_sq,
    Complex.ofReal_re, Complex.ofReal_re]
  calc
    ‖∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
        hA.eigenvectorBasis i b * star (hA.eigenvectorBasis i a)‖
      ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
          ‖hA.eigenvectorBasis i b * star (hA.eigenvectorBasis i a)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
          (‖hA.eigenvectorBasis i b‖ ^ 2 + ‖hA.eigenvectorBasis i a‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, norm_star]
          nlinarith [sq_nonneg (‖hA.eigenvectorBasis i b‖ - ‖hA.eigenvectorBasis i a‖)]
    _ = ((∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
            ‖hA.eigenvectorBasis i b‖ ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = μ),
            ‖hA.eigenvectorBasis i a‖ ^ 2)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- Valid upper bound of Claim 2 (`claim:matrix-inverse`): for any nonsingular Hermitian matrix `A`
and any vertices `a, b`, `‖A⁻¹ b a‖ ≤ (lambdaMin hA)⁻¹`. -/
theorem norm_inv_apply_le_inv_lambdaMin [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) (b a : V) :
    ‖A⁻¹ b a‖ ≤ (lambdaMin hA)⁻¹ := by
  have hpos : 0 < lambdaMin hA := lambdaMin_pos_of_det_ne_zero hA hdet
  have hdiag_sum (x : V) : ∑ μ ∈ spectrumFinset hA, (spectralProj hA μ x x).re = 1 := by
    have h1 : ∑ μ ∈ spectrumFinset hA, spectralProj hA μ x x = 1 := by
      simpa [Matrix.sum_apply] using congr_fun (congr_fun (sum_spectralProj_eq_one hA) x) x
    have h2 := congr_arg Complex.re h1
    simpa [Complex.re_sum] using h2
  rw [inv_eq_sum_spectralProj hA hdet, Matrix.sum_apply]
  calc
    ‖∑ μ ∈ spectrumFinset hA, ((μ : ℂ)⁻¹ • spectralProj hA μ) b a‖
      ≤ ∑ μ ∈ spectrumFinset hA, ‖((μ : ℂ)⁻¹ • spectralProj hA μ) b a‖ := norm_sum_le _ _
    _ = ∑ μ ∈ spectrumFinset hA, |μ|⁻¹ * ‖spectralProj hA μ b a‖ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          simp [Matrix.smul_apply, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ μ ∈ spectrumFinset hA,
          (lambdaMin hA)⁻¹ *
            (((spectralProj hA μ b b).re + (spectralProj hA μ a a).re) / 2) := by
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hA).mp hμ
          have hinv : |hA.eigenvalues i|⁻¹ ≤ (lambdaMin hA)⁻¹ :=
            inv_anti₀ hpos (lambdaMin_le_abs_eigenvalue hA i)
          exact mul_le_mul hinv (norm_spectralProj_apply_le_avg_diag hA _ b a)
            (norm_nonneg _) (inv_nonneg.mpr hpos.le)
    _ = (lambdaMin hA)⁻¹ *
          (((∑ μ ∈ spectrumFinset hA, (spectralProj hA μ b b).re) +
            (∑ μ ∈ spectrumFinset hA, (spectralProj hA μ a a).re)) / 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = (lambdaMin hA)⁻¹ := by rw [hdiag_sum b, hdiag_sum a]; ring

end SpectralInverseAndClaim2

/-! ### 3. Real Resolvent, Strict Cauchy Interlacing, and Sharp Repair of Lemma 6 -/

section ResolventAndLemma6Repair

/-- Real partial-fraction resolvent `R_{B, r}(t) = ∑ i, ‖v_i(r)‖² / (t - μ_i)` of a Hermitian
matrix `B` at root vertex `r`. -/
noncomputable def resolventReal {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) (t : ℝ) : ℝ :=
  ∑ i : W, ‖hB.eigenvectorBasis i r‖ ^ 2 / (t - hB.eigenvalues i)

theorem resolventReal_def {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) :
    resolventReal hB r = fun t ↦ ∑ i : W, ‖hB.eigenvectorBasis i r‖ ^ 2 / (t - hB.eigenvalues i) :=
  by rfl

@[simp]
theorem resolventReal_apply {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) (t : ℝ) :
    resolventReal hB r t = ∑ i : W, ‖hB.eigenvectorBasis i r‖ ^ 2 / (t - hB.eigenvalues i) := by
  rfl

private lemma sum_sq_norm_eigenvectorBasis_eq_one {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) :
    ∑ i : W, ‖hB.eigenvectorBasis i r‖ ^ 2 = 1 := by
  have hunit : (hB.eigenvectorUnitary : Matrix W W ℂ) *
      (hB.eigenvectorUnitary : Matrix W W ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  have hrr := congr_fun (congr_fun hunit r) r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Matrix.IsHermitian.eigenvectorUnitary_apply] at hrr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← hrr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Off the spectrum of `B`, `resolventReal hB r t` equals the ratio
`φ(B \ r, t) / φ(B, t)`. -/
theorem resolventReal_eq_ratio {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) {t : ℝ}
    (ht : t ∉ spectrumFinset hB) :
    resolventReal hB r t =
      (realCharpoly (deleteVertex_isHermitian hB r)).eval t / (realCharpoly hB).eval t := by
  apply Complex.ofReal_injective
  rw [resolventReal_apply, Complex.ofReal_sum, Complex.ofReal_div]
  have hsum :
      ∑ i : W, ((‖hB.eigenvectorBasis i r‖ ^ 2 / (t - hB.eigenvalues i) : ℝ) : ℂ) =
        ((t : ℂ) • (1 : Matrix W W ℂ) - B)⁻¹ r r := by
    rw [resolvent_root_eq_sum hB r ht]
    refine Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
  rw [hsum, resolvent_root_eq_ratio hB r ht,
    ← realCharpoly_map_ofReal (deleteVertex_isHermitian hB r), ← realCharpoly_map_ofReal hB,
    ← Complex.coe_algebraMap, Polynomial.eval_map_apply, Polynomial.eval_map_apply]

/-- At `t = 0`, for nonsingular Hermitian `B`, `resolventReal hB r 0 = -(B⁻¹ r r).re`. -/
theorem resolventReal_zero {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W) (hdet : B.det ≠ 0) :
    resolventReal hB r 0 = -((B⁻¹ r r).re) := by
  have h0 : (0 : ℝ) ∉ spectrumFinset hB := zero_notMem_spectrumFinset_of_det_ne_zero hB hdet
  have hneg_inv : (-B)⁻¹ = -(B⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet)]
  have hc : ((resolventReal hB r 0 : ℝ) : ℂ) = -(B⁻¹ r r) := by
    calc
      ((resolventReal hB r 0 : ℝ) : ℂ)
        = ∑ i : W, ((‖hB.eigenvectorBasis i r‖ ^ 2 / ((0 : ℝ) - hB.eigenvalues i) : ℝ) : ℂ) := by
            rw [resolventReal_apply, Complex.ofReal_sum]
      _ = (((0 : ℝ) : ℂ) • (1 : Matrix W W ℂ) - B)⁻¹ r r := by
            rw [resolvent_root_eq_sum hB r h0]
            refine Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
      _ = (-B)⁻¹ r r := by simp
      _ = -(B⁻¹ r r) := by rw [hneg_inv, Matrix.neg_apply]
  have hre := congr_arg Complex.re hc
  rw [Complex.ofReal_re, Complex.neg_re] at hre
  exact hre

/-- Elementary algebraic strict anti-monotonicity of `resolventReal hB r` on any interval `[s, t]`
disjoint from `Sp(B)`. -/
theorem strictAntiOn_resolvent_interval {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W)
    {s t : ℝ} (hst : s < t)
    (hgap : ∀ i : W, hB.eigenvalues i < s ∨ t < hB.eigenvalues i) :
    resolventReal hB r t < resolventReal hB r s := by
  have hterm_lt : ∀ i : W, 1 / (t - hB.eigenvalues i) < 1 / (s - hB.eigenvalues i) := by
    intro i
    have hprod_pos : 0 < (t - hB.eigenvalues i) * (s - hB.eigenvalues i) := by
      rcases hgap i with hlt | hgt
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht_ne : t - hB.eigenvalues i ≠ 0 := left_ne_zero_of_mul hprod_pos.ne'
    have hs_ne : s - hB.eigenvalues i ≠ 0 := right_ne_zero_of_mul hprod_pos.ne'
    have hdiff :
        1 / (t - hB.eigenvalues i) - 1 / (s - hB.eigenvalues i) =
          (s - t) / ((t - hB.eigenvalues i) * (s - hB.eigenvalues i)) := by
      field_simp
      ring
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hst) hprod_pos]
  have hex : ∃ i : W, 0 < ‖hB.eigenvectorBasis i r‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ i : W, ‖hB.eigenvectorBasis i r‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (sq_nonneg _)
    linarith [sum_sq_norm_eigenvectorBasis_eq_one hB r]
  obtain ⟨i₀, hi₀⟩ := hex
  rw [resolventReal_apply, resolventReal_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hterm_lt i).le (sq_nonneg ‖hB.eigenvectorBasis i r‖)
    simpa [div_eq_mul_inv] using h
  · have h := mul_lt_mul_of_pos_left (hterm_lt i₀) hi₀
    simpa [div_eq_mul_inv] using h

/-- Continuity of `resolventReal hB r` on any closed interval `[a, b]` disjoint from `Sp(B)`. -/
theorem continuousOn_resolventReal_of_gap {B : Matrix W W ℂ} (hB : B.IsHermitian) (r : W)
    {a b : ℝ} (hgap : ∀ i : W, hB.eigenvalues i < a ∨ b < hB.eigenvalues i) :
    ContinuousOn (resolventReal hB r) (Set.Icc a b) := by
  rw [resolventReal_def]
  have hterm (i : W) :
      ContinuousOn (fun t : ℝ ↦ ‖hB.eigenvectorBasis i r‖ ^ 2 / (t - hB.eigenvalues i))
        (Set.Icc a b) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
      fun x hx ↦ ?_
    rcases hgap i with hlt | hgt
    · linarith [hx.1]
    · linarith [hx.2]
  have hsum : ∀ s : Finset W,
      ContinuousOn (fun t : ℝ ↦ ∑ i ∈ s, ‖hB.eigenvectorBasis i r‖ ^ 2 / (t - hB.eigenvalues i))
        (Set.Icc a b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert i s hi ih =>
      have heq : (fun t : ℝ ↦
          ∑ j ∈ insert i s, ‖hB.eigenvectorBasis j r‖ ^ 2 / (t - hB.eigenvalues j)) =
          fun t : ℝ ↦ ‖hB.eigenvectorBasis i r‖ ^ 2 / (t - hB.eigenvalues i) +
            ∑ j ∈ s, ‖hB.eigenvectorBasis j r‖ ^ 2 / (t - hB.eigenvalues j) := by
        ext t; exact Finset.sum_insert hi
      rw [heq]
      exact (hterm i).add ih
  exact hsum Finset.univ

/-- Strict Cauchy interlacing for a controllable Hermitian matrix `(B, r)`: between any two
consecutive eigenvalues `μ_i < μ_j` of `B`, there is a unique eigenvalue of `B \ r`. -/
theorem strictCauchyInterlacing_of_controllable {B : Matrix W W ℂ} (hB : B.IsHermitian) {r : W}
    (hCtrl : IsControllable B r) {i j : W} (hij : hB.eigenvalues i < hB.eigenvalues j)
    (hconsec : ∀ k : W, hB.eigenvalues k ≤ hB.eigenvalues i ∨ hB.eigenvalues j ≤ hB.eigenvalues k) :
    ∃! θ : ℝ, θ ∈ Set.Ioo (hB.eigenvalues i) (hB.eigenvalues j) ∧
      θ ∈ spectrumFinset (deleteVertex_isHermitian hB r) := by
  let hBr := deleteVertex_isHermitian hB r
  let q := realCharpoly hBr
  have hv_pos (k : W) : 0 < ‖hB.eigenvectorBasis k r‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    refine hCtrl.eigenvector_root_ne_zero hB
      (by simpa [RCLike.real_smul_eq_coe_smul] using hB.mulVec_eigenvectorBasis k) fun h0 ↦ ?_
    have hnorm := hB.eigenvectorBasis.orthonormal.1 k
    have hb0 : hB.eigenvectorBasis k = 0 := by ext w; exact congr_fun h0 w
    rw [hb0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hne_ij : i ≠ j := fun h ↦ ne_of_lt hij (congr_arg hB.eigenvalues h)
  have hprod_common :
      0 < ∏ k ∈ (Finset.univ.erase i).erase j,
        ((hB.eigenvalues i - hB.eigenvalues k) * (hB.eigenvalues j - hB.eigenvalues k)) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hne_i : hB.eigenvalues k ≠ hB.eigenvalues i :=
      fun h ↦ hki (hCtrl.eigenvalues_injective hB h)
    have hne_j : hB.eigenvalues k ≠ hB.eigenvalues j :=
      fun h ↦ hkj (hCtrl.eigenvalues_injective hB h)
    rcases hconsec k with hle | hge
    · have hlt : hB.eigenvalues k < hB.eigenvalues i := lt_of_le_of_ne hle hne_i
      exact mul_pos (by linarith) (by linarith)
    · have hgt : hB.eigenvalues j < hB.eigenvalues k := lt_of_le_of_ne hge hne_j.symm
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hqi : q.eval (hB.eigenvalues i) =
      ‖hB.eigenvectorBasis i r‖ ^ 2 * (hB.eigenvalues i - hB.eigenvalues j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (hB.eigenvalues i - hB.eigenvalues k) := by
    rw [eval_realCharpoly_deleteVertex_at_eigenvalue hB r i,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ hB.eigenvalues i - hB.eigenvalues k)
        (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j⟩),
      mul_assoc]
  have hqj : q.eval (hB.eigenvalues j) =
      ‖hB.eigenvectorBasis j r‖ ^ 2 * (hB.eigenvalues j - hB.eigenvalues i) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (hB.eigenvalues j - hB.eigenvalues k) := by
    have herase : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j :=
      Finset.erase_right_comm
    rw [eval_realCharpoly_deleteVertex_at_eigenvalue hB r j,
      ← Finset.mul_prod_erase (Finset.univ.erase j) (fun k ↦ hB.eigenvalues j - hB.eigenvalues k)
        (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ i⟩),
      herase, mul_assoc]
  have hsign : q.eval (hB.eigenvalues i) * q.eval (hB.eigenvalues j) < 0 := by
    rw [hqi, hqj]
    have hmul :
        (‖hB.eigenvectorBasis i r‖ ^ 2 * (hB.eigenvalues i - hB.eigenvalues j) *
            ∏ k ∈ (Finset.univ.erase i).erase j, (hB.eigenvalues i - hB.eigenvalues k)) *
          (‖hB.eigenvectorBasis j r‖ ^ 2 * (hB.eigenvalues j - hB.eigenvalues i) *
            ∏ k ∈ (Finset.univ.erase i).erase j, (hB.eigenvalues j - hB.eigenvalues k)) =
          -(‖hB.eigenvectorBasis i r‖ ^ 2 * ‖hB.eigenvectorBasis j r‖ ^ 2 *
            (hB.eigenvalues j - hB.eigenvalues i) ^ 2 *
            ∏ k ∈ (Finset.univ.erase i).erase j,
              ((hB.eigenvalues i - hB.eigenvalues k) *
                (hB.eigenvalues j - hB.eigenvalues k))) := by
      rw [Finset.prod_mul_distrib]
      ring
    rw [hmul]
    exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos (hv_pos i) (hv_pos j))
      (sq_pos_of_pos (sub_pos.mpr hij))) hprod_common)
  have hex : ∃ θ ∈ Set.Ioo (hB.eigenvalues i) (hB.eigenvalues j), θ ∈ spectrumFinset hBr := by
    have hcont : ContinuousOn (fun x ↦ q.eval x) (Set.Icc (hB.eigenvalues i) (hB.eigenvalues j)) :=
      q.continuous.continuousOn
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with hneg | hpos
    · have hpos_j : 0 < q.eval (hB.eigenvalues j) :=
        pos_of_mul_neg_right hsign hneg.le
      obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
        intermediate_value_Ioo hij.le hcont (Set.mem_Ioo.mpr ⟨hneg, hpos_j⟩)
      exact ⟨θ, hθ_mem, (realCharpoly_eval_eq_zero_iff hBr θ).mp hθ_eq⟩
    · have hneg_j : q.eval (hB.eigenvalues j) < 0 :=
        neg_of_mul_neg_right hsign hpos.le
      obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
        intermediate_value_Ioo' hij.le hcont (Set.mem_Ioo.mpr ⟨hneg_j, hpos⟩)
      exact ⟨θ, hθ_mem, (realCharpoly_eval_eq_zero_iff hBr θ).mp hθ_eq⟩
  obtain ⟨θ, hθ_ioo, hθ_spec⟩ := hex
  refine ⟨θ, ⟨hθ_ioo, hθ_spec⟩, fun θ' ⟨hθ'_ioo, hθ'_spec⟩ ↦ ?_⟩
  by_contra hne
  have hroot (x : ℝ) (hx_ioo : x ∈ Set.Ioo (hB.eigenvalues i) (hB.eigenvalues j))
      (hx_spec : x ∈ spectrumFinset hBr) : resolventReal hB r x = 0 := by
    have hx_notMem : x ∉ spectrumFinset hB := by
      rw [mem_spectrumFinset_iff]
      rintro ⟨k, rfl⟩
      rcases hconsec k with hle | hge
      · linarith [hx_ioo.1]
      · linarith [hx_ioo.2]
    rw [resolventReal_eq_ratio hB r hx_notMem,
      (realCharpoly_eval_eq_zero_iff hBr x).mpr hx_spec, zero_div]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := strictAntiOn_resolvent_interval hB r hlt fun k ↦ by
      rcases hconsec k with hle | hge
      · exact Or.inl (lt_of_le_of_lt hle hθ'_ioo.1)
      · exact Or.inr (lt_of_lt_of_le hθ_ioo.2 hge)
    linarith [hroot θ hθ_ioo hθ_spec, hroot θ' hθ'_ioo hθ'_spec]
  · have hstrict := strictAntiOn_resolvent_interval hB r hgt fun k ↦ by
      rcases hconsec k with hle | hge
      · exact Or.inl (lt_of_le_of_lt hle hθ_ioo.1)
      · exact Or.inr (lt_of_lt_of_le hθ'_ioo.2 hge)
    linarith [hroot θ hθ_ioo hθ_spec, hroot θ' hθ'_ioo hθ'_spec]

/-- Sharp repair of Lemma 6 (`lemma:controllable-condition`) for `2 ≤ |W|`:
for any PSD Hermitian `A` and nonsingular Hermitian `B` with `(B⁻¹ r r).re > 0`,
`min (lambdaMin hB) (lambdaMin (B \ r)) ≤ lambdaMin (X^{(Y, r)})`. -/
theorem lambdaMin_rootedProduct_ge_min [Nonempty V] [Nonempty W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hApsd : A.PosSemidef)
    (hB : B.IsHermitian) {r : W} [Nonempty {w : W // w ≠ r}]
    (hBdet : B.det ≠ 0) (hPos : 0 < (B⁻¹ r r).re) :
    min (lambdaMin hB) (lambdaMin (deleteVertex_isHermitian hB r)) ≤
      lambdaMin (rootedProductMatrix_isHermitian hA hB r) := by
  let hM := rootedProductMatrix_isHermitian hA hB r
  let hBr := deleteVertex_isHermitian hB r
  change min (lambdaMin hB) (lambdaMin hBr) ≤ lambdaMin hM
  rw [lambdaMin_def (hA := hM)]
  refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
  by_contra hlt
  push Not at hlt
  set μ : ℝ := hM.eigenvalues k
  have hμ_lt_B : |μ| < lambdaMin hB := lt_of_lt_of_le hlt (min_le_left _ _)
  have hμ_lt_Br : |μ| < lambdaMin hBr := lt_of_lt_of_le hlt (min_le_right _ _)
  have hB_gap : ∀ i : W, hB.eigenvalues i < min μ 0 ∨ max μ 0 < hB.eigenvalues i := by
    intro i
    have hlt_i : |μ| < |hB.eigenvalues i| :=
      lt_of_lt_of_le hμ_lt_B (lambdaMin_le_abs_eigenvalue hB i)
    rcases lt_abs.mp hlt_i with hpos_i | hneg_i
    · exact Or.inr (max_lt_iff.mpr ⟨lt_of_le_of_lt (le_abs_self μ) hpos_i,
        lt_of_le_of_lt (abs_nonneg μ) hpos_i⟩)
    · exact Or.inl (lt_min_iff.mpr ⟨by linarith [neg_abs_le μ], by linarith [abs_nonneg μ]⟩)
  have hμ_notMem : μ ∉ spectrumFinset hB := by
    rw [mem_spectrumFinset_iff]
    rintro ⟨i, hi⟩
    have hle := lambdaMin_le_abs_eigenvalue hB i
    rw [hi] at hle
    linarith
  have hM_root : (realCharpoly hM).eval μ = 0 :=
    (realCharpoly_eval_eq_zero_iff hM μ).mpr ((mem_spectrumFinset_iff hM).mpr ⟨k, rfl⟩)
  rw [realCharpoly_rootedProductMatrix_eq_prod hA hB r, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hM_root
  obtain ⟨v, _, hv_root⟩ := hM_root
  set lam : ℝ := hA.eigenvalues v
  have hlam_nonneg : 0 ≤ lam := hApsd.eigenvalues_nonneg v
  rw [phiLambda_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    sub_eq_zero] at hv_root
  have hp_ne : (realCharpoly hB).eval μ ≠ 0 :=
    (realCharpoly_eval_eq_zero_iff hB μ).not.mpr hμ_notMem
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hv_root
    exact hp_ne hv_root
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg hlam_ne.symm
  have hres_μ : resolventReal hB r μ = 1 / lam := by
    rw [resolventReal_eq_ratio hB r hμ_notMem, div_eq_div_iff hp_ne hlam_ne]
    linarith
  have hres_μ_pos : 0 < resolventReal hB r μ := by rw [hres_μ]; positivity
  have hres_0_neg : resolventReal hB r 0 < 0 := by
    rw [resolventReal_zero hB r hBdet]
    linarith
  rcases lt_trichotomy μ 0 with hμ_neg | hμ_zero | hμ_pos
  · have hgap_neg : ∀ i : W, hB.eigenvalues i < μ ∨ 0 < hB.eigenvalues i := by
      intro i
      simpa [min_eq_left hμ_neg.le, max_eq_right hμ_neg.le] using hB_gap i
    have hcont : ContinuousOn (resolventReal hB r) (Set.Icc μ 0) :=
      continuousOn_resolventReal_of_gap hB r hgap_neg
    obtain ⟨θ, hθ_ioo, hθ_zero⟩ :=
      intermediate_value_Ioo' hμ_neg.le hcont (Set.mem_Ioo.mpr ⟨hres_0_neg, hres_μ_pos⟩)
    have hθ_notMem : θ ∉ spectrumFinset hB := by
      rw [mem_spectrumFinset_iff]
      rintro ⟨i, rfl⟩
      rcases hgap_neg i with h1 | h2
      · linarith [hθ_ioo.1]
      · linarith [hθ_ioo.2]
    rw [resolventReal_eq_ratio hB r hθ_notMem,
      div_eq_zero_iff] at hθ_zero
    have hq_zero : (realCharpoly hBr).eval θ = 0 :=
      hθ_zero.resolve_right ((realCharpoly_eval_eq_zero_iff hB θ).not.mpr hθ_notMem)
    obtain ⟨j, hj⟩ :=
      (mem_spectrumFinset_iff hBr).mp ((realCharpoly_eval_eq_zero_iff hBr θ).mp hq_zero)
    have hle := lambdaMin_le_abs_eigenvalue hBr j
    rw [hj, abs_of_neg hθ_ioo.2] at hle
    rw [abs_of_neg hμ_neg] at hμ_lt_Br
    linarith [hθ_ioo.1]
  · rw [hμ_zero] at hres_μ_pos
    linarith
  · have hgap_pos : ∀ i : W, hB.eigenvalues i < 0 ∨ μ < hB.eigenvalues i := by
      intro i
      simpa [min_eq_right hμ_pos.le, max_eq_left hμ_pos.le] using hB_gap i
    have hanti := strictAntiOn_resolvent_interval hB r hμ_pos hgap_pos
    linarith

/-- Singleton case (`|W| = 1`) of the sharp Lemma 6 repair:
for PSD Hermitian `A` and `1 × 1` nonsingular Hermitian `B` with `(B⁻¹ r r).re > 0`,
`lambdaMin hB ≤ lambdaMin (X^{(Y, r)})`. -/
theorem lambdaMin_rootedProduct_ge_of_subsingleton [Nonempty V] [Nonempty W] [Subsingleton W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hApsd : A.PosSemidef)
    (hB : B.IsHermitian) {r : W} (hBdet : B.det ≠ 0) (hPos : 0 < (B⁻¹ r r).re) :
    lambdaMin hB ≤ lambdaMin (rootedProductMatrix_isHermitian hA hB r) := by
  let hM := rootedProductMatrix_isHermitian hA hB r
  let hBr := deleteVertex_isHermitian hB r
  have huniv : (Finset.univ : Finset W) = {r} := by
    ext w; simp [Subsingleton.elim w r]
  have hempty : (Finset.univ : Finset {w : W // w ≠ r}) = ∅ := by
    ext ⟨w, hw⟩; exact absurd (Subsingleton.elim w r) hw
  have hBr_one : realCharpoly hBr = 1 := by
    rw [realCharpoly_def, hempty, Finset.prod_empty]
  have hB_eig_pos : 0 < hB.eigenvalues r := by
    have hres0 := resolventReal_zero hB r hBdet
    rw [resolventReal_apply, huniv, Finset.sum_singleton] at hres0
    have hsq1 : ‖hB.eigenvectorBasis r r‖ ^ 2 = 1 := by
      have hsum := sum_sq_norm_eigenvectorBasis_eq_one hB r
      rwa [huniv, Finset.sum_singleton] at hsum
    rw [hsq1, zero_sub, div_neg] at hres0
    have hinv_pos : 0 < 1 / hB.eigenvalues r := by linarith
    exact (one_div_pos).mp hinv_pos
  change lambdaMin hB ≤ lambdaMin hM
  rw [lambdaMin_def (hA := hM)]
  refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
  set μ : ℝ := hM.eigenvalues k
  have hM_root : (realCharpoly hM).eval μ = 0 :=
    (realCharpoly_eval_eq_zero_iff hM μ).mpr ((mem_spectrumFinset_iff hM).mpr ⟨k, rfl⟩)
  rw [realCharpoly_rootedProductMatrix_eq_prod hA hB r, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hM_root
  obtain ⟨v, _, hv_root⟩ := hM_root
  rw [phiLambda_def, realCharpoly_def, huniv, Finset.prod_singleton, hBr_one,
    Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, mul_one] at hv_root
  have hlam : 0 ≤ hA.eigenvalues v := hApsd.eigenvalues_nonneg v
  have hμ_ge : hB.eigenvalues r ≤ μ := by linarith
  have hlamB_le : lambdaMin hB ≤ |hB.eigenvalues r| := lambdaMin_le_abs_eigenvalue hB r
  rw [abs_of_pos hB_eig_pos] at hlamB_le
  rw [abs_of_pos (lt_of_lt_of_le hB_eig_pos hμ_ge)]
  exact hlamB_le.trans hμ_ge

/-- Condition number upper bound for the rooted product `X^{(Y, r)}`, combining Claim 1 and the
sharp Lemma 6 repair: when `A` is PSD, `B` and `B \ r` are nonsingular, and `(B⁻¹ r r).re > 0`,
`X^{(Y, r)}` is nonsingular and
`κ(X^{(Y, r)}) ≤ (λ_max(A) + λ_max(B)) / min(λ_min(B), λ_min(B \ r))`. -/
theorem conditionNumber_rootedProduct_le [Nonempty V] [Nonempty W]
    {A : Matrix V V ℂ} {B : Matrix W W ℂ} (hA : A.IsHermitian) (hApsd : A.PosSemidef)
    (hB : B.IsHermitian) {r : W} [Nonempty {w : W // w ≠ r}]
    (hBdet : B.det ≠ 0) (hBrdet : (deleteVertex B r).det ≠ 0) (hPos : 0 < (B⁻¹ r r).re) :
    (rootedProductMatrix A B r).det ≠ 0 ∧
      conditionNumber (rootedProductMatrix_isHermitian hA hB r) ≤
        (lambdaMax hA + lambdaMax hB) /
          min (lambdaMin hB) (lambdaMin (deleteVertex_isHermitian hB r)) := by
  let hM := rootedProductMatrix_isHermitian hA hB r
  let hBr := deleteVertex_isHermitian hB r
  have hmin_pos : 0 < min (lambdaMin hB) (lambdaMin hBr) :=
    lt_min (lambdaMin_pos_of_det_ne_zero hB hBdet) (lambdaMin_pos_of_det_ne_zero hBr hBrdet)
  have hmin_le : min (lambdaMin hB) (lambdaMin hBr) ≤ lambdaMin hM :=
    lambdaMin_rootedProduct_ge_min hA hApsd hB hBdet hPos
  have hM_pos : 0 < lambdaMin hM := lt_of_lt_of_le hmin_pos hmin_le
  refine ⟨det_ne_zero_of_lambdaMin_pos hM hM_pos, ?_⟩
  rw [conditionNumber_def]
  exact div_le_div₀ (add_nonneg (lambdaMax_nonneg hA) (lambdaMax_nonneg hB))
    (lambdaMax_rootedProductMatrix_le hA hB r) hmin_pos hmin_le

end ResolventAndLemma6Repair

end Papers.arxiv_2609_14537
