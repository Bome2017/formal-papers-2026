module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Papers.arxiv_2604_16041.MomentAndJNR

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Modulus and Trace-Orthogonal $\mathcal{B}$-Minimality Characterization

Hermitian matrix modulus `hermitianAbs` via the continuous functional calculus and the
trace-orthogonal modulus characterization of $\mathcal{B}$-minimal Hermitian matrices from Section 2
of *Best approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials*
(`arXiv:2604.16041`) by Tamara Bottazzi and Alejandro Varela.

## Main declarations

- **Matrix modulus `hermitianAbs`**: `hermitianAbs`, `hermitianAbs_def`,
  `isHermitian_eq_sum_rankOneDensity`, `hermitianAbs_eq_sum_rankOneDensity`,
  `hermitianAbs_isHermitian`, `hermitianAbs_posSemidef`,
  `hermitianAbs_trace_re_eq_sum_abs_eigenvalues`, `hermitianAbs_trace_pos_of_ne_zero`,
  `norm_re_trace_mul_le_l2_opNorm_mul_trace_hermitianAbs`,
  `hermitianAbs_sub_of_orthogonal_posSemidef`.
- **Trace-orthogonal modulus characterization and spectral endpoints**:
  `isMinimal_iff_exists_hermitian_traceOrth`, `mem_spectrum_pos_and_neg_norm_iff_max_min`,
  `mem_spectrum_pos_and_neg_norm_of_isMinimal`,
  `exists_densityMatrices_eigenspace_of_isMinimal`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`, Section 2:
- Theorem 1 (`\label{teo X mod}`): `isMinimal_iff_exists_hermitian_traceOrth`,
  `mem_spectrum_pos_and_neg_norm_of_isMinimal`, and
  `exists_densityMatrices_eigenspace_of_isMinimal` (making the routine nondegeneracy assumption
  `A ≠ 0` explicit for the nonzero witness `X` and spectral endpoint `±‖A‖` assertions).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2604_16041

/-! ### 0. Shared Private Helpers -/

section PrivateHelpers

open scoped Matrix.Norms.L2Operator

private lemma nonempty_of_matrix_ne_zero {ι : Type*} {A : Matrix ι ι ℂ}
    (hAne : A ≠ 0) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  exact hAne (Subsingleton.elim A 0)

private lemma isHermitian_smul_real {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
  rfl

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma unit_smul_mem_submodule {ι : Type*} [Fintype ι]
    {V : Submodule ℂ (EuclideanSpace ℂ ι)} {v : EuclideanSpace ℂ ι}
    (hv : v ∈ V) (hvne : v ≠ 0) :
    ((‖v‖ : ℂ)⁻¹ • v) ∈ V ∧ ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨V.smul_mem _ hv, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

private lemma abs_re_inner_le_l2_opNorm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    |(⟪v, M.toEuclideanLin v⟫_ℂ).re| ≤ ‖M‖ := by
  calc |(⟪v, M.toEuclideanLin v⟫_ℂ).re|
      ≤ ‖⟪v, M.toEuclideanLin v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := by
        gcongr
        rw [← l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm v
    _ = ‖M‖ := by rw [hv, one_mul, mul_one]

end PrivateHelpers

/-! ### 1. Matrix Modulus `hermitianAbs` -/

section HermitianAbs

open scoped Matrix.Norms.L2Operator

/-- Matrix modulus `|X| = cfc abs X` via the continuous functional calculus on Hermitian
matrices. -/
def hermitianAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (abs : ℝ → ℝ) X

/-- Definitional unfolding of `hermitianAbs`. -/
theorem hermitianAbs_def {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    hermitianAbs X = cfc (abs : ℝ → ℝ) X := by rfl

private lemma cfc_eq_sum_rankOneDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = ∑ i, (f (hX.eigenvalues i) : ℂ) • rankOneDensity (hX.eigenvectorBasis i) := by
  rw [hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  ext r c
  simp only [Matrix.mul_apply, diagonal_apply, star_apply, Function.comp_apply,
    Complex.coe_algebraMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneDensity_apply,
    IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Spectral rank-one expansion of a Hermitian matrix `X`. -/
theorem isHermitian_eq_sum_rankOneDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = ∑ i, (hX.eigenvalues i : ℂ) • rankOneDensity (hX.eigenvectorBasis i) := by
  simpa [cfc_id' ℝ X hX.isSelfAdjoint] using cfc_eq_sum_rankOneDensity hX id

/-- Spectral rank-one expansion of `hermitianAbs X` for Hermitian `X`. -/
theorem hermitianAbs_eq_sum_rankOneDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    hermitianAbs X =
      ∑ i, ((|hX.eigenvalues i| : ℝ) : ℂ) • rankOneDensity (hX.eigenvectorBasis i) :=
  cfc_eq_sum_rankOneDensity hX abs

/-- `hermitianAbs X` is always Hermitian. -/
theorem hermitianAbs_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : (hermitianAbs X).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate (abs : ℝ → ℝ) X)

/-- `hermitianAbs X` is always positive semidefinite. -/
theorem hermitianAbs_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : (hermitianAbs X).PosSemidef := by
  open scoped MatrixOrder in
  exact Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ abs_nonneg x)

/-- Real trace of `hermitianAbs X` equals the sum of the absolute values of the eigenvalues of
`X`. -/
theorem hermitianAbs_trace_re_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (hermitianAbs X).trace.re = ∑ i, |hX.eigenvalues i| := by
  rw [hermitianAbs_def, hX.trace_cfc abs, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

/-- For a nonzero Hermitian matrix `X`, `(hermitianAbs X).trace.re > 0`. -/
theorem hermitianAbs_trace_pos_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (hXne : X ≠ 0) :
    0 < (hermitianAbs X).trace.re := by
  rw [hermitianAbs_trace_re_eq_sum_abs_eigenvalues hX]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hX.eigenvalues_eq_zero_iff.not.mpr hXne)
  exact Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩

/-- Trace Cauchy-Schwarz bound: `|(M * X).trace.re| ≤ ‖M‖ * (hermitianAbs X).trace.re` for
any matrix `M` and Hermitian matrix `X`. -/
theorem norm_re_trace_mul_le_l2_opNorm_mul_trace_hermitianAbs
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    |(M * X).trace.re| ≤ ‖M‖ * (hermitianAbs X).trace.re := by
  have htr : ((M * X).trace).re =
      ∑ i, hX.eigenvalues i *
        (⟪hX.eigenvectorBasis i, M.toEuclideanLin (hX.eigenvectorBasis i)⟫_ℂ).re := by
    conv_lhs => rw [isHermitian_eq_sum_rankOneDensity hX]
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, trace_smul, trace_mul_comm, trace_rankOneDensity_mul, smul_eq_mul,
      ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
  rw [htr, hermitianAbs_trace_re_eq_sum_abs_eigenvalues hX, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm ‖M‖]
  exact mul_le_mul_of_nonneg_left
    (abs_re_inner_le_l2_opNorm' M (hX.eigenvectorBasis.norm_eq_one i)) (abs_nonneg _)

/-- For orthogonal positive semidefinite matrices `P` and `Q`, `|P - Q| = P + Q`. -/
theorem hermitianAbs_sub_of_orthogonal_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : P * Q = 0) :
    hermitianAbs (P - Q) = P + Q := by
  have hQP : Q * P = 0 := by
    have h := congrArg conjTranspose hPQ
    rwa [conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq, conjTranspose_zero] at h
  have hX : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  have hS : (P + Q).PosSemidef := hP.add hQ
  have hsq : (P + Q) * (P + Q) = star (P - Q) * (P - Q) := by
    rw [star_eq_conjTranspose, hX.eq]
    calc (P + Q) * (P + Q)
        = P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = P * P - P * Q - Q * P + Q * Q := by rw [hPQ, hQP]; simp
      _ = (P - Q) * (P - Q) := by noncomm_ring
  open scoped MatrixOrder in
  have habs : (abs : ℝ → ℝ) = norm := funext fun r ↦ (Real.norm_eq_abs r).symm
  open scoped MatrixOrder in
  rw [hermitianAbs_def, habs, ← CFC.abs_eq_cfc_norm (P - Q) hX.isSelfAdjoint, CFC.abs]
  open scoped MatrixOrder in
  exact CFC.sqrt_unique hsq hS.nonneg

end HermitianAbs

/-! ### 2. Trace-Orthogonal Modulus Characterization and Spectral Endpoints (Theorem 1) -/

section TheoremOne

open scoped Matrix.Norms.L2Operator

private lemma exists_hermitianTracePairing_eq {ι : Type*} [Fintype ι]
    (f : selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] ℝ) :
    ∃ X₀ : selfAdjoint (Matrix ι ι ℂ), ∀ M, f M = hermitianTracePairing ι X₀ M := by
  let valL : selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite ℝ (Matrix ι ι ℂ) := Module.Finite.trans ℂ (Matrix ι ι ℂ)
  have : Module.Finite ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
    Module.Finite.of_injective valL Subtype.val_injective
  let Φ : selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] Module.Dual ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
    hermitianTracePairing ι
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro X₀ hX₀
    have hself : hermitianTracePairing ι X₀ X₀ = 0 := congrArg (fun ℓ ↦ ℓ X₀) hX₀
    have hX : (X₀ : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr X₀.2
    have hsum : hermitianTracePairing ι X₀ X₀ =
        ∑ i, ∑ j, Complex.normSq ((X₀ : Matrix ι ι ℂ) i j) := by
      rw [hermitianTracePairing_apply]
      conv_lhs => arg 1; arg 1; arg 1; rw [← hX.eq]
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsum] at hself
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hself
    refine Subtype.ext (Matrix.ext fun i j ↦ Complex.normSq_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Complex.normSq_nonneg _).mp (hzero i (Finset.mem_univ i)) j (Finset.mem_univ j)
  obtain ⟨X₀, hX₀⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm)).mp hinj f
  exact ⟨X₀, fun M ↦ (congrArg (fun ℓ ↦ ℓ M) hX₀).symm⟩

private lemma eq_hermitianPart_add_I_smul {ι : Type*} (B : Matrix ι ι ℂ) :
    B = hermitianPart B + Complex.I • hermitianPart ((-Complex.I) • B) := by
  ext i j
  simp only [hermitianPart_def, conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I,
    neg_neg, Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul]
  calc B i j
      = (1 / 2 : ℂ) * (B i j + star (B j i)) +
          (1 / 2 : ℂ) * (-(Complex.I ^ 2) * B i j + Complex.I ^ 2 * star (B j i)) := by
        rw [Complex.I_sq]; ring
    _ = (1 / 2 : ℂ) * (B i j + star (B j i)) +
          Complex.I * ((1 / 2 : ℂ) * (-Complex.I * B i j + Complex.I * star (B j i))) := by ring

private lemma toEuclideanLin_eq_smul_of_re_inner_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) {c : ℝ} (hc : |c| = ‖A‖)
    (hre : (⟪v, A.toEuclideanLin v⟫_ℂ).re = c) :
    A.toEuclideanLin v = (c : ℂ) • v := by
  let u := A.toEuclideanLin v
  have hu_le : ‖u‖ ≤ ‖A‖ := by
    rw [← l2_opNorm_toEuclideanCLM]; simpa [hv] using (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v
  have hinner : (⟪u - (c : ℂ) • v, u - (c : ℂ) • v⟫_ℂ).re =
      ‖u‖ ^ 2 - 2 * c * (⟪v, u⟫_ℂ).re + c ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have hvv : (⟪v, v⟫_ℂ).re = 1 := by rw [re_inner_self_eq_norm_sq, hv, one_pow]
    have h1 : (starRingEnd ℂ (c : ℂ) * ⟪v, u⟫_ℂ).re = c * (⟪v, u⟫_ℂ).re := by
      rw [Complex.conj_ofReal, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
    have h2 : ((c : ℂ) * ⟪u, v⟫_ℂ).re = c * (⟪v, u⟫_ℂ).re := by
      rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul]
      congr 1; simpa using inner_re_symm (𝕜 := ℂ) u v
    have h3 : (starRingEnd ℂ (c : ℂ) * ((c : ℂ) * ⟪v, v⟫_ℂ)).re = c ^ 2 := by
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
        ← Complex.real_smul, Complex.smul_re, hvv, smul_eq_mul, mul_one]
    rw [re_inner_self_eq_norm_sq u, h1, h2, h3]; ring
  have hsq_eq : c ^ 2 = ‖A‖ ^ 2 := by rw [← sq_abs c, hc]
  have hnorm_sub : ‖u - (c : ℂ) • v‖ ^ 2 ≤ 0 := by
    rw [← re_inner_self_eq_norm_sq, hinner, hre]
    have hsq_le : ‖u‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg A]) hu_le
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sub (sq_nonneg _))))

private lemma exists_hahnBanach_traceOrth_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0) (hmin : ∀ B ∈ ℬ, ‖A‖ ≤ ‖A + B‖) :
    ∃ X : Matrix ι ι ℂ,
      X.IsHermitian ∧ X ∈ traceOrth ℬ ∧ X ≠ 0 ∧ 0 < ((A * X).trace).re ∧
        ∀ M : Matrix ι ι ℂ, M.IsHermitian → ‖M‖ < ‖A‖ →
          ((X * M).trace).re < ((A * X).trace).re := by
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let E := selfAdjoint (Matrix ι ι ℂ)
  let s : Set E := Metric.ball 0 ‖A‖
  let t : Set E := {M : E | ∃ B ∈ ℬ, B.IsHermitian ∧ (M : Matrix ι ι ℂ) = A + B}
  have ht_conv : Convex ℝ t := by
    rintro M₁ ⟨B₁, hB₁, hB₁h, hM₁⟩ M₂ ⟨B₂, hB₂, hB₂h, hM₂⟩ a b _ _ hab
    refine ⟨(a : ℂ) • B₁ + (b : ℂ) • B₂,
      add_mem (SMulMemClass.smul_mem _ hB₁) (SMulMemClass.smul_mem _ hB₂),
      (isHermitian_smul_real hB₁h a).add (isHermitian_smul_real hB₂h b), ?_⟩
    change a • (M₁ : Matrix ι ι ℂ) + b • (M₂ : Matrix ι ι ℂ) = A + ((a : ℂ) • B₁ + (b : ℂ) • B₂)
    rw [hM₁, hM₂, ← IsScalarTower.algebraMap_smul ℂ a, ← IsScalarTower.algebraMap_smul ℂ b]
    simp only [Complex.coe_algebraMap, smul_add]
    have hA_comb : (a : ℂ) • A + (b : ℂ) • A = A := by
      rw [← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]
    calc (a : ℂ) • A + (a : ℂ) • B₁ + ((b : ℂ) • A + (b : ℂ) • B₂)
        = ((a : ℂ) • A + (b : ℂ) • A) + ((a : ℂ) • B₁ + (b : ℂ) • B₂) := by abel
      _ = A + ((a : ℂ) • B₁ + (b : ℂ) • B₂) := by rw [hA_comb]
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro M hMs ⟨B, hB, _, hMt⟩
    have hlt : ‖(M : Matrix ι ι ℂ)‖ < ‖A‖ := by
      simpa [s, Metric.mem_ball, dist_zero_right, AddSubgroup.coe_norm] using hMs
    rw [hMt] at hlt
    exact hlt.not_ge (hmin B hB)
  obtain ⟨f, u, hf_lt, hf_ge⟩ :=
    geometric_hahn_banach_open (convex_ball 0 ‖A‖) Metric.isOpen_ball ht_conv hdisj
  have hu_pos : 0 < u := by
    have h0s : (0 : E) ∈ s := by simp [s, Metric.mem_ball, hnorm_pos]
    simpa using hf_lt 0 h0s
  let A₀ : E := ⟨A, isHermitian_iff_isSelfAdjoint.mp hA⟩
  have hfA₀_ge : u ≤ f A₀ := hf_ge A₀ ⟨0, zero_mem ℬ, isHermitian_zero, by simp [A₀]⟩
  have hfB_zero : ∀ {B : Matrix ι ι ℂ}, B ∈ ℬ → (hBh : B.IsHermitian) →
      f ⟨B, isHermitian_iff_isSelfAdjoint.mp hBh⟩ = 0 := by
    intro B hB hBh
    let B₀ : E := ⟨B, isHermitian_iff_isSelfAdjoint.mp hBh⟩
    by_contra hne
    let c : ℝ := (u - f A₀ - 1) / f B₀
    have hc_mem : A₀ + c • B₀ ∈ t := by
      refine ⟨(c : ℂ) • B, SMulMemClass.smul_mem _ hB, isHermitian_smul_real hBh c, ?_⟩
      change (A₀ : Matrix ι ι ℂ) + c • (B₀ : Matrix ι ι ℂ) = A + (c : ℂ) • B
      rw [← IsScalarTower.algebraMap_smul ℂ c, Complex.coe_algebraMap]
    have hge := hf_ge (A₀ + c • B₀) hc_mem
    rw [map_add, map_smul, smul_eq_mul, show c * f B₀ = u - f A₀ - 1 from div_mul_cancel₀ _ hne]
      at hge
    linarith
  obtain ⟨X₀, hX₀⟩ := exists_hermitianTracePairing_eq f.toLinearMap
  let X : Matrix ι ι ℂ := X₀
  have hX : X.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr X₀.2
  have hf_eq_tr : ∀ (M : Matrix ι ι ℂ) (hM : M.IsHermitian),
      f ⟨M, isHermitian_iff_isSelfAdjoint.mp hM⟩ = ((X * M).trace).re := fun M hM ↦ by
    have h1 := hX₀ ⟨M, isHermitian_iff_isSelfAdjoint.mp hM⟩; rwa [hermitianTracePairing_apply] at h1
  have hXA_pos : 0 < ((A * X).trace).re := by
    have h1 := hf_eq_tr A hA; rw [trace_mul_comm] at h1; linarith
  have hXne : X ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, trace_zero, Complex.zero_re] at hXA_pos; exact lt_irrefl 0 hXA_pos
  have hXorth : X ∈ traceOrth ℬ := by
    rw [mem_traceOrth_iff]; intro B hB
    have hH : ∀ {H : Matrix ι ι ℂ}, H ∈ ℬ → H.IsHermitian → (X * H).trace = 0 :=
      fun {H} hH hHh ↦ Complex.ext (by rw [← hf_eq_tr H hHh, hfB_zero hH hHh]; rfl) (by
        have hconj : star (X * H).trace = (X * H).trace := by
          rw [← trace_conjTranspose, conjTranspose_mul, hX.eq, hHh.eq, trace_mul_comm]
        exact Complex.conj_eq_iff_im.mp hconj)
    rw [eq_hermitianPart_add_I_smul B, mul_add, trace_add, mul_smul_comm, trace_smul,
      hH (hermitianPart_mem hB) (isHermitian_hermitianPart B),
      hH (hermitianPart_mem (SMulMemClass.smul_mem (-Complex.I) hB))
        (isHermitian_hermitianPart _), smul_zero, add_zero]
  refine ⟨X, hX, hXorth, hXne, hXA_pos, fun M hM hMlt ↦ ?_⟩
  have hMs : (⟨M, isHermitian_iff_isSelfAdjoint.mp hM⟩ : E) ∈ s := by
    simpa [s, Metric.mem_ball, dist_zero_right, AddSubgroup.coe_norm] using hMlt
  have h1 := hf_lt ⟨M, isHermitian_iff_isSelfAdjoint.mp hM⟩ hMs; rw [hf_eq_tr M hM] at h1
  have h2 := hf_eq_tr A hA; rw [trace_mul_comm] at h2; linarith

/-- **Theorem 1** (`\label{teo X mod}`): A nonzero Hermitian matrix `A` is `ℬ`-minimal if and
only if there exists a nonzero Hermitian `X ∈ traceOrth ℬ` with `A * X = ‖A‖ • |X|`. -/
theorem isMinimal_iff_exists_hermitian_traceOrth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0) :
    IsMinimal ℬ A ↔
      ∃ X : Matrix ι ι ℂ,
        X.IsHermitian ∧ X ∈ traceOrth ℬ ∧ X ≠ 0 ∧ A * X = (‖A‖ : ℂ) • hermitianAbs X := by
  constructor
  · intro hmin
    rw [IsMinimal_def] at hmin
    have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    obtain ⟨X, hX, hXorth, hXne, hXA_pos, hlt_witness⟩ :=
      exists_hahnBanach_traceOrth_witness hA hAne hmin
    let sgn : ℝ → ℝ := fun r ↦ if 0 ≤ r then 1 else -1
    let M : Matrix ι ι ℂ := cfc sgn X
    have hM : M.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate sgn X)
    have hM_norm : ‖M‖ ≤ 1 := by
      rw [show M = cfc sgn X from rfl, hX.cfc_eq sgn, IsHermitian.cfc,
        Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      simp only [Function.comp_apply, sgn]; split_ifs <;> norm_num
    have hXM : X * M = hermitianAbs X := by
      rw [show M = cfc sgn X from rfl, hX.mul_cfc sgn, hermitianAbs_def]
      refine cfc_congr fun r _ ↦ ?_
      dsimp only [sgn]; split_ifs with hr
      · rw [mul_one, abs_of_nonneg hr]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hr)]
    have htr_abs_pos : 0 < (hermitianAbs X).trace.re :=
      hermitianAbs_trace_pos_of_ne_zero hX hXne
    have hge_tr : ‖A‖ * (hermitianAbs X).trace.re ≤ ((A * X).trace).re := by
      by_contra! hlt
      let q : ℝ := ((A * X).trace).re / (hermitianAbs X).trace.re
      let r : ℝ := (q + ‖A‖) / 2
      have hq_pos : 0 < q := div_pos hXA_pos htr_abs_pos
      have hq_lt : q < ‖A‖ := (div_lt_iff₀ htr_abs_pos).mpr hlt
      have hr_pos : 0 < r := by dsimp only [r]; linarith
      have hr_lt : r < ‖A‖ := by dsimp only [r]; linarith
      have hrM_norm : ‖(r : ℂ) • M‖ < ‖A‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact (mul_le_of_le_one_right hr_pos.le hM_norm).trans_lt hr_lt
      have hlt_r := hlt_witness ((r : ℂ) • M) (isHermitian_smul_real hM r) hrM_norm
      have htr_r : ((X * ((r : ℂ) • M)).trace).re = r * (hermitianAbs X).trace.re := by
        rw [mul_smul_comm, trace_smul, hXM, smul_eq_mul, ← Complex.real_smul, Complex.smul_re,
          smul_eq_mul]
      rw [htr_r] at hlt_r
      have hcontr : ((A * X).trace).re < r * (hermitianAbs X).trace.re :=
        (div_lt_iff₀ htr_abs_pos).mp (by dsimp only [r]; linarith)
      linarith
    have heq_tr : ((A * X).trace).re = ‖A‖ * (hermitianAbs X).trace.re := le_antisymm
      ((le_abs_self _).trans (norm_re_trace_mul_le_l2_opNorm_mul_trace_hermitianAbs A hX)) hge_tr
    let b := hX.eigenvectorBasis
    have htr_expand : ((A * X).trace).re =
        ∑ j, hX.eigenvalues j * (⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re := by
      conv_lhs => rw [isHermitian_eq_sum_rankOneDensity hX]
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, trace_smul, trace_mul_comm, trace_rankOneDensity_mul, smul_eq_mul,
        ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
    have hsum_diff : ∑ j, (|hX.eigenvalues j| * ‖A‖ -
        hX.eigenvalues j * (⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← hermitianAbs_trace_re_eq_sum_abs_eigenvalues hX, ← htr_expand, mul_comm, heq_tr,
        sub_self]
    have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ |hX.eigenvalues j| * ‖A‖ -
        hX.eigenvalues j * (⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re := fun j _ ↦ by
      have hle1 : hX.eigenvalues j * (⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re ≤
          |hX.eigenvalues j| * |(⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
      have hle2 : |hX.eigenvalues j| * |(⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re| ≤
          |hX.eigenvalues j| * ‖A‖ :=
        mul_le_mul_of_nonneg_left (abs_re_inner_le_l2_opNorm' A (b.norm_eq_one j)) (abs_nonneg _)
      linarith
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_diff
    have hAb : ∀ j : ι, (hX.eigenvalues j : ℂ) • A.toEuclideanLin (b j) =
        ((|hX.eigenvalues j| * ‖A‖ : ℝ) : ℂ) • b j := fun j ↦ by
      have hj := sub_eq_zero.mp (hterm_zero j (Finset.mem_univ j))
      rcases lt_trichotomy (hX.eigenvalues j) 0 with hneg | h0 | hpos
      · have hre : (⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re = -‖A‖ := by
          rw [abs_of_neg hneg] at hj; nlinarith
        have hAv := toEuclideanLin_eq_smul_of_re_inner_eq A (b.norm_eq_one j)
          (by rw [abs_neg, abs_of_pos hnorm_pos]) hre
        rw [hAv, smul_smul, ← Complex.ofReal_mul, abs_of_neg hneg]; congr 1; push_cast; ring
      · rw [h0, Complex.ofReal_zero, zero_smul, abs_zero, zero_mul, Complex.ofReal_zero, zero_smul]
      · have hre : (⟪b j, A.toEuclideanLin (b j)⟫_ℂ).re = ‖A‖ := by
          rw [abs_of_pos hpos] at hj; nlinarith
        have hAv := toEuclideanLin_eq_smul_of_re_inner_eq A (b.norm_eq_one j)
          (abs_of_pos hnorm_pos) hre
        rw [hAv, smul_smul, ← Complex.ofReal_mul, abs_of_pos hpos, mul_comm]
    have hAX : A * X = (‖A‖ : ℂ) • hermitianAbs X := by
      apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
      conv_lhs => rw [isHermitian_eq_sum_rankOneDensity hX]
      conv_rhs => rw [hermitianAbs_eq_sum_rankOneDensity hX]
      rw [Matrix.mul_sum, map_sum, LinearMap.sum_apply, map_smul, map_sum,
        LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply,
        toEuclideanLin_rankOneDensity, map_smul, smul_comm (hX.eigenvalues j : ℂ) ⟪b j, x⟫_ℂ,
        hAb j, map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneDensity, smul_smul,
        smul_smul, smul_smul]
      congr 1; push_cast; ring
    exact ⟨X, hX, hXorth, hXne, hAX⟩
  · rintro ⟨X, hX, hXorth, hXne, hAX⟩
    rw [IsMinimal_def]; intro B hB
    have hBX : (B * X).trace = 0 := by
      rw [trace_mul_comm]; exact (mem_traceOrth_iff.mp hXorth) B hB
    have htr : ((A + B) * X).trace = (‖A‖ : ℂ) * (hermitianAbs X).trace := by
      rw [add_mul, trace_add, hBX, add_zero, hAX, trace_smul, smul_eq_mul]
    have hre : (((A + B) * X).trace).re = ‖A‖ * (hermitianAbs X).trace.re := by
      rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hbound : ‖A‖ * (hermitianAbs X).trace.re ≤ ‖A + B‖ * (hermitianAbs X).trace.re := by
      rw [← hre]
      exact (le_abs_self _).trans
        (norm_re_trace_mul_le_l2_opNorm_mul_trace_hermitianAbs (A + B) hX)
    exact le_of_mul_le_mul_right hbound (hermitianAbs_trace_pos_of_ne_zero hX hXne)

/-- For a nonzero Hermitian matrix `A`, `±‖A‖ ∈ spectrum ℂ A` iff `maxEigenvalue A = ‖A‖` and
`minEigenvalue A = -‖A‖`. -/
theorem mem_spectrum_pos_and_neg_norm_iff_max_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0) :
    ((‖A‖ : ℂ) ∈ spectrum ℂ A ∧ (-(‖A‖ : ℂ)) ∈ spectrum ℂ A) ↔
      (maxEigenvalue A = ‖A‖ ∧ minEigenvalue A = -‖A‖) := by
  have : Nonempty ι := nonempty_of_matrix_ne_zero hAne
  have hnorm_eq := l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA
  have hmax_le : maxEigenvalue A ≤ ‖A‖ := by rw [hnorm_eq]; exact le_max_left _ _
  have hneg_min_le : -minEigenvalue A ≤ ‖A‖ := by rw [hnorm_eq]; exact le_max_right _ _
  rw [hA.spectrum_eq_image_range, maxEigenvalue_eq_sup'_eigenvalues hA,
    minEigenvalue_eq_inf'_eigenvalues hA]
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨iPos, hiPos⟩, ⟨iNeg, hiNeg⟩⟩
    have h1 : ‖A‖ ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
      rw [← Complex.ofReal_injective hiPos]
      exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ iPos)
    have h2 : Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤ -‖A‖ := by
      have : (hA.eigenvalues iNeg : ℂ) = ((-‖A‖ : ℝ) : ℂ) := by simpa using hiNeg
      rw [← Complex.ofReal_injective this]
      exact Finset.inf'_le hA.eigenvalues (Finset.mem_univ iNeg)
    rw [maxEigenvalue_eq_sup'_eigenvalues hA] at hmax_le
    rw [minEigenvalue_eq_inf'_eigenvalues hA] at hneg_min_le
    exact ⟨le_antisymm hmax_le h1, le_antisymm h2 (by linarith)⟩
  · rintro ⟨hmax, hmin⟩
    obtain ⟨iPos, _, hiPos⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
    obtain ⟨iNeg, _, hiNeg⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
    refine ⟨⟨iPos, by rw [← hiPos, hmax]; rfl⟩, ⟨iNeg, ?_⟩⟩
    rw [← hiNeg, hmin]; push_cast; rfl

private lemma toEuclideanLin_eigenvectorBasis_of_mul_eq_smul_abs
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A X : Matrix ι ι ℂ}
    (hAX : A * X = (‖A‖ : ℂ) • hermitianAbs X) (hX : X.IsHermitian)
    {j : ι} (hj : hX.eigenvalues j ≠ 0) :
    A.toEuclideanLin (hX.eigenvectorBasis j) =
      (if 0 < hX.eigenvalues j then (‖A‖ : ℂ) else -(‖A‖ : ℂ)) • hX.eigenvectorBasis j := by
  let v := hX.eigenvectorBasis j
  have h1 : A.toEuclideanLin (X.toEuclideanLin v) =
      ((‖A‖ : ℂ) • (hermitianAbs X).toEuclideanLin v) := by
    have heq := congrArg (fun M : Matrix ι ι ℂ ↦ M.toEuclideanLin v) hAX
    simpa only [toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply] using heq
  have hXv : X.toEuclideanLin v = (hX.eigenvalues j : ℂ) • v :=
    hX.toEuclideanLin_eigenvectorBasis j
  have habsv : (hermitianAbs X).toEuclideanLin v = ((|hX.eigenvalues j| : ℝ) : ℂ) • v := by
    rw [hermitianAbs_def]
    exact hX.toEuclideanLin_cfc_apply_of_apply_eq_smul abs hXv
  rw [hXv, habsv, map_smul, smul_smul] at h1
  have hjC : (hX.eigenvalues j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
  have hcancel : A.toEuclideanLin v =
      ((hX.eigenvalues j : ℂ)⁻¹ * ((‖A‖ : ℂ) * ((|hX.eigenvalues j| : ℝ) : ℂ))) • v := by
    calc A.toEuclideanLin v
        = (hX.eigenvalues j : ℂ)⁻¹ • ((hX.eigenvalues j : ℂ) • A.toEuclideanLin v) :=
          (inv_smul_smul₀ hjC _).symm
      _ = (hX.eigenvalues j : ℂ)⁻¹ • (((‖A‖ : ℂ) * ((|hX.eigenvalues j| : ℝ) : ℂ)) • v) := by
          rw [h1]
      _ = _ := smul_smul _ _ _
  rw [hcancel]; congr 1
  split_ifs with hpos
  · rw [abs_of_pos hpos]; field_simp [hjC]
  · have hneg : hX.eigenvalues j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj
    rw [abs_of_neg hneg]; push_cast; field_simp [hjC]

/-- **Theorem 1 (spectral part)** (`\label{teo X mod}`): if `A` is nonzero Hermitian, `1 ∈ ℬ`,
and `A` is `ℬ`-minimal, then `±‖A‖ ∈ spectrum ℂ A`, `maxEigenvalue A = ‖A‖`, and
`minEigenvalue A = -‖A‖`. -/
theorem mem_spectrum_pos_and_neg_norm_of_isMinimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    (hmin : IsMinimal ℬ A) :
    (‖A‖ : ℂ) ∈ spectrum ℂ A ∧ (-(‖A‖ : ℂ)) ∈ spectrum ℂ A ∧
      maxEigenvalue A = ‖A‖ ∧ minEigenvalue A = -‖A‖ := by
  have : Nonempty ι := nonempty_of_matrix_ne_zero hAne
  obtain ⟨X, hX, hXorth, hXne, hAX⟩ :=
    (isMinimal_iff_exists_hermitian_traceOrth hA hAne).mp hmin
  have hXtr0 : X.trace = 0 := by simpa using (mem_traceOrth_iff.mp hXorth) 1 h1
  have hsum0 : ∑ i, hX.eigenvalues i = 0 := by
    have htr : ((∑ i, hX.eigenvalues i : ℝ) : ℂ) = 0 := by
      simpa [Complex.ofReal_sum, hXtr0] using hX.trace_eq_sum_eigenvalues.symm
    exact Complex.ofReal_injective htr
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hX.eigenvalues_eq_zero_iff.not.mpr hXne)
  have hex_pos : ∃ iPos, 0 < hX.eigenvalues iPos := by
    by_contra! hle
    have hall0 : ∀ i ∈ Finset.univ, hX.eigenvalues i = 0 := by
      have h' : ∑ i, (-hX.eigenvalues i) = 0 := by simp [hsum0]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_nonneg.mpr (hle i)).mp h'
      intro i hi; linarith [hz i hi]
    exact hi₀ (hall0 i₀ (Finset.mem_univ i₀))
  have hex_neg : ∃ iNeg, hX.eigenvalues iNeg < 0 := by
    by_contra! hge
    exact hi₀ ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hge i).mp hsum0 i₀ (Finset.mem_univ i₀))
  obtain ⟨iPos, hiPos⟩ := hex_pos
  obtain ⟨iNeg, hiNeg⟩ := hex_neg
  have hvPos : A.toEuclideanLin (hX.eigenvectorBasis iPos) =
      (‖A‖ : ℂ) • hX.eigenvectorBasis iPos := by
    simpa [hiPos] using toEuclideanLin_eigenvectorBasis_of_mul_eq_smul_abs hAX hX hiPos.ne'
  have hvNeg : A.toEuclideanLin (hX.eigenvectorBasis iNeg) =
      (-(‖A‖ : ℂ)) • hX.eigenvectorBasis iNeg := by
    simpa [not_lt.mpr hiNeg.le] using
      toEuclideanLin_eigenvectorBasis_of_mul_eq_smul_abs hAX hX hiNeg.ne
  have hmax : maxEigenvalue A = ‖A‖ := le_antisymm
    (by rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA]; exact le_max_left _ _) <| by
      have hre : (⟪hX.eigenvectorBasis iPos,
          A.toEuclideanLin (hX.eigenvectorBasis iPos)⟫_ℂ).re = ‖A‖ := by
        rw [hvPos, inner_smul_right, hX.eigenvectorBasis.inner_eq_one iPos, mul_one,
          Complex.ofReal_re]
      exact hre ▸ le_maxEigenvalue_of_norm_eq_one A (hX.eigenvectorBasis.norm_eq_one iPos)
  have hmin_eq : minEigenvalue A = -‖A‖ := le_antisymm
    (by
      have hre : (⟪hX.eigenvectorBasis iNeg,
          A.toEuclideanLin (hX.eigenvectorBasis iNeg)⟫_ℂ).re = -‖A‖ := by
        rw [hvNeg, inner_smul_right, hX.eigenvectorBasis.inner_eq_one iNeg, mul_one,
          ← Complex.ofReal_neg, Complex.ofReal_re]
      exact hre ▸ minEigenvalue_le_of_norm_eq_one A (hX.eigenvectorBasis.norm_eq_one iNeg))
    (by
      have h := l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA
      have : -minEigenvalue A ≤ ‖A‖ := by rw [h]; exact le_max_right _ _
      linarith)
  have hspec := (mem_spectrum_pos_and_neg_norm_iff_max_min hA hAne).mpr ⟨hmax, hmin_eq⟩
  exact ⟨hspec.1, hspec.2, hmax, hmin_eq⟩

private lemma hermitian_mul_hermitianAbs_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X : Matrix ι ι ℂ} (hX : X.IsHermitian) (hAX : A * X = (‖A‖ : ℂ) • hermitianAbs X) :
    A * hermitianAbs X = (‖A‖ : ℂ) • X := by
  apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  conv_lhs => rw [hermitianAbs_eq_sum_rankOneDensity hX]
  conv_rhs => rw [isHermitian_eq_sum_rankOneDensity hX]
  rw [Matrix.mul_sum, map_sum, LinearMap.sum_apply, map_smul, map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_rankOneDensity, map_smul,
    smul_comm ((|hX.eigenvalues j| : ℝ) : ℂ) ⟪hX.eigenvectorBasis j, x⟫_ℂ]
  by_cases hj : hX.eigenvalues j = 0
  · rw [hj, abs_zero, Complex.ofReal_zero, zero_smul, zero_smul, map_zero, LinearMap.zero_apply,
      smul_zero, smul_zero]
  · have hv := toEuclideanLin_eigenvectorBasis_of_mul_eq_smul_abs hAX hX hj
    rw [hv, map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneDensity]
    simp_rw [smul_smul]; congr 1
    split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · have hneg : hX.eigenvalues j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj
      rw [abs_of_neg hneg]; push_cast; ring

section MatrixOrderHelpers

open scoped MatrixOrder

private lemma hermitianAbs_add_self_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ((1 / 2 : ℂ) • (hermitianAbs X + X)).PosSemidef := by
  have hcfc : (1 / 2 : ℂ) • (hermitianAbs X + X) = cfc (fun r : ℝ ↦ (|r| + r) / 2) X := by
    have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ X) := fun f ↦
      X.finite_real_spectrum.continuousOn f
    rw [hermitianAbs_def]
    conv_lhs => arg 2; arg 2; rw [← cfc_id' ℝ X hX.isSelfAdjoint]
    rw [← cfc_add X abs (fun x ↦ x) (hcont _) (hcont _)]
    have hsmul : (1 / 2 : ℂ) • cfc (fun x : ℝ ↦ |x| + x) X =
        ((1 / 2 : ℝ) : ℝ) • cfc (fun x : ℝ ↦ |x| + x) X := by
      rw [← IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ), Complex.coe_algebraMap]; norm_num
    rw [hsmul, ← cfc_smul (1 / 2 : ℝ) (fun x : ℝ ↦ |x| + x) X (hcont _)]
    refine cfc_congr fun r _ ↦ ?_; change 1 / 2 * (|r| + r) = (|r| + r) / 2; ring
  rw [hcfc]
  exact Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun r _ ↦ by
    have := neg_le_abs r; linarith [abs_nonneg r])

private lemma hermitianAbs_sub_self_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ((1 / 2 : ℂ) • (hermitianAbs X - X)).PosSemidef := by
  have hneg : hermitianAbs (-X) = hermitianAbs X := by
    have habs : (abs : ℝ → ℝ) = norm := funext fun r ↦ (Real.norm_eq_abs r).symm
    rw [hermitianAbs_def, hermitianAbs_def, habs,
      ← CFC.abs_eq_cfc_norm (-X) hX.neg.isSelfAdjoint,
      ← CFC.abs_eq_cfc_norm X hX.isSelfAdjoint, CFC.abs_neg]
  simpa [sub_eq_add_neg, hneg] using hermitianAbs_add_self_posSemidef hX.neg

end MatrixOrderHelpers

/-- Construction of matching density matrices supported on `maxEigenspace A` and
`minEigenspace A` from `ℬ`-minimality of a nonzero Hermitian matrix `A` (`1 ∈ ℬ`). -/
theorem exists_densityMatrices_eigenspace_of_isMinimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hAne : A ≠ 0) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    (hmin : IsMinimal ℬ A) :
    ∃ ρ_pos ∈ subspaceDensityMatrices (maxEigenspace A),
      ∃ ρ_neg ∈ subspaceDensityMatrices (minEigenspace A),
        ∀ C ∈ ℬ, (ρ_pos * C).trace = (ρ_neg * C).trace := by
  obtain ⟨_, _, hmax, hmin_eq⟩ := mem_spectrum_pos_and_neg_norm_of_isMinimal hA hAne h1 hmin
  obtain ⟨X, hX, hXorth, hXne, hAX⟩ :=
    (isMinimal_iff_exists_hermitian_traceOrth hA hAne).mp hmin
  have hAXabs : A * hermitianAbs X = (‖A‖ : ℂ) • X :=
    hermitian_mul_hermitianAbs_eq_smul hX hAX
  let Xpos : Matrix ι ι ℂ := (1 / 2 : ℂ) • (hermitianAbs X + X)
  let Xneg : Matrix ι ι ℂ := (1 / 2 : ℂ) • (hermitianAbs X - X)
  have hXpos_psd : Xpos.PosSemidef := hermitianAbs_add_self_posSemidef hX
  have hXneg_psd : Xneg.PosSemidef := hermitianAbs_sub_self_posSemidef hX
  have hXtr0 : X.trace = 0 := by simpa using (mem_traceOrth_iff.mp hXorth) 1 h1
  have hsub_eq : Xpos - Xneg = X := by
    ext i j; simp only [Xpos, Xneg, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]; ring
  have hadd_eq : Xpos + Xneg = hermitianAbs X := by
    ext i j; simp only [Xpos, Xneg, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have htr_eq : Xpos.trace = Xneg.trace := by
    have h := congrArg Matrix.trace hsub_eq; rw [trace_sub, hXtr0] at h; exact sub_eq_zero.mp h
  have ht_pos : 0 < (Xpos.trace).re := by
    have htr_sum : Xpos.trace + Xneg.trace = (hermitianAbs X).trace := by rw [← trace_add, hadd_eq]
    have hre : 2 * (Xpos.trace).re = (hermitianAbs X).trace.re := by
      have h := congrArg Complex.re htr_sum; rw [Complex.add_re, ← htr_eq] at h; linarith
    linarith [hermitianAbs_trace_pos_of_ne_zero hX hXne]
  let t : ℝ := (Xpos.trace).re
  let ρ_pos : Matrix ι ι ℂ := (t⁻¹ : ℝ) • Xpos
  let ρ_neg : Matrix ι ι ℂ := (t⁻¹ : ℝ) • Xneg
  have hAXpos : A * Xpos = (‖A‖ : ℂ) • Xpos := by
    simp only [Xpos, mul_smul_comm, mul_add, hAXabs, hAX]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hAXneg : A * Xneg = (-(‖A‖ : ℂ)) • Xneg := by
    simp only [Xneg, mul_smul_comm, mul_sub, hAXabs, hAX]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hXpos_im : (Xpos.trace).im = 0 := (RCLike.nonneg_iff.mp hXpos_psd.trace_nonneg).2
  have hρpos_mem : ρ_pos ∈ subspaceDensityMatrices (maxEigenspace A) := by
    rw [mem_subspaceDensityMatrices_iff, mem_densityMatrices_iff]
    refine ⟨⟨hXpos_psd.smul (inv_nonneg.mpr ht_pos.le), ?_⟩, ?_⟩
    · have htr : Xpos.trace = (t : ℂ) := Complex.ext rfl hXpos_im
      dsimp only [ρ_pos]
      rw [← IsScalarTower.algebraMap_smul ℂ t⁻¹, Complex.coe_algebraMap, trace_smul, htr,
        smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]
    · rintro _ ⟨v, rfl⟩
      rw [mem_maxEigenspace_iff, hmax]
      have heq := congrArg (fun M : Matrix ι ι ℂ ↦ M.toEuclideanLin v) hAXpos
      simp only [toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply] at heq
      dsimp only [ρ_pos]
      rw [← IsScalarTower.algebraMap_smul ℂ t⁻¹, Complex.coe_algebraMap, map_smul,
        LinearMap.smul_apply, map_smul, heq, smul_comm]
  have hρneg_mem : ρ_neg ∈ subspaceDensityMatrices (minEigenspace A) := by
    rw [mem_subspaceDensityMatrices_iff, mem_densityMatrices_iff]
    refine ⟨⟨hXneg_psd.smul (inv_nonneg.mpr ht_pos.le), ?_⟩, ?_⟩
    · have htr : Xneg.trace = (t : ℂ) := by rw [← htr_eq]; exact Complex.ext rfl hXpos_im
      dsimp only [ρ_neg]
      rw [← IsScalarTower.algebraMap_smul ℂ t⁻¹, Complex.coe_algebraMap, trace_smul, htr,
        smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]
    · rintro _ ⟨v, rfl⟩
      rw [mem_minEigenspace_iff, hmin_eq]
      have heq := congrArg (fun M : Matrix ι ι ℂ ↦ M.toEuclideanLin v) hAXneg
      simp only [toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply] at heq
      dsimp only [ρ_neg]
      rw [← IsScalarTower.algebraMap_smul ℂ t⁻¹, Complex.coe_algebraMap, map_smul,
        LinearMap.smul_apply, map_smul, heq, smul_comm, Complex.ofReal_neg]
  refine ⟨ρ_pos, hρpos_mem, ρ_neg, hρneg_mem, fun C hC ↦ ?_⟩
  have hdiff : (ρ_pos * C).trace - (ρ_neg * C).trace = 0 := by
    rw [← trace_sub, ← sub_mul]
    have hsub : ρ_pos - ρ_neg = ((t⁻¹ : ℝ) : ℂ) • X := by
      rw [show ρ_pos - ρ_neg = t⁻¹ • (Xpos - Xneg) from (smul_sub t⁻¹ Xpos Xneg).symm,
        hsub_eq, ← IsScalarTower.algebraMap_smul ℂ t⁻¹, Complex.coe_algebraMap]
    rw [hsub, smul_mul_assoc, trace_smul, smul_eq_mul, (mem_traceOrth_iff.mp hXorth) C hC,
      mul_zero]
  exact sub_eq_zero.mp hdiff

end TheoremOne

end Papers.arxiv_2604_16041

end
