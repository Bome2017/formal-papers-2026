module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2608_18522.BilateralFilter
public import Papers.arxiv_2608_18522.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Spectral Enclosure, Chebyshev Contraction, and Bilateral Frobenius Stability

Euclidean spectral and Frobenius matrix norm inequalities, eigenvalue enclosure for regularized
trace-normalized and shifted Gramian operators, degree-independent Chebyshev polynomial spectral
contraction, bilateral Frobenius stability, real parameter dimension of learned Chebyshev weight
tensors, and non-degenerate `Fin 2` contraction witnesses from `arXiv:2608.18522v1`.

## Main declarations

- Norm inequalities on `Matrix.l2OpNorm` and `Matrix.matrixFrobNorm`: `l2OpNorm_sub_le`,
  `norm_toEuclideanLin_le_l2OpNorm`, `l2OpNorm_eq_toEuclideanCLM`, `l2OpNorm_unitary_mul`,
  `l2OpNorm_mul_unitary`, `l2OpNorm_diagonal`, `matrixFrobNorm_sub_le`, `matrixFrobNorm_sum_le`,
  `matrixFrobNorm_mul_le`, `matrixFrobNorm_mul_mul_le`, `matrixFrobNorm_eq_channelScale`.
- Spectral enclosure for regularized Gramians: `eigenvalues_traceNormOp_mem_Icc`,
  `eigenvalues_shiftedGramOp_mem_Icc`, `trace_add_smul_one_pos`, `trace_shiftedGramOp_of_ne_zero`,
  `eigenvalues_traceNormOp_mem_sharp`, `eigenvalues_traceNormOp_mem_Ioc`,
  `eigenvalues_shiftedGramOp_mem_sharp`, `eigenvalues_shiftedGramOp_mem_Ioc`.
- Chebyshev spectral contraction and bilateral Frobenius bound: `abs_chebyshev_eval_le_one`,
  `chebyshevEval_mulVec_of_eigenvector`, `chebyshevEval_eq_unitary_conj_diagonal`,
  `l2OpNorm_chebyshevEval_le_one`, `l2OpNorm_chebyshevEval_shiftedGramOp_le_one`,
  `matrixFrobNorm_bilateralChebyshevFilter_le`.
- Proposition B.1 and concrete `Fin 2` witnesses: `proposition_B1_eigenvalues_mem_Icc`,
  `proposition_B1_eigenvalues_mem_Ioc`, `proposition_B1_chebyshev_l2OpNorm_le_one`,
  `proposition_B1_frobenius_stability`, `finrank_gcnoLinearCore_weights`,
  `gramianChebyshev_spectral_contraction_fin_two_witness`,
  `gcnoLinearCore_spectral_stability_fin_two_witness`.

## Source correspondence

Formalizes Section 3.2 and Proposition B.1 of `arXiv:2608.18522v1`:

- `Sections/Methodology.tex` (`\label{eq:gcno-gramians}`, lines 87–147) and
  `Sections/Appendix_B.tex` (`\label{eq:app_gram_normalization}`, Proposition B.1, lines 132–221):
  `eigenvalues_traceNormOp_mem_Icc`, `eigenvalues_shiftedGramOp_mem_Icc`,
  `eigenvalues_traceNormOp_mem_Ioc`, `eigenvalues_shiftedGramOp_mem_Ioc`,
  `l2OpNorm_chebyshevEval_le_one`, `l2OpNorm_chebyshevEval_shiftedGramOp_le_one`,
  `matrixFrobNorm_bilateralChebyshevFilter_le`, `proposition_B1_eigenvalues_mem_Icc`,
  `proposition_B1_eigenvalues_mem_Ioc`, `proposition_B1_chebyshev_l2OpNorm_le_one`,
  `proposition_B1_frobenius_stability`, `finrank_gcnoLinearCore_weights`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix InnerProductSpace
open WithLp

namespace Papers.arxiv_2608_18522

open Matrix

/-! ### 1. Euclidean Spectral Norm and Frobenius Norm Helpers -/

section MatrixNorms

variable {𝕜 k l m n : Type*} [RCLike 𝕜]

/-- Difference bound for `Matrix.l2OpNorm`. -/
theorem l2OpNorm_sub_le [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n 𝕜) :
    l2OpNorm (A - B) ≤ l2OpNorm A + l2OpNorm B := by
  simpa [sub_eq_add_neg] using l2OpNorm_add_le A (-B)

/-- Action bound of `Matrix.l2OpNorm` on Euclidean vectors. -/
theorem norm_toEuclideanLin_le_l2OpNorm [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin x‖ ≤ l2OpNorm M * ‖x‖ :=
  ((toEuclideanLin.trans LinearMap.toContinuousLinearMap) M).le_opNorm x

/-- On square matrices, `Matrix.l2OpNorm` coincides with `‖toEuclideanCLM A‖`. -/
theorem l2OpNorm_eq_toEuclideanCLM [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    l2OpNorm A = ‖(toEuclideanCLM (n := n) (𝕜 := 𝕜) A)‖ :=
  rfl

/-- Left unitary invariance of `Matrix.l2OpNorm`. -/
theorem l2OpNorm_unitary_mul [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) (M : Matrix m n 𝕜) :
    l2OpNorm (U * M) = l2OpNorm M := by
  open scoped Matrix.Norms.L2Operator in
  have hUU : Uᴴ * U = 1 := by
    simpa [← star_eq_conjTranspose] using Unitary.coe_star_mul_self ⟨U, hU⟩
  have hsq : ‖U * M‖ * ‖U * M‖ = ‖M‖ * ‖M‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (U * M),
      ← Matrix.l2_opNorm_conjTranspose_mul_self M, conjTranspose_mul,
      Matrix.mul_assoc Mᴴ Uᴴ (U * M), ← Matrix.mul_assoc Uᴴ U M, hUU, Matrix.one_mul]
  exact mul_self_inj (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Right unitary invariance of `Matrix.l2OpNorm`. -/
theorem l2OpNorm_mul_unitary [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) {V : Matrix n n 𝕜} (hV : V ∈ unitaryGroup n 𝕜) :
    l2OpNorm (M * V) = l2OpNorm M := by
  classical
  have hV' : Vᴴ ∈ unitaryGroup n 𝕜 := by
    simpa [← star_eq_conjTranspose] using Unitary.star_mem hV
  rw [← l2OpNorm_conjTranspose (M * V), conjTranspose_mul, l2OpNorm_unitary_mul hV' Mᴴ,
    l2OpNorm_conjTranspose]

/-- Euclidean spectral norm of a diagonal matrix equals the sup-norm of its diagonal vector. -/
theorem l2OpNorm_diagonal [Fintype m] [DecidableEq m] (v : m → 𝕜) :
    l2OpNorm (diagonal v) = ‖v‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_diagonal v

/-- Difference bound for `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_sub_le [Fintype m] [Fintype n] (A B : Matrix m n 𝕜) :
    matrixFrobNorm (A - B) ≤ matrixFrobNorm A + matrixFrobNorm B := by
  simpa [sub_eq_add_neg] using matrixFrobNorm_add_le A (-B)

/-- Triangle inequality for finite sums under `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_sum_le {α : Type*} [Fintype m] [Fintype n]
    (s : Finset α) (f : α → Matrix m n 𝕜) :
    matrixFrobNorm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, matrixFrobNorm (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (matrixFrobNorm_add_le _ _).trans (by gcongr)

/-- Left Frobenius-spectral submultiplicativity:
`matrixFrobNorm (B * M) ≤ l2OpNorm B * matrixFrobNorm M`. -/
theorem matrixFrobNorm_mul_le [Fintype l] [Fintype m] [Fintype n] [DecidableEq m]
    (B : Matrix l m 𝕜) (M : Matrix m n 𝕜) :
    matrixFrobNorm (B * M) ≤ l2OpNorm B * matrixFrobNorm M := by
  open scoped Matrix.Norms.L2Operator in
  exact matrixFrobNorm_mul_le_l2_opNorm_mul B M

/-- Two-sided Frobenius-spectral submultiplicativity:
`matrixFrobNorm (B * M * C) ≤ l2OpNorm B * matrixFrobNorm M * l2OpNorm C`. -/
theorem matrixFrobNorm_mul_mul_le [Fintype k] [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq n]
    (B : Matrix k l 𝕜) (M : Matrix l m 𝕜) (C : Matrix m n 𝕜) :
    matrixFrobNorm (B * M * C) ≤ l2OpNorm B * matrixFrobNorm M * l2OpNorm C := by
  open scoped Matrix.Norms.L2Operator in
  calc matrixFrobNorm (B * M * C)
      = matrixFrobNorm (B * (M * C)) := by rw [Matrix.mul_assoc]
    _ ≤ l2OpNorm B * matrixFrobNorm (M * C) := matrixFrobNorm_mul_le B (M * C)
    _ ≤ l2OpNorm B * (matrixFrobNorm M * l2OpNorm C) :=
      mul_le_mul_of_nonneg_left (matrixFrobNorm_mul_le_mul_l2_opNorm M C) (l2OpNorm_nonneg B)
    _ = l2OpNorm B * matrixFrobNorm M * l2OpNorm C := (mul_assoc _ _ _).symm

/-- Exact equality between `Matrix.matrixFrobNorm M` and `channelScale M` on complex matrices. -/
theorem matrixFrobNorm_eq_channelScale {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : Matrix.matrixFrobNorm M = channelScale M := by
  rw [Matrix.matrixFrobNorm_def, channelScale_def, frobeniusNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Complex.normSq_eq_norm_sq (M i j)).symm

end MatrixNorms

/-! ### 2. Spectral Enclosure for Trace-Normalized and Shifted Gramians -/

section SpectralEnclosure

variable {𝕜 m : Type*} [RCLike 𝕜]

private theorem re_star_dotProduct_self_eq_sum_norm_sq [Fintype m] (y : m → 𝕜) :
    RCLike.re (star y ⬝ᵥ y) = ∑ j : m, ‖y j‖ ^ 2 := by
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.star_apply, mul_comm (star (y j)) (y j), ← starRingEnd_apply, RCLike.mul_conj,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

private theorem re_nonneg_of_starOrdered [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {a : 𝕜} (ha : 0 ≤ a) : 0 ≤ RCLike.re a := by
  rw [StarOrderedRing.nonneg_iff] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨s, rfl⟩
    dsimp only
    rw [mul_comm (star s) s, ← starRingEnd_apply, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
    exact sq_nonneg ‖s‖
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_nonneg hx hy

private theorem posSemidef_re_dotProduct_nonneg [Fintype m] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) (x : m → 𝕜) :
    0 ≤ RCLike.re (star x ⬝ᵥ (G *ᵥ x)) := by
  have hsum : (0 : 𝕜) ≤ ∑ i : m, ∑ j : m, star (x i) * G i j * x j := by
    simpa [Finsupp.sum_fintype] using hG_psd.2 (Finsupp.equivFunOnFinite.symm x)
  have hdot : star x ⬝ᵥ (G *ᵥ x) = ∑ i : m, ∑ j : m, star (x i) * G i j * x j := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hdot]
  exact re_nonneg_of_starOrdered hsum

private theorem posSemidef_eigenvalues_nonneg [Fintype m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜] {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) (i : m) :
    0 ≤ hG_psd.1.eigenvalues i := by
  rw [hG_psd.1.eigenvalues_eq i]
  exact posSemidef_re_dotProduct_nonneg hG_psd _

private theorem re_trace_hermitian_eq_trace [Fintype m]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    ((RCLike.re H.trace : ℝ) : 𝕜) = H.trace := by
  classical
  rw [hH.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]

private theorem re_dotProduct_le_re_trace_of_hermitian_nonneg [Fintype m]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (hH_nonneg : ∀ y : m → 𝕜, 0 ≤ RCLike.re (star y ⬝ᵥ (H *ᵥ y)))
    {x : m → 𝕜} (hx : star x ⬝ᵥ x = 1) :
    RCLike.re (star x ⬝ᵥ (H *ᵥ x)) ≤ RCLike.re H.trace := by
  classical
  let U : Matrix m m 𝕜 := hH.eigenvectorUnitary
  let y : m → 𝕜 := Uᴴ *ᵥ x
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hy_norm : ∑ j : m, ‖y j‖ ^ 2 = 1 := by
    rw [← re_star_dotProduct_self_eq_sum_norm_sq y]
    have hdot : star y ⬝ᵥ y = 1 := by
      calc star y ⬝ᵥ y = (star x ᵥ* (Uᴴ)ᴴ) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [Matrix.star_mulVec]
        _ = star x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by
          rw [conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = 1 := by rw [hUU, Matrix.one_mulVec, hx]
    rw [hdot, RCLike.one_re]
  have hquad : RCLike.re (star x ⬝ᵥ (H *ᵥ x)) = ∑ j : m, hH.eigenvalues j * ‖y j‖ ^ 2 := by
    have hspec : star x ⬝ᵥ (H *ᵥ x) = ∑ j : m, (hH.eigenvalues j : 𝕜) * (y j * star (y j)) := by
      conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have hmul : ((U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *ᵥ x) =
          U *ᵥ (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ y) := by
        simp [U, y, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
      have hxy : star x ⬝ᵥ (U *ᵥ (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ y)) =
          star y ⬝ᵥ (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, ← conjTranspose_conjTranspose U, ← Matrix.star_mulVec]
      rw [hmul, hxy]
      simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Function.comp_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hspec, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← starRingEnd_apply, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]
  rw [hquad, hH.trace_eq_sum_eigenvalues]
  simp only [← RCLike.ofReal_sum, RCLike.ofReal_re]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj_le : ‖y j‖ ^ 2 ≤ 1 := by
    rw [← hy_norm]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖y k‖) (Finset.mem_univ j)
  have heig : 0 ≤ hH.eigenvalues j := by
    rw [hH.eigenvalues_eq j]
    exact hH_nonneg _
  exact (mul_le_mul_of_nonneg_left hj_le heig).trans (mul_one _).le

private theorem rayleigh_traceNormOp_bounds_of_nonneg [Fintype m] [DecidableEq m]
    {G : Matrix m m 𝕜} (hG : G.IsHermitian)
    (hG_nonneg_all : ∀ y : m → 𝕜, 0 ≤ RCLike.re (star y ⬝ᵥ (G *ᵥ y)))
    {ε : ℝ} (hε : 0 ≤ ε) {x : m → 𝕜} (hx : star x ⬝ᵥ x = 1) :
    let τ := RCLike.re ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)
    0 ≤ τ ∧ RCLike.re (star x ⬝ᵥ (traceNormOp G ε *ᵥ x)) ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < τ → RCLike.re (star x ⬝ᵥ (traceNormOp G ε *ᵥ x)) ∈ Set.Icc (ε / τ) 1) := by
  let H : Matrix m m 𝕜 := G + (ε : 𝕜) • (1 : Matrix m m 𝕜)
  have hH : H.IsHermitian :=
    hG.add (isHermitian_one.smul (isSelfAdjoint_iff.mpr (RCLike.conj_ofReal ε)))
  have hH_nonneg : ∀ y : m → 𝕜, 0 ≤ RCLike.re (star y ⬝ᵥ (H *ᵥ y)) := fun y ↦ by
    have hy : RCLike.re (star y ⬝ᵥ (H *ᵥ y)) =
        RCLike.re (star y ⬝ᵥ (G *ᵥ y)) + ε * RCLike.re (star y ⬝ᵥ y) := by
      rw [add_mulVec, smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, map_add, RCLike.re_ofReal_mul]
    rw [hy, re_star_dotProduct_self_eq_sum_norm_sq]
    exact add_nonneg (hG_nonneg_all y) (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
  let τ : ℝ := RCLike.re H.trace
  have hτ_nonneg : 0 ≤ τ := by
    change 0 ≤ RCLike.re H.trace
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [← RCLike.ofReal_sum, RCLike.ofReal_re]
    exact Finset.sum_nonneg fun j _ ↦ by rw [hH.eigenvalues_eq j]; exact hH_nonneg _
  have hH_tr : H.trace = (τ : 𝕜) := (re_trace_hermitian_eq_trace hH).symm
  have hray_H : RCLike.re (star x ⬝ᵥ (H *ᵥ x)) = RCLike.re (star x ⬝ᵥ (G *ᵥ x)) + ε := by
    rw [add_mulVec, smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hx, mul_one, map_add, RCLike.ofReal_re]
  have hray : RCLike.re (star x ⬝ᵥ (traceNormOp G ε *ᵥ x)) =
      τ⁻¹ * (RCLike.re (star x ⬝ᵥ (G *ᵥ x)) + ε) := by
    rw [traceNormOp_def, smul_mulVec, dotProduct_smul, smul_eq_mul, hH_tr, ← RCLike.ofReal_inv,
      RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, hray_H]
  have h_upper : RCLike.re (star x ⬝ᵥ (traceNormOp G ε *ᵥ x)) ≤ 1 := by
    rw [hray, ← hray_H]
    rcases eq_or_lt_of_le hτ_nonneg with hτ0 | hτ_pos
    · simp [← hτ0]
    · rw [inv_mul_le_iff₀ hτ_pos, mul_one]
      exact re_dotProduct_le_re_trace_of_hermitian_nonneg hH hH_nonneg hx
  have h_lower0 : 0 ≤ RCLike.re (star x ⬝ᵥ (traceNormOp G ε *ᵥ x)) := by
    rw [hray]
    exact mul_nonneg (inv_nonneg.mpr hτ_nonneg) (add_nonneg (hG_nonneg_all x) hε)
  refine ⟨hτ_nonneg, ⟨h_lower0, h_upper⟩, fun _ ↦ ⟨?_, h_upper⟩⟩
  rw [hray, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hG_nonneg_all x))
    (inv_nonneg.mpr hτ_nonneg)

private theorem eigenvectorBasis_dotProduct_self [Fintype m] [DecidableEq m]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) (i : m) :
    star ⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i]
  simp

private theorem eigenvalues_shiftedGramOp_eq_rayleigh [Fintype m] [DecidableEq m]
    {G : Matrix m m 𝕜} (hG : G.IsHermitian) (ε : ℝ) (i : m) :
    let hA := isHermitian_shiftedGramOp hG ε
    let x : m → 𝕜 := ⇑(hA.eigenvectorBasis i)
    hA.eigenvalues i = 2 * RCLike.re (star x ⬝ᵥ (traceNormOp G ε *ᵥ x)) - 1 := by
  intro hA x
  have hx : star x ⬝ᵥ x = 1 := eigenvectorBasis_dotProduct_self hA i
  rw [hA.eigenvalues_eq i]
  change RCLike.re (star x ⬝ᵥ (((2 : 𝕜) • traceNormOp G ε - 1) *ᵥ x)) = _
  rw [sub_mulVec, smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hx, map_sub, RCLike.one_re, ← RCLike.ofReal_ofNat, RCLike.mul_re, RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero]

/-- Eigenvalue enclosure in `[0, 1]` for `traceNormOp` on positive-semidefinite matrices. -/
theorem eigenvalues_traceNormOp_mem_Icc [Fintype m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) (i : m) :
    (isHermitian_traceNormOp hG_psd.1 ε).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  let hT := isHermitian_traceNormOp hG_psd.1 ε
  rw [hT.eigenvalues_eq i]
  exact (rayleigh_traceNormOp_bounds_of_nonneg hG_psd.1 (posSemidef_re_dotProduct_nonneg hG_psd)
    hε (eigenvectorBasis_dotProduct_self hT i)).2.1

/-- Eigenvalue enclosure in `[-1, 1]` for `shiftedGramOp` on positive-semidefinite matrices. -/
theorem eigenvalues_shiftedGramOp_mem_Icc [Fintype m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) (i : m) :
    (isHermitian_shiftedGramOp hG_psd.1 ε).eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 := by
  let hA := isHermitian_shiftedGramOp hG_psd.1 ε
  have hmem := (rayleigh_traceNormOp_bounds_of_nonneg hG_psd.1
    (posSemidef_re_dotProduct_nonneg hG_psd) hε (eigenvectorBasis_dotProduct_self hA i)).2.1
  rw [eigenvalues_shiftedGramOp_eq_rayleigh hG_psd.1 ε i]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Strictly positive trace denominator `re(tr(G + ε I)) > 0` when `m` is nonempty, `G` is
positive semidefinite, `ε ≥ 0`, and either `ε > 0` or `G ≠ 0`. -/
theorem trace_add_smul_one_pos [Fintype m] [Nonempty m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) (h_ne : 0 < ε ∨ G ≠ 0) :
    0 < RCLike.re ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace) := by
  have htr_eq : RCLike.re ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace) =
      (∑ j : m, hG_psd.1.eigenvalues j) + Fintype.card m * ε := by
    rw [trace_add, trace_smul, trace_one, smul_eq_mul, map_add,
      hG_psd.1.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re,
      ← RCLike.ofReal_natCast, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    ring
  rw [htr_eq]
  have hG_sum_nonneg : 0 ≤ ∑ j : m, hG_psd.1.eigenvalues j :=
    Finset.sum_nonneg fun j _ ↦ posSemidef_eigenvalues_nonneg hG_psd j
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  rcases h_ne with hε_pos | hG_ne
  · exact add_pos_of_nonneg_of_pos hG_sum_nonneg (mul_pos hcard_pos hε_pos)
  · have hG_sum_pos : 0 < ∑ j : m, hG_psd.1.eigenvalues j := by
      refine lt_of_le_of_ne hG_sum_nonneg fun hzero ↦
        hG_ne (hG_psd.1.eigenvalues_eq_zero_iff.mp ?_)
      ext j
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ posSemidef_eigenvalues_nonneg hG_psd k)).mp hzero.symm j (Finset.mem_univ j)
    exact add_pos_of_pos_of_nonneg hG_sum_pos (mul_nonneg hcard_pos.le hε)

/-- Trace identity `tr(shiftedGramOp G ε) = 2 - card(m)` whenever `tr(G + ε I)` is strictly
positive. -/
theorem trace_shiftedGramOp_of_ne_zero [Fintype m] [Nonempty m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) (h_ne : 0 < ε ∨ G ≠ 0) :
    (shiftedGramOp G ε).trace = 2 - (Fintype.card m : 𝕜) := by
  have hpos := trace_add_smul_one_pos hG_psd hε h_ne
  have hne : (G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [shiftedGramOp_def, trace_sub, trace_smul, trace_traceNormOp_of_ne_zero hne, smul_eq_mul,
    mul_one, trace_one]

/-- Sharp eigenvalue enclosure in `[ε / τ, 1]` for `traceNormOp`, where
`τ = re(tr(G + ε I)) > 0`. -/
theorem eigenvalues_traceNormOp_mem_sharp [Fintype m] [Nonempty m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) (h_ne : 0 < ε ∨ G ≠ 0)
    (i : m) :
    (isHermitian_traceNormOp hG_psd.1 ε).eigenvalues i ∈
      Set.Icc (ε / RCLike.re ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)) 1 := by
  let hT := isHermitian_traceNormOp hG_psd.1 ε
  rw [hT.eigenvalues_eq i]
  exact (rayleigh_traceNormOp_bounds_of_nonneg hG_psd.1 (posSemidef_re_dotProduct_nonneg hG_psd)
    hε (eigenvectorBasis_dotProduct_self hT i)).2.2 (trace_add_smul_one_pos hG_psd hε h_ne)

/-- Strict lower bound `(0, 1]` for eigenvalues of `traceNormOp` when `ε > 0`. -/
theorem eigenvalues_traceNormOp_mem_Ioc [Fintype m] [Nonempty m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) (i : m) :
    (isHermitian_traceNormOp hG_psd.1 ε).eigenvalues i ∈ Set.Ioc (0 : ℝ) 1 := by
  have hmem := eigenvalues_traceNormOp_mem_sharp hG_psd hε.le (Or.inl hε) i
  have hpos := div_pos hε (trace_add_smul_one_pos hG_psd hε.le (Or.inl hε))
  exact ⟨lt_of_lt_of_le hpos hmem.1, hmem.2⟩

/-- Sharp eigenvalue enclosure in `[2 ε / τ - 1, 1]` for `shiftedGramOp`, where
`τ = re(tr(G + ε I)) > 0`. -/
theorem eigenvalues_shiftedGramOp_mem_sharp [Fintype m] [Nonempty m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) (h_ne : 0 < ε ∨ G ≠ 0)
    (i : m) :
    (isHermitian_shiftedGramOp hG_psd.1 ε).eigenvalues i ∈
      Set.Icc (2 * (ε / RCLike.re ((G + (ε : 𝕜) • (1 : Matrix m m 𝕜)).trace)) - 1) 1 := by
  let hA := isHermitian_shiftedGramOp hG_psd.1 ε
  have hmem := (rayleigh_traceNormOp_bounds_of_nonneg hG_psd.1
    (posSemidef_re_dotProduct_nonneg hG_psd) hε (eigenvectorBasis_dotProduct_self hA i)).2.2
    (trace_add_smul_one_pos hG_psd hε h_ne)
  rw [eigenvalues_shiftedGramOp_eq_rayleigh hG_psd.1 ε i]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Strict lower bound `(-1, 1]` for eigenvalues of `shiftedGramOp` when `ε > 0`. -/
theorem eigenvalues_shiftedGramOp_mem_Ioc [Fintype m] [Nonempty m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) (i : m) :
    (isHermitian_shiftedGramOp hG_psd.1 ε).eigenvalues i ∈ Set.Ioc (-1 : ℝ) 1 := by
  have hmem := eigenvalues_shiftedGramOp_mem_sharp hG_psd hε.le (Or.inl hε) i
  have hpos := div_pos hε (trace_add_smul_one_pos hG_psd hε.le (Or.inl hε))
  exact ⟨by linarith [hmem.1], hmem.2⟩

end SpectralEnclosure

/-! ### 3. Chebyshev Contraction and Bilateral Frobenius Stability -/

section ChebyshevContraction

variable {𝕜 m n ι ι' : Type*} [RCLike 𝕜]

/-- Uniform bound `|T_q(x)| ≤ 1` on `[-1, 1]` for real Chebyshev polynomials of the first kind. -/
theorem abs_chebyshev_eval_le_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (q : ℕ) :
    |(Polynomial.Chebyshev.T ℝ q).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Eigenvector action of Chebyshev matrix polynomials: if `A *ᵥ u = (x : 𝕜) • u` for `x : ℝ`,
then `chebyshevEval A q *ᵥ u = T_q(x) • u`. -/
theorem chebyshevEval_mulVec_of_eigenvector [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} {u : m → 𝕜} {x : ℝ} (hu : A *ᵥ u = (x : 𝕜) • u) (q : ℕ) :
    chebyshevEval A q *ᵥ u = (RCLike.ofReal ((Polynomial.Chebyshev.T ℝ q).eval x) : 𝕜) • u := by
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hu
  | more q ih1 ih2 =>
    have hcast2 : ((q + 2 : ℕ) : ℤ) = (q : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
    have h2 : (2 * A * chebyshevEval A (q + 1)) *ᵥ u =
        (2 : 𝕜) • (A *ᵥ (chebyshevEval A (q + 1) *ᵥ u)) := by
      have h2A : (2 : Matrix m m 𝕜) * A = (2 : 𝕜) • A := by
        rw [← one_add_one_eq_two, add_mul, one_mul, two_smul]
      rw [h2A, Matrix.smul_mul, smul_mulVec, mulVec_mulVec]
    rw [chebyshevEval_succ_succ, hcast2, Polynomial.Chebyshev.T_add_two, ← hcast1]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
    rw [sub_mulVec, h2, ih2, mulVec_smul, hu, smul_smul, smul_smul, ih1, sub_smul]
    congr 2
    ring

/-- Unitary diagonalization of `chebyshevEval A q` for any Hermitian matrix `A`. -/
theorem chebyshevEval_eq_unitary_conj_diagonal [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (q : ℕ) :
    chebyshevEval A q =
      (hA.eigenvectorUnitary : Matrix m m 𝕜) *
        diagonal (fun i ↦ RCLike.ofReal ((Polynomial.Chebyshev.T ℝ q).eval (hA.eigenvalues i))) *
        (hA.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  let U : Matrix m m 𝕜 := hA.eigenvectorUnitary
  let D : Matrix m m 𝕜 :=
    diagonal (fun i ↦ RCLike.ofReal ((Polynomial.Chebyshev.T ℝ q).eval (hA.eigenvalues i)))
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_mul : chebyshevEval A q * U = U * D := by
    apply Matrix.toEuclideanLin.injective
    refine (EuclideanSpace.basisFun m 𝕜).toBasis.ext fun j ↦ ?_
    apply PiLp.ext fun i ↦ ?_
    have hsing : ∀ c : 𝕜, Pi.single j c = c • Pi.single j (1 : 𝕜) := fun c ↦ by
      ext a
      simp [Pi.single_apply]
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      toLpLin_apply, PiLp.toLp_apply, ← mulVec_mulVec]
    rw [hA.eigenvectorUnitary_mulVec j, chebyshevEval_mulVec_of_eigenvector
      (x := hA.eigenvalues j)
      (by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j) q,
      diagonal_mulVec_single, mul_one, hsing, mulVec_smul, hA.eigenvectorUnitary_mulVec j]
  calc chebyshevEval A q = chebyshevEval A q * (U * Uᴴ) := by rw [hUU, mul_one]
    _ = (chebyshevEval A q * U) * Uᴴ := (mul_assoc _ _ _).symm
    _ = U * D * Uᴴ := by rw [hU_mul]

/-- Chebyshev spectral-norm contraction `l2OpNorm (chebyshevEval A q) ≤ 1` for any Hermitian
matrix `A` whose eigenvalues all lie in `[-1, 1]`. -/
theorem l2OpNorm_chebyshevEval_le_one [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1) (q : ℕ) :
    l2OpNorm (chebyshevEval A q) ≤ 1 := by
  have hU' : (hA.eigenvectorUnitary : Matrix m m 𝕜)ᴴ ∈ unitaryGroup m 𝕜 := by
    simp [← star_eq_conjTranspose]
  rw [chebyshevEval_eq_unitary_conj_diagonal hA q, l2OpNorm_mul_unitary _ hU',
    l2OpNorm_unitary_mul hA.eigenvectorUnitary.prop, l2OpNorm_diagonal,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [RCLike.norm_ofReal]
  exact abs_chebyshev_eval_le_one (hspec i) q

/-- Degree-independent Chebyshev spectral-norm contraction
`l2OpNorm (chebyshevEval (shiftedGramOp G ε) q) ≤ 1` for any positive-semidefinite `G` and
`ε ≥ 0`. -/
theorem l2OpNorm_chebyshevEval_shiftedGramOp_le_one [Fintype m] [DecidableEq m]
    [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {G : Matrix m m 𝕜} (hG_psd : G.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) (q : ℕ) :
    l2OpNorm (chebyshevEval (shiftedGramOp G ε) q) ≤ 1 :=
  l2OpNorm_chebyshevEval_le_one (isHermitian_shiftedGramOp hG_psd.1 ε)
    (eigenvalues_shiftedGramOp_mem_Icc hG_psd hε) q

private theorem eigenvalues_shiftedGramOp_channelLeftGram_mem_Icc
    [Fintype m] [Fintype n] [DecidableEq m] [Fintype ι]
    (X : ι → Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) (i : m) :
    (isHermitian_shiftedGramOp (isHermitian_channelLeftGram X) ε).eigenvalues i ∈
      Set.Icc (-1 : ℝ) 1 := by
  let G := channelLeftGram X
  let hG := isHermitian_channelLeftGram X
  let hA := isHermitian_shiftedGramOp hG ε
  have hG_nonneg : ∀ y : m → 𝕜, 0 ≤ RCLike.re (star y ⬝ᵥ (G *ᵥ y)) := fun y ↦ by
    have hdot : star y ⬝ᵥ (G *ᵥ y) = ∑ c : ι, star ((X c)ᴴ *ᵥ y) ⬝ᵥ ((X c)ᴴ *ᵥ y) := by
      simp only [G, channelLeftGram_def, sum_mulVec, dotProduct_sum, ← Matrix.mulVec_mulVec]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.dotProduct_mulVec]
      congr 1
      rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
    rw [hdot, map_sum]
    exact Finset.sum_nonneg fun c _ ↦ by
      rw [re_star_dotProduct_self_eq_sum_norm_sq]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hmem := (rayleigh_traceNormOp_bounds_of_nonneg hG hG_nonneg hε
    (eigenvectorBasis_dotProduct_self hA i)).2.1
  rw [eigenvalues_shiftedGramOp_eq_rayleigh hG ε i]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Degree-independent bilateral Frobenius stability bound for `bilateralChebyshevFilter` when
`ε ≥ 0`. -/
theorem matrixFrobNorm_bilateralChebyshevFilter_le
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype ι]
    {Q : ℕ} (Θ : ι' → ι → Fin (Q + 1) → Fin (Q + 1) → 𝕜)
    {ε : ℝ} (hε : 0 ≤ ε) (X : ι → Matrix m n 𝕜) (o : ι') :
    matrixFrobNorm (bilateralChebyshevFilter Θ ε X o) ≤
      ∑ c : ι, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1), ‖Θ o c p q‖ * matrixFrobNorm (X c) := by
  have hL : ∀ p : ℕ, l2OpNorm (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p) ≤ 1 :=
    l2OpNorm_chebyshevEval_le_one (isHermitian_shiftedGramOp (isHermitian_channelLeftGram X) ε)
      (eigenvalues_shiftedGramOp_channelLeftGram_mem_Icc X hε)
  have hR : ∀ q : ℕ, l2OpNorm (chebyshevEval (shiftedGramOp (channelRightGram X) ε) q) ≤ 1 := by
    rw [← channelLeftGram_conjTranspose X]
    exact l2OpNorm_chebyshevEval_le_one
      (isHermitian_shiftedGramOp (isHermitian_channelLeftGram (fun c ↦ (X c)ᴴ)) ε)
      (eigenvalues_shiftedGramOp_channelLeftGram_mem_Icc (fun c ↦ (X c)ᴴ) hε)
  rw [bilateralChebyshevFilter_def]
  refine (matrixFrobNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  refine (matrixFrobNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (matrixFrobNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [matrixFrobNorm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc matrixFrobNorm (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p * X c *
          chebyshevEval (shiftedGramOp (channelRightGram X) ε) q)
      ≤ l2OpNorm (chebyshevEval (shiftedGramOp (channelLeftGram X) ε) p) *
          matrixFrobNorm (X c) *
          l2OpNorm (chebyshevEval (shiftedGramOp (channelRightGram X) ε) q) :=
        matrixFrobNorm_mul_mul_le _ _ _
    _ ≤ 1 * matrixFrobNorm (X c) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hL p) (matrixFrobNorm_nonneg _)) (hR q)
          (l2OpNorm_nonneg _) (mul_nonneg zero_le_one (matrixFrobNorm_nonneg _))
    _ = matrixFrobNorm (X c) := by ring

end ChebyshevContraction

/-! ### 4. Proposition B.1: Spectral Stability and Size-Independent Weight Dimension -/

section PropositionB1

open scoped ComplexOrder

/-- Spectral enclosure in `[-1, 1]` and `[0, 1]`: for every complex feature state `X` and `ε ≥ 0`,
all eigenvalues of `gcnoShiftedOpR X ε` and `gcnoShiftedOpT X ε` lie in `[-1, 1]`, and all
eigenvalues of `gcnoNormalizedGramR X ε` and `gcnoNormalizedGramT X ε` lie in `[0, 1]`. -/
theorem proposition_B1_eigenvalues_mem_Icc {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ i : Fin N_r,
      (isHermitian_gcnoShiftedOpR X ε).eigenvalues i ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ j : Fin N_t,
      (isHermitian_gcnoShiftedOpT X ε).eigenvalues j ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ i : Fin N_r,
      (isHermitian_gcnoNormalizedGramR X ε).eigenvalues i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : Fin N_t,
      (isHermitian_gcnoNormalizedGramT X ε).eigenvalues j ∈ Set.Icc (0 : ℝ) 1) :=
  ⟨eigenvalues_shiftedGramOp_mem_Icc (posSemidef_gcnoReceiveGram X) hε,
   eigenvalues_shiftedGramOp_mem_Icc (posSemidef_gcnoTransmitGram X) hε,
   eigenvalues_traceNormOp_mem_Icc (posSemidef_gcnoReceiveGram X) hε,
   eigenvalues_traceNormOp_mem_Icc (posSemidef_gcnoTransmitGram X) hε⟩

/-- Strict spectral enclosure in `(-1, 1]`: when `1 ≤ N_r`, `1 ≤ N_t`, and `0 < ε`, every
eigenvalue of `gcnoShiftedOpR X ε` and `gcnoShiftedOpT X ε` lies in `(-1, 1]`. -/
theorem proposition_B1_eigenvalues_mem_Ioc {N_r N_t C : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) {ε : ℝ} (hε : 0 < ε) :
    (∀ i : Fin N_r,
      (isHermitian_gcnoShiftedOpR X ε).eigenvalues i ∈ Set.Ioc (-1 : ℝ) 1) ∧
    (∀ j : Fin N_t,
      (isHermitian_gcnoShiftedOpT X ε).eigenvalues j ∈ Set.Ioc (-1 : ℝ) 1) := by
  have _ : Nonempty (Fin N_r) := ⟨⟨0, hr⟩⟩
  have _ : Nonempty (Fin N_t) := ⟨⟨0, ht⟩⟩
  exact ⟨eigenvalues_shiftedGramOp_mem_Ioc (posSemidef_gcnoReceiveGram X) hε,
    eigenvalues_shiftedGramOp_mem_Ioc (posSemidef_gcnoTransmitGram X) hε⟩

/-- Degree-independent Chebyshev spectral-norm contraction on complex feature states: for every
feature state `X`, `ε ≥ 0`, and polynomial degrees `p, q : ℕ`,
`‖T_p(A_r(X, ε))‖_2 ≤ 1` and `‖T_q(A_t(X, ε))‖_2 ≤ 1`. -/
theorem proposition_B1_chebyshev_l2OpNorm_le_one {N_r N_t C : ℕ}
    (X : Fin C → Matrix (Fin N_r) (Fin N_t) ℂ) {ε : ℝ} (hε : 0 ≤ ε) (p q : ℕ) :
    Matrix.l2OpNorm (chebyshevEval (gcnoShiftedOpR X ε) p) ≤ 1 ∧
      Matrix.l2OpNorm (chebyshevEval (gcnoShiftedOpT X ε) q) ≤ 1 :=
  ⟨l2OpNorm_chebyshevEval_shiftedGramOp_le_one (posSemidef_gcnoReceiveGram X) hε p,
   l2OpNorm_chebyshevEval_shiftedGramOp_le_one (posSemidef_gcnoTransmitGram X) hε q⟩

/-- Degree-independent bilateral Frobenius stability of the linear GCNO core: for every weight
tensor `Θ`, `ε ≥ 0`, feature state `X`, and output channel `o`,
`‖F_Θ(X)_o‖_F ≤ ∑ c, ∑ p, ∑ q, ‖Θ_{o, c, p, q}‖ * ‖X_c‖_F`. -/
theorem proposition_B1_frobenius_stability {N_r N_t C_in C_out Q : ℕ}
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (X : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ) (o : Fin C_out) :
    channelScale (gcnoLinearCore Θ ε X o) ≤
      ∑ c : Fin C_in, ∑ p : Fin (Q + 1), ∑ q : Fin (Q + 1),
        ‖Θ o c p q‖ * channelScale (X c) := by
  simp_rw [← matrixFrobNorm_eq_channelScale, gcnoLinearCore_def]
  exact matrixFrobNorm_bilateralChebyshevFilter_le Θ hε X o

/-- Real vector-space dimension of bilateral Chebyshev filter weight tensors
`Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ`, equal to
`2 * C_in * C_out * (Q + 1) * (Q + 1)` independently of receive or transmit dimensions. -/
theorem finrank_gcnoLinearCore_weights (C_in C_out Q : ℕ) :
    Module.finrank ℝ (Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ) =
      2 * C_in * C_out * (Q + 1) * (Q + 1) := by
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end PropositionB1

/-! ### 5. Concrete `Fin 2` Spectral Contraction Witnesses -/

section Witnesses

open scoped ComplexOrder

/-- Non-diagonal real `Fin 2 × Fin 2` witness verifying sharp and strict eigenvalue enclosure,
Chebyshev spectral-norm contraction, and strict bilateral Frobenius contraction. -/
theorem gramianChebyshev_spectral_contraction_fin_two_witness :
    let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 0 then 0 else 1
    let Θ : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ :=
      fun _ _ p q ↦ if p.1 = 1 ∧ q.1 = 1 then 5 else 0
    let G := channelLeftGram X
    let hG_psd := posSemidef_channelLeftGram X
    let hT := isHermitian_traceNormOp hG_psd.1 1
    let hA := isHermitian_shiftedGramOp hG_psd.1 1
    (∀ i : Fin 2,
      hT.eigenvalues i ∈ Set.Icc (1 / 5 : ℝ) 1 ∧ hT.eigenvalues i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i : Fin 2,
        hA.eigenvalues i ∈ Set.Icc (-3 / 5 : ℝ) 1 ∧ hA.eigenvalues i ∈ Set.Ioc (-1 : ℝ) 1) ∧
      l2OpNorm (chebyshevEval (shiftedGramOp G 1) 2) ≤ 1 ∧
      matrixFrobNorm (bilateralChebyshevFilter Θ 1 X 0) <
        ∑ c : Fin 1, ∑ p : Fin 2, ∑ q : Fin 2, ‖Θ 0 c p q‖ * matrixFrobNorm (X c) := by
  intro X Θ G hG_psd hT hA
  have htr : RCLike.re ((channelLeftGram X + (@RCLike.ofReal ℝ _ 1) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace) = 5 := by
    simp [X, trace, Fin.sum_univ_two]
    norm_num
  have hT_enc : ∀ i : Fin 2,
      hT.eigenvalues i ∈ Set.Icc (1 / 5 : ℝ) 1 ∧ hT.eigenvalues i ∈ Set.Ioc (0 : ℝ) 1 :=
    fun i ↦ by
      have hs := eigenvalues_traceNormOp_mem_sharp hG_psd zero_le_one (Or.inl zero_lt_one) i
      rw [htr] at hs
      exact ⟨hs, eigenvalues_traceNormOp_mem_Ioc hG_psd zero_lt_one i⟩
  have hA_enc : ∀ i : Fin 2,
      hA.eigenvalues i ∈ Set.Icc (-3 / 5 : ℝ) 1 ∧ hA.eigenvalues i ∈ Set.Ioc (-1 : ℝ) 1 :=
    fun i ↦ by
      have hs := eigenvalues_shiftedGramOp_mem_sharp hG_psd zero_le_one (Or.inl zero_lt_one) i
      rw [htr] at hs
      exact ⟨⟨by linarith [hs.1], hs.2⟩, eigenvalues_shiftedGramOp_mem_Ioc hG_psd zero_lt_one i⟩
  have hstrict : matrixFrobNorm (bilateralChebyshevFilter Θ 1 X 0) <
      ∑ c : Fin 1, ∑ p : Fin 2, ∑ q : Fin 2, ‖Θ 0 c p q‖ * matrixFrobNorm (X c) := by
    have hX_pos : 0 < matrixFrobNorm (X 0) := by
      have hsq : matrixFrobNorm (X 0) ^ 2 = 3 := by
        rw [matrixFrobNorm_sq]
        simp [X, Fin.sum_univ_two]
        norm_num
      exact lt_of_le_of_ne (matrixFrobNorm_nonneg _) fun h0 ↦ by
        rw [← h0, zero_pow two_ne_zero] at hsq
        norm_num at hsq
    have hrhs : (∑ c : Fin 1, ∑ p : Fin 2, ∑ q : Fin 2,
        ‖Θ 0 c p q‖ * matrixFrobNorm (X c)) = 5 * matrixFrobNorm (X 0) := by
      simp [Θ, Fin.sum_univ_two]
    rw [bilateralChebyshevFilter_fin_two_witness.2.2.2.2.2.2.2, hrhs]
    linarith
  exact ⟨hT_enc, hA_enc,
    l2OpNorm_chebyshevEval_shiftedGramOp_le_one hG_psd zero_le_one 2, hstrict⟩

/-- Non-diagonal complex `Fin 2 × Fin 2` witness instantiating `gcnoShiftedOpR`, `gcnoShiftedOpT`,
`gcnoLinearCore`, and `channelScale` with asymmetric Gramians, strict eigenvalue enclosure in
`(-1, 1]`, Chebyshev spectral contraction, and strict Frobenius contraction. -/
theorem gcnoLinearCore_spectral_stability_fin_two_witness :
    let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 0 then 0 else 1
    let Θ : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℂ :=
      fun _ _ p q ↦ if p.1 = 1 ∧ q.1 = 1 then 5 else 0
    gcnoReceiveGram X ≠ gcnoTransmitGram X ∧
      (∀ i : Fin 2, (isHermitian_gcnoShiftedOpR X 1).eigenvalues i ∈ Set.Ioc (-1 : ℝ) 1) ∧
      (∀ j : Fin 2, (isHermitian_gcnoShiftedOpT X 1).eigenvalues j ∈ Set.Ioc (-1 : ℝ) 1) ∧
      l2OpNorm (chebyshevEval (gcnoShiftedOpR X 1) 2) ≤ 1 ∧
      l2OpNorm (chebyshevEval (gcnoShiftedOpT X 1) 2) ≤ 1 ∧
      gcnoLinearCore Θ 1 X 0 = X 0 ∧
      channelScale (gcnoLinearCore Θ 1 X 0) <
        ∑ c : Fin 1, ∑ p : Fin 2, ∑ q : Fin 2, ‖Θ 0 c p q‖ * channelScale (X c) := by
  intro X Θ
  have hGL : gcnoReceiveGram X =
      Matrix.of (fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hGR : gcnoTransmitGram X =
      Matrix.of (fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then 2 else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hne : gcnoReceiveGram X ≠ gcnoTransmitGram X := by
    rw [hGL, hGR]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num at h00
  have heig := proposition_B1_eigenvalues_mem_Ioc (by decide) (by decide) X zero_lt_one
  have hcheb := proposition_B1_chebyshev_l2OpNorm_le_one X zero_le_one 2 2
  have hAL : gcnoShiftedOpR X 1 =
      (1 / 5 : ℂ) • Matrix.of (fun i j : Fin 2 ↦
        if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then -1 else 2) := by
    rw [gcnoShiftedOpR_def, hGL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace] <;> norm_num
  have hAR : gcnoShiftedOpT X 1 =
      (1 / 5 : ℂ) • Matrix.of (fun i j : Fin 2 ↦
        if i.1 = 0 ∧ j.1 = 0 then -1 else if i.1 = 1 ∧ j.1 = 1 then 1 else 2) := by
    rw [gcnoShiftedOpT_def, hGR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace] <;> norm_num
  have hcore : gcnoLinearCore Θ 1 X 0 = X 0 := by
    ext i j
    simp only [gcnoLinearCore_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Θ]
    rw [hAL, hAR]
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply] <;> norm_num
  have hstrict : channelScale (gcnoLinearCore Θ 1 X 0) <
      ∑ c : Fin 1, ∑ p : Fin 2, ∑ q : Fin 2, ‖Θ 0 c p q‖ * channelScale (X c) := by
    have hX_pos : 0 < channelScale (X 0) := by
      have hsq : channelScale (X 0) ^ 2 = 3 := by
        rw [channelScale_sq, frobeniusNormSq_def]
        simp [X, Fin.sum_univ_two]
        norm_num
      exact lt_of_le_of_ne (channelScale_nonneg _) fun h0 ↦ by
        rw [← h0, zero_pow two_ne_zero] at hsq
        norm_num at hsq
    have hrhs : (∑ c : Fin 1, ∑ p : Fin 2, ∑ q : Fin 2,
        ‖Θ 0 c p q‖ * channelScale (X c)) = 5 * channelScale (X 0) := by
      simp [Θ, Fin.sum_univ_two]
    rw [hcore, hrhs]
    linarith
  exact ⟨hne, heig.1, heig.2, hcheb.1, hcheb.2, hcore, hstrict⟩

end Witnesses

end Papers.arxiv_2608_18522
