module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Papers.arxiv_2609_38749.OptimalRecoveryExact
public import Papers.arxiv_2609_38749.TensorSampling
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Finite-Dimensional Matrix SDPs, Gramian Formulas, and Tensor ANOVA Bases

This module formalizes the finite-dimensional matrix SDP and spectral characterizations of
Section 3 (`\label{SecORExact}`) and the explicit Fourier/Hartley orthonormal basis constructions
of Section 3.2 from Simon Foucart and Jingchun Shao, *Worst-Case Completion of Tensors with
Approximately Few ANOVA Terms* (`arXiv:2609.38749`), entirely under standard Lean axioms.

## Main declarations

- **Local worst-case error via S-lemma and block SDP (`\label{LWCE^2}`, Schur `(t)`)**:
  `exactLWCE_sq_eq_sInf_sLemma`, `range_matCLM_eq_span_col`, `fromBlocks_homog_posSemidef_iff_ker`,
  `exactLWCE_matrix_sq_eq_sInf_fromBlocks`, `norm_sq_eq_sInf_fromBlocks_one`.
- **Chebyshev radius largest eigenvalue (`\label{CheRadEigMax}`)**:
  `exactLWCE_sq_chebCenter_eq_sSup_ker`, `chebRadSqrtEquiv`, `chebRadOp`,
  `chebRadOp_isSymmetric`, `exactLWCE_sq_chebCenter_eq_maxEigenvalue`,
  `chebRadOp_eigenvalue_zero_eq_matrix_maxEigenvalue`.
- **Gramian / cross-Gramian (`\label{FlaGram}`) and representer program**:
  `rieszObsMap`, `obsGramian`, `obsCrossGramian`, `obsGramian_eq_one_of_orthonormal`,
  `obsGramian_posDef`, `rieszObsMap_surjective_of_linearIndependent`,
  `obsCrossGramian_quad_posDef`, `isMinNormInterp_flaGram`,
  `isMinNormInterp_flaGram_of_orthonormal`, `representerProgram_isLeast_and_eq_sInf`.
- **Section 3.2 complex DFT and real Hartley orthonormal bases for `V_s`**:
  `complexFourierBasisVec`, `orthonormal_complexFourierBasisVec`,
  `complexFourierBasisVec_neg_apply`,
  `mem_tensorAnovaSpace_complex_iff_dft_support`, `tensorAnovaSpace_complex_eq_span`,
  `realHartleyVec`, `ofRealTensor_realHartleyVec`, `orthonormal_realHartleyVec`,
  `mem_tensorAnovaSpace_real_iff_ofRealTensor`, `ofRealTensor_image_tensorAnovaSpace_eq`,
  `tensorAnovaSpace_real_eq_span_hartley`, `tensorAnovaSpace_real_eq_span_re_im`,
  `realTensorObsVec`, `orthonormal_realTensorObsVec`, `rieszObsMap_realTensorObsVec`,
  `isMinNormInterp_tensorAnova_flaGram`.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`), Section 3:
- Section 3.1 (L1057–1191, L1273–1282): `\eqref{LWCE^2}`, Schur `(t)` block, `\eqref{CheRadEigMax}`,
  `\eqref{FlaGram}`, and the representer optimization program.
- Section 3.2 (L1226–1241): canonical tensor sampling basis `E_i`, complex Fourier basis
  `\mathcal{F}^{-1}(E_k)`, and its real Hartley / real-imaginary orthonormal counterparts for `V_s`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open Matrix NumericalAnalysis.OptimalRecovery Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

/-! ### Section 1: Local Worst-Case Error via S-Lemma and Block SDPs (`\label{LWCE^2}`) -/

section LocalWorstCaseSLemma

variable {F H Y G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private lemma quad_basis_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℕ} {W : Submodule ℝ F} (b : OrthonormalBasis (Fin q) ℝ W) (L : F →L[ℝ] E)
    (z : Fin q → ℝ) :
    z ⬝ᵥ (Matrix.of fun i j ↦ ⟪L (b i : F), L (b j : F)⟫_ℝ) *ᵥ z =
      ‖L (∑ i, z i • (b i : F))‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner]
  simp only [dotProduct, mulVec, Matrix.of_apply, map_smul, Finset.mul_sum]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  refine Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ ?_
  ring

private lemma basis_sum_repr {q : ℕ} {W : Submodule ℝ F} (b : OrthonormalBasis (Fin q) ℝ W)
    {h : F} (hh : h ∈ W) :
    ∑ i, b.repr ⟨h, hh⟩ i • (b i : F) = h := by
  simpa using congrArg Subtype.val (b.sum_repr ⟨h, hh⟩)

/-- **Squared local worst-case error via Yakubovich's inhomogeneous S-lemma** (L1057–1068):
for a strictly feasible minimal-norm interpolant `f_y` (`‖T f_y‖ < 1`) with
`ker T ⊓ ker Λ = ⊥` in finite-dimensional `F`, `(exactLWCE T Λ Γ y g) ^ 2` equals
`‖Γ f_y - g‖ ^ 2 + sInf {d | ...}`. -/
theorem exactLWCE_sq_eq_sInf_sLemma [FiniteDimensional ℝ F] [CompleteSpace G]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    {y : Y} {f_y : F} (hfy : IsMinNormInterp T Λ y f_y) (hstrict : ‖T f_y‖ < 1) (g : G) :
    (exactLWCE T Λ Γ y g) ^ 2 = ‖Γ f_y - g‖ ^ 2 +
      sInf {d : ℝ | ∃ c : ℝ, 0 ≤ c ∧ ∀ h ∈ LinearMap.ker Λ.toLinearMap,
        0 ≤ c * ‖T h‖ ^ 2 - ‖Γ h‖ ^ 2 +
          2 * ⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), h⟫_ℝ +
          d - c * (1 - ‖T f_y‖ ^ 2)} := by
  let W : Submodule ℝ F := LinearMap.ker Λ.toLinearMap
  let q : ℕ := Module.finrank ℝ W
  let b : OrthonormalBasis (Fin q) ℝ W := stdOrthonormalBasis ℝ W
  let B : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦ ⟪T (b i : F), T (b j : F)⟫_ℝ
  let A : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦ ⟪Γ (b i : F), Γ (b j : F)⟫_ℝ
  let a : Fin q → ℝ := fun i ↦ -⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), (b i : F)⟫_ℝ
  have hB_symm : B.IsSymm := by ext i j; simp [B, real_inner_comm]
  have hA_symm : A.IsSymm := by ext i j; simp [A, real_inner_comm]
  have hlin_a : ∀ z : Fin q → ℝ,
      a ⬝ᵥ z = -⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), ∑ i, z i • (b i : F)⟫_ℝ := fun z ↦ by
    simp only [a, dotProduct, inner_sum, inner_smul_right, neg_mul, Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hSlater : ∃ z₀ : Fin q → ℝ, inhomogQuad B 0 (-(1 - ‖T f_y‖ ^ 2)) z₀ < 0 := by
    refine ⟨0, ?_⟩
    simp only [inhomogQuad_apply, mulVec_zero, dotProduct_zero, mul_zero,
      add_zero, zero_add, neg_lt_zero, sub_pos]
    nlinarith [norm_nonneg (T f_y)]
  have hbdd : BddAbove {r : ℝ | ∃ f ∈ hyperellipsoid T, Λ f = y ∧ ‖Γ f - g‖ = r} := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : G)).mp
      (targetValueSet_isBounded_of_finiteDimensional T Λ Γ hker y)
    refine ⟨M + ‖g‖, ?_⟩
    rintro r ⟨f, hfT, hfΛ, rfl⟩
    have hle : ‖Γ f‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hM (mem_targetValueSet_iff.mpr ⟨f, hfT, hfΛ, rfl⟩)
    exact (norm_sub_le _ _).trans (add_le_add_left hle _)
  have hfy_mem : f_y ∈ hyperellipsoid T := (mem_hyperellipsoid_iff T f_y).mpr hstrict.le
  have hset : {d : ℝ | ∃ c : ℝ, 0 ≤ c ∧ ∀ h ∈ W,
      0 ≤ c * ‖T h‖ ^ 2 - ‖Γ h‖ ^ 2 +
        2 * ⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), h⟫_ℝ +
        d - c * (1 - ‖T f_y‖ ^ 2)} =
      Set.Ici ((exactLWCE T Λ Γ y g) ^ 2 - ‖Γ f_y - g‖ ^ 2) := by
    ext d
    have hE_le : (exactLWCE T Λ Γ y g) ^ 2 ≤ ‖Γ f_y - g‖ ^ 2 + d ↔
        ∀ f ∈ hyperellipsoid T, Λ f = y → ‖Γ f - g‖ ^ 2 ≤ ‖Γ f_y - g‖ ^ 2 + d := by
      rw [exactLWCE_eq_sSup]
      constructor
      · intro hle f hfT hfΛ
        have hsq : ‖Γ f - g‖ ^ 2 ≤
            (sSup {r : ℝ | ∃ f ∈ hyperellipsoid T, Λ f = y ∧ ‖Γ f - g‖ = r}) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (Γ f - g), exactLWCE_eq_sSup T Λ Γ y g ▸
            exactLWCE_nonneg T Λ Γ y g]) (le_csSup hbdd ⟨f, hfT, hfΛ, rfl⟩)
        exact hsq.trans hle
      · intro hforall
        have hsup : sSup {r : ℝ | ∃ f ∈ hyperellipsoid T, Λ f = y ∧ ‖Γ f - g‖ = r} ≤
            Real.sqrt (‖Γ f_y - g‖ ^ 2 + d) := csSup_le
          ⟨‖Γ f_y - g‖, f_y, hfy_mem, hfy.apply_eq, rfl⟩ fun _ ⟨f, hfT, hfΛ, hf⟩ ↦
          hf ▸ Real.le_sqrt_of_sq_le (hforall f hfT hfΛ)
        have hsq := mul_self_le_mul_self
          (by rw [← exactLWCE_eq_sSup]; exact exactLWCE_nonneg T Λ Γ y g) hsup
        rw [Real.mul_self_sqrt ((sq_nonneg _).trans (hforall f_y hfy_mem hfy.apply_eq))] at hsq
        simpa [sq] using hsq
    have hW_imp : (∀ f ∈ hyperellipsoid T, Λ f = y → ‖Γ f - g‖ ^ 2 ≤ ‖Γ f_y - g‖ ^ 2 + d) ↔
        ∀ h ∈ W, ‖T h‖ ^ 2 - (1 - ‖T f_y‖ ^ 2) ≤ 0 →
          ‖Γ h‖ ^ 2 - 2 * ⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), h⟫_ℝ - d ≤ 0 := by
      have hid_T : ∀ h ∈ W, ‖T (f_y + h)‖ ^ 2 = ‖T f_y‖ ^ 2 + ‖T h‖ ^ 2 := fun h hh ↦ by
        rw [map_add, norm_add_sq_real,
          ((isMinNormInterp_iff_ker_inner_zero T Λ y f_y).mp hfy).2 h hh]; ring
      have hid_G : ∀ h : F, ‖Γ (f_y + h) - g‖ ^ 2 =
          ‖Γ f_y - g‖ ^ 2 + ‖Γ h‖ ^ 2 -
            2 * ⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), h⟫_ℝ := fun h ↦ by
        have hrew : Γ (f_y + h) - g = Γ h - (g - Γ f_y) := by rw [map_add]; abel
        rw [hrew, norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_left,
          real_inner_comm (g - Γ f_y), norm_sub_rev g (Γ f_y)]; ring
      constructor
      · intro hf h hh hTh
        have hmem : f_y + h ∈ hyperellipsoid T := by
          rw [mem_hyperellipsoid_iff]
          exact le_of_sq_le_sq (by rw [hid_T h hh]; linarith) zero_le_one
        have hΛ : Λ (f_y + h) = y := by
          rw [map_add, hfy.apply_eq, show Λ h = 0 from LinearMap.mem_ker.mp hh, add_zero]
        have hle := hf (f_y + h) hmem hΛ; rw [hid_G h] at hle; linarith
      · intro hw f hfT hfΛ
        have hk : f - f_y ∈ W := by rw [LinearMap.mem_ker]; simp [hfΛ, hfy.apply_eq]
        have hT1 : ‖T f‖ ^ 2 ≤ 1 := by
          have := (mem_hyperellipsoid_iff T f).mp hfT; nlinarith [norm_nonneg (T f)]
        have h2 := hid_T (f - f_y) hk; rw [add_sub_cancel] at h2
        have hG := hw (f - f_y) hk (by linarith)
        have hG2 := hid_G (f - f_y); rw [add_sub_cancel] at hG2; linarith
    have hZ_imp : (∀ h ∈ W, ‖T h‖ ^ 2 - (1 - ‖T f_y‖ ^ 2) ≤ 0 →
        ‖Γ h‖ ^ 2 - 2 * ⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), h⟫_ℝ - d ≤ 0) ↔
        ∀ z : Fin q → ℝ, inhomogQuad B 0 (-(1 - ‖T f_y‖ ^ 2)) z ≤ 0 →
          inhomogQuad A a (-d) z ≤ 0 := by
      constructor
      · intro hw z hz
        rw [inhomogQuad_apply, quad_basis_eq b T, zero_dotProduct, mul_zero, add_zero] at hz
        rw [inhomogQuad_apply, quad_basis_eq b Γ, hlin_a]
        have h0 := hw _ (W.sum_mem fun i _ ↦ W.smul_mem (z i) (b i).2) (by linarith)
        linarith
      · intro hz h hhW hTh
        let z : Fin q → ℝ := fun i ↦ b.repr ⟨h, hhW⟩ i
        have hzeq : ∑ i, z i • (b i : F) = h := basis_sum_repr b hhW
        have hz_cond : inhomogQuad B 0 (-(1 - ‖T f_y‖ ^ 2)) z ≤ 0 := by
          rw [inhomogQuad_apply, quad_basis_eq b T, hzeq, zero_dotProduct, mul_zero, add_zero]
          linarith
        have hzc := hz z hz_cond
        rw [inhomogQuad_apply, quad_basis_eq b Γ, hlin_a, hzeq] at hzc; linarith
    have hZ_W : (∃ c : ℝ, 0 ≤ c ∧ ∀ z : Fin q → ℝ,
        inhomogQuad A a (-d) z ≤ c * inhomogQuad B 0 (-(1 - ‖T f_y‖ ^ 2)) z) ↔
        ∃ c : ℝ, 0 ≤ c ∧ ∀ h ∈ W, 0 ≤ c * ‖T h‖ ^ 2 - ‖Γ h‖ ^ 2 +
          2 * ⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), h⟫_ℝ +
          d - c * (1 - ‖T f_y‖ ^ 2) := by
      refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun hz h hhW ↦ ?_, fun hw z ↦ ?_⟩
      · have hzz := hz (fun i ↦ b.repr ⟨h, hhW⟩ i)
        rw [inhomogQuad_apply, inhomogQuad_apply, quad_basis_eq b Γ, quad_basis_eq b T, hlin_a,
          zero_dotProduct, mul_zero, add_zero, basis_sum_repr b hhW] at hzz; linarith
      · have hzz := hw (∑ i, z i • (b i : F)) (W.sum_mem fun i _ ↦ W.smul_mem (z i) (b i).2)
        rw [inhomogQuad_apply, inhomogQuad_apply, quad_basis_eq b Γ, quad_basis_eq b T, hlin_a,
          zero_dotProduct, mul_zero, add_zero]
        linarith
    change (∃ c : ℝ, 0 ≤ c ∧ ∀ h ∈ W, 0 ≤ c * ‖T h‖ ^ 2 - ‖Γ h‖ ^ 2 +
        2 * ⟪ContinuousLinearMap.adjoint Γ (g - Γ f_y), h⟫_ℝ + d - c * (1 - ‖T f_y‖ ^ 2)) ↔
      (exactLWCE T Λ Γ y g) ^ 2 - ‖Γ f_y - g‖ ^ 2 ≤ d
    rw [sub_le_iff_le_add', hE_le, hW_imp, hZ_imp,
      Matrix.sLemma_inhomog_iff hA_symm hB_symm hSlater, hZ_W]
  rw [hset, csInf_Ici]; ring

end LocalWorstCaseSLemma

section MatrixBlockSDPs

variable {n q h m dG : Type*}

private lemma dot_transpose_mul_mulVec [Fintype n] [Fintype q] [Fintype h]
    (X : Matrix h n ℝ) (Y : Matrix h q ℝ) (u : n → ℝ) (v : q → ℝ) :
    u ⬝ᵥ (Xᵀ * Y) *ᵥ v = (X *ᵥ u) ⬝ᵥ (Y *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma norm_sq_matCLM_eq_dotProduct [Fintype n] [DecidableEq n] [Fintype h]
    (M : Matrix h n ℝ) (x : EuclideanSpace ℝ n) :
    ‖matCLM M x‖ ^ 2 = x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
  rw [matCLM_apply, ← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply]
  have hinner : ⟪WithLp.toLp 2 (M *ᵥ x.ofLp), WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ =
      (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply]; simp [dotProduct, sq]
  rw [hinner, dot_transpose_mul_mulVec]

/-- The range of `matCLM M` equals the span of the columns of `M` in `EuclideanSpace ℝ n`. -/
theorem range_matCLM_eq_span_col [Fintype n] [Fintype q] [DecidableEq q] (M : Matrix n q ℝ) :
    LinearMap.range (matCLM M).toLinearMap =
      Submodule.span ℝ (Set.range fun j : q ↦ WithLp.toLp 2 (M.col j)) := by
  have happly : ∀ z : EuclideanSpace ℝ q,
      matCLM M z = ∑ j : q, z j • WithLp.toLp 2 (M.col j) := fun z ↦ by
    ext i
    simp [matCLM_apply, Matrix.toLpLin_apply, mulVec, dotProduct, mul_comm]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    change matCLM M z ∈ _
    rw [happly]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨EuclideanSpace.single j 1, ?_⟩
    change matCLM M (EuclideanSpace.single j 1) = WithLp.toLp 2 (M.col j)
    rw [happly, Finset.sum_eq_single j] <;> simp +contextual

/-- **Block PSD equivalence for `(LWCE^2)` (L1073–1085)**: when `range (matCLM M) = ker (matCLM Λ)`,
the homogenized `(q ⊕ Unit) × (q ⊕ Unit)` block matrix is positive semidefinite if and only if
the inhomogeneous quadratic constraint holds on `ker (matCLM Λ)`. -/
theorem fromBlocks_homog_posSemidef_iff_ker [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype h] [Fintype m] [Fintype dG]
    (T : Matrix h n ℝ) (Λ : Matrix m n ℝ) (Γ : Matrix dG n ℝ) (M : Matrix n q ℝ)
    (hrange : LinearMap.range (matCLM M).toLinearMap = LinearMap.ker (matCLM Λ).toLinearMap)
    (f_y : EuclideanSpace ℝ n) (g : EuclideanSpace ℝ dG) (c d : ℝ) :
    (Matrix.fromBlocks (Mᵀ * (c • (Tᵀ * T) - Γᵀ * Γ) * M)
        (Matrix.of fun i (_ : Unit) ↦ (Mᵀ *ᵥ (Γᵀ *ᵥ (g - matCLM Γ f_y).ofLp)) i)
        (Matrix.of fun (_ : Unit) j ↦ (Mᵀ *ᵥ (Γᵀ *ᵥ (g - matCLM Γ f_y).ofLp)) j)
        (Matrix.of fun (_ _ : Unit) ↦ d - c * (1 - ‖matCLM T f_y‖ ^ 2))).PosSemidef ↔
      ∀ h ∈ LinearMap.ker (matCLM Λ).toLinearMap,
        0 ≤ c * ‖matCLM T h‖ ^ 2 - ‖matCLM Γ h‖ ^ 2 +
          2 * ⟪(matCLM Γ).adjoint (g - matCLM Γ f_y), h⟫_ℝ +
          d - c * (1 - ‖matCLM T f_y‖ ^ 2) := by
  let Q : Matrix q q ℝ := Mᵀ * (c • (Tᵀ * T) - Γᵀ * Γ) * M
  let b : q → ℝ := Mᵀ *ᵥ (Γᵀ *ᵥ (g - matCLM Γ f_y).ofLp)
  let α : ℝ := d - c * (1 - ‖matCLM T f_y‖ ^ 2)
  have hQ_symm : Q.IsSymm := by
    have hS : (c • (Tᵀ * T) - Γᵀ * Γ).IsSymm :=
      (by simp [IsSymm] : (c • (Tᵀ * T)).IsSymm).sub (by simp [IsSymm])
    simp only [Q, IsSymm, transpose_mul, hS.eq, transpose_transpose, Matrix.mul_assoc]
  have hneg_eq : -(Matrix.homogQuadMatrix Q b α) = Matrix.homogQuadMatrix (-Q) (-b) (-α) := by
    ext (i | u) (j | v) <;> simp
  have hpsd_iff : (Matrix.homogQuadMatrix Q b α).PosSemidef ↔
      Matrix.homogQuadMatrix (-Q) (-b) (-α) ≤ 0 := by
    rw [← hneg_eq, Matrix.le_iff, zero_sub, neg_neg]
  rw [← Matrix.homogQuadMatrix_def Q b α, hpsd_iff, Matrix.homogQuadMatrix_le_zero_iff,
    and_iff_right hQ_symm.neg]
  have hquad : ∀ z : q → ℝ,
      z ⬝ᵥ Q *ᵥ z =
        c * ‖matCLM T (matCLM M (WithLp.toLp 2 z))‖ ^ 2 -
          ‖matCLM Γ (matCLM M (WithLp.toLp 2 z))‖ ^ 2 := fun z ↦ by
    have hv_of : (matCLM M (WithLp.toLp 2 z)).ofLp = M *ᵥ z := by
      rw [matCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [norm_sq_matCLM_eq_dotProduct, norm_sq_matCLM_eq_dotProduct, hv_of,
      dot_transpose_mul_mulVec, dot_transpose_mul_mulVec]
    dsimp [Q]
    rw [Matrix.mul_assoc, dot_transpose_mul_mulVec, ← Matrix.mulVec_mulVec, sub_mulVec,
      smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_transpose_mul_mulVec,
      dot_transpose_mul_mulVec]
  have hlin : ∀ z : q → ℝ,
      b ⬝ᵥ z =
        ⟪(matCLM Γ).adjoint (g - matCLM Γ f_y), matCLM M (WithLp.toLp 2 z)⟫_ℝ := fun z ↦ by
    have hvec : (matCLM Γ (matCLM M (WithLp.toLp 2 z))).ofLp = Γ *ᵥ (M *ᵥ z) := by
      rw [matCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        matCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, hvec]
    simp only [b, RCLike.inner_apply, conj_trivial]
    rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [dotProduct]
  constructor
  · intro h hv hker_mem
    rcases hrange ▸ hker_mem with ⟨u, hu⟩
    rw [ContinuousLinearMap.coe_coe] at hu
    have hz_u := h u.ofLp
    have hq := hquad u.ofLp
    have hl := hlin u.ofLp
    rw [WithLp.toLp_ofLp, hu] at hq hl
    rw [inhomogQuad_neg, neg_nonpos, inhomogQuad_apply, hq, hl] at hz_u
    linarith
  · intro h z
    rw [inhomogQuad_neg, neg_nonpos, inhomogQuad_apply]
    have hz := h (matCLM M (WithLp.toLp 2 z)) (hrange ▸ ⟨WithLp.toLp 2 z, rfl⟩)
    rw [hquad z, hlin z]; linarith

/-- **Matrix block SDP formula for squared local worst-case error (`\label{LWCE^2}`, L1073–1085)**
on `EuclideanSpace`. -/
theorem exactLWCE_matrix_sq_eq_sInf_fromBlocks [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype h] [Fintype m] [Fintype dG]
    (T : Matrix h n ℝ) (Λ : Matrix m n ℝ) (Γ : Matrix dG n ℝ) (M : Matrix n q ℝ)
    (hrange : LinearMap.range (matCLM M).toLinearMap = LinearMap.ker (matCLM Λ).toLinearMap)
    (hker : LinearMap.ker (matCLM T).toLinearMap ⊓ LinearMap.ker (matCLM Λ).toLinearMap = ⊥)
    {y : EuclideanSpace ℝ m} {f_y : EuclideanSpace ℝ n}
    (hfy : IsMinNormInterp (matCLM T) (matCLM Λ) y f_y)
    (hstrict : ‖matCLM T f_y‖ < 1) (g : EuclideanSpace ℝ dG) :
    (exactLWCE (matCLM T) (matCLM Λ) (matCLM Γ) y g) ^ 2 = ‖matCLM Γ f_y - g‖ ^ 2 +
      sInf {d : ℝ | ∃ c : ℝ, 0 ≤ c ∧
        (Matrix.fromBlocks (Mᵀ * (c • (Tᵀ * T) - Γᵀ * Γ) * M)
          (Matrix.of fun i (_ : Unit) ↦ (Mᵀ *ᵥ (Γᵀ *ᵥ (g - matCLM Γ f_y).ofLp)) i)
          (Matrix.of fun (_ : Unit) j ↦ (Mᵀ *ᵥ (Γᵀ *ᵥ (g - matCLM Γ f_y).ofLp)) j)
          (Matrix.of fun (_ _ : Unit) ↦ d - c * (1 - ‖matCLM T f_y‖ ^ 2))).PosSemidef} := by
  rw [exactLWCE_sq_eq_sInf_sLemma (matCLM T) (matCLM Λ) (matCLM Γ) hker hfy hstrict g]
  congr 2; ext d
  exact exists_congr fun c ↦ and_congr_right fun _ ↦
    (fromBlocks_homog_posSemidef_iff_ker T Λ Γ M hrange f_y g c d).symm

/-- **Schur-complement block SDP representation for `‖v‖ ^ 2` (L1107–1113)**:
`‖v‖ ^ 2 = sInf {t ≥ 0 | fromBlocks 1 v vᵀ t ⪰ 0}`. -/
theorem norm_sq_eq_sInf_fromBlocks_one [Fintype dG] [DecidableEq dG] (v : EuclideanSpace ℝ dG) :
    ‖v‖ ^ 2 = sInf {t : ℝ | 0 ≤ t ∧
      (Matrix.fromBlocks (1 : Matrix dG dG ℝ)
        (Matrix.of fun i (_ : Unit) ↦ v i)
        (Matrix.of fun (_ : Unit) j ↦ v j)
        (Matrix.of fun (_ _ : Unit) ↦ t)).PosSemidef} := by
  let Vcol : Matrix dG Unit ℝ := Matrix.of fun i (_ : Unit) ↦ v i
  have hV_adj : Vcolᴴ = Matrix.of fun (_ : Unit) j ↦ v j := by ext u j; rfl
  have h1 : (1 : Matrix dG dG ℝ).PosDef := Matrix.PosDef.one
  have hnorm_sq : (Vcolᵀ * Vcol) () () = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [Matrix.mul_apply, Vcol, sq]
  have hset : {t : ℝ | 0 ≤ t ∧
      (Matrix.fromBlocks (1 : Matrix dG dG ℝ) Vcol Vcolᴴ
        (Matrix.of fun (_ _ : Unit) ↦ t)).PosSemidef} = Set.Ici (‖v‖ ^ 2) := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici,
      h1.posSemidef_fromBlocks_iff_quadOverLin_le Vcol (Matrix.of fun _ _ ↦ t),
      quadOverLin_one_right, conjTranspose_eq_transpose_of_trivial, Matrix.le_iff,
      posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
    have hsymm : (Matrix.of (fun (_ _ : Unit) ↦ t) - Vcolᵀ * Vcol).IsSymm := by ext ⟨⟩ ⟨⟩; rfl
    rw [and_iff_right hsymm]
    constructor
    · rintro ⟨_, hquad⟩
      have h0 := hquad (fun _ ↦ 1)
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, Matrix.sub_apply,
        Matrix.of_apply, mul_one, one_mul, hnorm_sq, sub_nonneg] at h0
      exact h0
    · intro hle
      refine ⟨(sq_nonneg _).trans hle, fun x ↦ ?_⟩
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, Matrix.sub_apply,
        Matrix.of_apply, hnorm_sq]
      nlinarith [sq_nonneg (x ())]
  rw [← hV_adj]
  change _ = sInf {t : ℝ | 0 ≤ t ∧ (Matrix.fromBlocks (1 : Matrix dG dG ℝ) Vcol Vcolᴴ
    (Matrix.of fun (_ _ : Unit) ↦ t)).PosSemidef}
  rw [hset, csInf_Ici]

end MatrixBlockSDPs

/-! ### Section 2: Chebyshev Radius Largest Eigenvalue Formula (`\label{CheRadEigMax}`) -/

section ChebyshevRadiusEigenvalue

variable {F H Y G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **Fiber-scaling formula for the Chebyshev radius** (`\eqref{CheRadEigMax}`):
for a minimal-norm interpolant `f_y` with `‖T f_y‖ ≤ 1`,
`(exactLWCE T Λ Γ y (Γ f_y)) ^ 2 = (1 - ‖T f_y‖ ^ 2) * sup {‖Γ h‖ ^ 2 : h ∈ ker Λ, ‖T h‖ = 1}`. -/
theorem exactLWCE_sq_chebCenter_eq_sSup_ker [FiniteDimensional ℝ F]
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    {y : Y} {f_y : F} (hfy : IsMinNormInterp T Λ y f_y) (hnorm : ‖T f_y‖ ≤ 1) :
    (exactLWCE T Λ Γ y (Γ f_y)) ^ 2 = (1 - ‖T f_y‖ ^ 2) *
      sSup {r : ℝ | ∃ h ∈ LinearMap.ker Λ.toLinearMap, ‖T h‖ = 1 ∧ r = ‖Γ h‖ ^ 2} := by
  let W : Submodule ℝ F := LinearMap.ker Λ.toLinearMap
  let S : Set ℝ := {r : ℝ | ∃ h ∈ W, ‖T h‖ = 1 ∧ r = ‖Γ h‖ ^ 2}
  let P : Set ℝ := {r : ℝ | ∃ f ∈ hyperellipsoid T, Λ f = y ∧ ‖Γ f - Γ f_y‖ = r}
  have hT_zero : ∀ h ∈ W, T h = 0 → h = 0 := fun h hh hTh ↦ by
    have hm : h ∈ LinearMap.ker T.toLinearMap ⊓ W := ⟨hTh, hh⟩
    rwa [hker, Submodule.mem_bot] at hm
  obtain ⟨δ, hδ_pos, hcoer⟩ := exists_coercive_on_ker_of_finiteDimensional T Λ hker
  have hS_bdd : BddAbove S := by
    refine ⟨(‖Γ‖ / δ) ^ 2, ?_⟩
    rintro r ⟨h, hhW, hTh, rfl⟩
    have hh_le : ‖h‖ ≤ 1 / δ := (le_div_iff₀' hδ_pos).mpr ((hcoer h hhW).trans hTh.le)
    have hΓ_le : ‖Γ h‖ ≤ ‖Γ‖ / δ :=
      (Γ.le_opNorm h).trans ((mul_le_mul_of_nonneg_left hh_le (norm_nonneg Γ)).trans_eq (by ring))
    exact sq_le_sq' (by linarith [norm_nonneg (Γ h), div_nonneg (norm_nonneg Γ) hδ_pos.le]) hΓ_le
  have hP_ne : P.Nonempty :=
    ⟨0, f_y, (mem_hyperellipsoid_iff T f_y).mpr hnorm, hfy.apply_eq, by simp⟩
  have hP_bdd : BddAbove P := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : G)).mp
      (targetValueSet_isBounded_of_finiteDimensional T Λ Γ hker y)
    refine ⟨M + ‖Γ f_y‖, ?_⟩
    rintro r ⟨f, hfT, hfΛ, rfl⟩
    have hle : ‖Γ f‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hM (mem_targetValueSet_iff.mpr ⟨f, hfT, hfΛ, rfl⟩)
    exact (norm_sub_le _ _).trans (add_le_add_left hle _)
  have hid_T : ∀ h ∈ W, ‖T (f_y + h)‖ ^ 2 = ‖T f_y‖ ^ 2 + ‖T h‖ ^ 2 := fun h hh ↦ by
    rw [map_add, norm_add_sq_real,
      ((isMinNormInterp_iff_ker_inner_zero T Λ y f_y).mp hfy).2 h hh]; ring
  have hc_nn : 0 ≤ 1 - ‖T f_y‖ ^ 2 := by nlinarith [norm_nonneg (T f_y)]
  by_cases hW : W = ⊥
  · have hLWCE : exactLWCE T Λ Γ y (Γ f_y) = 0 := by
      refine le_antisymm ?_ (exactLWCE_nonneg T Λ Γ y (Γ f_y))
      rw [exactLWCE_eq_sSup]
      refine csSup_le hP_ne ?_
      rintro r ⟨f, _, hfΛ, rfl⟩
      have hfk : f - f_y ∈ W := by rw [LinearMap.mem_ker]; simp [hfΛ, hfy.apply_eq]
      rw [hW, Submodule.mem_bot] at hfk
      rw [sub_eq_zero.mp hfk, sub_self, norm_zero]
    have hS_empty : S = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, hhW, hTh, _⟩
      rw [hW, Submodule.mem_bot] at hhW
      rw [hhW, map_zero, norm_zero] at hTh; exact zero_ne_one hTh
    change (exactLWCE T Λ Γ y (Γ f_y)) ^ 2 = (1 - ‖T f_y‖ ^ 2) * sSup S
    rw [hLWCE, hS_empty, Real.sSup_empty, mul_zero, sq_eq_zero_iff]
  · obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hw₀_T : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ hw₀_ne (hT_zero w₀ hw₀W h0)
    have hS_ne : S.Nonempty := ⟨‖Γ (‖T w₀‖⁻¹ • w₀)‖ ^ 2, ‖T w₀‖⁻¹ • w₀, W.smul_mem _ hw₀W, by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_T.le),
        inv_mul_cancel₀ hw₀_T.ne'], rfl⟩
    have hS_nn : 0 ≤ sSup S := by
      obtain ⟨_, h₀, hh₀W, hTh₀, rfl⟩ := hS_ne
      exact (sq_nonneg _).trans (le_csSup hS_bdd ⟨h₀, hh₀W, hTh₀, rfl⟩)
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · have hLWCE : exactLWCE T Λ Γ y (Γ f_y) = 0 := by
        refine le_antisymm ?_ (exactLWCE_nonneg T Λ Γ y (Γ f_y))
        rw [exactLWCE_eq_sSup]
        refine csSup_le hP_ne ?_
        rintro r ⟨f, hfT, hfΛ, rfl⟩
        have hfk : f - f_y ∈ W := by rw [LinearMap.mem_ker]; simp [hfΛ, hfy.apply_eq]
        have hT1 : ‖T f‖ ^ 2 ≤ 1 := by
          have := (mem_hyperellipsoid_iff T f).mp hfT; nlinarith [norm_nonneg (T f)]
        have h2 := hid_T (f - f_y) hfk; rw [add_sub_cancel] at h2
        have hTh0 : ‖T (f - f_y)‖ = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
        rw [sub_eq_zero.mp (hT_zero _ hfk (norm_eq_zero.mp hTh0)), sub_self, norm_zero]
      rw [hLWCE, ← hc0, zero_mul, sq_eq_zero_iff]
    · have hle : (exactLWCE T Λ Γ y (Γ f_y)) ^ 2 ≤ (1 - ‖T f_y‖ ^ 2) * sSup S := by
        have hsqrt : exactLWCE T Λ Γ y (Γ f_y) ≤ Real.sqrt ((1 - ‖T f_y‖ ^ 2) * sSup S) := by
          rw [exactLWCE_eq_sSup]
          refine csSup_le hP_ne ?_
          rintro r ⟨f, hfT, hfΛ, rfl⟩
          have hfk : f - f_y ∈ W := by rw [LinearMap.mem_ker]; simp [hfΛ, hfy.apply_eq]
          have hT1 : ‖T f‖ ^ 2 ≤ 1 := by
            have := (mem_hyperellipsoid_iff T f).mp hfT; nlinarith [norm_nonneg (T f)]
          have hTh_sq : ‖T (f - f_y)‖ ^ 2 ≤ 1 - ‖T f_y‖ ^ 2 := by
            have h2 := hid_T (f - f_y) hfk; rw [add_sub_cancel] at h2; linarith
          refine Real.le_sqrt_of_sq_le ?_
          rw [← map_sub Γ f f_y]
          by_cases hTh0 : ‖T (f - f_y)‖ = 0
          · rw [hT_zero _ hfk (norm_eq_zero.mp hTh0), map_zero, norm_zero, sq_eq_zero_iff.mpr rfl]
            exact mul_nonneg hc_pos.le hS_nn
          · have hTh_pos : 0 < ‖T (f - f_y)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTh0)
            let u : F := ‖T (f - f_y)‖⁻¹ • (f - f_y)
            have hu_mem : ‖Γ u‖ ^ 2 ∈ S := ⟨u, W.smul_mem _ hfk, by
              rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTh_pos.le),
                inv_mul_cancel₀ hTh_pos.ne'], rfl⟩
            have hfu : f - f_y = ‖T (f - f_y)‖ • u := by
              dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hTh_pos.ne', one_smul]
            conv_lhs => rw [hfu]
            rw [map_smul, norm_smul, Real.norm_of_nonneg hTh_pos.le, mul_pow]
            exact mul_le_mul hTh_sq (le_csSup hS_bdd hu_mem) (sq_nonneg _) hc_pos.le
        have hsq := mul_self_le_mul_self (exactLWCE_nonneg T Λ Γ y (Γ f_y)) hsqrt
        rw [Real.mul_self_sqrt (mul_nonneg hc_pos.le hS_nn)] at hsq
        simpa [sq] using hsq
      have hge : (1 - ‖T f_y‖ ^ 2) * sSup S ≤ (exactLWCE T Λ Γ y (Γ f_y)) ^ 2 := by
        refine (le_div_iff₀' hc_pos).mp (csSup_le hS_ne ?_)
        rintro r ⟨h, hhW, hTh, rfl⟩
        let t : ℝ := Real.sqrt (1 - ‖T f_y‖ ^ 2)
        let f : F := f_y + t • h
        have hfT : f ∈ hyperellipsoid T := by
          rw [mem_hyperellipsoid_iff]
          have hsq : ‖T f‖ ^ 2 = 1 := by
            dsimp [f]; rw [hid_T (t • h) (W.smul_mem t hhW), map_smul, norm_smul,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc_pos.le, hTh]
            ring
          exact le_of_sq_le_sq (by simpa using hsq.le) zero_le_one
        have hfΛ : Λ f = y := by
          dsimp [f]; rw [map_add, map_smul, hfy.apply_eq,
            show Λ h = 0 from LinearMap.mem_ker.mp hhW, smul_zero, add_zero]
        have hnorm_le : ‖Γ f - Γ f_y‖ ≤ exactLWCE T Λ Γ y (Γ f_y) := by
          rw [exactLWCE_eq_sSup]; exact le_csSup hP_bdd ⟨f, hfT, hfΛ, rfl⟩
        have hsq_le : ‖Γ f - Γ f_y‖ ^ 2 ≤ (exactLWCE T Λ Γ y (Γ f_y)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (Γ f - Γ f_y),
            exactLWCE_nonneg T Λ Γ y (Γ f_y)]) hnorm_le
        have hdiff_sq : ‖Γ f - Γ f_y‖ ^ 2 = (1 - ‖T f_y‖ ^ 2) * ‖Γ h‖ ^ 2 := by
          rw [show Γ f - Γ f_y = t • Γ h by simp [f], norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc_pos.le]
        rw [hdiff_sq] at hsq_le
        exact (le_div_iff₀' hc_pos).mpr hsq_le
      exact le_antisymm hle hge

section ChebRadOperator

variable [FiniteDimensional ℝ F] [CompleteSpace H] [CompleteSpace G]

private lemma ker_restricted_T_eq_bot (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let TW : W →L[ℝ] H := T.comp W.subtypeL
    LinearMap.ker (TW.adjoint ∘L TW).toLinearMap = ⊥ := by
  intro W _ TW
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hinner : ⟪(TW.adjoint ∘L TW) w, w⟫_ℝ = 0 := by
    rw [show (TW.adjoint ∘L TW) w = 0 from hw, inner_zero_left]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at hinner
  have hTw : T (w : F) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  have hm : (w : F) ∈ LinearMap.ker T.toLinearMap ⊓ W := ⟨hTw, w.2⟩
  rw [hker, Submodule.mem_bot] at hm
  exact Subtype.ext hm

/-- Square-root equivalence `B^{1/2} : ker Λ ≃ₗ[ℝ] ker Λ` for `B = T|_W^* T|_W`. -/
def chebRadSqrtEquiv (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    let _ : CompleteSpace (LinearMap.ker Λ.toLinearMap) := Λ.isClosed_ker.completeSpace_coe
    LinearMap.ker Λ.toLinearMap ≃ₗ[ℝ] LinearMap.ker Λ.toLinearMap :=
  let W := LinearMap.ker Λ.toLinearMap
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let TW : W →L[ℝ] H := T.comp W.subtypeL
  let hB : (TW.adjoint ∘L TW).toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self TW)
  have hinj : Function.Injective hB.sqrt := LinearMap.ker_eq_bot.mp
    (by rw [hB.ker_sqrt]; exact ker_restricted_T_eq_bot T Λ hker)
  LinearEquiv.ofBijective hB.sqrt ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Self-adjoint Chebyshev radius operator
`R = [T|_W^* T|_W]^{-1/2} (Γ|_W^* Γ|_W) [T|_W^* T|_W]^{-1/2}` on `W = ker Λ`
(`\eqref{CheRadEigMax}`, L1147). -/
def chebRadOp (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    LinearMap.ker Λ.toLinearMap →ₗ[ℝ] LinearMap.ker Λ.toLinearMap :=
  let W := LinearMap.ker Λ.toLinearMap
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
  let BinvSqrt : W →ₗ[ℝ] W := (chebRadSqrtEquiv T Λ hker).symm.toLinearMap
  BinvSqrt ∘ₗ (ΓW.adjoint ∘L ΓW).toLinearMap ∘ₗ BinvSqrt

/-- Symmetry of `chebRadOp`. -/
theorem chebRadOp_isSymmetric (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    (chebRadOp T Λ Γ hker).IsSymmetric := by
  let W := LinearMap.ker Λ.toLinearMap
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let TW : W →L[ℝ] H := T.comp W.subtypeL
  let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
  let hB : (TW.adjoint ∘L TW).toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self TW)
  have hBinv : ∀ x y : W,
      ⟪(chebRadSqrtEquiv T Λ hker).symm x, y⟫_ℝ = ⟪x, (chebRadSqrtEquiv T Λ hker).symm y⟫_ℝ :=
    LinearMap.IsSymmetric.toLinearMap_symm (T := chebRadSqrtEquiv T Λ hker) hB.sqrt_isSymmetric
  have hA : (ΓW.adjoint ∘L ΓW).toLinearMap.IsSymmetric :=
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self ΓW)).isSymmetric
  intro x y
  change ⟪(chebRadSqrtEquiv T Λ hker).symm ((ΓW.adjoint ∘L ΓW).toLinearMap
      ((chebRadSqrtEquiv T Λ hker).symm x)), y⟫_ℝ =
    ⟪x, (chebRadSqrtEquiv T Λ hker).symm ((ΓW.adjoint ∘L ΓW).toLinearMap
      ((chebRadSqrtEquiv T Λ hker).symm y))⟫_ℝ
  rw [hBinv, hA, hBinv]

/-- Symmetry of `chebRadSqrtEquiv`. -/
theorem chebRadSqrtEquiv_isSymmetric (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    (chebRadSqrtEquiv T Λ hker).toLinearMap.IsSymmetric := by
  let W := LinearMap.ker Λ.toLinearMap
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let TW : W →L[ℝ] H := T.comp W.subtypeL
  let hB : (TW.adjoint ∘L TW).toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self TW)
  exact hB.sqrt_isSymmetric

/-- Square identity `E (E u) = (TW^* TW) u` for `E = chebRadSqrtEquiv T Λ hker`. -/
theorem chebRadSqrtEquiv_sq_apply (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (u : LinearMap.ker Λ.toLinearMap) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let TW : W →L[ℝ] H := T.comp W.subtypeL
    chebRadSqrtEquiv T Λ hker (chebRadSqrtEquiv T Λ hker u) =
      (TW.adjoint ∘L TW).toLinearMap u := by
  let W := LinearMap.ker Λ.toLinearMap
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let TW : W →L[ℝ] H := T.comp W.subtypeL
  let hB : (TW.adjoint ∘L TW).toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self TW)
  change (hB.sqrt ∘ₗ hB.sqrt) u = _
  rw [hB.sqrt_sq]

/-- Conjugation identity `E (chebRadOp T Λ Γ hker (E u)) = (ΓW^* ΓW) u`. -/
theorem chebRadSqrtEquiv_apply_chebRadOp (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (u : LinearMap.ker Λ.toLinearMap) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
    chebRadSqrtEquiv T Λ hker (chebRadOp T Λ Γ hker (chebRadSqrtEquiv T Λ hker u)) =
      (ΓW.adjoint ∘L ΓW).toLinearMap u := by
  let W := LinearMap.ker Λ.toLinearMap
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
  let E := chebRadSqrtEquiv T Λ hker
  change E (E.symm ((ΓW.adjoint ∘L ΓW).toLinearMap (E.symm (E u)))) = _
  rw [E.symm_apply_apply, E.apply_symm_apply]


private lemma chebRadOp_rayleigh_le {q : ℕ} (hq : 0 < q)
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hn : Module.finrank ℝ (LinearMap.ker Λ.toLinearMap) = q)
    (u : LinearMap.ker Λ.toLinearMap) (hu : ‖u‖ = 1) :
    ⟪chebRadOp T Λ Γ hker u, u⟫_ℝ ≤
      (chebRadOp_isSymmetric T Λ Γ hker).eigenvalues hn ⟨0, hq⟩ := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let hR := chebRadOp_isSymmetric T Λ Γ hker
  let b := hR.eigenvectorBasis hn
  have hsum_eig := hR.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn u
  simp only [RCLike.re_to_real] at hsum_eig
  have hsum_norm : ∑ i : Fin q, ‖b.repr u i‖ ^ 2 = 1 := by
    have hs := b.sum_sq_norm_inner_right u
    simpa only [b.repr_apply_apply, hu, one_pow] using hs
  rw [hsum_eig]
  calc ∑ i : Fin q, hR.eigenvalues hn i * ‖b.repr u i‖ ^ 2
    _ ≤ ∑ i : Fin q, hR.eigenvalues hn ⟨0, hq⟩ * ‖b.repr u i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hR.eigenvalues_antitone hn (Fin.zero_le i)) (sq_nonneg _)
    _ = hR.eigenvalues hn ⟨0, hq⟩ := by rw [← Finset.mul_sum, hsum_norm, mul_one]

private lemma chebRadOp_rayleigh_eq_sSup {q : ℕ} (hq : 0 < q)
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hn : Module.finrank ℝ (LinearMap.ker Λ.toLinearMap) = q) :
    sSup {r : ℝ | ∃ h ∈ LinearMap.ker Λ.toLinearMap, ‖T h‖ = 1 ∧ r = ‖Γ h‖ ^ 2} =
      (chebRadOp_isSymmetric T Λ Γ hker).eigenvalues hn ⟨0, hq⟩ := by
  let W := LinearMap.ker Λ.toLinearMap
  let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  let TW : W →L[ℝ] H := T.comp W.subtypeL
  let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
  let hB : (TW.adjoint ∘L TW).toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self TW)
  let E_eq := chebRadSqrtEquiv T Λ hker
  let R := chebRadOp T Λ Γ hker
  let hR := chebRadOp_isSymmetric T Λ Γ hker
  have hnorm_B : ∀ u : W, ‖T (E_eq.symm u : F)‖ = ‖u‖ := fun u ↦ by
    have hsq : ‖T (E_eq.symm u : F)‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 : ⟪(TW.adjoint ∘L TW).toLinearMap (E_eq.symm u), E_eq.symm u⟫_ℝ =
          ‖T (E_eq.symm u : F)‖ ^ 2 := by
        change ⟪TW.adjoint (TW (E_eq.symm u)), E_eq.symm u⟫_ℝ = _
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; rfl
      have h2 := hB.norm_sqrt_apply_sq (E_eq.symm u)
      have h3 : hB.sqrt (E_eq.symm u) = u := E_eq.apply_symm_apply u
      rw [h3, RCLike.re_to_real, h1] at h2; exact h2.symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hray_R : ∀ u : W, ⟪R u, u⟫_ℝ = ‖Γ (E_eq.symm u : F)‖ ^ 2 := fun u ↦ by
    have hBinv : ∀ x y : W, ⟪E_eq.symm x, y⟫_ℝ = ⟪x, E_eq.symm y⟫_ℝ :=
      LinearMap.IsSymmetric.toLinearMap_symm (T := E_eq) hB.sqrt_isSymmetric
    change ⟪E_eq.symm ((ΓW.adjoint ∘L ΓW).toLinearMap (E_eq.symm u)), u⟫_ℝ = _
    rw [hBinv]
    change ⟪ΓW.adjoint (ΓW (E_eq.symm u)), E_eq.symm u⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; rfl
  have hset_eq : {r : ℝ | ∃ h ∈ W, ‖T h‖ = 1 ∧ r = ‖Γ h‖ ^ 2} =
      {r : ℝ | ∃ u : W, ‖u‖ = 1 ∧ r = ⟪R u, u⟫_ℝ} := by
    ext r; constructor
    · rintro ⟨h, hhW, hTh, rfl⟩
      have hsym : E_eq.symm (E_eq ⟨h, hhW⟩) = ⟨h, hhW⟩ := E_eq.symm_apply_apply ⟨h, hhW⟩
      exact ⟨E_eq ⟨h, hhW⟩, by rw [← hnorm_B, hsym]; exact hTh, by rw [hray_R, hsym]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(E_eq.symm u : F), (E_eq.symm u).2, (hnorm_B u).trans hu, hray_R u⟩
  rw [hset_eq]
  let b := hR.eigenvectorBasis hn
  have hmax_mem : hR.eigenvalues hn ⟨0, hq⟩ ∈ {r : ℝ | ∃ u : W, ‖u‖ = 1 ∧ r = ⟪R u, u⟫_ℝ} := by
    refine ⟨b ⟨0, hq⟩, b.orthonormal.1 ⟨0, hq⟩, ?_⟩
    rw [hR.apply_eigenvectorBasis hn ⟨0, hq⟩, inner_smul_left, RCLike.ofReal_real_eq_id, id,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, b.orthonormal.1 ⟨0, hq⟩,
      one_pow, mul_one]
  refine le_antisymm (csSup_le ⟨_, hmax_mem⟩ ?_) (le_csSup ⟨hR.eigenvalues hn ⟨0, hq⟩, ?_⟩ hmax_mem)
  all_goals rintro r ⟨u, hu, rfl⟩; exact chebRadOp_rayleigh_le hq T Λ Γ hker hn u hu

/-- **Chebyshev radius largest eigenvalue formula (`\label{CheRadEigMax}`, L1145–1151)**:
for a minimal-norm interpolant `f_y` with `‖T f_y‖ ≤ 1` and nontrivial `ker Λ`,
`(exactLWCE T Λ Γ y (Γ f_y)) ^ 2 = eig_max (chebRadOp T Λ Γ hker) * (1 - ‖T f_y‖ ^ 2)`. -/
theorem exactLWCE_sq_chebCenter_eq_maxEigenvalue {q : ℕ} (hq : 0 < q)
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hn : Module.finrank ℝ (LinearMap.ker Λ.toLinearMap) = q)
    {y : Y} {f_y : F} (hfy : IsMinNormInterp T Λ y f_y) (hnorm : ‖T f_y‖ ≤ 1) :
    (exactLWCE T Λ Γ y (Γ f_y)) ^ 2 =
      (chebRadOp_isSymmetric T Λ Γ hker).eigenvalues hn ⟨0, hq⟩ * (1 - ‖T f_y‖ ^ 2) := by
  rw [exactLWCE_sq_chebCenter_eq_sSup_ker T Λ Γ hker hfy hnorm,
    chebRadOp_rayleigh_eq_sSup hq T Λ Γ hker hn, mul_comm]

/-- Equivalence between the top eigenvalue of `chebRadOp` and `Matrix.IsHermitian.maxEigenvalue`
of its matrix representation in any orthonormal basis of `ker Λ`. -/
theorem chebRadOp_eigenvalue_zero_eq_matrix_maxEigenvalue {q : ℕ} (hq : 0 < q)
    (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hn : Module.finrank ℝ (LinearMap.ker Λ.toLinearMap) = q)
    (b : OrthonormalBasis (Fin q) ℝ (LinearMap.ker Λ.toLinearMap)) :
    let M : Matrix (Fin q) (Fin q) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis (chebRadOp T Λ Γ hker)
    ∃ hM : M.IsHermitian,
      let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      (chebRadOp_isSymmetric T Λ Γ hker).eigenvalues hn ⟨0, hq⟩ = hM.maxEigenvalue := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let R := chebRadOp T Λ Γ hker
  let hR := chebRadOp_isSymmetric T Λ Γ hker
  let M : Matrix (Fin q) (Fin q) ℝ := LinearMap.toMatrix b.toBasis b.toBasis R
  have hM_entry : ∀ i j : Fin q, M i j = ⟪b i, R (b j)⟫_ℝ := fun i j ↦ by
    simp only [M, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.repr_apply_apply]
  have hM : M.IsHermitian := by
    ext i j
    have hsym : ⟪R (b i), b j⟫_ℝ = ⟪b i, R (b j)⟫_ℝ := hR (b i) (b j)
    rw [conjTranspose_apply, star_trivial, hM_entry j i, hM_entry i j, ← hsym, real_inner_comm]
  refine ⟨hM, ?_⟩
  have hM_lin : ∀ u : LinearMap.ker Λ.toLinearMap,
      M.toEuclideanLin (b.repr u) = b.repr (R u) := fun u ↦ by
    ext i
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct, b.repr_apply_apply]
    simp_rw [hM_entry, b.repr_apply_apply]
    calc ∑ j, ⟪b i, R (b j)⟫_ℝ * ⟪b j, u⟫_ℝ
      _ = ∑ j, ⟪b i, ⟪b j, u⟫_ℝ • R (b j)⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_smul_right, mul_comm]
      _ = ⟪b i, R (∑ j, ⟪b j, u⟫_ℝ • b j)⟫_ℝ := by
          rw [← inner_sum, map_sum]; simp_rw [map_smul]
      _ = ⟪b i, R u⟫_ℝ := by rw [b.sum_repr']
  have hM_ray : ∀ u : LinearMap.ker Λ.toLinearMap,
      ⟪R u, u⟫_ℝ = ⟪b.repr u, M.toEuclideanLin (b.repr u)⟫_ℝ := fun u ↦ by
    rw [hM_lin, b.repr.inner_map_map, real_inner_comm]
  have hle : hR.eigenvalues hn ⟨0, hq⟩ ≤ hM.maxEigenvalue := by
    let u₀ := hR.eigenvectorBasis hn ⟨0, hq⟩
    have hu₀ : ‖u₀‖ = 1 := (hR.eigenvectorBasis hn).orthonormal.1 ⟨0, hq⟩
    have hev : R u₀ = (hR.eigenvalues hn ⟨0, hq⟩) • u₀ := by
      simp [u₀, R]
    have heig : ⟪R u₀, u₀⟫_ℝ = hR.eigenvalues hn ⟨0, hq⟩ := by
      rw [hev, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hu₀,
        one_pow, mul_one]
    rw [← heig, hM_ray u₀]
    have hbu : ‖b.repr u₀‖ = 1 := (b.repr.norm_map u₀).trans hu₀
    simpa only [RCLike.re_to_real, hbu, one_pow, mul_one] using
      hM.re_inner_le_maxEigenvalue_mul_norm_sq (b.repr u₀)
  have hge : hM.maxEigenvalue ≤ hR.eigenvalues hn ⟨0, hq⟩ := by
    obtain ⟨i₀, hi₀⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    let x₀ : EuclideanSpace ℝ (Fin q) := hM.eigenvectorBasis i₀
    let u₁ : LinearMap.ker Λ.toLinearMap := b.repr.symm x₀
    have hu₁ : ‖u₁‖ = 1 :=
      (b.repr.symm.norm_map x₀).trans (hM.eigenvectorBasis.orthonormal.1 i₀)
    have hray₁ : ⟪R u₁, u₁⟫_ℝ = hM.maxEigenvalue := by
      rw [hM_ray u₁]
      have hbx : b.repr u₁ = x₀ := b.repr.apply_symm_apply x₀
      have hlin : M.toEuclideanLin x₀ = (hM.eigenvalues i₀) • x₀ := by
        ext j; simpa [x₀, Matrix.toLpLin_apply] using congrFun (hM.mulVec_eigenvectorBasis i₀) j
      rw [hbx, hlin, inner_smul_right, real_inner_self_eq_norm_sq,
        hM.eigenvectorBasis.orthonormal.1 i₀, one_pow, mul_one, hi₀]
    exact hray₁ ▸ chebRadOp_rayleigh_le hq T Λ Γ hker hn u₁ hu₁
  exact le_antisymm hle hge

end ChebRadOperator

end ChebyshevRadiusEigenvalue

/-! ### Section 3: Gramian / Cross-Gramian Formula (`\label{FlaGram}`) and Representer Program -/

section GramianAndRepresenter

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Continuous observation map `f ↦ (⟪u i, f⟫_ℝ)_{i ∈ ι}` associated with Riesz representers
`u : ι → F`. -/
def rieszObsMap {ι : Type*} [Fintype ι] (u : ι → F) : F →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 fun i ↦ ⟪u i, f⟫_ℝ
      map_add' := fun f g ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c f ↦ by ext i; simp [inner_smul_right] }
    (Real.sqrt (∑ i : ι, ‖u i‖ ^ 2))
    fun f ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ i : ι, ⟪u i, f⟫_ℝ ^ 2
        _ ≤ ∑ i : ι, (‖u i‖ * ‖f‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              (abs_real_inner_le_norm (u i) f) 2
        _ = (∑ i : ι, ‖u i‖ ^ 2) * ‖f‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
        _ ≤ (Real.sqrt (∑ i : ι, ‖u i‖ ^ 2)) ^ 2 * ‖f‖ ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- Defining equation for `rieszObsMap`. -/
theorem rieszObsMap_def {ι : Type*} [Fintype ι] (u : ι → F) (f : F) :
    rieszObsMap u f = WithLp.toLp 2 fun i ↦ ⟪u i, f⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `rieszObsMap`. -/
@[simp, grind =]
theorem rieszObsMap_apply {ι : Type*} [Fintype ι] (u : ι → F) (f : F) (i : ι) :
    rieszObsMap u f i = ⟪u i, f⟫_ℝ := by rfl

/-- Gramian matrix `G_{i,i'} = ⟪u i, u i'⟫_ℝ` of Riesz representers `u : ι → F`. -/
def obsGramian {ι : Type*} (u : ι → F) : Matrix ι ι ℝ := Matrix.of fun i i' ↦ ⟪u i, u i'⟫_ℝ

/-- Defining equation for `obsGramian`. -/
theorem obsGramian_def {ι : Type*} (u : ι → F) :
    obsGramian u = Matrix.of fun i i' ↦ ⟪u i, u i'⟫_ℝ := by rfl

/-- Entrywise evaluation formula for `obsGramian`. -/
@[simp, grind =]
theorem obsGramian_apply {ι : Type*} (u : ι → F) (i i' : ι) :
    obsGramian u i i' = ⟪u i, u i'⟫_ℝ := by rfl

/-- Cross-Gramian matrix `C_{i,j} = ⟪u i, v j⟫_ℝ` (`\eqref{FlaGram}`, L1164–1173). -/
def obsCrossGramian {ι κ : Type*} (u : ι → F) (v : κ → F) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ⟪u i, v j⟫_ℝ

/-- Defining equation for `obsCrossGramian`. -/
theorem obsCrossGramian_def {ι κ : Type*} (u : ι → F) (v : κ → F) :
    obsCrossGramian u v = Matrix.of fun i j ↦ ⟪u i, v j⟫_ℝ := by rfl

/-- Entrywise evaluation formula for `obsCrossGramian`. -/
@[simp, grind =]
theorem obsCrossGramian_apply {ι κ : Type*} (u : ι → F) (v : κ → F) (i : ι) (j : κ) :
    obsCrossGramian u v i j = ⟪u i, v j⟫_ℝ := by rfl

/-- When `u` is orthonormal, its Gramian `obsGramian u` equals the identity matrix `1`. -/
theorem obsGramian_eq_one_of_orthonormal {ι : Type*} [DecidableEq ι] {u : ι → F}
    (hu : Orthonormal ℝ u) : obsGramian u = 1 := by
  ext i i'
  by_cases h : i = i'
  · subst h; simp [hu.1 i]
  · simp [h, hu.2 h]

/-- Positive definiteness (and invertibility) of `obsGramian u` when `u` is linearly
independent. -/
theorem obsGramian_posDef {ι : Type*} [Finite ι] {u : ι → F} (hu : LinearIndependent ℝ u) :
    (obsGramian u).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsymm : (obsGramian u).IsHermitian := by ext i i'; simp [real_inner_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hquad : x ⬝ᵥ obsGramian u *ᵥ x = ‖∑ i : ι, x i • u i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, mulVec, obsGramian_apply, Finset.mul_sum]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    refine Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
      Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ ?_
    ring
  rw [star_trivial, hquad]
  have hne : ∑ i : ι, x i • u i ≠ 0 := fun h0 ↦
    hx (funext fun i ↦ (linearIndependent_iff'.mp hu) Finset.univ x h0 i (Finset.mem_univ i))
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)

/-- Surjectivity of `rieszObsMap u` when `u` is linearly independent. -/
theorem rieszObsMap_surjective_of_linearIndependent {ι : Type*} [Fintype ι]
    {u : ι → F} (hu : LinearIndependent ℝ u) : Function.Surjective (rieszObsMap u) := by
  classical
  intro y
  let G := obsGramian u
  have hunit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp (obsGramian_posDef hu).isUnit
  let a : ι → ℝ := G⁻¹ *ᵥ y.ofLp
  refine ⟨∑ i : ι, a i • u i, ?_⟩
  ext i
  have hGa : G *ᵥ a = y.ofLp := by
    dsimp [a]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
  rw [rieszObsMap_apply, inner_sum]
  have h1 : ∑ j : ι, ⟪u i, a j • u j⟫_ℝ = (G *ᵥ a) i := by
    simp only [G, inner_smul_right, mulVec, dotProduct, obsGramian_apply, mul_comm]
  rw [h1, hGa]

/-- Positive definiteness of `Cᵀ * G⁻¹ * C` when `u, v` are linearly independent and
`span (range v) ⊓ ker (rieszObsMap u) = ⊥`. -/
theorem obsCrossGramian_quad_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {u : ι → F} (hu : LinearIndependent ℝ u) {v : κ → F} (hv : LinearIndependent ℝ v)
    (hVW : Submodule.span ℝ (Set.range v) ⊓
      LinearMap.ker (rieszObsMap u).toLinearMap = ⊥) :
    ((obsCrossGramian u v)ᵀ * (obsGramian u)⁻¹ * obsCrossGramian u v).PosDef := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let G := obsGramian u
  let C := obsCrossGramian u v
  have hGinv : G⁻¹.PosDef := (obsGramian_posDef hu).inv
  have hGinv_T : G⁻¹ᵀ = G⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hGinv.isHermitian.eq
  have hsymm : (Cᵀ * G⁻¹ * C).IsHermitian := by
    ext i j
    rw [conjTranspose_apply, star_trivial, ← Matrix.transpose_apply (Cᵀ * G⁻¹ * C) i j,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_T,
      Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun z hz ↦ ?_
  have heq : z ⬝ᵥ (Cᵀ * G⁻¹ * C) *ᵥ z = (C *ᵥ z) ⬝ᵥ G⁻¹ *ᵥ (C *ᵥ z) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose,
      ← Matrix.mulVec_mulVec]
  rw [star_trivial, heq]
  have hCz_ne : C *ᵥ z ≠ 0 := by
    intro h0
    let w : F := ∑ j : κ, z j • v j
    have hwΛ : w ∈ LinearMap.ker (rieszObsMap u).toLinearMap := by
      rw [LinearMap.mem_ker]; ext i
      have hi := congrFun h0 i
      simp only [C, Matrix.mulVec, dotProduct, obsCrossGramian_apply] at hi
      rw [ContinuousLinearMap.coe_coe, rieszObsMap_apply, inner_sum, PiLp.zero_apply]
      simp only [inner_smul_right]
      exact (Finset.sum_congr rfl fun j _ ↦ mul_comm (z j) ⟪u i, v j⟫_ℝ).trans hi
    have hw0 : w = 0 := by
      have hmem : w ∈ Submodule.span ℝ (Set.range v) ⊓
          LinearMap.ker (rieszObsMap u).toLinearMap :=
        ⟨Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
          hwΛ⟩
      rwa [hVW, Submodule.mem_bot] at hmem
    exact hz (funext fun j ↦ (linearIndependent_iff'.mp hv) Finset.univ z hw0 j (Finset.mem_univ j))
  simpa only [star_trivial] using hGinv.dotProduct_mulVec_pos hCz_ne

/-- **Explicit Gramian / cross-Gramian formula (`\label{FlaGram}`, L1178–1187)**:
with `G = obsGramian u`, `C = obsCrossGramian u v`, `b = (Cᵀ G⁻¹ C)⁻¹ Cᵀ G⁻¹ y`, and
`a = G⁻¹ (y - C b)`, `f₀ = ∑ a_i u_i + ∑ b_j v_j` is the minimal-norm interpolant minimizing
`‖P_{V⊥} f‖` subject to `rieszObsMap u f = y`. -/
theorem isMinNormInterp_flaGram [CompleteSpace F] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {u : ι → F} (hu : LinearIndependent ℝ u)
    {v : κ → F} (hv : LinearIndependent ℝ v)
    (hVW : Submodule.span ℝ (Set.range v) ⊓
      LinearMap.ker (rieszObsMap u).toLinearMap = ⊥)
    (y : EuclideanSpace ℝ ι) :
    let V : Submodule ℝ F := Submodule.span ℝ (Set.range v)
    let G := obsGramian u
    let C := obsCrossGramian u v
    let b := (Cᵀ * G⁻¹ * C)⁻¹ *ᵥ (Cᵀ *ᵥ (G⁻¹ *ᵥ y.ofLp))
    let a := G⁻¹ *ᵥ (y.ofLp - C *ᵥ b)
    let f₀ : F := ∑ i : ι, a i • u i + ∑ j : κ, b j • v j
    IsMinNormInterp Vᗮ.starProjection (rieszObsMap u) y f₀ := by
  intro V G C b a f₀
  have hG_unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp (obsGramian_posDef hu).isUnit
  have hQ_unit : IsUnit (Cᵀ * G⁻¹ * C).det :=
    (Matrix.isUnit_iff_isUnit_det (Cᵀ * G⁻¹ * C)).mp
      (obsCrossGramian_quad_posDef hu hv hVW).isUnit
  have hCa : Cᵀ *ᵥ a = 0 := by
    dsimp [a, b]
    have hassoc : (Cᵀ * G⁻¹ * C) *ᵥ ((Cᵀ * G⁻¹ * C)⁻¹ *ᵥ (Cᵀ *ᵥ (G⁻¹ *ᵥ y.ofLp))) =
        Cᵀ *ᵥ (G⁻¹ *ᵥ y.ofLp) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_unit, Matrix.one_mulVec]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hassoc,
      Matrix.mulVec_mulVec, sub_self]
  let u₀ : F := ∑ i : ι, a i • u i
  let v₀ : F := ∑ j : κ, b j • v j
  have hv₀_mem : v₀ ∈ V :=
    Submodule.sum_mem V fun j _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩)
  have hu₀_perp : u₀ ∈ Vᗮ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hinner : ⟪v j, u₀⟫_ℝ = (Cᵀ *ᵥ a) j := by
        dsimp [u₀, C]; rw [inner_sum]
        simp only [inner_smul_right, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          obsCrossGramian_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, mul_comm]
      rw [hinner, hCa, Pi.zero_apply]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [isMinNormInterp_iff_ker_inner_zero]
  refine ⟨?_, ?_⟩
  · ext i
    rw [rieszObsMap_apply, inner_add_right, inner_sum, inner_sum]
    have h1 : (∑ i' : ι, ⟪u i, a i' • u i'⟫_ℝ) = (G *ᵥ a) i := by
      simp only [G, inner_smul_right, mulVec, dotProduct, obsGramian_apply, mul_comm]
    have h2 : (∑ j : κ, ⟪u i, b j • v j⟫_ℝ) = (C *ᵥ b) i := by
      simp only [C, inner_smul_right, mulVec, dotProduct, obsCrossGramian_apply, mul_comm]
    have hGa : G *ᵥ a = y.ofLp - C *ᵥ b := by
      dsimp [a]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
    rw [h1, h2, hGa]; simp
  · intro h hh
    have hPf₀ : Vᗮ.starProjection f₀ = u₀ := by
      change Vᗮ.starProjection (u₀ + v₀) = u₀
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hu₀_perp,
        Submodule.starProjection_orthogonal_apply_eq_zero hv₀_mem, add_zero]
    rw [hPf₀, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hu₀_perp]
    dsimp [u₀]; rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ⟪u i, h⟫_ℝ = 0 := by
      simpa [rieszObsMap_apply] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i)
        (LinearMap.mem_ker.mp hh)
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hi, mul_zero]

/-- Simplified `\eqref{FlaGram}` when `u` is orthonormal (`G = 1`): `b = (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y)`
and `a = y - C *ᵥ b` (L1189–1191). -/
theorem isMinNormInterp_flaGram_of_orthonormal [CompleteSpace F] {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {u : ι → F} (hu : Orthonormal ℝ u)
    {v : κ → F} (hv : LinearIndependent ℝ v)
    (hVW : Submodule.span ℝ (Set.range v) ⊓
      LinearMap.ker (rieszObsMap u).toLinearMap = ⊥)
    (y : EuclideanSpace ℝ ι) :
    let V : Submodule ℝ F := Submodule.span ℝ (Set.range v)
    let C := obsCrossGramian u v
    let b := (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)
    let a := y.ofLp - C *ᵥ b
    let f₀ : F := ∑ i : ι, a i • u i + ∑ j : κ, b j • v j
    IsMinNormInterp Vᗮ.starProjection (rieszObsMap u) y f₀ := by
  classical
  simpa [obsGramian_eq_one_of_orthonormal hu] using
    isMinNormInterp_flaGram hu.linearIndependent hv hVW y

/-- **Representer program equivalence (L1276–1282)**: for orthonormal `u`, minimizing
`‖∑ a_i P_{V⊥} u_i‖` subject to `a_i + ∑_j b_j ⟪u_i, v_j⟫ = y_i` equals
`min {‖P_{V⊥} f‖ | Λ f = y}` and is attained by the `\eqref{FlaGram}` formula `(a₀, b₀)`. -/
theorem representerProgram_isLeast_and_eq_sInf [CompleteSpace F] {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {u : ι → F} (hu : Orthonormal ℝ u)
    {v : κ → F} (hv : LinearIndependent ℝ v)
    (hVW : Submodule.span ℝ (Set.range v) ⊓
      LinearMap.ker (rieszObsMap u).toLinearMap = ⊥)
    (y : EuclideanSpace ℝ ι) :
    let V : Submodule ℝ F := Submodule.span ℝ (Set.range v)
    let C := obsCrossGramian u v
    let b₀ := (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)
    let a₀ := y.ofLp - C *ᵥ b₀
    let val₀ := ‖∑ i : ι, a₀ i • Vᗮ.starProjection (u i)‖
    IsLeast
        {r : ℝ | ∃ (a : ι → ℝ) (b : κ → ℝ),
          (∀ i : ι, a i + ∑ j : κ, b j * ⟪u i, v j⟫_ℝ = y i) ∧
          r = ‖∑ i : ι, a i • Vᗮ.starProjection (u i)‖}
        val₀ ∧
      IsLeast {r : ℝ | ∃ f : F, rieszObsMap u f = y ∧ r = ‖Vᗮ.starProjection f‖} val₀ ∧
      sInf {r : ℝ | ∃ (a : ι → ℝ) (b : κ → ℝ),
          (∀ i : ι, a i + ∑ j : κ, b j * ⟪u i, v j⟫_ℝ = y i) ∧
          r = ‖∑ i : ι, a i • Vᗮ.starProjection (u i)‖} =
        sInf {r : ℝ | ∃ f : F, rieszObsMap u f = y ∧ r = ‖Vᗮ.starProjection f‖} := by
  classical
  intro V C b₀ a₀ val₀
  let f₀ : F := ∑ i : ι, a₀ i • u i + ∑ j : κ, b₀ j • v j
  have hmin : IsMinNormInterp Vᗮ.starProjection (rieszObsMap u) y f₀ :=
    isMinNormInterp_flaGram_of_orthonormal hu hv hVW y
  have hP_eq : ∀ (a : ι → ℝ) (b : κ → ℝ),
      Vᗮ.starProjection (∑ i : ι, a i • u i + ∑ j : κ, b j • v j) =
        ∑ i : ι, a i • Vᗮ.starProjection (u i) := fun a b ↦ by
    have hvmem : ∑ j : κ, b j • v j ∈ V :=
      Submodule.sum_mem V fun j _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hvmem, add_zero, map_sum]
    simp_rw [map_smul]
  have hval₀_eq : val₀ = ‖Vᗮ.starProjection f₀‖ := by rw [hP_eq a₀ b₀]
  have hconstr₀ : ∀ i : ι, a₀ i + ∑ j : κ, b₀ j * ⟪u i, v j⟫_ℝ = y i := fun i ↦ by
    dsimp [a₀, C]
    simp only [mulVec, dotProduct, obsCrossGramian_apply]
    change y.ofLp i - ∑ j, ⟪u i, v j⟫_ℝ * b₀ j + ∑ j, b₀ j * ⟪u i, v j⟫_ℝ = y i
    rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (⟪u i, v j⟫_ℝ) (b₀ j)]
    ring
  have hconstr_Λ : ∀ (a : ι → ℝ) (b : κ → ℝ),
      (∀ i : ι, a i + ∑ j : κ, b j * ⟪u i, v j⟫_ℝ = y i) →
      rieszObsMap u (∑ i : ι, a i • u i + ∑ j : κ, b j • v j) = y := fun a b hcon ↦ by
    ext i
    rw [rieszObsMap_apply, inner_add_right, inner_sum, inner_sum]
    have h1 : (∑ i' : ι, ⟪u i, a i' • u i'⟫_ℝ) = a i := by
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by rw [hu.2 hi'.symm, mul_zero]) (by simp)]
      simp [hu.1 i]
    have h2 : (∑ j : κ, ⟪u i, b j • v j⟫_ℝ) = ∑ j : κ, b j * ⟪u i, v j⟫_ℝ := by
      simp only [inner_smul_right]
    rw [h1, h2]; exact hcon i
  have hleast1 : IsLeast
      {r : ℝ | ∃ (a : ι → ℝ) (b : κ → ℝ),
        (∀ i : ι, a i + ∑ j : κ, b j * ⟪u i, v j⟫_ℝ = y i) ∧
        r = ‖∑ i : ι, a i • Vᗮ.starProjection (u i)‖} val₀ :=
    ⟨⟨a₀, b₀, hconstr₀, rfl⟩, fun _ ⟨a, b, hcon, hr⟩ ↦
      hr ▸ hval₀_eq.symm ▸ hP_eq a b ▸ hmin.norm_le (hconstr_Λ a b hcon)⟩
  have hleast2 : IsLeast
      {r : ℝ | ∃ f : F, rieszObsMap u f = y ∧ r = ‖Vᗮ.starProjection f‖} val₀ :=
    ⟨⟨f₀, hmin.apply_eq, hval₀_eq⟩, fun _ ⟨_, hf, hr⟩ ↦ hr ▸ hval₀_eq.symm ▸ hmin.norm_le hf⟩
  exact ⟨hleast1, hleast2, hleast1.csInf_eq.trans hleast2.csInf_eq.symm⟩

end GramianAndRepresenter

/-! ### Section 4: Section 3.2 Tensor ANOVA Fourier / Hartley Orthonormal Bases -/

section TensorAnovaBases

variable {d : ℕ}

/-- Complex orthonormal Fourier basis vector $\mathcal{F}^{-1}(E_{\mathbf{k}})$ in
`TensorSpace ℂ n` (Section 3.2, L1232–1233). -/
def complexFourierBasisVec (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    TensorSpace ℂ n :=
  (tensorDFT n).symm (EuclideanSpace.single k (1 : ℂ))

/-- Defining equation for `complexFourierBasisVec`. -/
theorem complexFourierBasisVec_def (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    complexFourierBasisVec n k = (tensorDFT n).symm (EuclideanSpace.single k (1 : ℂ)) := by rfl

/-- Explicit entrywise formula for `complexFourierBasisVec`. -/
theorem complexFourierBasisVec_eq_smul_tensorFourierVec (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (k : TensorIdx n) :
    complexFourierBasisVec n k =
      (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ)⁻¹ • tensorFourierVec n k :=
  tensorDFT_symm_single n k

/-- Orthonormality of `(complexFourierBasisVec n k)_{k}` in `TensorSpace ℂ n` (L1232–1233). -/
theorem orthonormal_complexFourierBasisVec (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    Orthonormal ℂ (complexFourierBasisVec n) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [complexFourierBasisVec_def, complexFourierBasisVec_def, (tensorDFT n).symm.inner_map_map,
    EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

private lemma tensorAddChar_neg_apply_eq_star (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (k i : TensorIdx n) :
    tensorAddChar n (-k) i = star (tensorAddChar n k i) := by
  have hnorm : ‖tensorAddChar n k i‖ = 1 := by
    have hpow : (tensorAddChar n k i) ^ Fintype.card (TensorIdx n) = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
      (by rw [← norm_pow, hpow, norm_one])
  rw [tensorAddChar_neg, AddChar.neg_apply, AddChar.map_neg_eq_inv]
  have hmul : tensorAddChar n k i * star (tensorAddChar n k i) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Conjugation symmetry `v_{-k}(i) = star (v_k(i))` of `complexFourierBasisVec`. -/
theorem complexFourierBasisVec_neg_apply (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (k i : TensorIdx n) :
    complexFourierBasisVec n (-k) i = star (complexFourierBasisVec n k i) := by
  rw [complexFourierBasisVec_eq_smul_tensorFourierVec,
    complexFourierBasisVec_eq_smul_tensorFourierVec, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, tensorFourierVec_apply, tensorFourierVec_apply,
    tensorAddChar_neg_apply_eq_star, star_mul']
  congr 1; simp

/-- DFT-support characterization of the complex ANOVA space `tensorAnovaSpace ℂ n s`. -/
theorem mem_tensorAnovaSpace_complex_iff_dft_support (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) (X : TensorSpace ℂ n) :
    X ∈ tensorAnovaSpace ℂ n s ↔ ∀ k ∉ anovaObsIdx n s, tensorDFT n X k = 0 := by
  have hproj_iff : X ∈ tensorAnovaSpace ℂ n s ↔ tensorAnovaTruncProj ℂ n s X = X := by
    rw [tensorAnovaTruncProj_eq_starProjection]
    exact (Submodule.starProjection_eq_self_iff (K := tensorAnovaSpace ℂ n s)).symm
  rw [hproj_iff, tensorAnovaTruncProj_eq_dft_mask, (tensorDFT n).symm_apply_eq]
  constructor
  · intro heq k hk
    have h1 := congrArg (fun Y : TensorSpace ℂ n ↦ Y k) heq
    rw [tensorHadamard_apply, tensorAnovaTruncMask_apply,
      ite_eq_right_iff.mpr (by simpa [mem_anovaObsIdx_iff] using hk), zero_mul] at h1
    exact h1.symm
  · intro hsupp; ext k
    rw [tensorHadamard_apply, tensorAnovaTruncMask_apply]
    by_cases hk : k ∈ anovaObsIdx n s
    · rw [mem_anovaObsIdx_iff] at hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), one_mul]
    · rw [hsupp k hk, mul_zero]

/-- **Complex ANOVA span (Section 3.2, L1230–1233)**:
`tensorAnovaSpace ℂ n s = span ℂ { (tensorDFT n).symm (single k 1) | k ∈ anovaObsIdx n s }`. -/
theorem tensorAnovaSpace_complex_eq_span (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) :
    tensorAnovaSpace ℂ n s =
      Submodule.span ℂ (complexFourierBasisVec n '' (anovaObsIdx n s : Set (TensorIdx n))) := by
  apply le_antisymm
  · intro X hX
    have hsupp := (mem_tensorAnovaSpace_complex_iff_dft_support n s X).mp hX
    have hsum : X = ∑ k : TensorIdx n, tensorDFT n X k • complexFourierBasisVec n k := by
      conv_lhs => rw [← (tensorDFT n).symm_apply_apply X, tensorDFT_symm_eq_sum_tensorFourierVec]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [complexFourierBasisVec_eq_smul_tensorFourierVec, smul_smul, smul_smul, mul_comm]
    rw [hsum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : k ∈ anovaObsIdx n s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [hsupp k hk, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    change complexFourierBasisVec n k ∈ tensorAnovaSpace ℂ n s
    rw [mem_tensorAnovaSpace_complex_iff_dft_support]
    intro k' hk'
    by_cases h : k' = k
    · exact absurd (h ▸ hk) hk'
    · simp [complexFourierBasisVec_def, h]

/-- Real discrete Hartley basis vector `H_k = Re(v_k) + Im(v_k)` in `TensorSpace ℝ n`,
forming a real orthonormal basis of `tensorAnovaSpace ℝ n s` indexed by `anovaObsIdx n s`. -/
def realHartleyVec (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    TensorSpace ℝ n :=
  WithLp.toLp 2 fun i ↦
    (complexFourierBasisVec n k i).re + (complexFourierBasisVec n k i).im

/-- Defining equation for `realHartleyVec`. -/
theorem realHartleyVec_def (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    realHartleyVec n k = WithLp.toLp 2 fun i ↦
      (complexFourierBasisVec n k i).re + (complexFourierBasisVec n k i).im := by rfl

/-- Pointwise evaluation formula for `realHartleyVec`. -/
@[simp, grind =]
theorem realHartleyVec_apply (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k i : TensorIdx n) :
    realHartleyVec n k i =
      (complexFourierBasisVec n k i).re + (complexFourierBasisVec n k i).im := by rfl

/-- Complexification identity for the discrete Hartley vector:
`ofRealTensor n (realHartleyVec n k) = ((1 - I) / 2) • v_k + ((1 + I) / 2) • v_{-k}`. -/
theorem ofRealTensor_realHartleyVec (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    ofRealTensor n (realHartleyVec n k) =
      ((1 - Complex.I) / 2) • complexFourierBasisVec n k +
        ((1 + Complex.I) / 2) • complexFourierBasisVec n (-k) := by
  ext i
  rw [ofRealTensor_apply, realHartleyVec_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, complexFourierBasisVec_neg_apply]
  apply Complex.ext <;> simp [Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im] <;> ring

/-- **Real orthonormality of the discrete Hartley system** `(realHartleyVec n k)_{k}` in
`TensorSpace ℝ n`. -/
theorem orthonormal_realHartleyVec (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    Orthonormal ℝ (realHartleyVec n) := by
  have hinner_eq : ∀ k l : TensorIdx n,
      (⟪realHartleyVec n k, realHartleyVec n l⟫_ℝ : ℂ) =
        ⟪ofRealTensor n (realHartleyVec n k), ofRealTensor n (realHartleyVec n l)⟫_ℂ := fun k l ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hcomplex : ∀ k l : TensorIdx n,
      ⟪ofRealTensor n (realHartleyVec n k), ofRealTensor n (realHartleyVec n l)⟫_ℂ =
        if k = l then 1 else 0 := fun k l ↦ by
    let α : ℂ := (1 - Complex.I) / 2
    let β : ℂ := (1 + Complex.I) / 2
    have hpair : ∀ a b : TensorIdx n,
        ⟪complexFourierBasisVec n a, complexFourierBasisVec n b⟫_ℂ = if a = b then 1 else 0 :=
      (orthonormal_iff_ite.mp (orthonormal_complexFourierBasisVec n))
    rw [ofRealTensor_realHartleyVec, ofRealTensor_realHartleyVec]
    change ⟪α • complexFourierBasisVec n k + β • complexFourierBasisVec n (-k),
        α • complexFourierBasisVec n l + β • complexFourierBasisVec n (-l)⟫_ℂ = _
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, hpair, neg_eq_iff_eq_neg, neg_neg]
    split_ifs <;> apply Complex.ext <;> simp [α, β] <;> ring
  rw [orthonormal_iff_ite]
  intro k l
  exact Complex.ofReal_injective (by rw [hinner_eq k l, hcomplex k l]; split_ifs <;> simp)

/-- Membership in `tensorAnovaSpace ℝ n s` is equivalent to membership of `ofRealTensor n X` in
`tensorAnovaSpace ℂ n s`. -/
theorem mem_tensorAnovaSpace_real_iff_ofRealTensor (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) (X : TensorSpace ℝ n) :
    X ∈ tensorAnovaSpace ℝ n s ↔ ofRealTensor n X ∈ tensorAnovaSpace ℂ n s := by
  rw [tensorAnovaSpace_def, anovaSpace_def, LinearMap.mem_range,
    tensorAnovaSpace_def, anovaSpace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨ofRealTensor n Y, ?_⟩
    rw [← tensorAnovaTruncProj_def, ← tensorAnovaTruncProj_def]
    exact tensorAnovaTruncProj_ofRealTensor n s Y
  · intro hmem
    have hfixC : tensorAnovaTruncProj ℂ n s (ofRealTensor n X) = ofRealTensor n X := by
      rw [tensorAnovaTruncProj_eq_starProjection]
      refine Submodule.starProjection_eq_self_iff.mpr ?_
      rw [tensorAnovaSpace_def, anovaSpace_def]; exact hmem
    refine ⟨X, ?_⟩
    rw [ContinuousLinearMap.coe_coe, ← tensorAnovaTruncProj_def]
    apply ofRealTensor_injective n
    rw [← tensorAnovaTruncProj_ofRealTensor n s X]
    exact hfixC

/-- The real ANOVA space `ofRealTensor n '' tensorAnovaSpace ℝ n s` equals the real-entry
(self-conjugate) elements in the complex span of `(tensorDFT n).symm (single k 1)`. -/
theorem ofRealTensor_image_tensorAnovaSpace_eq (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) :
    ofRealTensor n '' (tensorAnovaSpace ℝ n s : Set (TensorSpace ℝ n)) =
      {Z ∈ (Submodule.span ℂ
          (complexFourierBasisVec n '' (anovaObsIdx n s : Set (TensorIdx n))) :
        Set (TensorSpace ℂ n)) | ∀ i, (Z i).im = 0} := by
  ext Z
  rw [Set.mem_image, Set.mem_ofPred_eq, ← tensorAnovaSpace_complex_eq_span]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨(mem_tensorAnovaSpace_real_iff_ofRealTensor n s X).mp hX,
      fun i ↦ by simp [ofRealTensor_apply]⟩
  · rintro ⟨hZC, him⟩
    let X : TensorSpace ℝ n := WithLp.toLp 2 fun i ↦ (Z i).re
    have hXZ : ofRealTensor n X = Z := by
      ext i; rw [ofRealTensor_apply, PiLp.toLp_apply]; exact Complex.ext rfl (him i).symm
    exact ⟨X, (mem_tensorAnovaSpace_real_iff_ofRealTensor n s X).mpr (hXZ ▸ hZC), hXZ⟩

/-- **Real orthonormal basis of `V_s` (Section 3.2)**:
`tensorAnovaSpace ℝ n s` equals the real span of the orthonormal discrete Hartley system
`(realHartleyVec n k)_{k ∈ anovaObsIdx n s}`. -/
theorem tensorAnovaSpace_real_eq_span_hartley (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) :
    tensorAnovaSpace ℝ n s =
      Submodule.span ℝ (realHartleyVec n '' (anovaObsIdx n s : Set (TensorIdx n))) := by
  have hle : Submodule.span ℝ (realHartleyVec n '' (anovaObsIdx n s : Set (TensorIdx n))) ≤
      tensorAnovaSpace ℝ n s := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    change realHartleyVec n k ∈ tensorAnovaSpace ℝ n s
    rw [mem_tensorAnovaSpace_real_iff_ofRealTensor, tensorAnovaSpace_complex_eq_span,
      ofRealTensor_realHartleyVec]
    have hneg : -k ∈ anovaObsIdx n s := by
      rw [Finset.mem_coe, mem_anovaObsIdx_iff] at hk
      rw [mem_anovaObsIdx_iff]; simpa using hk
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨-k, hneg, rfl⟩))
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hind : LinearIndependent ℝ (fun k : anovaObsIdx n s ↦ realHartleyVec n k.1) :=
    ((orthonormal_realHartleyVec n).comp Subtype.val Subtype.val_injective).linearIndependent
  have hrange : (Set.range fun k : anovaObsIdx n s ↦ realHartleyVec n k.1) =
      realHartleyVec n '' (anovaObsIdx n s : Set (TensorIdx n)) := by ext x; simp
  rw [← hrange, finrank_span_eq_card hind, Fintype.card_coe,
    card_anovaObsIdx_eq_finrank_tensorAnovaSpace ℝ n s]

/-- **Real and imaginary Fourier parts span `V_s` (Section 3.2)**:
`tensorAnovaSpace ℝ n s` equals the real span of the real and imaginary parts of
`(tensorDFT n).symm (single k 1)` for `k ∈ anovaObsIdx n s`. -/
theorem tensorAnovaSpace_real_eq_span_re_im (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) :
    let reVec : TensorIdx n → TensorSpace ℝ n := fun k ↦
      WithLp.toLp 2 fun i ↦ (complexFourierBasisVec n k i).re
    let imVec : TensorIdx n → TensorSpace ℝ n := fun k ↦
      WithLp.toLp 2 fun i ↦ (complexFourierBasisVec n k i).im
    tensorAnovaSpace ℝ n s =
      Submodule.span ℝ
        (reVec '' (anovaObsIdx n s : Set (TensorIdx n)) ∪
          imVec '' (anovaObsIdx n s : Set (TensorIdx n))) := by
  intro reVec imVec
  apply le_antisymm
  · rw [tensorAnovaSpace_real_eq_span_hartley]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [show realHartleyVec n k = reVec k + imVec k by ext i; rfl]
    exact Submodule.add_mem _
      (Submodule.subset_span (Or.inl ⟨k, hk, rfl⟩))
      (Submodule.subset_span (Or.inr ⟨k, hk, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;>
      rw [tensorAnovaSpace_real_eq_span_hartley] <;>
      have hneg : -k ∈ anovaObsIdx n s := by
        rw [Finset.mem_coe, mem_anovaObsIdx_iff] at hk
        rw [mem_anovaObsIdx_iff]; simpa using hk
    · have hre : reVec k = (1 / 2 : ℝ) • (realHartleyVec n k + realHartleyVec n (-k)) := by
        ext i
        simp only [reVec, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, realHartleyVec_apply,
          complexFourierBasisVec_neg_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hre]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨-k, hneg, rfl⟩))
    · have him : imVec k = (1 / 2 : ℝ) • (realHartleyVec n k - realHartleyVec n (-k)) := by
        ext i
        simp only [imVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, realHartleyVec_apply,
          complexFourierBasisVec_neg_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [him]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨-k, hneg, rfl⟩))

/-- Orthonormal Riesz representers `(E_i)_{i ∈ O}` of coordinate sampling in `TensorSpace ℝ n`
(Section 3.2, L1227–1229). -/
def realTensorObsVec (n : Fin d → ℕ) (O : Finset (TensorIdx n)) :
    O → TensorSpace ℝ n :=
  fun i ↦ EuclideanSpace.single i.1 1

/-- Defining equation for `realTensorObsVec`. -/
theorem realTensorObsVec_def (n : Fin d → ℕ) (O : Finset (TensorIdx n))
    (i : O) : realTensorObsVec n O i = EuclideanSpace.single i.1 1 := by rfl

/-- Orthonormality of `(E_i)_{i ∈ O}` in `TensorSpace ℝ n` (`G = I_m`, L1227–1229). -/
theorem orthonormal_realTensorObsVec (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (O : Finset (TensorIdx n)) : Orthonormal ℝ (realTensorObsVec n O) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [realTensorObsVec_def, realTensorObsVec_def, EuclideanSpace.inner_single_left,
    PiLp.single_apply, starRingEnd_apply, star_trivial, one_mul]
  by_cases h : i = j <;> simp [h, Subtype.val_injective.eq_iff]

/-- Identification of `rieszObsMap (realTensorObsVec n O)` with `tensorObsMap ℝ n O`. -/
theorem rieszObsMap_realTensorObsVec (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (O : Finset (TensorIdx n)) :
    rieszObsMap (realTensorObsVec n O) = tensorObsMap ℝ n O := by
  ext X i
  rw [rieszObsMap_apply, realTensorObsVec_def, EuclideanSpace.inner_single_left,
    tensorObsMap_apply, starRingEnd_apply, star_trivial, one_mul]

/-- **Tensor completion `\eqref{FlaGram}` specialization (Section 3.2, L1225–1253)**:
when `anovaObsIdx n s ⊆ O`, using the canonical coordinate basis `u_i = E_i` (`G = I_m`) and the
real Hartley orthonormal basis `v_k = realHartleyVec n k` of `V_s`, `Cᵀ * C` is positive definite
and `f₀ = ∑ a_i E_i + ∑ b_k v_k` is the minimal-norm ANOVA interpolant at `y`. -/
theorem isMinNormInterp_tensorAnova_flaGram (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ)
    {O : Finset (TensorIdx n)} (hO : anovaObsIdx n s ⊆ O) (y : EuclideanSpace ℝ O) :
    let u := realTensorObsVec n O
    let v : anovaObsIdx n s → TensorSpace ℝ n := fun k ↦ realHartleyVec n k.1
    let C := obsCrossGramian u v
    let b := (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)
    let a := y.ofLp - C *ᵥ b
    let f₀ : TensorSpace ℝ n := ∑ i : O, a i • u i + ∑ k : anovaObsIdx n s, b k • v k
    obsGramian u = 1 ∧ (Cᵀ * C).PosDef ∧
      IsMinNormInterp (tensorAnovaSpace ℝ n s)ᗮ.starProjection (tensorObsMap ℝ n O) y f₀ := by
  intro u v C b a f₀
  have hu : Orthonormal ℝ u := orthonormal_realTensorObsVec n O
  have hv_orth : Orthonormal ℝ v :=
    (orthonormal_realHartleyVec n).comp Subtype.val Subtype.val_injective
  have hv : LinearIndependent ℝ v := hv_orth.linearIndependent
  have hV_eq : Submodule.span ℝ (Set.range v) = tensorAnovaSpace ℝ n s := by
    have hrange : Set.range v = realHartleyVec n '' (anovaObsIdx n s : Set (TensorIdx n)) := by
      ext x; simp [v]
    rw [hrange, ← tensorAnovaSpace_real_eq_span_hartley]
  have hVW : Submodule.span ℝ (Set.range v) ⊓
      LinearMap.ker (rieszObsMap u).toLinearMap = ⊥ := by
    rw [hV_eq, rieszObsMap_realTensorObsVec]
    exact tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot ℝ n s hO
  have hgram : obsGramian u = 1 := obsGramian_eq_one_of_orthonormal hu
  have hpos : (Cᵀ * C).PosDef := by
    simpa [hgram] using obsCrossGramian_quad_posDef hu.linearIndependent hv hVW
  have hmin := isMinNormInterp_flaGram_of_orthonormal hu hv hVW y
  rw [hV_eq, rieszObsMap_realTensorObsVec] at hmin
  exact ⟨hgram, hpos, hmin⟩

end TensorAnovaBases

end Papers.arxiv_2609_38749

end
