module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, "Approximations of extremal
   eigenspace and orthonormal polar factor", arXiv:2601.04479, https://arxiv.org/abs/2601.04479,
   DOI: https://doi.org/10.1016/j.laa.2026.01.021. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthonormalPolar
public import PaperLib.Analysis.Matrix.StiefelPrincipalAngles
public import PaperLib.Analysis.Matrix.UnitaryStiefel

import PaperLib.Analysis.Matrix.PolarFrobeniusPerturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Orthonormal Polar Factor Trace Maximization and Perturbation Bounds (`arXiv:2601.04479`, §4)

This module formalizes Section 4 (*Orthonormal Polar Factor*) of Ren-Cang Li,
*Approximations of Extremal Eigenspace and Orthonormal Polar Factor* (`arXiv:2601.04479`,
`extreme2arXiv.tex`), quantifying how
closely an approximate maximizer $P \in \mathrm{St}(k, n)$ of $\Re(\mathrm{tr}(P^{\mathrm{H}} B))$
over complex rectangular matrices $B \in \mathbb{C}^{n \times k}$ approximates the orthonormal
polar factor $P_*$ of $B$:

1. **Rectangular von Neumann trace inequality and polar decomposition structure**:
   complex specialization of von Neumann's trace inequality
   $\|\mathrm{tr}(B^{\mathrm{H}} C)\| \le \sum_{i=1}^k \sigma_i(B)\,\sigma_i(C)$, existence of an
   orthonormal polar decomposition $B = P \Lambda$ ($P \in \mathrm{St}(k, n)$, $\Lambda \succeq 0$)
   for $k \le n$, uniqueness of $\Lambda = (B^{\mathrm{H}} B)^{1/2}$, and uniqueness of $P$ iff
   $\mathrm{rank}(B) = k$ with closed form $P = B (B^{\mathrm{H}} B)^{-1/2}$.
2. **Variational nuclear-norm characterization over $\mathrm{St}(k, n)$**:
   upper bound $\Re(\mathrm{tr}(P^{\mathrm{H}} B)) \le \|B\|_{\mathrm{tr}}$, equality iff
   $B = P \Lambda$ for some $\Lambda \succeq 0$, and attainment of the maximum $\|B\|_{\mathrm{tr}}$
   on $\mathrm{St}(k, n)$ at an orthonormal polar factor $P_*$.
3. **Suboptimality residual, subspace-angle, and polar-factor error bounds**:
   for full-column-rank $B \in \mathbb{C}^{n \times k}$ ($\mathrm{rank}(B) = k$, $0 < k$),
   $\eta = \|B\|_{\mathrm{tr}} - \Re(\mathrm{tr}(P^{\mathrm{H}} B))$, and
   $\varepsilon = \sqrt{2 \eta / \sigma_{\min}(B)}$:
   - projection residual and canonical-angle bound
     $\|B - P(P^{\mathrm{H}} B)\|_{\mathrm{F}} / \|B\|_2 \le
       \|\sin \Theta(\mathcal{R}(P), \mathcal{R}(P_*))\|_{\mathrm{F}} \le \varepsilon$,
   - strengthened half-angle bound
     $\|\sin(\tfrac{1}{2}\Theta(\mathcal{R}(P), \mathcal{R}(P_*)))\|_{\mathrm{F}} \le
       \tfrac{1}{2}\varepsilon$ and column-space identity $\mathcal{R}(P_*) = \mathcal{R}(B)$,
   - polar-factor perturbation bound under $P^{\mathrm{H}} B \succ 0$:
     $\|P - P_*\|_{\mathrm{F}} \le
       (1 + 2 \|B\|_2 / (\sigma_{\min}(B) + \sigma_{\min}(P^{\mathrm{H}} B))) \varepsilon$,
   - direct $\varepsilon$-bound $\|P - P_*\|_{\mathrm{F}} \le \varepsilon$ and vanishing
     $\sin \Theta(\mathcal{R}(P), \mathcal{R}(P_*)) = 0$ when $\mathcal{R}(P) = \mathcal{R}(P_*)$.
4. **Right-unitary Gauge Optimization Corollary**:
   improved bounds with $\eta' = \|B\|_{\mathrm{tr}} - \|P^{\mathrm{H}} B\|_{\mathrm{tr}}$ and
   $\varepsilon' = \sqrt{2 \eta' / \sigma_{\min}(B)}$, together with the aligned factor bound on
   $\|P Q - P_*\|_{\mathrm{F}}$ when $\mathrm{rank}(P^{\mathrm{H}} B) = k$ and $Q$ is the
   orthonormal polar factor of $P^{\mathrm{H}} B$.
5. **Joint non-vacuity witnesses in $\mathbb{C}^{3 \times 2}$**:
   genuinely complex full-rank matrices witnessing strict residual positivity and all hypotheses
   simultaneously in both the misaligned positive-definite regime and the equal-range regime.

## Main declarations

- **Von Neumann trace inequality & polar structure**:
  `Papers.arxiv_2601_04479.norm_trace_conjTranspose_mul_le_sum_singularValues_complex`,
  `Papers.arxiv_2601_04479.exists_orthonormalPolarDecomp_and_unique_iff_rank_complex`,
  `Papers.arxiv_2601_04479.isOrthonormalPolarDecomp_of_thinSVD_complex`,
  `Papers.arxiv_2601_04479.exists_thinSVD_and_orthonormalPolarDecomp_complex`.
- **Variational characterization**:
  `Papers.arxiv_2601_04479.re_trace_conjTranspose_mul_le_matrixNuclearNorm_complex`,
  `Papers.arxiv_2601_04479.re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_polar_complex`,
  `Papers.arxiv_2601_04479.isGreatest_re_trace_isUnitaryCols_complex`,
  `Papers.arxiv_2601_04479.sSup_re_trace_isUnitaryCols_complex`.
- **Suboptimality error bounds**:
  `Papers.arxiv_2601_04479.polarFactor_residual_le_sinPrincipalAngleDiag_le_eps`,
  `Papers.arxiv_2601_04479.polarFactor_halfAngle_sin_le_half_eps_and_range_eq`,
  `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_of_posDef`,
  `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_eps`,
  `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_eps_of_range_eq`.
- **Nuclear-gap corollary**:
  `Papers.arxiv_2601_04479.polarFactor_right_isUnitaryCols_invariance`,
  `Papers.arxiv_2601_04479.isGreatest_re_trace_mul_isUnitaryCols_and_polarFactor`,
  `Papers.arxiv_2601_04479.polarFactor_residual_le_sinPrincipalAngleDiag_le_nuclear_eps`,
  `Papers.arxiv_2601_04479.polarFactor_mul_polarFactor_sub_le_of_rank_eq`.
- **Complex $\mathbb{C}^{3 \times 2}$ non-vacuity witnesses**:
  `Papers.arxiv_2601_04479.polarFactor_main_complex_fin_three_witness`,
  `Papers.arxiv_2601_04479.polarFactor_same_range_complex_fin_three_witness`.

## Source correspondence

- `extreme2arXiv.tex`, Section 4:
  - Lemma 4.1:
    `Papers.arxiv_2601_04479.norm_trace_conjTranspose_mul_le_sum_singularValues_complex`.
  - Section 4 polar decomposition prose & thin SVD construction (lines 478–485):
    `Papers.arxiv_2601_04479.exists_orthonormalPolarDecomp_and_unique_iff_rank_complex`,
    `Papers.arxiv_2601_04479.isOrthonormalPolarDecomp_of_thinSVD_complex`,
    `Papers.arxiv_2601_04479.exists_thinSVD_and_orthonormalPolarDecomp_complex`.
  - Lemma 4.2:
    - (a) `Papers.arxiv_2601_04479.re_trace_conjTranspose_mul_le_matrixNuclearNorm_complex`,
    - (b)
      `Papers.arxiv_2601_04479.re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_polar_complex`,
    - (c) `Papers.arxiv_2601_04479.isGreatest_re_trace_isUnitaryCols_complex`,
      `Papers.arxiv_2601_04479.sSup_re_trace_isUnitaryCols_complex`.
  - Theorem 4.1:
    - (a):
      `Papers.arxiv_2601_04479.polarFactor_residual_le_sinPrincipalAngleDiag_le_eps`,
    - Footnote 2 (lines 568–570):
      `Papers.arxiv_2601_04479.polarFactor_halfAngle_sin_le_half_eps_and_range_eq`,
    - (b):
      `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_of_posDef`,
    - (c):
      `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_eps_of_range_eq`,
      `Papers.arxiv_2601_04479.polarFactor_matrixFrobNorm_sub_le_eps`.
  - Right-unitary invariance & trace maximization (lines 706–713) and Corollary 4.1:
    `Papers.arxiv_2601_04479.polarFactor_right_isUnitaryCols_invariance`,
    `Papers.arxiv_2601_04479.isGreatest_re_trace_mul_isUnitaryCols_and_polarFactor`,
    `Papers.arxiv_2601_04479.polarFactor_residual_le_sinPrincipalAngleDiag_le_nuclear_eps`,
    `Papers.arxiv_2601_04479.polarFactor_mul_polarFactor_sub_le_of_rank_eq`.

## Formalization Notes

See `README.md#formalization-notes`: all numbered theorems, lemmas, and corollaries in Section 4
hold as stated. In Eq. (4.10) (`\label{eq:polar2max:pf-6}`, line 640), the proof text writes
$\|P_* - \widetilde P\|_{\mathrm{F}}^2 = \sum_{i=1}^k 4 \sin^2(\theta_i / 2)$ for
$\widetilde P = P_* Q^{\mathrm{H}}$; the intended Procrustes-aligned difference (used in lines
649–655) is $\|P - \widetilde P\|_{\mathrm{F}}^2 = \sum_{i=1}^k 4 \sin^2(\theta_i / 2)$, while
$\|\widetilde P - P_*\|_{\mathrm{F}} = \|I_k - Q\|_{\mathrm{F}}$.
-/

namespace Matrix
public noncomputable abbrev polarFactor := @PaperLib.Matrix.polarFactor
end Matrix

namespace Papers.arxiv_2601_04479

@[expose] public section

noncomputable section

open Matrix Submodule
open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix ComplexOrder MatrixOrder

/-! ### 1. Rectangular von Neumann Trace Inequality and Orthonormal Polar Decomposition -/

section PolarStructureComplex

/-- **Von Neumann's rectangular trace inequality over `ℂ`**: for `B, C : Matrix (Fin n) (Fin k) ℂ`,
the norm of `(Bᴴ * C).trace` is bounded above by `∑ i : Fin k, σᵢ(B) * σᵢ(C)`. -/
theorem norm_trace_conjTranspose_mul_le_sum_singularValues_complex {n k : ℕ}
    (B C : Matrix (Fin n) (Fin k) ℂ) :
    ‖(Bᴴ * C).trace‖ ≤
      ∑ i : Fin k, (toEuclideanLin B).singularValues i * (toEuclideanLin C).singularValues i := by
  refine (norm_trace_conjTranspose_mul_le_sum_mul_singularValues B C).trans_eq ?_
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl

/-- **Existence, modulus uniqueness, and factor uniqueness of complex rectangular polar
decompositions**: when `k ≤ n`, every `B : Matrix (Fin n) (Fin k) ℂ` admits an orthonormal polar
decomposition `B = P * Λ` with `P.IsUnitaryCols` and `Λ.PosSemidef`; the positive-semidefinite
modulus is uniquely `Λ = CFC.sqrt (Bᴴ * B)`; and the orthonormal polar factor `P` is unique if and
only if `B.rank = k`, in which case `P = B * (CFC.sqrt (Bᴴ * B))⁻¹`. -/
theorem exists_orthonormalPolarDecomp_and_unique_iff_rank_complex {n k : ℕ} (hkn : k ≤ n)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    (∃ P : Matrix (Fin n) (Fin k) ℂ, ∃ Λ : Matrix (Fin k) (Fin k) ℂ,
      B.IsOrthonormalPolarDecomp P Λ) ∧
    (∀ P : Matrix (Fin n) (Fin k) ℂ, ∀ Λ : Matrix (Fin k) (Fin k) ℂ,
      B.IsOrthonormalPolarDecomp P Λ → Λ = CFC.sqrt (Bᴴ * B)) ∧
    ((∃! P : Matrix (Fin n) (Fin k) ℂ, B.IsOrthonormalPolarFactor P) ↔ B.rank = k) ∧
    (B.rank = k →
      B.polarFactor = B * (CFC.sqrt (Bᴴ * B))⁻¹ ∧
      ∀ P : Matrix (Fin n) (Fin k) ℂ,
        B.IsOrthonormalPolarFactor P ↔ P = B * (CFC.sqrt (Bᴴ * B))⁻¹) := by
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hkn
  refine ⟨?_, fun _ _ h ↦ h.eq_cfc_sqrt, ?_, fun hrank ↦ ?_⟩
  · obtain ⟨P, Λ, hdecomp⟩ := exists_isOrthonormalPolarFactor_of_card_le hcard B
    exact ⟨P, Λ, hdecomp⟩
  · simpa only [Fintype.card_fin] using existsUnique_isOrthonormalPolarFactor_iff hcard B
  · have hrank' : B.rank = Fintype.card (Fin k) := by simpa only [Fintype.card_fin] using hrank
    have hclosed := polarFactor_eq_mul_inv_sqrt hrank'
    refine ⟨hclosed, fun P ↦ ?_⟩
    rw [isOrthonormalPolarFactor_iff_eq_polarFactor hrank', hclosed]

/-- **Orthonormal polar decomposition from a complex thin SVD**: given
`U : Matrix (Fin n) (Fin k) ℂ` with `U.IsUnitaryCols`, `V : Matrix (Fin k) (Fin k) ℂ` with
`V.IsUnitaryCols`, nonnegative `σ : Fin k → ℝ`, and
`B = U * diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ`, the pair
`(U * Vᴴ, V * diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)` is an orthonormal polar decomposition of `B`. -/
theorem isOrthonormalPolarDecomp_of_thinSVD_complex {n k : ℕ}
    {B U : Matrix (Fin n) (Fin k) ℂ} {V : Matrix (Fin k) (Fin k) ℂ} {σ : Fin k → ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (hσ : ∀ i, 0 ≤ σ i)
    (hB : B = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ) :
    B.IsOrthonormalPolarDecomp (U * Vᴴ)
      (V * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ) := by
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  have hVh : Vᴴ.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_conjTranspose]
    exact hV.mul_conjTranspose
  have hUVh : (U * Vᴴ).IsUnitaryCols := hU.mul hVh
  have hD_psd : D.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by change (0 : ℂ) ≤ (σ i : ℂ); exact_mod_cast hσ i
  have hVDVh_psd : (V * D * Vᴴ).PosSemidef := hD_psd.mul_mul_conjTranspose_same V
  refine isOrthonormalPolarDecomp_iff.mpr ⟨hUVh, hVDVh_psd, ?_⟩
  calc B = U * D * Vᴴ := hB
    _ = U * (1 * D) * Vᴴ := by rw [Matrix.one_mul]
    _ = U * ((Vᴴ * V) * D) * Vᴴ := by rw [isUnitaryCols_iff.mp hV]
    _ = (U * Vᴴ) * (V * D * Vᴴ) := by simp only [Matrix.mul_assoc]

/-- **Thin SVD construction of the complex rectangular orthonormal polar decomposition**: when
`k ≤ n`, every `B : Matrix (Fin n) (Fin k) ℂ` admits a thin singular value decomposition
`B = U * D * Vᴴ` with `U.IsUnitaryCols`, `V.IsUnitaryCols`, and
`D = diagonal (fun i : Fin k ↦ ((toEuclideanLin B).singularValues i : ℂ))`, yielding an
orthonormal polar decomposition `B.IsOrthonormalPolarDecomp (U * Vᴴ) (V * D * Vᴴ)` with
`V * D * Vᴴ = CFC.sqrt (Bᴴ * B)`. -/
theorem exists_thinSVD_and_orthonormalPolarDecomp_complex {n k : ℕ} (hkn : k ≤ n)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    let D : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.diagonal fun i : Fin k ↦ ((toEuclideanLin B).singularValues i : ℂ)
    ∃ U : Matrix (Fin n) (Fin k) ℂ, U.IsUnitaryCols ∧
      ∃ V : Matrix (Fin k) (Fin k) ℂ, V.IsUnitaryCols ∧
        B = U * D * Vᴴ ∧
        B.IsOrthonormalPolarDecomp (U * Vᴴ) (V * D * Vᴴ) ∧
        V * D * Vᴴ = CFC.sqrt (Bᴴ * B) := by
  dsimp only
  let D : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.diagonal fun i : Fin k ↦ ((toEuclideanLin B).singularValues i : ℂ)
  let e := EuclideanSpace.basisFun (Fin k) ℂ
  let f := EuclideanSpace.basisFun (Fin n) ℂ
  obtain ⟨U₀, V₀, hB_lin⟩ := B.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let J : Matrix (Fin n) (Fin k) ℂ :=
    Matrix.of fun (j : Fin n) (i : Fin k) ↦ if (j : ℕ) = i then 1 else 0
  have hJ : J.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨i₁.1, i₁.2.trans_le hkn⟩]
    · simp [J, Fin.ext_iff]
    · intro j _ hj
      simp [J, show (j : ℕ) ≠ i₁ from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hcU : (U₀ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      U₀.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hB_lin
  let U₁ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨U₀.toMatrix f.toBasis f.toBasis, U₀.toMatrix_mem_unitaryGroup f f⟩
  let V₁ : Matrix.unitaryGroup (Fin k) ℂ :=
    ⟨V₀.toMatrix e.toBasis e.toBasis, V₀.toMatrix_mem_unitaryGroup e e⟩
  have hB_mat :
      B = (U₁ : Matrix (Fin n) (Fin n) ℂ) * (J * D) * (V₁ : Matrix (Fin k) (Fin k) ℂ) := by
    have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hB_lin
    conv_lhs at hmat =>
      dsimp only [e, f]
      rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    simp only [LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_toLin, ← Matrix.mul_assoc] at hmat
    rw [hmat]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
    ext j i
    rw [Matrix.mul_diagonal]
    simp [J]
  let U : Matrix (Fin n) (Fin k) ℂ := (U₁ : Matrix (Fin n) (Fin n) ℂ) * J
  let V_u : Matrix.unitaryGroup (Fin k) ℂ := star V₁
  let V : Matrix (Fin k) (Fin k) ℂ := V_u
  have hU : U.IsUnitaryCols := (IsUnitaryCols.of_mem_unitaryGroup U₁.2).mul hJ
  have hV : V.IsUnitaryCols := IsUnitaryCols.of_mem_unitaryGroup V_u.2
  have hVh : Vᴴ = (V₁ : Matrix (Fin k) (Fin k) ℂ) := by
    change ((V₁ : Matrix (Fin k) (Fin k) ℂ)ᴴ)ᴴ = (V₁ : Matrix (Fin k) (Fin k) ℂ)
    exact conjTranspose_conjTranspose _
  have hB_eq : B = U * D * Vᴴ := by
    rw [hB_mat, hVh]
    simp only [U, Matrix.mul_assoc]
  have hdecomp : B.IsOrthonormalPolarDecomp (U * Vᴴ) (V * D * Vᴴ) :=
    isOrthonormalPolarDecomp_of_thinSVD_complex hU hV
      (fun i ↦ (toEuclideanLin B).singularValues_nonneg i) hB_eq
  exact ⟨U, hU, V, hV, hB_eq, hdecomp, hdecomp.eq_cfc_sqrt⟩

end PolarStructureComplex

/-! ### 2. Variational Trace Maximization on the Complex Unitary Stiefel Set -/

section VariationalCharacterizationComplex

/-- For any `B : Matrix (Fin n) (Fin k) ℂ` and `P` with `P.IsUnitaryCols`, the real trace inner
product `RCLike.re (Pᴴ * B).trace` is at most the nuclear norm `B.matrixNuclearNorm`. -/
theorem re_trace_conjTranspose_mul_le_matrixNuclearNorm_complex {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℂ) {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    RCLike.re (Pᴴ * B).trace ≤ B.matrixNuclearNorm :=
  re_trace_conjTranspose_mul_le_matrixNuclearNorm hP B

/-- For `B : Matrix (Fin n) (Fin k) ℂ` and `P` with `P.IsUnitaryCols`, equality
`RCLike.re (Pᴴ * B).trace = B.matrixNuclearNorm` holds if and only if `B = P * Λ` for some
positive-semidefinite `Λ : Matrix (Fin k) (Fin k) ℂ`. -/
theorem re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_polar_complex {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℂ) {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    RCLike.re (Pᴴ * B).trace = B.matrixNuclearNorm ↔
      ∃ Λ : Matrix (Fin k) (Fin k) ℂ, Λ.PosSemidef ∧ B = P * Λ := by
  rw [re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hP B,
    isOrthonormalPolarFactor_iff]
  exact exists_congr fun Λ ↦ by simp only [isOrthonormalPolarDecomp_iff, hP, true_and]

/-- When `k ≤ n`, the nuclear norm `B.matrixNuclearNorm` is the greatest value of
`RCLike.re (Pᴴ * B).trace` over `{P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols}`, and this
maximum is attained by an orthonormal polar factor `P_star` of `B`. -/
theorem isGreatest_re_trace_isUnitaryCols_complex {n k : ℕ} (hkn : k ≤ n)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    IsGreatest
        ((fun P : Matrix (Fin n) (Fin k) ℂ ↦ RCLike.re (Pᴴ * B).trace) ''
          {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols})
        B.matrixNuclearNorm ∧
      ∃ P_star : Matrix (Fin n) (Fin k) ℂ,
        B.IsOrthonormalPolarFactor P_star ∧
          RCLike.re (P_starᴴ * B).trace = B.matrixNuclearNorm := by
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hkn
  refine ⟨isGreatest_re_trace_isUnitaryCols hcard B, ?_⟩
  obtain ⟨P_star, hP_star⟩ := exists_isOrthonormalPolarFactor_of_card_le hcard B
  have hmem : P_star.IsUnitaryCols := by
    rcases isOrthonormalPolarFactor_iff.mp hP_star with ⟨_, hdecomp⟩
    exact (isOrthonormalPolarDecomp_iff.mp hdecomp).1
  exact ⟨P_star, hP_star,
    (re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hmem B).mpr
      hP_star⟩

/-- When `k ≤ n`, the supremum of `RCLike.re (Pᴴ * B).trace` over
`{P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols}` equals `B.matrixNuclearNorm`. -/
theorem sSup_re_trace_isUnitaryCols_complex {n k : ℕ} (hkn : k ≤ n)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    sSup ((fun P : Matrix (Fin n) (Fin k) ℂ ↦ RCLike.re (Pᴴ * B).trace) ''
        {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols}) =
      B.matrixNuclearNorm :=
  (isGreatest_re_trace_isUnitaryCols_complex hkn B).1.csSup_eq

end VariationalCharacterizationComplex

/-! ### 3. Suboptimality Perturbation Bounds for Approximate Orthonormal Polar Factors -/

section PolarSuboptimalityBounds

private lemma one_sub_cos_eq_two_mul_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith

private lemma half_mul_sin_sq_le_one_sub_cos (θ : ℝ) :
    (1 / 2 : ℝ) * Real.sin θ ^ 2 ≤ 1 - Real.cos θ := by
  rw [one_sub_cos_eq_two_mul_sin_half_sq]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  have hcos : Real.cos (θ / 2) ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.sin (θ / 2))]
  rw [hs]
  nlinarith [sq_nonneg (Real.sin (θ / 2))]

private lemma minSingularValue_mul_sum_one_sub_principalCosines_le {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    B.minSingularValue *
        ∑ i : Fin k,
          (1 - (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range B.polarFactor.toEuclideanLin) i) ≤
      B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace := by
  let P_star := B.polarFactor
  let Λ := CFC.sqrt (Bᴴ * B)
  have hrank' : B.rank = Fintype.card (Fin k) := by simpa only [Fintype.card_fin] using hrank
  have hdecomp : B.IsOrthonormalPolarDecomp P_star Λ :=
    isOrthonormalPolarDecomp_polarFactor hrank'
  obtain ⟨hP_star, _, hB_eq⟩ := isOrthonormalPolarDecomp_iff.mp hdecomp
  have hPB_eq : (P_starᴴ * P)ᴴ * Λ = Pᴴ * B := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← hB_eq]
  have hvN : RCLike.re (Pᴴ * B).trace ≤
      ∑ i : Fin k,
        (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range P_star.toEuclideanLin) i *
          (toEuclideanLin B).singularValues i := by
    rw [← hPB_eq]
    refine (re_trace_conjTranspose_mul_le_sum_mul_singularValues (P_starᴴ * P) Λ).trans_eq ?_
    refine Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun i ↦ ?_
    simp only [finCongr_apply, Fin.val_cast,
      singularValues_conjTranspose_mul_eq_principalCosines hP_star hP,
      Submodule.principalCosines_comm, hdecomp.singularValues_eq]
  have hnuc : B.matrixNuclearNorm = ∑ i : Fin k, (toEuclideanLin B).singularValues i := by
    rw [matrixNuclearNorm_def]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl
  have hgap :
      ∑ i : Fin k,
          (1 - (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range P_star.toEuclideanLin) i) *
            (toEuclideanLin B).singularValues i ≤
        B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace := by
    have hsplit :
        ∑ i : Fin k,
            (1 - (LinearMap.range P.toEuclideanLin).principalCosines
              (LinearMap.range P_star.toEuclideanLin) i) *
              (toEuclideanLin B).singularValues i =
          (∑ i : Fin k, (toEuclideanLin B).singularValues i) -
            ∑ i : Fin k,
              (LinearMap.range P.toEuclideanLin).principalCosines
                (LinearMap.range P_star.toEuclideanLin) i *
                (toEuclideanLin B).singularValues i := by
      simp_rw [sub_mul, one_mul]
      exact Finset.sum_sub_distrib _ _
    linarith [hvN, hnuc]
  refine (le_of_eq_of_le (Finset.mul_sum _ _ _) ?_).trans hgap
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm B.minSingularValue]
  refine mul_le_mul_of_nonneg_left
    (B.minSingularValue_le_singularValues (by simpa only [Fintype.card_fin] using i.isLt)) ?_
  exact sub_nonneg.mpr (Submodule.principalCosines_le_one _ _ _)

private lemma sum_one_sub_cos_principalAngles_eq_sum_one_sub_principalCosines {n k : ℕ}
    {P P_star : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    ∑ i : Fin k,
        (1 - Real.cos ((LinearMap.range P.toEuclideanLin).principalAngles
          (LinearMap.range P_star.toEuclideanLin) i)) =
      ∑ i : Fin k,
        (1 - (LinearMap.range P.toEuclideanLin).principalCosines
          (LinearMap.range P_star.toEuclideanLin) i) := by
  let revEquiv : Fin k ≃ Fin k :=
    { toFun := Fin.rev, invFun := Fin.rev,
      left_inv := Fin.rev_involutive, right_inv := Fin.rev_involutive }
  refine Fintype.sum_equiv revEquiv _ _ fun i ↦ ?_
  rw [cos_principalAngles_range_eq_principalCosines hP i]
  have hrev : (revEquiv i : ℕ) = k - 1 - i := by
    change (Fin.rev i : ℕ) = k - 1 - i
    rw [Fin.val_rev]
    omega
  rw [hrev]

private lemma matrixFrobNorm_diagonal_real {k : ℕ} (f : Fin k → ℝ) :
    (Matrix.diagonal fun i : Fin k ↦ (f i : ℂ)).matrixFrobNorm =
      Real.sqrt (∑ i : Fin k, f i ^ 2) := by
  rw [matrixFrobNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- **Projection residual and canonical-angle bound for approximate orthonormal polar factors**:
for `B : Matrix (Fin n) (Fin k) ℂ` of full column rank `B.rank = k` (`0 < k`) with unique
orthonormal polar factor `P_star = B.polarFactor`, and any `P : Matrix (Fin n) (Fin k) ℂ` with
`P.IsUnitaryCols`, trace gap `η = B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace`, and error
parameter `ε = Real.sqrt (2 * η / B.minSingularValue)`, the normalized projection residual is
bounded by the Frobenius sine of the principal angles between `ran P` and `ran P_star`, which is
at most `ε`. -/
theorem polarFactor_residual_le_sinPrincipalAngleDiag_le_eps {n k : ℕ} (hk : 0 < k)
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    let P_star := B.polarFactor
    let η : ℝ := B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace
    let ε : ℝ := Real.sqrt (2 * η / B.minSingularValue)
    (B - P * (Pᴴ * B)).matrixFrobNorm / ‖B‖ ≤
        ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
          (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
      ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
        (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε := by
  intro P_star η ε
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hrank' : B.rank = Fintype.card (Fin k) := by simpa only [Fintype.card_fin] using hrank
  have hσ_pos : 0 < B.minSingularValue := minSingularValue_pos_iff_rank_eq_card.mpr hrank'
  have hB_pos : 0 < ‖B‖ := hσ_pos.trans_le B.minSingularValue_le_opNorm
  let Λ := CFC.sqrt (Bᴴ * B)
  have hdecomp : B.IsOrthonormalPolarDecomp P_star Λ :=
    isOrthonormalPolarDecomp_polarFactor hrank'
  obtain ⟨hP_star, _, hB_eq⟩ := isOrthonormalPolarDecomp_iff.mp hdecomp
  have hfinrank : Module.finrank ℂ (LinearMap.range P.toEuclideanLin) ≤ k := by
    rw [hP.finrank_range_toEuclideanLin, Fintype.card_fin]
  constructor
  · rw [div_le_iff₀' hB_pos,
      Submodule.matrixFrobNorm_sinPrincipalAngleDiag_eq_sinThetaFrobenius hfinrank,
      ← hdecomp.l2_opNorm_eq]
    conv_lhs => rw [hB_eq]
    exact matrixFrobNorm_mul_sub_mul_conjTranspose_mul_le hP hP_star Λ
  · refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    have hη_nn : 0 ≤ η := sub_nonneg.mpr (re_trace_conjTranspose_mul_le_matrixNuclearNorm hP B)
    rw [Submodule.matrixFrobNorm_sinPrincipalAngleDiag,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hη_nn) hσ_pos.le),
      le_div_iff₀' hσ_pos]
    have htrig :
        (1 / 2 : ℝ) *
            ∑ i : Fin k,
              Real.sin ((LinearMap.range P.toEuclideanLin).principalAngles
                (LinearMap.range P_star.toEuclideanLin) i) ^ 2 ≤
          ∑ i : Fin k,
            (1 - (LinearMap.range P.toEuclideanLin).principalCosines
              (LinearMap.range P_star.toEuclideanLin) i) := by
      rw [← sum_one_sub_cos_principalAngles_eq_sum_one_sub_principalCosines hP, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ half_mul_sin_sq_le_one_sub_cos _
    have hmain := minSingularValue_mul_sum_one_sub_principalCosines_le hrank hP
    have hmul := mul_le_mul_of_nonneg_left htrig hσ_pos.le
    linarith

/-- **Strengthened half-angle canonical-sine bound and polar column-space identity**: under the
hypotheses of `Papers.arxiv_2601_04479.polarFactor_residual_le_sinPrincipalAngleDiag_le_eps`, the
Frobenius norm of `diag(sin(θᵢ(ran P, ran P_star) / 2))` is at most `(1 / 2) * ε`, and
`ran P_star = ran B`. -/
theorem polarFactor_halfAngle_sin_le_half_eps_and_range_eq {n k : ℕ} (hk : 0 < k)
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    let P_star := B.polarFactor
    let η : ℝ := B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace
    let ε : ℝ := Real.sqrt (2 * η / B.minSingularValue)
    (Matrix.diagonal fun i : Fin k ↦
        (Real.sin (((LinearMap.range P.toEuclideanLin).principalAngles
          (LinearMap.range P_star.toEuclideanLin) i) / 2) : ℂ)).matrixFrobNorm ≤
      (1 / 2 : ℝ) * ε ∧
      LinearMap.range P_star.toEuclideanLin = LinearMap.range B.toEuclideanLin := by
  intro P_star η ε
  refine ⟨?_, range_toEuclideanLin_polarFactor B⟩
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hrank' : B.rank = Fintype.card (Fin k) := by simpa only [Fintype.card_fin] using hrank
  have hσ_pos : 0 < B.minSingularValue := minSingularValue_pos_iff_rank_eq_card.mpr hrank'
  have hη_nn : 0 ≤ η := sub_nonneg.mpr (re_trace_conjTranspose_mul_le_matrixNuclearNorm hP B)
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp ?_
  rw [matrixFrobNorm_diagonal_real, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hη_nn) hσ_pos.le)]
  have hhalf :
      2 * ∑ i : Fin k,
          Real.sin (((LinearMap.range P.toEuclideanLin).principalAngles
            (LinearMap.range P_star.toEuclideanLin) i) / 2) ^ 2 =
        ∑ i : Fin k,
          (1 - (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range P_star.toEuclideanLin) i) := by
    rw [← sum_one_sub_cos_principalAngles_eq_sum_one_sub_principalCosines hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (one_sub_cos_eq_two_mul_sin_half_sq _).symm
  have hsum_le :
      2 * ∑ i : Fin k,
          Real.sin (((LinearMap.range P.toEuclideanLin).principalAngles
            (LinearMap.range P_star.toEuclideanLin) i) / 2) ^ 2 ≤
        η / B.minSingularValue := by
    rw [hhalf, le_div_iff₀' hσ_pos]
    exact minSingularValue_mul_sum_one_sub_principalCosines_le hrank hP
  ring_nf at hsum_le ⊢
  linarith

/-- **Orthonormal polar factor Frobenius error bound under positive definiteness of `Pᴴ * B`**:
for full-column-rank `B : Matrix (Fin n) (Fin k) ℂ` (`B.rank = k`, `0 < k`),
`P : Matrix (Fin n) (Fin k) ℂ` with `P.IsUnitaryCols`, and `(Pᴴ * B).PosDef`, the Frobenius
distance between `P` and `P_star = B.polarFactor` is bounded by
`(1 + 2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε`. -/
theorem polarFactor_matrixFrobNorm_sub_le_of_posDef {n k : ℕ} (hk : 0 < k)
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) (hPB : (Pᴴ * B).PosDef) :
    let P_star := B.polarFactor
    let η : ℝ := B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace
    let ε : ℝ := Real.sqrt (2 * η / B.minSingularValue)
    (P - P_star).matrixFrobNorm ≤
      (1 + 2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε := by
  intro P_star η ε
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hrank' : B.rank = Fintype.card (Fin k) := by simpa only [Fintype.card_fin] using hrank
  have hσ_pos : 0 < B.minSingularValue := minSingularValue_pos_iff_rank_eq_card.mpr hrank'
  have hdenom_pos : 0 < B.minSingularValue + (Pᴴ * B).minSingularValue :=
    add_pos_of_pos_of_nonneg hσ_pos (Pᴴ * B).minSingularValue_nonneg
  let Λ := CFC.sqrt (Bᴴ * B)
  have hdecomp : B.IsOrthonormalPolarDecomp P_star Λ :=
    isOrthonormalPolarDecomp_polarFactor hrank'
  obtain ⟨hP_star, hΛ, hB_eq⟩ := isOrthonormalPolarDecomp_iff.mp hdecomp
  obtain ⟨Q, hQ_sq⟩ := exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq hP hP_star
  let P_tilde : Matrix (Fin n) (Fin k) ℂ := P_star * (Q : Matrix (Fin k) (Fin k) ℂ)ᴴ
  have hη_nn : 0 ≤ η := sub_nonneg.mpr (re_trace_conjTranspose_mul_le_matrixNuclearNorm hP B)
  have hP_tilde_le : (P - P_tilde).matrixFrobNorm ≤ ε := by
    refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hη_nn) hσ_pos.le), hQ_sq,
      le_div_iff₀' hσ_pos, ← mul_assoc, mul_comm B.minSingularValue 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (minSingularValue_mul_sum_one_sub_principalCosines_le hrank hP) zero_le_two
  have hPtilde_B : P_tildeᴴ * B = (Q : Matrix (Fin k) (Fin k) ℂ) * Λ := by
    dsimp only [P_tilde]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hB_eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc P_starᴴ, isUnitaryCols_iff.mp hP_star, Matrix.one_mul]
  have hLi := mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub
    (A := Pᴴ * B) (B := P_tildeᴴ * B)
    (U := (1 : Matrix.unitaryGroup (Fin k) ℂ)) (V := Q)
    hPB.posSemidef hΛ (by simp) hPtilde_B
  have hσ_sum :
      (toEuclideanLin (Pᴴ * B)).singularValues (Fintype.card (Fin k) - 1) +
        (toEuclideanLin (P_tildeᴴ * B)).singularValues (Fintype.card (Fin k) - 1) =
        B.minSingularValue + (Pᴴ * B).minSingularValue := by
    rw [← minSingularValue_def, ← minSingularValue_def, hPtilde_B, minSingularValue_unitary_mul,
      hdecomp.minSingularValue_eq, add_comm]
  have hnorm_Q :
      (P_tilde - P_star).matrixFrobNorm =
        (((1 : Matrix.unitaryGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) -
          (Q : Matrix (Fin k) (Fin k) ℂ)).matrixFrobNorm := by
    have hfac : P_tilde - P_star = P_star * ((Q : Matrix (Fin k) (Fin k) ℂ)ᴴ - 1) := by
      dsimp only [P_tilde]; rw [Matrix.mul_sub, Matrix.mul_one]
    have hconj : (((Q : Matrix (Fin k) (Fin k) ℂ)ᴴ - 1)ᴴ) =
        -(((1 : Matrix.unitaryGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) -
          (Q : Matrix (Fin k) (Fin k) ℂ)) := by
      rw [conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_one, Submonoid.coe_one,
        neg_sub]
    have hleft :
        (P_star * ((Q : Matrix (Fin k) (Fin k) ℂ)ᴴ - 1)).matrixFrobNorm =
          ((Q : Matrix (Fin k) (Fin k) ℂ)ᴴ - 1).matrixFrobNorm := by
      open scoped Matrix.Norms.Frobenius in
      rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm,
        hP_star.frobenius_norm_mul_left]
    rw [hfac, hleft, ← matrixFrobNorm_conjTranspose ((Q : Matrix (Fin k) (Fin k) ℂ)ᴴ - 1), hconj,
      matrixFrobNorm_neg]
  have hdiff_B :
      (Pᴴ * B - P_tildeᴴ * B).matrixFrobNorm ≤ ‖B‖ * (P - P_tilde).matrixFrobNorm := by
    have hsub : Pᴴ * B - P_tildeᴴ * B = (P - P_tilde)ᴴ * B := by
      rw [conjTranspose_sub, Matrix.sub_mul]
    rw [hsub, mul_comm]
    exact (matrixFrobNorm_mul_le_mul_l2_opNorm (P - P_tilde)ᴴ B).trans_eq
      (by rw [matrixFrobNorm_conjTranspose])
  have hQ_bound :
      (P_tilde - P_star).matrixFrobNorm ≤
        (2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hdenom_pos, hnorm_Q, ← hσ_sum]
    exact hLi.trans ((mul_le_mul_of_nonneg_left hdiff_B zero_le_two).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hP_tilde_le (mul_nonneg zero_le_two (norm_nonneg B))))
  calc
    (P - P_star).matrixFrobNorm = ((P - P_tilde) + (P_tilde - P_star)).matrixFrobNorm := by
      rw [sub_add_sub_cancel]
    _ ≤ (P - P_tilde).matrixFrobNorm + (P_tilde - P_star).matrixFrobNorm :=
      matrixFrobNorm_add_le _ _
    _ ≤ ε + (2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε :=
      add_le_add hP_tilde_le hQ_bound
    _ = (1 + 2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε := by ring

/-- **Unconditional `ε`-bound for orthonormal polar factors**: for full-column-rank
`B : Matrix (Fin n) (Fin k) ℂ` (`B.rank = k`, `0 < k`) and any `P : Matrix (Fin n) (Fin k) ℂ`
with `P.IsUnitaryCols`, `(P - B.polarFactor).matrixFrobNorm ≤ ε` where
`η = B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace` and
`ε = Real.sqrt (2 * η / B.minSingularValue)`. -/
theorem polarFactor_matrixFrobNorm_sub_le_eps {n k : ℕ} (hk : 0 < k)
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    let P_star := B.polarFactor
    let η : ℝ := B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace
    let ε : ℝ := Real.sqrt (2 * η / B.minSingularValue)
    (P - P_star).matrixFrobNorm ≤ ε := by
  intro P_star η ε
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hrank' : B.rank = Fintype.card (Fin k) := by simpa only [Fintype.card_fin] using hrank
  have hσ_pos : 0 < B.minSingularValue := minSingularValue_pos_iff_rank_eq_card.mpr hrank'
  have hη_nn : 0 ≤ η := sub_nonneg.mpr (re_trace_conjTranspose_mul_le_matrixNuclearNorm hP B)
  let Λ := CFC.sqrt (Bᴴ * B)
  have hdecomp : B.IsOrthonormalPolarDecomp P_star Λ :=
    isOrthonormalPolarDecomp_polarFactor hrank'
  obtain ⟨hP_star, hΛ, hB_eq⟩ := isOrthonormalPolarDecomp_iff.mp hdecomp
  let U := hΛ.isHermitian.eigenvectorUnitary
  let Us : Matrix (Fin k) (Fin k) ℂ := (star U : Matrix.unitaryGroup (Fin k) ℂ)
  let d : Fin k → ℝ := hΛ.isHermitian.eigenvalues
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  let Z : Matrix (Fin k) (Fin k) ℂ := Us * (P_starᴴ * P) * (U : Matrix (Fin k) (Fin k) ℂ)
  have hspec : Λ = (U : Matrix (Fin k) (Fin k) ℂ) * D * Us := by
    simpa only [U, Us, D, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hΛ.isHermitian.spectral_theorem
  have hU_Us : (U : Matrix (Fin k) (Fin k) ℂ) * Us = 1 := Unitary.mul_star_self_of_mem U.2
  have hUs_U : Us * (U : Matrix (Fin k) (Fin k) ℂ) = 1 := Unitary.star_mul_self_of_mem U.2
  have hZ_le_one (i : Fin k) : RCLike.re (Z i i) ≤ 1 := by
    refine (RCLike.re_le_norm _).trans ((norm_apply_le_l2_opNorm Z i i).trans ?_)
    have hZ_norm : ‖Z‖ = ‖P_starᴴ * P‖ := by
      dsimp only [Z, Us]
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    rw [hZ_norm]
    refine (l2_opNorm_mul P_starᴴ P).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_left (norm_nonneg P)
      (PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one hP_star)).trans
      (PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one hP)
  have hZ_tr : Z.trace = (P_starᴴ * P).trace := by
    dsimp only [Z]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU_Us, Matrix.one_mul]
  have hfrob_sq : (P - P_star).matrixFrobNorm ^ 2 = 2 * ∑ i : Fin k, (1 - RCLike.re (Z i i)) := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    have hexp : (P - P_star)ᴴ * (P - P_star) =
        1 + 1 - (P_starᴴ * P)ᴴ - P_starᴴ * P := by
      calc
        (P - P_star)ᴴ * (P - P_star) =
            Pᴴ * P + P_starᴴ * P_star - Pᴴ * P_star - P_starᴴ * P := by
          simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
          abel
        _ = 1 + 1 - (P_starᴴ * P)ᴴ - P_starᴴ * P := by
          rw [isUnitaryCols_iff.mp hP, isUnitaryCols_iff.mp hP_star,
            conjTranspose_mul, conjTranspose_conjTranspose]
    have hre_Z : RCLike.re Z.trace = ∑ i : Fin k, RCLike.re (Z i i) := by
      rw [Matrix.trace, map_sum]
      rfl
    rw [hexp, trace_sub, trace_sub, trace_add, trace_one, Fintype.card_fin, trace_conjTranspose,
      ← hZ_tr, map_sub, map_sub, map_add, RCLike.star_def, RCLike.conj_re, RCLike.natCast_re,
      hre_Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  have hη_eq : η = ∑ i : Fin k, (1 - RCLike.re (Z i i)) * d i := by
    have hnuc : B.matrixNuclearNorm = ∑ i : Fin k, d i := by
      rw [← hdecomp.re_trace_eq_matrixNuclearNorm, hspec, trace_mul_comm, ← Matrix.mul_assoc,
        hUs_U, Matrix.one_mul, trace_diagonal]
      simp only [Function.comp_apply, map_sum, RCLike.ofReal_re]
    have hUs_eq : Us = (U : Matrix (Fin k) (Fin k) ℂ)ᴴ := by
      dsimp only [Us]
      rw [Unitary.coe_star, star_eq_conjTranspose]
    have hZh : Zᴴ = Us * (Pᴴ * P_star) * (U : Matrix (Fin k) (Fin k) ℂ) := by
      dsimp only [Z]
      rw [hUs_eq]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hPB_tr : (Pᴴ * B).trace = (Zᴴ * D).trace := by
      rw [hB_eq, ← Matrix.mul_assoc, hspec, ← Matrix.mul_assoc (Pᴴ * P_star),
        trace_mul_comm _ Us, hZh]
      simp only [Matrix.mul_assoc]
    have hre_ZhD : RCLike.re (Zᴴ * D).trace = ∑ i : Fin k, RCLike.re (Z i i) * d i := by
      rw [Matrix.trace, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, D, mul_diagonal, Function.comp_apply, conjTranspose_apply,
        RCLike.re_to_complex, RCLike.star_def, RCLike.ofReal_eq_complex_ofReal, Complex.mul_re,
        Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    dsimp only [η]
    rw [hnuc, hPB_tr, hre_ZhD, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hd_ge (i : Fin k) : B.minSingularValue ≤ d i := by
    rw [← hdecomp.minSingularValue_eq, hΛ.minSingularValue_eq_eigenvalues₀_last]
    simpa only [Fintype.card_fin] using hΛ.isHermitian.eigenvalues₀_last_le_eigenvalues i
  have hsum_le :
      B.minSingularValue * ∑ i : Fin k, (1 - RCLike.re (Z i i)) ≤ η := by
    rw [hη_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm B.minSingularValue]
    exact mul_le_mul_of_nonneg_left (hd_ge i) (sub_nonneg.mpr (hZ_le_one i))
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hη_nn) hσ_pos.le), hfrob_sq,
    le_div_iff₀' hσ_pos, ← mul_assoc, mul_comm B.minSingularValue 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_le zero_le_two

/-- **Direct `ε`-bound when `ran P = ran P_star`**: for full-column-rank
`B : Matrix (Fin n) (Fin k) ℂ` (`B.rank = k`, `0 < k`) and `P : Matrix (Fin n) (Fin k) ℂ` with
`P.IsUnitaryCols` sharing the same Euclidean column space as `P_star = B.polarFactor`, the
principal-sine matrix vanishes and `(P - P_star).matrixFrobNorm ≤ ε`. -/
theorem polarFactor_matrixFrobNorm_sub_le_eps_of_range_eq {n k : ℕ} (hk : 0 < k)
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range B.polarFactor.toEuclideanLin) :
    let P_star := B.polarFactor
    let η : ℝ := B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace
    let ε : ℝ := Real.sqrt (2 * η / B.minSingularValue)
    (LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
        (LinearMap.range P_star.toEuclideanLin) = 0 ∧
      (P - P_star).matrixFrobNorm ≤ ε :=
  ⟨by rw [hrange, Submodule.sinPrincipalAngleDiag_self],
    polarFactor_matrixFrobNorm_sub_le_eps hk hrank hP⟩

end PolarSuboptimalityBounds

/-! ### 4. Right-Unitary Gauge Optimization Corollary (`η' = ‖B‖_tr - ‖Pᴴ * B‖_tr`) -/

section NuclearGapCorollary

/-- **Right-unitary gauge invariance**: for any square `Q : Matrix (Fin k) (Fin k) ℂ` with
`Q.IsUnitaryCols`, replacing `P` by `P * Q` leaves `P * (Pᴴ * B)` and the principal-sine matrix
`(LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k V` unchanged. -/
theorem polarFactor_right_isUnitaryCols_invariance {n k : ℕ}
    (P B : Matrix (Fin n) (Fin k) ℂ) {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.IsUnitaryCols)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (P * Q) * ((P * Q)ᴴ * B) = P * (Pᴴ * B) ∧
      (LinearMap.range (P * Q).toEuclideanLin).sinPrincipalAngleDiag k V =
        (LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k V :=
  ⟨hQ.mul_conjTranspose_mul_right P B, by rw [hQ.range_toEuclideanLin_mul_right P]⟩

/-- **Right-unitary trace maximization over the square Stiefel manifold**: for any
`P, B : Matrix (Fin n) (Fin k) ℂ`, the maximum of `RCLike.re ((P * Q)ᴴ * B).trace` over
`{Q : Matrix (Fin k) (Fin k) ℂ | Q.IsUnitaryCols}` equals `(Pᴴ * B).matrixNuclearNorm`, and any
orthonormal polar factor `Q` of `Pᴴ * B` satisfies `Q.IsUnitaryCols`, attains this maximum, and
satisfies `((P * Q)ᴴ * B).PosSemidef`. -/
theorem isGreatest_re_trace_mul_isUnitaryCols_and_polarFactor {n k : ℕ}
    (P B : Matrix (Fin n) (Fin k) ℂ) :
    IsGreatest
        ((fun Q : Matrix (Fin k) (Fin k) ℂ ↦ RCLike.re ((P * Q)ᴴ * B).trace) ''
          {Q : Matrix (Fin k) (Fin k) ℂ | Q.IsUnitaryCols})
        (Pᴴ * B).matrixNuclearNorm ∧
      (∃ Q : Matrix (Fin k) (Fin k) ℂ, (Pᴴ * B).IsOrthonormalPolarFactor Q) ∧
      (∀ Q : Matrix (Fin k) (Fin k) ℂ,
        (Pᴴ * B).IsOrthonormalPolarFactor Q →
          Q.IsUnitaryCols ∧
          RCLike.re ((P * Q)ᴴ * B).trace = (Pᴴ * B).matrixNuclearNorm ∧
          ((P * Q)ᴴ * B).PosSemidef) := by
  refine ⟨?_, exists_isOrthonormalPolarFactor_of_card_le le_rfl (Pᴴ * B), fun Q hQ ↦ ?_⟩
  · have hfun :
        (fun Q : Matrix (Fin k) (Fin k) ℂ ↦ RCLike.re ((P * Q)ᴴ * B).trace) =
          fun Q : Matrix (Fin k) (Fin k) ℂ ↦ RCLike.re (Qᴴ * (Pᴴ * B)).trace := by
      ext Q
      rw [conjTranspose_mul, Matrix.mul_assoc]
    rw [hfun]
    exact isGreatest_re_trace_isUnitaryCols le_rfl (Pᴴ * B)
  · rcases isOrthonormalPolarFactor_iff.mp hQ with ⟨Λ, hdecomp⟩
    rcases isOrthonormalPolarDecomp_iff.mp hdecomp with ⟨hQ_mem, hΛ_psd, hPB_eq⟩
    have hPQB : (P * Q)ᴴ * B = Λ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, hPB_eq, ← Matrix.mul_assoc Qᴴ,
        isUnitaryCols_iff.mp hQ_mem, Matrix.one_mul]
    refine ⟨hQ_mem, ?_, hPQB ▸ hΛ_psd⟩
    rw [conjTranspose_mul, Matrix.mul_assoc]
    exact (re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hQ_mem
      (Pᴴ * B)).mpr hQ

/-- **Projection residual and canonical-angle bound via nuclear-norm gap**: for full-column-rank
`B : Matrix (Fin n) (Fin k) ℂ` (`B.rank = k`, `0 < k`) and `P : Matrix (Fin n) (Fin k) ℂ` with
`P.IsUnitaryCols`, nuclear-norm gap `η' = B.matrixNuclearNorm - (Pᴴ * B).matrixNuclearNorm`, and
`ε' = Real.sqrt (2 * η' / B.minSingularValue)`, the residual and canonical-angle bounds hold with
`ε'` in place of `ε`. -/
theorem polarFactor_residual_le_sinPrincipalAngleDiag_le_nuclear_eps {n k : ℕ} (hk : 0 < k)
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    let P_star := B.polarFactor
    let η' : ℝ := B.matrixNuclearNorm - (Pᴴ * B).matrixNuclearNorm
    let ε' : ℝ := Real.sqrt (2 * η' / B.minSingularValue)
    (B - P * (Pᴴ * B)).matrixFrobNorm / ‖B‖ ≤
        ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
          (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
      ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag k
        (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε' := by
  intro P_star η' ε'
  obtain ⟨Q, hQ_polar⟩ := exists_isOrthonormalPolarFactor_of_card_le le_rfl (Pᴴ * B)
  have hQ : Q.IsUnitaryCols := by
    rcases isOrthonormalPolarFactor_iff.mp hQ_polar with ⟨_, hdecomp⟩
    exact (isOrthonormalPolarDecomp_iff.mp hdecomp).1
  have hPQ : (P * Q).IsUnitaryCols := hP.mul hQ
  have htr : RCLike.re ((P * Q)ᴴ * B).trace = (Pᴴ * B).matrixNuclearNorm := by
    rw [conjTranspose_mul, Matrix.mul_assoc]
    exact (re_trace_conjTranspose_mul_eq_matrixNuclearNorm_iff_isOrthonormalPolarFactor hQ
      (Pᴴ * B)).mpr hQ_polar
  have hmain := polarFactor_residual_le_sinPrincipalAngleDiag_le_eps hk hrank hPQ
  simpa only [P_star, η', ε', htr, hQ.mul_conjTranspose_mul_right P B,
    hQ.range_toEuclideanLin_mul_right P] using hmain

/-- **Aligned polar-factor error bound via nuclear-norm gap**: when additionally
`(Pᴴ * B).rank = k`, post-multiplying `P` by the unique orthonormal polar factor
`Q = (Pᴴ * B).polarFactor` satisfies
`(P * Q - P_star).matrixFrobNorm ≤
  (1 + 2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε'`. -/
theorem polarFactor_mul_polarFactor_sub_le_of_rank_eq {n k : ℕ} (hk : 0 < k)
    {B : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) (hrankPB : (Pᴴ * B).rank = k) :
    let P_star := B.polarFactor
    let Q := (Pᴴ * B).polarFactor
    let η' : ℝ := B.matrixNuclearNorm - (Pᴴ * B).matrixNuclearNorm
    let ε' : ℝ := Real.sqrt (2 * η' / B.minSingularValue)
    (P * Q - P_star).matrixFrobNorm ≤
      (1 + 2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε' := by
  intro P_star Q η' ε'
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hrankPB' : (Pᴴ * B).rank = Fintype.card (Fin k) := by
    simpa only [Fintype.card_fin] using hrankPB
  let S := CFC.sqrt ((Pᴴ * B)ᴴ * (Pᴴ * B))
  have hdecompPB : (Pᴴ * B).IsOrthonormalPolarDecomp Q S :=
    isOrthonormalPolarDecomp_polarFactor hrankPB'
  obtain ⟨hQ, _, hPB_eq⟩ := isOrthonormalPolarDecomp_iff.mp hdecompPB
  have hPQ : (P * Q).IsUnitaryCols := hP.mul hQ
  have hPQ_B : (P * Q)ᴴ * B = S := by
    rw [conjTranspose_mul, Matrix.mul_assoc, hPB_eq, ← Matrix.mul_assoc,
      isUnitaryCols_iff.mp hQ, Matrix.one_mul]
  have hS_pd : S.PosDef :=
    posDef_sqrt_conjTranspose_mul_self_of_minSingularValue_pos
      (minSingularValue_pos_iff_rank_eq_card.mpr hrankPB')
  have hPQB_pd : ((P * Q)ᴴ * B).PosDef := hPQ_B ▸ hS_pd
  have htr : RCLike.re ((P * Q)ᴴ * B).trace = (Pᴴ * B).matrixNuclearNorm := by
    rw [hPQ_B]
    exact hdecompPB.re_trace_eq_matrixNuclearNorm
  have hmin : ((P * Q)ᴴ * B).minSingularValue = (Pᴴ * B).minSingularValue := by
    rw [hPQ_B]
    exact hdecompPB.minSingularValue_eq
  simpa only [P_star, η', ε', htr, hmin] using
    polarFactor_matrixFrobNorm_sub_le_of_posDef hk hrank hPQ hPQB_pd

end NuclearGapCorollary

/-! ### 5. Joint Complex `ℂ^{3×2}` Non-Vacuity Witnesses -/

section ComplexFinThreeWitnesses

private def witnessPolarFactor : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then Complex.I
    else 0

private def witnessModulus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j : Fin 2 ↦ if j = 0 then (20 : ℂ) else 10

private def witnessMatrix : Matrix (Fin 3) (Fin 2) ℂ :=
  witnessPolarFactor * witnessModulus

private lemma witnessPolarFactor_isUnitaryCols : witnessPolarFactor.IsUnitaryCols := by
  rw [isUnitaryCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessPolarFactor, Matrix.mul_apply]

private lemma witnessMatrix_rank_and_polar :
    witnessMatrix.rank = 2 ∧
      (witnessMatrix 1 1).im ≠ 0 ∧
      witnessMatrix.polarFactor = witnessPolarFactor ∧
      witnessMatrix.matrixNuclearNorm = 30 ∧
      witnessModulus.minSingularValue = 10 := by
  let d : Fin 2 → ℝ := fun j ↦ if j = 0 then 20 else 10
  have hΛ_eq : witnessModulus = Matrix.diagonal fun j ↦ (d j : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessModulus, d]
  have hΛ_pd : witnessModulus.PosDef := by
    rw [hΛ_eq]
    exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num [d]
  have hdecomp : witnessMatrix.IsOrthonormalPolarDecomp witnessPolarFactor witnessModulus :=
    isOrthonormalPolarDecomp_iff.mpr
      ⟨witnessPolarFactor_isUnitaryCols, hΛ_pd.posSemidef, rfl⟩
  have hd_nn (j : Fin 2) : 0 ≤ d j := by fin_cases j <;> norm_num [d]
  have hanti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hsv (j : Fin 2) : (toEuclideanLin witnessModulus).singularValues j = d j :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary witnessModulus d hd_nn hanti
      1 1 (by simp [hΛ_eq]) j
  have hmin_mod : witnessModulus.minSingularValue = 10 := by
    rw [minSingularValue_def, Fintype.card_fin]
    simpa [d] using hsv 1
  have hmin : witnessMatrix.minSingularValue = 10 := by
    rw [← hdecomp.minSingularValue_eq, hmin_mod]
  have hrank' : witnessMatrix.rank = Fintype.card (Fin 2) :=
    minSingularValue_pos_iff_rank_eq_card.mp (by linarith [hmin])
  have hrank : witnessMatrix.rank = 2 := by simpa only [Fintype.card_fin] using hrank'
  have hpolar : witnessMatrix.polarFactor = witnessPolarFactor :=
    ((isOrthonormalPolarFactor_iff_eq_polarFactor hrank').mp ⟨witnessModulus, hdecomp⟩).symm
  have hnuc : witnessMatrix.matrixNuclearNorm = 30 := by
    rw [← hdecomp.re_trace_eq_matrixNuclearNorm, hΛ_eq, trace_diagonal, map_sum]
    simp [Fin.sum_univ_two, d]
    norm_num
  have him : (witnessMatrix 1 1).im ≠ 0 := by
    simp [witnessMatrix, witnessPolarFactor, witnessModulus]
  exact ⟨hrank, him, hpolar, hnuc, hmin_mod⟩

/-- **Joint complex `ℂ^{3×2}` non-vacuity witness** for the misaligned positive-definite and
nuclear-gap perturbation bounds: concrete `B, P : Matrix (Fin 3) (Fin 2) ℂ` with non-real entry
`(B 1 1).im ≠ 0`, `B.rank = 2`, `P.IsUnitaryCols`, `P ≠ B.polarFactor`, `(Pᴴ * B).PosDef`,
`(Pᴴ * B).rank = 2`, strictly positive projection residual `0 < (B - P * (Pᴴ * B)).matrixFrobNorm`,
strictly positive trace and nuclear-norm gaps
`0 < B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace` and
`0 < B.matrixNuclearNorm - (Pᴴ * B).matrixNuclearNorm`, and the residual, principal-angle,
positive-definite factor-error, and nuclear-gap bounds holding simultaneously. -/
theorem polarFactor_main_complex_fin_three_witness :
    ∃ B P : Matrix (Fin 3) (Fin 2) ℂ,
      let P_star := B.polarFactor
      let Q := (Pᴴ * B).polarFactor
      let η : ℝ := B.matrixNuclearNorm - RCLike.re (Pᴴ * B).trace
      let ε : ℝ := Real.sqrt (2 * η / B.minSingularValue)
      let η' : ℝ := B.matrixNuclearNorm - (Pᴴ * B).matrixNuclearNorm
      let ε' : ℝ := Real.sqrt (2 * η' / B.minSingularValue)
      0 < (2 : ℕ) ∧
      B.rank = 2 ∧
      (B 1 1).im ≠ 0 ∧
      P.IsUnitaryCols ∧
      P ≠ P_star ∧
      (Pᴴ * B).PosDef ∧
      (Pᴴ * B).rank = 2 ∧
      0 < (B - P * (Pᴴ * B)).matrixFrobNorm ∧
      0 < η ∧
      0 < η' ∧
      ((B - P * (Pᴴ * B)).matrixFrobNorm / ‖B‖ ≤
          ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag 2
            (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
        ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag 2
          (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε) ∧
      (P - P_star).matrixFrobNorm ≤
        (1 + 2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε ∧
      ((B - P * (Pᴴ * B)).matrixFrobNorm / ‖B‖ ≤
          ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag 2
            (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
        ((LinearMap.range P.toEuclideanLin).sinPrincipalAngleDiag 2
          (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε') ∧
      (P * Q - P_star).matrixFrobNorm ≤
        (1 + 2 * ‖B‖ / (B.minSingularValue + (Pᴴ * B).minSingularValue)) * ε' := by
  obtain ⟨hrank, him, hpolar, hnuc, _⟩ := witnessMatrix_rank_and_polar
  let P : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (3 / 5 : ℂ)
      else if i = 2 ∧ j = 0 then (4 / 5 : ℂ)
      else if i = 1 ∧ j = 1 then Complex.I
      else 0
  have hP : P.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_I, map_ofNat]; norm_num
  have hP_ne : P ≠ witnessMatrix.polarFactor := by
    rw [hpolar]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [P, witnessPolarFactor] at h00
    norm_num at h00
  let dPB : Fin 2 → ℝ := fun j ↦ if j = 0 then 12 else 10
  have hPB_diag : Pᴴ * witnessMatrix = Matrix.diagonal fun j ↦ (dPB j : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, witnessMatrix, witnessPolarFactor, witnessModulus, dPB, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.conj_I, map_ofNat] <;>
      norm_num [Complex.ext_iff]
  have hPB_pd : (Pᴴ * witnessMatrix).PosDef := by
    rw [hPB_diag]
    exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num [dPB]
  have hPB_rank : (Pᴴ * witnessMatrix).rank = 2 := by
    have hd_nn (j : Fin 2) : 0 ≤ dPB j := by fin_cases j <;> norm_num [dPB]
    have hanti : Antitone dPB := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [dPB]; norm_num
    have hsv (j : Fin 2) : (toEuclideanLin (Pᴴ * witnessMatrix)).singularValues j = dPB j :=
      singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (Pᴴ * witnessMatrix) dPB
        hd_nn hanti 1 1 (by simp [hPB_diag]) j
    have hmin : (Pᴴ * witnessMatrix).minSingularValue = 10 := by
      rw [minSingularValue_def, Fintype.card_fin]
      simpa [dPB] using hsv 1
    have hrank' : (Pᴴ * witnessMatrix).rank = Fintype.card (Fin 2) :=
      minSingularValue_pos_iff_rank_eq_card.mp (by linarith [hmin])
    simpa only [Fintype.card_fin] using hrank'
  have hres_pos : 0 < (witnessMatrix - P * (Pᴴ * witnessMatrix)).matrixFrobNorm := by
    refine lt_of_le_of_ne (matrixFrobNorm_nonneg _) (Ne.symm (mt matrixFrobNorm_eq_zero_iff.mp ?_))
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rw [hPB_diag] at h00
    simp [P, witnessMatrix, witnessPolarFactor, witnessModulus, dPB, Matrix.mul_apply] at h00
    norm_num at h00
  have htrPB : RCLike.re (Pᴴ * witnessMatrix).trace = 22 := by
    rw [hPB_diag, trace_diagonal, map_sum]
    simp [Fin.sum_univ_two, dPB]
    norm_num
  have hPB_nuc : (Pᴴ * witnessMatrix).matrixNuclearNorm = 22 := by
    have hdecompPB : (Pᴴ * witnessMatrix).IsOrthonormalPolarDecomp 1 (Pᴴ * witnessMatrix) :=
      isOrthonormalPolarDecomp_iff.mpr
        ⟨isUnitaryCols_one, hPB_pd.posSemidef, (Matrix.one_mul _).symm⟩
    rw [← hdecompPB.re_trace_eq_matrixNuclearNorm, htrPB]
  have hη_pos : 0 < witnessMatrix.matrixNuclearNorm - RCLike.re (Pᴴ * witnessMatrix).trace := by
    linarith [hnuc, htrPB]
  have hη'_pos : 0 < witnessMatrix.matrixNuclearNorm - (Pᴴ * witnessMatrix).matrixNuclearNorm := by
    linarith [hnuc, hPB_nuc]
  exact ⟨witnessMatrix, P, Nat.zero_lt_two, hrank, him, hP, hP_ne, hPB_pd, hPB_rank, hres_pos,
    hη_pos, hη'_pos,
    polarFactor_residual_le_sinPrincipalAngleDiag_le_eps Nat.zero_lt_two hrank hP,
    polarFactor_matrixFrobNorm_sub_le_of_posDef Nat.zero_lt_two hrank hP hPB_pd,
    polarFactor_residual_le_sinPrincipalAngleDiag_le_nuclear_eps Nat.zero_lt_two hrank hP,
    polarFactor_mul_polarFactor_sub_le_of_rank_eq Nat.zero_lt_two hrank hP hPB_rank⟩

/-- **Joint complex `ℂ^{3×2}` non-vacuity witness** for the equal-column-space regime: concrete
`B, P₂ : Matrix (Fin 3) (Fin 2) ℂ` with `(B 1 1).im ≠ 0`, `B.rank = 2`, `P₂.IsUnitaryCols`,
`LinearMap.range P₂.toEuclideanLin = LinearMap.range B.polarFactor.toEuclideanLin`,
`(P₂ᴴ * B).rank = 2`, strictly positive factor distance `0 < (P₂ - B.polarFactor).matrixFrobNorm`,
strictly positive trace gap `0 < B.matrixNuclearNorm - RCLike.re (P₂ᴴ * B).trace`, and the
residual, principal-angle, equal-range, and nuclear-gap perturbation bounds holding
simultaneously. -/
theorem polarFactor_same_range_complex_fin_three_witness :
    ∃ B P₂ : Matrix (Fin 3) (Fin 2) ℂ,
      let P_star := B.polarFactor
      let Q₂ := (P₂ᴴ * B).polarFactor
      let η : ℝ := B.matrixNuclearNorm - RCLike.re (P₂ᴴ * B).trace
      let ε : ℝ := Real.sqrt (2 * η / B.minSingularValue)
      let η' : ℝ := B.matrixNuclearNorm - (P₂ᴴ * B).matrixNuclearNorm
      let ε' : ℝ := Real.sqrt (2 * η' / B.minSingularValue)
      0 < (2 : ℕ) ∧
      B.rank = 2 ∧
      (B 1 1).im ≠ 0 ∧
      P₂.IsUnitaryCols ∧
      LinearMap.range P₂.toEuclideanLin = LinearMap.range P_star.toEuclideanLin ∧
      (P₂ᴴ * B).rank = 2 ∧
      0 < (P₂ - P_star).matrixFrobNorm ∧
      0 < η ∧
      ((B - P₂ * (P₂ᴴ * B)).matrixFrobNorm / ‖B‖ ≤
          ((LinearMap.range P₂.toEuclideanLin).sinPrincipalAngleDiag 2
            (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
        ((LinearMap.range P₂.toEuclideanLin).sinPrincipalAngleDiag 2
          (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε) ∧
      ((LinearMap.range P₂.toEuclideanLin).sinPrincipalAngleDiag 2
          (LinearMap.range P_star.toEuclideanLin) = 0 ∧
        (P₂ - P_star).matrixFrobNorm ≤ ε) ∧
      ((B - P₂ * (P₂ᴴ * B)).matrixFrobNorm / ‖B‖ ≤
          ((LinearMap.range P₂.toEuclideanLin).sinPrincipalAngleDiag 2
            (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ∧
        ((LinearMap.range P₂.toEuclideanLin).sinPrincipalAngleDiag 2
          (LinearMap.range P_star.toEuclideanLin)).matrixFrobNorm ≤ ε') ∧
      (P₂ * Q₂ - P_star).matrixFrobNorm ≤
        (1 + 2 * ‖B‖ / (B.minSingularValue + (P₂ᴴ * B).minSingularValue)) * ε' := by
  obtain ⟨hrank, him, hpolar, hnuc, hmin_mod⟩ := witnessMatrix_rank_and_polar
  let W₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun j : Fin 2 ↦ if j = 0 then Complex.I else 1
  have hW₂ : W₂.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W₂]
  let P₂ : Matrix (Fin 3) (Fin 2) ℂ := witnessPolarFactor * W₂
  have hP₂ : P₂.IsUnitaryCols := witnessPolarFactor_isUnitaryCols.mul hW₂
  have hrange : LinearMap.range P₂.toEuclideanLin =
      LinearMap.range witnessMatrix.polarFactor.toEuclideanLin := by
    rw [hpolar]
    exact hW₂.range_toEuclideanLin_mul_right witnessPolarFactor
  have hP₂B_eq : P₂ᴴ * witnessMatrix = W₂ᴴ * witnessModulus := by
    dsimp only [P₂, witnessMatrix]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc witnessPolarFactorᴴ,
      isUnitaryCols_iff.mp witnessPolarFactor_isUnitaryCols, Matrix.one_mul]
  have hP₂B_rank : (P₂ᴴ * witnessMatrix).rank = 2 := by
    have hW₂h : W₂ᴴ.IsUnitaryCols := by
      rw [isUnitaryCols_iff, conjTranspose_conjTranspose]
      exact hW₂.mul_conjTranspose
    have hminW : (P₂ᴴ * witnessMatrix).minSingularValue = 10 := by
      rw [hP₂B_eq, hW₂h.minSingularValue_mul witnessModulus, hmin_mod]
    have hrank' : (P₂ᴴ * witnessMatrix).rank = Fintype.card (Fin 2) :=
      minSingularValue_pos_iff_rank_eq_card.mp (by linarith [hminW])
    simpa only [Fintype.card_fin] using hrank'
  have hdiff_pos : 0 < (P₂ - witnessMatrix.polarFactor).matrixFrobNorm := by
    refine lt_of_le_of_ne (matrixFrobNorm_nonneg _) (Ne.symm (mt matrixFrobNorm_eq_zero_iff.mp ?_))
    rw [hpolar]
    intro hzero
    have h00 := congrArg Complex.im (congrFun (congrFun hzero 0) 0)
    simp [P₂, witnessPolarFactor, W₂, Matrix.mul_apply] at h00
  have hη_pos : 0 < witnessMatrix.matrixNuclearNorm - RCLike.re (P₂ᴴ * witnessMatrix).trace := by
    have htr : RCLike.re (P₂ᴴ * witnessMatrix).trace = 10 := by
      rw [hP₂B_eq, Matrix.trace, map_sum]
      simp [Fin.sum_univ_two, W₂, witnessModulus]
    linarith [hnuc, htr]
  exact ⟨witnessMatrix, P₂, Nat.zero_lt_two, hrank, him, hP₂, hrange, hP₂B_rank, hdiff_pos,
    hη_pos,
    polarFactor_residual_le_sinPrincipalAngleDiag_le_eps Nat.zero_lt_two hrank hP₂,
    polarFactor_matrixFrobNorm_sub_le_eps_of_range_eq Nat.zero_lt_two hrank hP₂ hrange,
    polarFactor_residual_le_sinPrincipalAngleDiag_le_nuclear_eps Nat.zero_lt_two hrank hP₂,
    polarFactor_mul_polarFactor_sub_le_of_rank_eq Nat.zero_lt_two hrank hP₂ hP₂B_rank⟩

end ComplexFinThreeWitnesses

end

end

end Papers.arxiv_2601_04479
