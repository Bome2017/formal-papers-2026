module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Forouhesh, "Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail", arXiv:2607.25664 (v1, 2026),
https://arxiv.org/abs/2607.25664v1. Original paper copyright (c) 2026 Mohammad Forouhesh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_25664.Operators
public import Papers.arxiv_2607_25664.Profiling

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.Compact

/-!
# Support Recovery, Sign Recovery, and Baseline Error Decomposition

Formalization of the smoothing-bias nullspace characterization, spectral restricted-eigenvalue
and support-submatrix helpers, regularity conditions (`AssumptionA`), deterministic primal-dual
witness theorem for the profiled Lasso, isotropic Gaussian effective-noise and smoother
concentration bounds, and the main identifiability and baseline error decomposition theorems from
Mohammad Forouhesh, *Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail* (`arXiv:2607.25664v1`).

## Main declarations

- **Smoothing bias nullspace (`\ref{app:theory-setup}`)**:
  `Papers.arxiv_2607_25664.profileProjSqrt_mulVec_eq_zero_iff`,
  `Papers.arxiv_2607_25664.profileProjSqrt_firstDiff_eq_zero_iff`,
  `Papers.arxiv_2607_25664.profileProjSqrt_secondDiff_eq_zero_iff`.
- **Spectral & support helpers**: `Papers.arxiv_2607_25664.supportSubmatrix`,
  `Papers.arxiv_2607_25664.designColumn`, `Papers.arxiv_2607_25664.restrictSupport`,
  `Papers.arxiv_2607_25664.padSupport`,
  `Papers.arxiv_2607_25664.quadFormLowerBound_iff_forall_eigenvalue_le`,
  `Papers.arxiv_2607_25664.posDef_of_forall_eigenvalue_pos`.
- **Regularity (`\ref{ass:A}`) & witness**: `Papers.arxiv_2607_25664.AssumptionA`,
  `Papers.arxiv_2607_25664.assumptionA_iff`, `Papers.arxiv_2607_25664.AssumptionA.of_quadForm`,
  `Papers.arxiv_2607_25664.lasso_primal_dual_recovery`,
  `Papers.arxiv_2607_25664.effectiveNoise_and_smoother_prob_bound`.
- **Support recovery & baseline error (`\ref{thm:identifiability}`, `\eqref{eq:baseline-bound}`)**:
  `Papers.arxiv_2607_25664.identifiability_and_baseline_error`,
  `Papers.arxiv_2607_25664.identifiability_and_baseline_error_contextModulated`,
  `Papers.arxiv_2607_25664.exists_assumptionA_witness`.

## Source correspondence

Read against `arXiv:2607.25664v1` (`sections/appendix.tex`):
- Subsection `\ref{app:theory-setup}` (lines 199–200): `profileProjSqrt_mulVec_eq_zero_iff`,
  `profileProjSqrt_firstDiff_eq_zero_iff`, `profileProjSqrt_secondDiff_eq_zero_iff`.
- Assumption `\ref{ass:A}` (lines 208–234): `AssumptionA`, `assumptionA_iff`,
  `AssumptionA.of_quadForm`.
- Theorem `\ref{thm:identifiability}` & `\eqref{eq:baseline-bound}` (lines 236–402, Steps 1–4):
  `lasso_primal_dual_recovery`, `effectiveNoise_and_smoother_prob_bound`,
  `identifiability_and_baseline_error`, `identifiability_and_baseline_error_contextModulated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25664

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Smoothing bias nullspace characterization -/

section NullspaceCharacterization

private lemma toEuclideanLin_mul_eq {m k n : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (N : Matrix (Fin k) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i; simp [Matrix.mulVec_mulVec]

/-- Smoothing bias nullspace characterization: for strictly positive smoothing parameter
`0 < lamSmooth`, the smoothing bias `P^{1/2} x` vanishes if and only if `L x = 0`. -/
theorem profileProjSqrt_mulVec_eq_zero_iff {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 < lamSmooth) (x : EuclideanSpace ℝ (Fin T)) :
    (profileProjSqrt L hSmooth.le).toEuclideanLin x = 0 ↔ L.toEuclideanLin x = 0 := by
  constructor
  · intro hPx
    have hP2 : (profileProjMatrix L lamSmooth).toEuclideanLin x = 0 := by
      rw [← profileProjSqrt_mul_self L hSmooth.le, toEuclideanLin_mul_eq, hPx, map_zero]
    have hSx : (smootherMatrix L lamSmooth).toEuclideanLin x = x :=
      (sub_eq_zero.mp (by simpa [profileProjMatrix_def, map_sub] using hP2)).symm
    have hPrior : (1 + lamSmooth • (Lᵀ * L)).toEuclideanLin x = x := by
      calc (1 + lamSmooth • (Lᵀ * L)).toEuclideanLin x
          = (1 + lamSmooth • (Lᵀ * L)).toEuclideanLin
              ((smootherMatrix L lamSmooth).toEuclideanLin x) := by rw [hSx]
        _ = ((1 + lamSmooth • (Lᵀ * L)) * smootherMatrix L lamSmooth).toEuclideanLin x :=
              (toEuclideanLin_mul_eq _ _ x).symm
        _ = x := by rw [one_add_mul_smootherMatrix L hSmooth.le]; simp
    have hLLx : (Lᵀ * L).toEuclideanLin x = 0 := (smul_eq_zero.mp (add_left_cancel (a := x)
      (by simpa [map_add, map_smul] using hPrior))).resolve_left hSmooth.ne'
    have hnorm : ‖L.toEuclideanLin x‖ ^ 2 = 0 := by
      rw [show L.toEuclideanLin x = WithLp.toLp 2 (L *ᵥ x.ofLp) from rfl,
        PaperLib.Matrix.norm_toLp_mulVec_sq]
      change x.ofLp ⬝ᵥ ((Lᵀ * L).toEuclideanLin x).ofLp = 0; rw [hLLx]; simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro hLx
    have hsq := norm_profileProjSqrt_mulVec_sq_le_smooth L hSmooth.le x
    rw [hLx, norm_zero, zero_pow two_ne_zero, mul_zero] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- First-difference nullspace characterization: for `1 ≤ T` and `0 < lamSmooth`,
`P^{1/2} x = 0` under `firstDiffMatrix T` if and only if `x` is constant. -/
theorem profileProjSqrt_firstDiff_eq_zero_iff {T : ℕ} (hT : 1 ≤ T) {lamSmooth : ℝ}
    (hSmooth : 0 < lamSmooth) (x : EuclideanSpace ℝ (Fin T)) :
    (profileProjSqrt (firstDiffMatrix T) hSmooth.le).toEuclideanLin x = 0 ↔
      ∀ i j : Fin T, x i = x j := by
  rw [profileProjSqrt_mulVec_eq_zero_iff (firstDiffMatrix T) hSmooth x,
    ← firstDiffMatrix_mulVec_eq_zero_iff hT x.ofLp]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin (T - 1)) ↦ v i) h,
    fun h ↦ by ext i; exact congr_fun h i⟩

/-- Second-difference nullspace characterization: for `2 ≤ T` and `0 < lamSmooth`,
`P^{1/2} x = 0` under `secondDiffMatrix T` if and only if `x` is affine (`x i = a + b * i`). -/
theorem profileProjSqrt_secondDiff_eq_zero_iff {T : ℕ} (hT : 2 ≤ T) {lamSmooth : ℝ}
    (hSmooth : 0 < lamSmooth) (x : EuclideanSpace ℝ (Fin T)) :
    (profileProjSqrt (secondDiffMatrix T) hSmooth.le).toEuclideanLin x = 0 ↔
      ∃ a b : ℝ, ∀ i : Fin T, x i = a + b * (i : ℝ) := by
  rw [profileProjSqrt_mulVec_eq_zero_iff (secondDiffMatrix T) hSmooth x,
    ← secondDiffMatrix_mulVec_eq_zero_iff hT x.ofLp]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin (T - 2)) ↦ v i) h,
    fun h ↦ by ext i; exact congr_fun h i⟩

end NullspaceCharacterization

/-! ### Spectral minimum eigenvalue and support-submatrix helpers -/

section SpectralAndSupportHelpers

/-- Real Gram matrices `Aᵀ * A` are Hermitian. -/
theorem isHermitian_transpose_mul_self {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) : (Aᵀ * A).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self A

/-- Column submatrix `M_S ∈ ℝ^{T × S}` obtained by restricting columns of `M` to support `S`. -/
def supportSubmatrix {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) (S : Finset (Fin T)) :
    Matrix (Fin T) S ℝ := M.submatrix id Subtype.val

/-- Definitional unfolding of `Papers.arxiv_2607_25664.supportSubmatrix`. -/
theorem supportSubmatrix_def {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) (S : Finset (Fin T)) :
    supportSubmatrix M S = M.submatrix id Subtype.val := rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_25664.supportSubmatrix`. -/
@[simp, grind =] theorem supportSubmatrix_apply {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ)
    (S : Finset (Fin T)) (i : Fin T) (j : S) : supportSubmatrix M S i j = M i j.1 := rfl

/-- `j`-th column of `M` viewed as a vector in `EuclideanSpace ℝ (Fin T)`. -/
def designColumn {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) (j : Fin T) :
    EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun i ↦ M i j

/-- Definitional unfolding of `Papers.arxiv_2607_25664.designColumn`. -/
theorem designColumn_def {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) (j : Fin T) :
    designColumn M j = WithLp.toLp 2 fun i ↦ M i j := rfl

/-- Coordinate evaluation of `Papers.arxiv_2607_25664.designColumn`. -/
@[simp, grind =] theorem designColumn_apply {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) (j i : Fin T) :
    designColumn M j i = M i j := rfl

/-- Restriction of a vector `x ∈ ℝ^T` to the coordinate subset `S`. -/
def restrictSupport {T : ℕ} (S : Finset (Fin T)) (x : EuclideanSpace ℝ (Fin T)) :
    EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦ x i.1

/-- Definitional unfolding of `Papers.arxiv_2607_25664.restrictSupport`. -/
theorem restrictSupport_def {T : ℕ} (S : Finset (Fin T)) (x : EuclideanSpace ℝ (Fin T)) :
    restrictSupport S x = WithLp.toLp 2 fun i : S ↦ x i.1 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2607_25664.restrictSupport`. -/
@[simp, grind =] theorem restrictSupport_apply {T : ℕ} (S : Finset (Fin T))
    (x : EuclideanSpace ℝ (Fin T)) (i : S) : restrictSupport S x i = x i.1 := rfl

/-- Zero-padding of a vector `u ∈ ℝ^S` off `S` into `EuclideanSpace ℝ (Fin T)`. -/
def padSupport {T : ℕ} (S : Finset (Fin T)) (u : EuclideanSpace ℝ S) :
    EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun j : Fin T ↦ if h : j ∈ S then u ⟨j, h⟩ else 0

/-- Definitional unfolding of `Papers.arxiv_2607_25664.padSupport`. -/
theorem padSupport_def {T : ℕ} (S : Finset (Fin T)) (u : EuclideanSpace ℝ S) :
    padSupport S u = WithLp.toLp 2 fun j : Fin T ↦ if h : j ∈ S then u ⟨j, h⟩ else 0 := rfl

/-- Coordinate evaluation of `padSupport` on `j ∈ S`. -/
@[simp, grind =] theorem padSupport_apply_mem {T : ℕ} (S : Finset (Fin T))
    (u : EuclideanSpace ℝ S) {j : Fin T} (hj : j ∈ S) : padSupport S u j = u ⟨j, hj⟩ := by
  change (if h : j ∈ S then u ⟨j, h⟩ else 0) = u ⟨j, hj⟩; split_ifs; rfl

/-- Coordinate evaluation of `padSupport` on `j ∉ S`. -/
@[simp, grind =] theorem padSupport_apply_notMem {T : ℕ} (S : Finset (Fin T))
    (u : EuclideanSpace ℝ S) {j : Fin T} (hj : j ∉ S) : padSupport S u j = 0 := by
  change (if h : j ∈ S then u ⟨j, h⟩ else 0) = 0; split_ifs; rfl

/-- Restricting a zero-padded vector recovers the original vector on `S`. -/
@[simp] theorem restrictSupport_padSupport {T : ℕ} (S : Finset (Fin T)) (u : EuclideanSpace ℝ S) :
    restrictSupport S (padSupport S u) = u := by ext i; simp

/-- Zero-padding the restriction of a vector supported on `S` recovers the original vector. -/
theorem padSupport_restrictSupport {T : ℕ} (S : Finset (Fin T)) {x : EuclideanSpace ℝ (Fin T)}
    (hx : ∀ j : Fin T, j ∉ S → x j = 0) : padSupport S (restrictSupport S x) = x := by
  ext j; by_cases hj : j ∈ S <;> simp [hj, hx]

private lemma sum_dite_mem_support {T : ℕ} (S : Finset (Fin T)) (g : S → ℝ) :
    (∑ j : Fin T, if h : j ∈ S then g ⟨j, h⟩ else 0) = ∑ j : S, g j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : (∑ j ∈ Finset.univ.filter (· ∈ S), if h : j ∈ S then g ⟨j, h⟩ else 0) =
      ∑ j : S, g j := by
    rw [show Finset.univ.filter (· ∈ S) = S by ext j; simp, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · exact False.elim (h j.2)
  have h2 : (∑ j ∈ Finset.univ.filter (· ∉ S), if h : j ∈ S then g ⟨j, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      split_ifs with h
      · exact False.elim ((Finset.mem_filter.mp hj).2 h)
      · rfl
  rw [h1, h2, add_zero]

/-- Zero-padding preserves the Euclidean norm: `‖padSupport S u‖₂ = ‖u‖₂`. -/
theorem norm_padSupport {T : ℕ} (S : Finset (Fin T)) (u : EuclideanSpace ℝ S) :
    ‖padSupport S u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, padSupport_def]
  rw [Finset.sum_congr rfl fun j _ ↦ show (if h : j ∈ S then u ⟨j, h⟩ else 0) ^ 2 =
    if h : j ∈ S then u ⟨j, h⟩ ^ 2 else 0 from by split_ifs <;> simp]
  exact sum_dite_mem_support S (fun j ↦ u j ^ 2)

/-- Applying `supportSubmatrix M S` to `u` agrees with applying `M` to `padSupport S u`. -/
theorem supportSubmatrix_toEuclideanLin_eq {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ)
    (S : Finset (Fin T)) (u : EuclideanSpace ℝ S) :
    (supportSubmatrix M S).toEuclideanLin u = M.toEuclideanLin (padSupport S u) := by
  ext i; change (∑ j : S, M i j.1 * u j) = ∑ j : Fin T, M i j * (if h : j ∈ S then u ⟨j, h⟩ else 0)
  simp_rw [show ∀ j : Fin T, M i j * (if h : j ∈ S then u ⟨j, h⟩ else 0) =
    if h : j ∈ S then M i j * u ⟨j, h⟩ else 0 from fun j ↦ by split_ifs <;> simp]
  exact (sum_dite_mem_support S (fun j ↦ M i j.1 * u j)).symm

private lemma orthonormalBasis_inner_sum_mul_sum {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (c d : ι → ℝ) :
    inner ℝ (∑ i, c i • b i) (∑ j, d j • b j) = ∑ i, c i * d i := by
  classical
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_comm]

/-- Spectral lower-bound equivalence for a real Hermitian matrix `H`: the Rayleigh-quotient lower
bound `∀ u, kappa * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H *ᵥ u)` holds if and only if every eigenvalue of `H`
is at least `kappa`. -/
theorem quadFormLowerBound_iff_forall_eigenvalue_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (kappa : ℝ) :
    (∀ u : n → ℝ, kappa * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H *ᵥ u)) ↔ ∀ i : n, kappa ≤ hH.eigenvalues i := by
  let b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n) := hH.eigenvectorBasis
  constructor
  · intro h i
    have hvv : (⇑(b i)) ⬝ᵥ (⇑(b i)) = 1 := by
      have hinner : inner ℝ (b i) (b i) = 1 := by simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner; simpa using hinner
    have hi := h (⇑(b i))
    rwa [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hvv, mul_one, mul_one] at hi
  · intro h u
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 u
    let c : n → ℝ := fun i ↦ (b.repr x).ofLp i
    have hx_eq : ∑ i, c i • b i = x := b.sum_repr x
    have hHx_eq : H.toEuclideanLin x = ∑ i, (c i * hH.eigenvalues i) • b i := by
      conv_lhs => rw [← hx_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, show H.toEuclideanLin (b i) = hH.eigenvalues i • b i from by
        ext k; exact congr_fun (hH.mulVec_eigenvectorBasis i) k, smul_smul]
    rw [show u ⬝ᵥ u = ∑ i, c i ^ 2 from by
        rw [show u ⬝ᵥ u = inner ℝ (∑ i, c i • b i) (∑ i, c i • b i) from by
          rw [hx_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
          orthonormalBasis_inner_sum_mul_sum b c c]
        exact Finset.sum_congr rfl fun i _ ↦ (sq (c i)).symm,
      show u ⬝ᵥ (H *ᵥ u) = ∑ i, hH.eigenvalues i * c i ^ 2 from by
        rw [show u ⬝ᵥ (H *ᵥ u) =
          inner ℝ (∑ i, c i • b i) (∑ i, (c i * hH.eigenvalues i) • b i) from by
          rw [hx_eq, ← hHx_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct_comm]
          rfl,
          orthonormalBasis_inner_sum_mul_sum b c (fun i ↦ c i * hH.eigenvalues i)]
        exact Finset.sum_congr rfl fun i _ ↦ by ring,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (sq_nonneg (c i))

/-- A real Hermitian matrix whose eigenvalues are all strictly positive is positive definite. -/
theorem posDef_of_forall_eigenvalue_pos {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (hpos : ∀ i : n, 0 < hH.eigenvalues i) :
    H.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hne : (Finset.univ : Finset n).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let kappa : ℝ := Finset.univ.inf' hne hH.eigenvalues
  have hquad := (quadFormLowerBound_iff_forall_eigenvalue_le hH kappa).mpr
    (fun i ↦ Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)) x
  have hxx_pos : 0 < x ⬝ᵥ x := lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀))
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hpos i) hxx_pos) hquad

/-- Contraction preserves column normalization: if every column of `A` has Euclidean norm at most
`1` and `0 ≤ lamSmooth`, then every column of `M = P^{1/2} A` has Euclidean norm at most `1`. -/
theorem colNorm_profiledDesign_le {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (hCol : ∀ j : Fin T, ‖designColumn A j‖ ≤ 1) (j : Fin T) :
    ‖designColumn (profiledDesign A L hSmooth) j‖ ≤ 1 := by
  rw [show designColumn (profiledDesign A L hSmooth) j =
    (profileProjSqrt L hSmooth).toEuclideanLin (designColumn A j) from by
    ext i; simp [profiledDesign_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]]
  exact (norm_profileProjSqrt_mulVec_le L hSmooth (designColumn A j)).trans (hCol j)

end SpectralAndSupportHelpers

/-! ### Regularity conditions (`ass:A`) -/

section RegularityAssumptions

/-- Regularity assumptions governing the profiled Lasso and baseline error decomposition:
`(A1)` approximate smoothness `‖L xBaseStar‖₂ ≤ epsL`, `(A2)` column normalization
`‖M_j‖₂ ≤ 1`, `(A3)` mutual incoherence `max_{j ∉ S} ‖(M_Sᵀ M_S)⁻¹ M_Sᵀ M_j‖₁ ≤ 1 - gamma`,
`(A4)` restricted eigenvalue `λ_min(M_Sᵀ M_S) ≥ kappa > 0`, and `(A5)` regularization level
`lam1 ≥ (4 / gamma) * (2 * sigma * √(log T) + √lamSmooth * epsL)`. -/
structure AssumptionA {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T)) (S : Finset (Fin T))
    (lamSmooth lam1 sigma epsL gamma kappa : ℝ) : Prop where
  smooth_pos : 0 < lamSmooth
  sparse_pos : 0 < lam1
  sigma_nonneg : 0 ≤ sigma
  gamma_mem : gamma ∈ Set.Ioc (0 : ℝ) 1
  kappa_pos : 0 < kappa
  support_sub : ∀ j : Fin T, j ∉ S → xSpecStar j = 0
  a1_smooth : ‖L.toEuclideanLin xBaseStar‖ ≤ epsL
  a2_colNorm : ∀ j : Fin T, ‖designColumn (profiledDesign A L smooth_pos.le) j‖ ≤ 1
  a3_incoherence : ∀ j : Fin T, j ∉ S →
    ∑ i : S, |(((supportSubmatrix (profiledDesign A L smooth_pos.le) S)ᵀ *
        supportSubmatrix (profiledDesign A L smooth_pos.le) S)⁻¹ *ᵥ
      ((supportSubmatrix (profiledDesign A L smooth_pos.le) S)ᵀ *ᵥ
        (designColumn (profiledDesign A L smooth_pos.le) j).ofLp)) i| ≤ 1 - gamma
  a4_restrictedEig : ∀ i : S, kappa ≤ (isHermitian_transpose_mul_self
    (supportSubmatrix (profiledDesign A L smooth_pos.le) S)).eigenvalues i
  a5_regLevel : (4 / gamma) * (2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL) ≤ lam1

/-- Unfolding equivalence for `Papers.arxiv_2607_25664.AssumptionA`. -/
theorem assumptionA_iff {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T)) (S : Finset (Fin T))
    (lamSmooth lam1 sigma epsL gamma kappa : ℝ) :
    AssumptionA A L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa ↔
      ∃ hSmooth : 0 < lamSmooth, 0 < lam1 ∧ 0 ≤ sigma ∧ gamma ∈ Set.Ioc (0 : ℝ) 1 ∧
        0 < kappa ∧ (∀ j : Fin T, j ∉ S → xSpecStar j = 0) ∧
        ‖L.toEuclideanLin xBaseStar‖ ≤ epsL ∧
        (∀ j : Fin T, ‖designColumn (profiledDesign A L hSmooth.le) j‖ ≤ 1) ∧
        (∀ j : Fin T, j ∉ S →
          ∑ i : S, |(((supportSubmatrix (profiledDesign A L hSmooth.le) S)ᵀ *
              supportSubmatrix (profiledDesign A L hSmooth.le) S)⁻¹ *ᵥ
            ((supportSubmatrix (profiledDesign A L hSmooth.le) S)ᵀ *ᵥ
              (designColumn (profiledDesign A L hSmooth.le) j).ofLp)) i| ≤ 1 - gamma) ∧
        (∀ i : S, kappa ≤ (isHermitian_transpose_mul_self
          (supportSubmatrix (profiledDesign A L hSmooth.le) S)).eigenvalues i) ∧
        (4 / gamma) * (2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL) ≤ lam1 :=
  ⟨fun h ↦ ⟨h.smooth_pos, h.sparse_pos, h.sigma_nonneg, h.gamma_mem, h.kappa_pos, h.support_sub,
      h.a1_smooth, h.a2_colNorm, h.a3_incoherence, h.a4_restrictedEig, h.a5_regLevel⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- Construct `AssumptionA` from a quadratic-form restricted eigenvalue bound on `M_Sᵀ * M_S`. -/
theorem AssumptionA.of_quadForm {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T))
    (S : Finset (Fin T)) (lamSmooth lam1 sigma epsL gamma kappa : ℝ)
    (hSmooth : 0 < lamSmooth) (hSparse : 0 < lam1) (hSigma : 0 ≤ sigma)
    (hGamma : gamma ∈ Set.Ioc (0 : ℝ) 1) (hKappa : 0 < kappa)
    (hSupp : ∀ j : Fin T, j ∉ S → xSpecStar j = 0) (hA1 : ‖L.toEuclideanLin xBaseStar‖ ≤ epsL)
    (hA2 : ∀ j : Fin T, ‖designColumn (profiledDesign A L hSmooth.le) j‖ ≤ 1)
    (hA3 : ∀ j : Fin T, j ∉ S →
      ∑ i : S, |(((supportSubmatrix (profiledDesign A L hSmooth.le) S)ᵀ *
          supportSubmatrix (profiledDesign A L hSmooth.le) S)⁻¹ *ᵥ
        ((supportSubmatrix (profiledDesign A L hSmooth.le) S)ᵀ *ᵥ
          (designColumn (profiledDesign A L hSmooth.le) j).ofLp)) i| ≤ 1 - gamma)
    (hA4 : ∀ u : S → ℝ, kappa * (u ⬝ᵥ u) ≤ u ⬝ᵥ (((supportSubmatrix (profiledDesign A L
      hSmooth.le) S)ᵀ * supportSubmatrix (profiledDesign A L hSmooth.le) S) *ᵥ u))
    (hA5 : (4 / gamma) * (2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL) ≤ lam1) :
    AssumptionA A L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa :=
  ⟨hSmooth, hSparse, hSigma, hGamma, hKappa, hSupp, hA1, hA2, hA3,
    (quadFormLowerBound_iff_forall_eigenvalue_le (isHermitian_transpose_mul_self
      (supportSubmatrix (profiledDesign A L hSmooth.le) S)) kappa).mp hA4, hA5⟩

/-- Quadratic-form restricted eigenvalue bound extracted from `AssumptionA`. -/
theorem AssumptionA.quadForm_le {T m : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    {L : Matrix (Fin m) (Fin T) ℝ} {xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T)}
    {S : Finset (Fin T)} {lamSmooth lam1 sigma epsL gamma kappa : ℝ}
    (hA : AssumptionA A L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa)
    (u : S → ℝ) :
    kappa * (u ⬝ᵥ u) ≤ u ⬝ᵥ (((supportSubmatrix (profiledDesign A L hA.smooth_pos.le) S)ᵀ *
      supportSubmatrix (profiledDesign A L hA.smooth_pos.le) S) *ᵥ u) :=
  (quadFormLowerBound_iff_forall_eigenvalue_le (isHermitian_transpose_mul_self
    (supportSubmatrix (profiledDesign A L hA.smooth_pos.le) S)) kappa).mpr hA.a4_restrictedEig u

end RegularityAssumptions

/-! ### Deterministic primal-dual witness recovery (`Step 3`) -/

section PrimalDualWitness

private lemma norm_le_sum_abs_euclidean {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ≤ ∑ i : ι, |u i| := by
  refine (sq_le_sq₀ (norm_nonneg u) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons ha, Finset.sum_cons ha, add_sq]
    linarith [show 0 ≤ 2 * |u a| * ∑ x ∈ s, |u x| by positivity]

private lemma inner_designColumn_eq {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) (j : Fin T)
    (v : EuclideanSpace ℝ (Fin T)) : inner ℝ (designColumn M j) v = (Mᵀ *ᵥ v.ofLp) j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp [Matrix.mulVec, dotProduct]

private lemma supportSubmatrix_transpose_mulVec_apply {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ)
    (S : Finset (Fin T)) (v : EuclideanSpace ℝ (Fin T)) (i : S) :
    ((supportSubmatrix M S)ᵀ *ᵥ v.ofLp) i = inner ℝ (designColumn M i.1) v := by
  rw [inner_designColumn_eq]; simp [Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_eq_sum_designColumn {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ)
    (r d : EuclideanSpace ℝ (Fin T)) :
    inner ℝ r (M.toEuclideanLin d) = ∑ j : Fin T, inner ℝ (designColumn M j) r * d j := by
  rw [show inner ℝ r (M.toEuclideanLin d) = ∑ i : Fin T, r i * ∑ j : Fin T, M i j * d j from by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [Matrix.mulVec, dotProduct]]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ i : Fin T, r i * (M i j * d j)
      = (∑ i : Fin T, Mᵀ j i * r i) * d j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]; ring
    _ = inner ℝ (designColumn M j) r * d j := by rw [inner_designColumn_eq]; rfl

private lemma sign_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) : Real.sign a = Real.sign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg hb, abs_lt] at h; rw [Real.sign_of_neg (by linarith), Real.sign_of_neg hb]
  · simp only [sub_zero, abs_zero] at h; exact False.elim ((abs_nonneg a).not_gt h)
  · rw [abs_of_pos hb, abs_lt] at h; rw [Real.sign_of_pos (by linarith), Real.sign_of_pos hb]

private lemma pos_of_quadratic_nonneg_small (a c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ t : ℝ, 0 < t → t < δ → 0 ≤ t * c + t ^ 2 * a) : 0 ≤ c := by
  by_contra! hlt
  let M0 : ℝ := |a| + 1; have hM0_pos : 0 < M0 := by positivity
  let t : ℝ := min (δ / 2) ((-c) / (2 * M0))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos (neg_pos.mpr hlt) (by positivity))
  have hstep := hc t ht_pos ((min_le_left _ _).trans_lt (by linarith))
  have hle1 : t * a ≤ t * M0 :=
    mul_le_mul_of_nonneg_left ((le_abs_self a).trans (by dsimp [M0]; linarith)) ht_pos.le
  have hle2 : t * M0 ≤ (-c) / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    hM0_pos.le).trans_eq (by field_simp [hM0_pos.ne'])
  have hsq_le : t ^ 2 * a ≤ t * ((-c) / 2) := (by ring : t ^ 2 * a = t * (t * a)) ▸
    (mul_le_mul_of_nonneg_left hle1 ht_pos.le).trans (mul_le_mul_of_nonneg_left hle2 ht_pos.le)
  linarith [show t * (c / 2) < 0 from mul_neg_of_pos_of_neg ht_pos (by linarith)]

private lemma exists_kkt_restricted_minimizer {T : ℕ}
    (y : EuclideanSpace ℝ (Fin T)) (M : Matrix (Fin T) (Fin T) ℝ)
    (S : Finset (Fin T)) {lam1 : ℝ} (hSparse : 0 < lam1) :
    ∃ (uHat : EuclideanSpace ℝ S) (z_S : S → ℝ),
      (∀ i : S, |z_S i| ≤ 1) ∧ (∀ i : S, z_S i * uHat i = |uHat i|) ∧
      2 * ((supportSubmatrix M S)ᵀ *ᵥ
        ((supportSubmatrix M S).toEuclideanLin uHat - y).ofLp) + lam1 • z_S = 0 := by
  let M_S : Matrix (Fin T) S ℝ := supportSubmatrix M S
  let f : EuclideanSpace ℝ S → ℝ :=
    fun u ↦ ‖y - M_S.toEuclideanLin u‖ ^ 2 + lam1 * ∑ i : S, |u i|
  have hsum_cont : ∀ s : Finset S, Continuous fun u : EuclideanSpace ℝ S ↦ ∑ i ∈ s, |u i| :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact Continuous.add (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : S ↦ ℝ) a)) ih
  have hf_cont : Continuous f :=
    ((continuous_const.sub M_S.toEuclideanLin.continuous_of_finiteDimensional).norm).pow 2 |>.add
      (continuous_const.mul (hsum_cont Finset.univ))
  let R : ℝ := (f 0 + 1) / lam1
  have h0_mem : (0 : EuclideanSpace ℝ S) ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) R := by
    simpa [Metric.mem_closedBall, dist_self] using
      (div_pos (add_pos_of_nonneg_of_pos (by dsimp [f]; positivity) zero_lt_one) hSparse).le
  obtain ⟨uHat, _, huHat_ball⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ S) R).exists_isMinOn
    ⟨0, h0_mem⟩ hf_cont.continuousOn
  have huHat_min : ∀ u : EuclideanSpace ℝ S, f uHat ≤ f u := fun u ↦ by
    by_cases hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ S) R
    · exact huHat_ball hu
    · exact (huHat_ball h0_mem).trans (by
        linarith [show f 0 + 1 = lam1 * R from by dsimp [R]; field_simp [hSparse.ne'],
          mul_lt_mul_of_pos_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hu :
            R < ‖u‖) hSparse,
          mul_le_mul_of_nonneg_left (norm_le_sum_abs_euclidean u) hSparse.le,
          show lam1 * ∑ i : S, |u i| ≤ f u from by
            dsimp [f]; linarith [sq_nonneg ‖y - M_S.toEuclideanLin u‖]])
  let r : EuclideanSpace ℝ (Fin T) := M_S.toEuclideanLin uHat - y
  let mCol : S → EuclideanSpace ℝ (Fin T) :=
    fun i ↦ M_S.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
  have hquad_step : ∀ (i : S) (t : ℝ),
      0 ≤ 2 * t * inner ℝ r (mCol i) + t ^ 2 * ‖mCol i‖ ^ 2 +
        lam1 * (|uHat i + t| - |uHat i|) := fun i t ↦ by
    have hmin := huHat_min (uHat + t • EuclideanSpace.single i (1 : ℝ))
    have hrest : (∑ j ∈ Finset.univ.erase i, |(uHat + t • EuclideanSpace.single i (1 : ℝ)) j|) =
        ∑ j ∈ Finset.univ.erase i, |uHat j| :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    dsimp only [f] at hmin
    rw [show ‖y - M_S.toEuclideanLin uHat‖ ^ 2 = ‖r‖ ^ 2 from by
      rw [show y - M_S.toEuclideanLin uHat = -r by simp [r], norm_neg],
      show ‖y - M_S.toEuclideanLin (uHat + t • EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
        ‖r‖ ^ 2 + 2 * t * inner ℝ r (mCol i) + t ^ 2 * ‖mCol i‖ ^ 2 from by
        rw [show y - M_S.toEuclideanLin (uHat + t • EuclideanSpace.single i (1 : ℝ)) =
          -(r + t • mCol i) from by simp only [r, mCol, map_add, map_smul]; abel,
          norm_neg, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]; ring,
      show (∑ j : S, |(uHat + t • EuclideanSpace.single i (1 : ℝ)) j|) =
        (∑ j : S, |uHat j|) + (|uHat i + t| - |uHat i|) from by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun j ↦ |uHat j|) (Finset.mem_univ i), hrest]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ↓reduceIte, mul_one]; ring] at hmin
    linarith
  have hbound_dir : ∀ (i : S) (s : ℝ), s ^ 2 = 1 → 0 ≤ s * (2 * inner ℝ r (mCol i)) + lam1 :=
    fun i s hs2 ↦ pos_of_quadratic_nonneg_small (‖mCol i‖ ^ 2)
      (s * (2 * inner ℝ r (mCol i)) + lam1) zero_lt_one fun t ht _ ↦ by
      have habs_s : |s| = 1 := by rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;> norm_num
      have habs : |uHat i + s * t| - |uHat i| ≤ t := by
        have htri := abs_add_le (uHat i) (s * t)
        rw [abs_mul, habs_s, one_mul, abs_of_pos ht] at htri; linarith
      have hs := hquad_step i (s * t)
      rw [show (s * t) ^ 2 = t ^ 2 by rw [mul_pow, hs2, one_mul]] at hs
      nlinarith [mul_le_mul_of_nonneg_left habs hSparse.le]
  have hcomp_dir : ∀ (i : S) (s δ : ℝ), s ^ 2 = 1 → 0 < δ →
      (∀ t : ℝ, 0 < t → t < δ → |uHat i + s * t| - |uHat i| = -t) →
      0 ≤ s * (2 * inner ℝ r (mCol i)) - lam1 := fun i s δ hs2 hδ hdiff ↦
    pos_of_quadratic_nonneg_small (‖mCol i‖ ^ 2) (s * (2 * inner ℝ r (mCol i)) - lam1)
      hδ fun t ht ht_ub ↦ by
      have hs := hquad_step i (s * t)
      rw [hdiff t ht ht_ub, show (s * t) ^ 2 = t ^ 2 by rw [mul_pow, hs2, one_mul]] at hs
      nlinarith
  let z_S : S → ℝ := fun i ↦ -2 * inner ℝ r (mCol i) / lam1
  refine ⟨uHat, z_S, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hub := hbound_dir i (-1) (by norm_num); have hlb := hbound_dir i 1 (by norm_num)
    rw [abs_le, le_div_iff₀ hSparse, div_le_iff₀ hSparse]; exact ⟨by linarith, by linarith⟩
  · rcases lt_trichotomy (uHat i) 0 with hi_neg | hi_zero | hi_pos
    · have h1 := hcomp_dir i 1 (-uHat i) (by norm_num) (neg_pos.mpr hi_neg) fun t ht _ ↦ by
        rw [one_mul, abs_of_neg (by linarith), abs_of_neg hi_neg]; ring
      have h2 := hbound_dir i (-1) (by norm_num)
      rw [show z_S i = -1 from by dsimp [z_S]; field_simp [hSparse.ne']; linarith,
        abs_of_neg hi_neg]; ring
    · rw [hi_zero, mul_zero, abs_zero]
    · have h1 := hbound_dir i 1 (by norm_num)
      have h2 := hcomp_dir i (-1) (uHat i) (by norm_num) hi_pos fun t ht _ ↦ by
        rw [neg_one_mul, abs_of_pos (by linarith), abs_of_pos hi_pos]; ring
      rw [show z_S i = 1 from by dsimp [z_S]; field_simp [hSparse.ne']; linarith,
        one_mul, abs_of_pos hi_pos]
  · ext i
    have hdot : (M_Sᵀ *ᵥ r.ofLp) i = inner ℝ r (mCol i) := by
      rw [show mCol i = designColumn M i.1 from by
        ext k; simp [mCol, M_S, Matrix.mulVec, dotProduct, Pi.single_apply],
        supportSubmatrix_transpose_mulVec_apply, real_inner_comm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change 2 * (M_Sᵀ *ᵥ r.ofLp) i + lam1 * z_S i = 0
    rw [hdot]; dsimp [z_S]; field_simp [hSparse.ne']; ring

private lemma lasso_excess_loss_lower_bound {T : ℕ} (y : EuclideanSpace ℝ (Fin T))
    (M : Matrix (Fin T) (Fin T) ℝ) (S : Finset (Fin T)) {lam1 : ℝ} (hSparse : 0 < lam1)
    (uHat : EuclideanSpace ℝ S) (z_S : S → ℝ) (hz_norm : ∀ i : S, |z_S i| ≤ 1)
    (hz_comp : ∀ i : S, z_S i * uHat i = |uHat i|)
    (hkkt : 2 * ((supportSubmatrix M S)ᵀ *ᵥ (M.toEuclideanLin (padSupport S uHat) - y).ofLp) +
      lam1 • z_S = 0) (d : EuclideanSpace ℝ (Fin T)) :
    ‖M.toEuclideanLin d‖ ^ 2 + ∑ j ∈ Finset.univ.filter (· ∉ S), (lam1 - |2 * inner ℝ
        (designColumn M j) (M.toEuclideanLin (padSupport S uHat) - y)|) * |d j| ≤
      profiledLassoObjective y M lam1 (padSupport S uHat + d) -
        profiledLassoObjective y M lam1 (padSupport S uHat) := by
  let xHat : EuclideanSpace ℝ (Fin T) := padSupport S uHat
  let g : Fin T → ℝ := fun j ↦ 2 * inner ℝ (designColumn M j) (M.toEuclideanLin xHat - y)
  have hg_mem : ∀ i : S, g i.1 = -lam1 * z_S i := fun i ↦ by
    have hi := congr_fun hkkt i
    change 2 * ((supportSubmatrix M S)ᵀ *ᵥ (M.toEuclideanLin xHat - y).ofLp) i +
      lam1 * z_S i = 0 at hi
    rw [supportSubmatrix_transpose_mulVec_apply] at hi; dsimp [g]; linarith
  have hquad_diff : ‖y - M.toEuclideanLin (xHat + d)‖ ^ 2 - ‖y - M.toEuclideanLin xHat‖ ^ 2 =
      (∑ j : Fin T, g j * d j) + ‖M.toEuclideanLin d‖ ^ 2 := by
    rw [show y - M.toEuclideanLin (xHat + d) = -((M.toEuclideanLin xHat - y) + M.toEuclideanLin d)
      from by rw [map_add]; abel, norm_neg, norm_add_sq_real,
      show ‖y - M.toEuclideanLin xHat‖ ^ 2 = ‖M.toEuclideanLin xHat - y‖ ^ 2 from by
        rw [← norm_neg (M.toEuclideanLin xHat - y), neg_sub],
      inner_toEuclideanLin_eq_sum_designColumn,
      show (2 * ∑ j : Fin T, inner ℝ (designColumn M j) (M.toEuclideanLin xHat - y) * d j) =
        ∑ j : Fin T, g j * d j from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring]; ring
  have hmem_nonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (· ∈ S),
      (g j * d j + lam1 * (|(xHat + d) j| - |xHat j|)) :=
    Finset.sum_nonneg fun j hj ↦ by
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).2
      let i : S := ⟨j, hjS⟩
      have hle_abs : z_S i * (uHat i + d j) ≤ |uHat i + d j| := (le_abs_self _).trans (by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hz_norm i) (abs_nonneg _)).trans_eq
          (one_mul _))
      rw [show g j * d j + lam1 * (|(xHat + d) j| - |xHat j|) =
        lam1 * (|uHat i + d j| - z_S i * (uHat i + d j)) from by
        change g j * d j + lam1 * (|xHat j + d j| - |xHat j|) = _
        rw [hg_mem i, padSupport_apply_mem S uHat hjS, ← hz_comp i]; ring]
      exact mul_nonneg hSparse.le (sub_nonneg.mpr hle_abs)
  have hnotMem_ge : (∑ j ∈ Finset.univ.filter (· ∉ S), (lam1 - |g j|) * |d j|) ≤
      ∑ j ∈ Finset.univ.filter (· ∉ S), (g j * d j + lam1 * (|(xHat + d) j| - |xHat j|)) :=
    Finset.sum_le_sum fun j hj ↦ by
      have hjS : j ∉ S := (Finset.mem_filter.mp hj).2
      have hgd : -(|g j| * |d j|) ≤ g j * d j := by
        have h := neg_abs_le (g j * d j); rwa [abs_mul] at h
      rw [show |(xHat + d) j| - |xHat j| = |d j| from by
        change |xHat j + d j| - |xHat j| = |d j|
        rw [padSupport_apply_notMem S uHat hjS, zero_add, abs_zero, sub_zero]]; linarith
  rw [profiledLassoObjective_def, profiledLassoObjective_def]
  have hsum_split : (∑ j : Fin T, (g j * d j + lam1 * (|(xHat + d) j| - |xHat j|))) =
      (∑ j : Fin T, g j * d j) +
        lam1 * ((∑ j : Fin T, |(xHat + d) j|) - ∑ j : Fin T, |xHat j|) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
    (fun j ↦ g j * d j + lam1 * (|(xHat + d) j| - |xHat j|))).symm
  dsimp [g] at hmem_nonneg hnotMem_ge hsum_split hpart ⊢; linarith

private lemma abs_sub_half_mul_le {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ 1) (hd : 0 < d) :
    |a - d * b| ≤ c + d := by
  have hdb : |d * b| ≤ d := by
    rw [abs_mul, abs_of_pos hd]; exact (mul_le_mul_of_nonneg_left hb hd.le).trans_eq (mul_one d)
  exact (abs_sub a (d * b)).trans (by linarith)

private lemma dual_feasibility_off_support {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ)
    (S : Finset (Fin T)) (G : Matrix S S ℝ) (hG_inv_symm : ∀ u v : S → ℝ, u ⬝ᵥ (G⁻¹ *ᵥ v) =
      (G⁻¹ *ᵥ u) ⬝ᵥ v) (w : EuclideanSpace ℝ (Fin T)) (z_S : S → ℝ) (Δ : S → ℝ)
    {lam1 gamma : ℝ} (hSparse : 0 < lam1) (hGamma : gamma ∈ Set.Ioc (0 : ℝ) 1)
    (hz_norm : ∀ i : S, |z_S i| ≤ 1) (hNoise : ∀ j : Fin T, |inner ℝ (designColumn M j) w| ≤
      gamma * lam1 / 4) (hΔ_eq : Δ = G⁻¹ *ᵥ ((supportSubmatrix M S)ᵀ *ᵥ w.ofLp - (lam1 / 2) • z_S))
    (hIncoh : ∀ j : Fin T, j ∉ S → ∑ i : S, |(G⁻¹ *ᵥ ((supportSubmatrix M S)ᵀ *ᵥ
      (designColumn M j).ofLp)) i| ≤ 1 - gamma) {j : Fin T} (hj : j ∉ S) :
    |2 * inner ℝ (designColumn M j)
        ((supportSubmatrix M S).toEuclideanLin (WithLp.toLp 2 Δ) - w)| < lam1 := by
  let M_S : Matrix (Fin T) S ℝ := supportSubmatrix M S
  let rhs : S → ℝ := M_Sᵀ *ᵥ w.ofLp - (lam1 / 2) • z_S
  have hrhs_bound : ∀ i : S, |rhs i| ≤ gamma * lam1 / 4 + lam1 / 2 := fun i ↦ by
    dsimp [rhs]; rw [supportSubmatrix_transpose_mulVec_apply]
    exact abs_sub_half_mul_le (hNoise i.1) (hz_norm i) (by positivity)
  let a_j : S → ℝ := G⁻¹ *ᵥ (M_Sᵀ *ᵥ (designColumn M j).ofLp)
  have hinner_eq : inner ℝ (designColumn M j) (M_S.toEuclideanLin (WithLp.toLp 2 Δ) - w) =
      a_j ⬝ᵥ rhs - inner ℝ (designColumn M j) w := by
    rw [show inner ℝ (designColumn M j) (M_S.toEuclideanLin (WithLp.toLp 2 Δ) - w) =
      (designColumn M j).ofLp ⬝ᵥ (M_S *ᵥ Δ - w.ofLp) from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl,
      dotProduct_sub, show (designColumn M j).ofLp ⬝ᵥ (M_S *ᵥ Δ) =
        (M_Sᵀ *ᵥ (designColumn M j).ofLp) ⬝ᵥ Δ from by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm],
      show (M_Sᵀ *ᵥ (designColumn M j).ofLp) ⬝ᵥ Δ = a_j ⬝ᵥ rhs from by rw [hΔ_eq, hG_inv_symm],
      show (designColumn M j).ofLp ⬝ᵥ w.ofLp = inner ℝ (designColumn M j) w from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
  have hdot_le : |a_j ⬝ᵥ rhs| ≤ (1 - gamma) * (gamma * lam1 / 4 + lam1 / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ i : S, |a_j i * rhs i|
          = ∑ i : S, |a_j i| * |rhs i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : S, |a_j i| * (gamma * lam1 / 4 + lam1 / 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrhs_bound i) (abs_nonneg _)
        _ = (∑ i : S, |a_j i|) * (gamma * lam1 / 4 + lam1 / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - gamma) * (gamma * lam1 / 4 + lam1 / 2) :=
            mul_le_mul_of_nonneg_right (hIncoh j hj) (by have := hGamma.1; positivity))
  have hgj_le : |2 * inner ℝ (designColumn M j) (M_S.toEuclideanLin (WithLp.toLp 2 Δ) - w)| ≤
      lam1 * (1 - gamma ^ 2 / 2) := by
    rw [hinner_eq, mul_sub]
    calc |2 * (a_j ⬝ᵥ rhs) - 2 * inner ℝ (designColumn M j) w|
        ≤ 2 * |a_j ⬝ᵥ rhs| + 2 * |inner ℝ (designColumn M j) w| := by
          simpa [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using
            abs_sub (2 * (a_j ⬝ᵥ rhs)) (2 * inner ℝ (designColumn M j) w)
      _ ≤ 2 * ((1 - gamma) * (gamma * lam1 / 4 + lam1 / 2)) + 2 * (gamma * lam1 / 4) := by
          gcongr; exact hNoise j
      _ = lam1 * (1 - gamma ^ 2 / 2) := by ring
  exact lt_of_le_of_lt hgj_le (by
    have hpos : 0 < gamma ^ 2 / 2 := div_pos (sq_pos_of_pos hGamma.1) zero_lt_two; nlinarith)

private lemma lasso_support_l2_bound {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ)
    (S : Finset (Fin T)) (w : EuclideanSpace ℝ (Fin T)) (z_S : S → ℝ) (uDiff : EuclideanSpace ℝ S)
    {lam1 gamma kappa : ℝ} (hSparse : 0 < lam1) (hGamma : gamma ∈ Set.Ioc (0 : ℝ) 1)
    (hKappa : 0 < kappa) (hz_norm : ∀ i : S, |z_S i| ≤ 1) (hNoise : ∀ j : Fin T,
      |inner ℝ (designColumn M j) w| ≤ gamma * lam1 / 4) (hRE : ∀ u : S → ℝ, kappa * (u ⬝ᵥ u) ≤
      u ⬝ᵥ (((supportSubmatrix M S)ᵀ * supportSubmatrix M S) *ᵥ u))
    (hkkt_eq : ((supportSubmatrix M S)ᵀ * supportSubmatrix M S) *ᵥ uDiff.ofLp =
      (supportSubmatrix M S)ᵀ *ᵥ w.ofLp - (lam1 / 2) • z_S) :
    ‖uDiff‖ ≤ 2 * lam1 * √(S.card : ℝ) / kappa := by
  let M_S : Matrix (Fin T) S ℝ := supportSubmatrix M S
  let rhs : S → ℝ := M_Sᵀ *ᵥ w.ofLp - (lam1 / 2) • z_S
  have hrhs_bound : ∀ i : S, |rhs i| ≤ (3 / 4 : ℝ) * lam1 := fun i ↦ by
    dsimp [rhs]; rw [supportSubmatrix_transpose_mulVec_apply]
    have h1 := abs_sub_half_mul_le (hNoise i.1) (hz_norm i) (by positivity : 0 < lam1 / 2)
    linarith [show gamma * lam1 / 4 ≤ lam1 / 4 by nlinarith [hGamma.2]]
  have hcs : uDiff.ofLp ⬝ᵥ rhs ≤ ‖uDiff‖ * ((3 / 4 : ℝ) * lam1 * √(S.card : ℝ)) := by
    calc uDiff.ofLp ⬝ᵥ rhs ≤ ∑ i : S, |uDiff.ofLp i| * |rhs i| :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i : S, |uDiff.ofLp i| * ((3 / 4 : ℝ) * lam1) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrhs_bound i) (abs_nonneg _)
      _ = (∑ i : S, |uDiff.ofLp i| * 1) * ((3 / 4 : ℝ) * lam1) := by rw [← Finset.sum_mul]; simp
      _ ≤ (√(∑ i : S, |uDiff.ofLp i| ^ 2) * √(∑ _i : S, (1 : ℝ) ^ 2)) * ((3 / 4 : ℝ) * lam1) := by
          gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |uDiff.ofLp i|) fun _ ↦ 1
      _ = ‖uDiff‖ * ((3 / 4 : ℝ) * lam1 * √(S.card : ℝ)) := by
          rw [show √(∑ i : S, |uDiff.ofLp i| ^ 2) = ‖uDiff‖ by rw [EuclideanSpace.norm_eq]; simp,
            show √(∑ _i : S, (1 : ℝ) ^ 2) = √(S.card : ℝ) by simp]; ring
  have hnorm_le : ‖uDiff‖ ≤ (3 / 4 : ℝ) * lam1 * √(S.card : ℝ) / kappa := by
    rcases eq_or_lt_of_le (norm_nonneg uDiff) with h0 | hpos
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hKappa]
      refine le_of_mul_le_mul_left ?_ hpos
      calc ‖uDiff‖ * (‖uDiff‖ * kappa) = kappa * (uDiff.ofLp ⬝ᵥ uDiff.ofLp) := by
            rw [show uDiff.ofLp ⬝ᵥ uDiff.ofLp = ‖uDiff‖ ^ 2 from by
              rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]]; ring
        _ ≤ uDiff.ofLp ⬝ᵥ ((M_Sᵀ * M_S) *ᵥ uDiff.ofLp) := hRE uDiff.ofLp
        _ = uDiff.ofLp ⬝ᵥ rhs := by rw [hkkt_eq]
        _ ≤ ‖uDiff‖ * ((3 / 4 : ℝ) * lam1 * √(S.card : ℝ)) := hcs
  exact hnorm_le.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) hKappa.le)

/-- **Deterministic Primal-Dual Witness Recovery (`Step 3`)**: under `0 < lam1`, mutual incoherence
`(1 - gamma)` with `gamma ∈ (0, 1]`, restricted eigenvalue `kappa > 0` on `S`, and effective-noise
bound `‖Mᵀ w‖_∞ ≤ gamma * lam1 / 4`, the profiled Lasso admits a unique global minimizer `xSpecHat`
supported on `S`, satisfies `‖xSpecHat_S - xSpecStar_S‖₂ ≤ 2 * lam1 * √|S| / kappa`, and recovers
all signs under the `β`-min condition. -/
theorem lasso_primal_dual_recovery {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ)
    (xSpecStar w : EuclideanSpace ℝ (Fin T)) (S : Finset (Fin T)) {lam1 gamma kappa : ℝ}
    (hSparse : 0 < lam1) (hGamma : gamma ∈ Set.Ioc (0 : ℝ) 1) (hKappa : 0 < kappa)
    (hSupp : ∀ j : Fin T, j ∉ S → xSpecStar j = 0)
    (hIncoh : ∀ j : Fin T, j ∉ S → ∑ i : S, |(((supportSubmatrix M S)ᵀ *
      supportSubmatrix M S)⁻¹ *ᵥ ((supportSubmatrix M S)ᵀ *ᵥ (designColumn M j).ofLp)) i| ≤
      1 - gamma)
    (hRE : ∀ u : S → ℝ,
      kappa * (u ⬝ᵥ u) ≤ u ⬝ᵥ (((supportSubmatrix M S)ᵀ * supportSubmatrix M S) *ᵥ u))
    (hNoise : ∀ j : Fin T, |inner ℝ (designColumn M j) w| ≤ gamma * lam1 / 4) :
    (∃! xSpecHat, IsMinOn (profiledLassoObjective (M.toEuclideanLin xSpecStar + w) M lam1)
      Set.univ xSpecHat) ∧
    (∀ xSpecHat, IsMinOn (profiledLassoObjective (M.toEuclideanLin xSpecStar + w) M lam1)
        Set.univ xSpecHat →
      (∀ j : Fin T, j ∉ S → xSpecHat j = 0) ∧
      ‖restrictSupport S xSpecHat - restrictSupport S xSpecStar‖ ≤
        2 * lam1 * √(S.card : ℝ) / kappa ∧
      ((∀ j ∈ S, 2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) →
        ∀ j : Fin T, Real.sign (xSpecHat j) = Real.sign (xSpecStar j))) := by
  let y : EuclideanSpace ℝ (Fin T) := M.toEuclideanLin xSpecStar + w
  let M_S : Matrix (Fin T) S ℝ := supportSubmatrix M S
  let G : Matrix S S ℝ := M_Sᵀ * M_S
  have hG_herm : G.IsHermitian := isHermitian_transpose_mul_self M_S
  have hG_unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp
    (posDef_of_forall_eigenvalue_pos hG_herm fun i ↦ lt_of_lt_of_le hKappa
      ((quadFormLowerBound_iff_forall_eigenvalue_le hG_herm kappa).mp hRE i)).isUnit
  have hG_inv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_unit
  have hG_mul_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
  have hG_inv_symm : ∀ u v : S → ℝ, u ⬝ᵥ (G⁻¹ *ᵥ v) = (G⁻¹ *ᵥ u) ⬝ᵥ v := fun u v ↦ by
    have hu : G *ᵥ (G⁻¹ *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hG_mul_inv, Matrix.one_mulVec]
    have hv : G *ᵥ (G⁻¹ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hG_mul_inv, Matrix.one_mulVec]
    calc u ⬝ᵥ (G⁻¹ *ᵥ v) = (G *ᵥ (G⁻¹ *ᵥ u)) ⬝ᵥ (G⁻¹ *ᵥ v) := by rw [hu]
      _ = (G⁻¹ *ᵥ v) ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ u)) := dotProduct_comm _ _
      _ = ((G⁻¹ *ᵥ v) ᵥ* G) ⬝ᵥ (G⁻¹ *ᵥ u) := Matrix.dotProduct_mulVec _ _ _
      _ = (Gᵀ *ᵥ (G⁻¹ *ᵥ v)) ⬝ᵥ (G⁻¹ *ᵥ u) := by rw [Matrix.mulVec_transpose]
      _ = (G⁻¹ *ᵥ u) ⬝ᵥ v := by
          rw [show Gᵀ = G from by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG_herm, hv, dotProduct_comm]
  obtain ⟨uHat, z_S, hz_norm, hz_comp, hkkt⟩ := exists_kkt_restricted_minimizer y M S hSparse
  let xHat : EuclideanSpace ℝ (Fin T) := padSupport S uHat
  have hMxHat : M.toEuclideanLin xHat = M_S.toEuclideanLin uHat :=
    (supportSubmatrix_toEuclideanLin_eq M S uHat).symm
  have hkkt_pad : 2 * (M_Sᵀ *ᵥ (M.toEuclideanLin xHat - y).ofLp) + lam1 • z_S = 0 := by
    simpa [M_S, xHat, hMxHat] using hkkt
  let uDiff : EuclideanSpace ℝ S := uHat - restrictSupport S xSpecStar
  have hRes_eq : M.toEuclideanLin xHat - y = M_S.toEuclideanLin uDiff - w := by
    rw [hMxHat, map_sub]; dsimp only [y]
    rw [show M.toEuclideanLin xSpecStar = M_S.toEuclideanLin (restrictSupport S xSpecStar) from by
      conv_lhs => rw [← padSupport_restrictSupport S hSupp, ← supportSubmatrix_toEuclideanLin_eq]]
    abel
  have hkkt_Δ : G *ᵥ uDiff.ofLp = M_Sᵀ *ᵥ w.ofLp - (lam1 / 2) • z_S := by
    have h1 : 2 * (M_Sᵀ *ᵥ (M_S *ᵥ uDiff.ofLp - w.ofLp)) + lam1 • z_S = 0 := by
      simpa [show (M.toEuclideanLin xHat - y).ofLp = M_S *ᵥ uDiff.ofLp - w.ofLp from
        by rw [hRes_eq]; rfl] using hkkt_pad
    rw [show M_Sᵀ *ᵥ (M_S *ᵥ uDiff.ofLp - w.ofLp) = G *ᵥ uDiff.ofLp - M_Sᵀ *ᵥ w.ofLp by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]] at h1
    ext i; have hi := congr_fun h1 i
    simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢; linarith
  have hΔ_eq : uDiff.ofLp = G⁻¹ *ᵥ (M_Sᵀ *ᵥ w.ofLp - (lam1 / 2) • z_S) := by
    rw [← hkkt_Δ, Matrix.mulVec_mulVec, hG_inv_mul, Matrix.one_mulVec]
  have hgj_strict : ∀ j : Fin T, j ∉ S →
      |2 * inner ℝ (designColumn M j) (M.toEuclideanLin xHat - y)| < lam1 := fun j hj ↦
    hRes_eq ▸ dual_feasibility_off_support M S G hG_inv_symm w z_S uDiff.ofLp hSparse
      hGamma hz_norm hNoise hΔ_eq hIncoh hj
  have hoff_nn : ∀ v : EuclideanSpace ℝ (Fin T), 0 ≤ ∑ j ∈ Finset.univ.filter (· ∉ S),
      (lam1 - |2 * inner ℝ (designColumn M j) (M.toEuclideanLin xHat - y)|) * |v j| := fun v ↦
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (sub_nonneg.mpr (hgj_strict j (Finset.mem_filter.mp hj).2).le) (abs_nonneg _)
  have hxHat_min : IsMinOn (profiledLassoObjective y M lam1) Set.univ xHat := by
    rw [isMinOn_univ_iff]; intro x
    have hex := lasso_excess_loss_lower_bound y M S hSparse uHat z_S hz_norm hz_comp hkkt_pad
      (x - xHat)
    change _ ≤ profiledLassoObjective y M lam1 (xHat + (x - xHat)) -
      profiledLassoObjective y M lam1 xHat at hex
    rw [show xHat + (x - xHat) = x by abel] at hex
    linarith [sq_nonneg ‖M.toEuclideanLin (x - xHat)‖, hoff_nn (x - xHat)]
  have hxHat_eq_any : ∀ xSpecHat, IsMinOn (profiledLassoObjective y M lam1) Set.univ xSpecHat →
      xSpecHat = xHat := fun xSpecHat hxSpecHat ↦ by
    set d : EuclideanSpace ℝ (Fin T) := xSpecHat - xHat
    have hmin_d : profiledLassoObjective y M lam1 (xHat + d) ≤
        profiledLassoObjective y M lam1 xHat := by
      rw [show xHat + d = xSpecHat by simp [d]]; exact (isMinOn_univ_iff.mp hxSpecHat) xHat
    have hex := lasso_excess_loss_lower_bound y M S hSparse uHat z_S hz_norm hz_comp hkkt_pad d
    have h1 : 0 ≤ ‖M.toEuclideanLin d‖ ^ 2 := sq_nonneg _
    have h2 := hoff_nn d
    have hsum_zero : ∑ j ∈ Finset.univ.filter (· ∉ S),
        (lam1 - |2 * inner ℝ (designColumn M j) (M.toEuclideanLin xHat - y)|) * |d j| = 0 := by
      linarith
    have hnorm_zero : ‖M.toEuclideanLin d‖ ^ 2 = 0 := by linarith
    have hd_off : ∀ j : Fin T, j ∉ S → d j = 0 := fun j hj ↦ abs_eq_zero.mp ((mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg (sub_nonneg.mpr
        (hgj_strict k (Finset.mem_filter.mp hk).2).le) (abs_nonneg _)).mp hsum_zero j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))).resolve_left
        (sub_pos.mpr (hgj_strict j hj)).ne')
    have hd_pad : padSupport S (restrictSupport S d) = d := padSupport_restrictSupport S hd_off
    have hMd : M.toEuclideanLin d = M_S.toEuclideanLin (restrictSupport S d) := by
      conv_lhs => rw [← hd_pad, ← supportSubmatrix_toEuclideanLin_eq M S]
    have hRE_d : kappa * ‖restrictSupport S d‖ ^ 2 ≤ 0 := by
      have hre := hRE (restrictSupport S d).ofLp
      rw [show (restrictSupport S d).ofLp ⬝ᵥ (restrictSupport S d).ofLp =
        ‖restrictSupport S d‖ ^ 2 from by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq],
        show (restrictSupport S d).ofLp ⬝ᵥ (G *ᵥ (restrictSupport S d).ofLp) =
          ‖M_S.toEuclideanLin (restrictSupport S d)‖ ^ 2 from by
          rw [show M_S.toEuclideanLin (restrictSupport S d) =
            WithLp.toLp 2 (M_S *ᵥ (restrictSupport S d).ofLp) from rfl,
            PaperLib.Matrix.norm_toLp_mulVec_sq],
        ← hMd, hnorm_zero] at hre
      exact hre
    have hd_on : restrictSupport S d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith [inv_pos.mpr hKappa]) (sq_nonneg _)))
    have hd0 : d = 0 := by rw [← hd_pad, hd_on]; ext j; simp [padSupport_def]
    exact sub_eq_zero.mp hd0
  have hl2_xHat : ‖restrictSupport S xHat - restrictSupport S xSpecStar‖ ≤
      2 * lam1 * √(S.card : ℝ) / kappa := by
    rw [restrictSupport_padSupport S uHat]
    exact lasso_support_l2_bound M S w z_S uDiff hSparse hGamma hKappa hz_norm hNoise hRE hkkt_Δ
  refine ⟨⟨xHat, hxHat_min, hxHat_eq_any⟩, fun xSpecHat hxSpecHat ↦ ?_⟩
  rcases hxHat_eq_any xSpecHat hxSpecHat with rfl
  refine ⟨fun j hj ↦ padSupport_apply_notMem S uHat hj, hl2_xHat, fun hbeta j ↦ ?_⟩
  by_cases hj : j ∈ S
  · have hcoord : |xHat j - xSpecStar j| < |xSpecStar j| := by
      let i : S := ⟨j, hj⟩
      have h2 : |(restrictSupport S xHat - restrictSupport S xSpecStar) i| ≤
          ‖restrictSupport S xHat - restrictSupport S xSpecStar‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (restrictSupport S xHat - restrictSupport S xSpecStar) i
      exact ((show |xHat j - xSpecStar j| =
        |(restrictSupport S xHat - restrictSupport S xSpecStar) i| from by simp [i]).trans_le
        (h2.trans hl2_xHat)).trans_lt (hbeta j hj)
    exact sign_eq_of_abs_sub_lt hcoord
  · rw [padSupport_apply_notMem S uHat hj, hSupp j hj]

end PrimalDualWitness

/-! ### Gaussian effective-noise and smoother tail bound (`Step 2 + Step 4`) -/

section GaussianEffectiveNoiseAndSmoother

private lemma isProbabilityMeasure_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ} {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) : IsProbabilityMeasure P := ⟨by
  rw [← Set.preimage_univ (f := xi),
    ← Measure.map_apply_of_aemeasurable hxi.aemeasurable MeasurableSet.univ,
    hxi.map_eq, measure_univ]⟩

private lemma trace_pow_smootherMatrix {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) (k : ℕ) :
    (smootherMatrix L lamSmooth ^ k).trace =
      ∑ i : Fin T, (smootherMatrix_isHermitian L hSmooth).eigenvalues i ^ k := by
  let S := smootherMatrix L lamSmooth; have hS := smootherMatrix_isHermitian L hSmooth
  let U : Matrix (Fin T) (Fin T) ℝ := hS.eigenvectorUnitary; let μ : Fin T → ℝ := hS.eigenvalues
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hpow : ∀ n : ℕ, S ^ n = U * Matrix.diagonal (fun i ↦ μ i ^ n) * star U := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero]
      rw [show Matrix.diagonal (fun _ : Fin T ↦ (1 : ℝ)) = 1 from Matrix.diagonal_one,
        Matrix.mul_one]
      exact (Unitary.coe_mul_star_self hS.eigenvectorUnitary).symm
    | succ n ih =>
      have hspec : S = U * Matrix.diagonal μ * star U := by
        simpa [S, U, μ, Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
      calc S ^ (n + 1) = S ^ n * S := pow_succ S n
        _ = U * (Matrix.diagonal (fun i ↦ μ i ^ n) * ((star U * U) * Matrix.diagonal μ)) *
              star U := by rw [ih, hspec]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ μ i ^ (n + 1)) * star U := by
              rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; simp only [← pow_succ]
  rw [hpow k, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma trace_smootherMatrix_pow_four_le_sq {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (smootherMatrix L lamSmooth ^ 4).trace ≤ (smootherMatrix L lamSmooth ^ 2).trace := by
  rw [trace_pow_smootherMatrix L hSmooth 4, trace_pow_smootherMatrix L hSmooth 2]
  have hS := smootherMatrix_isHermitian L hSmooth
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 : 0 ≤ hS.eigenvalues i := (posSemidef_smootherMatrix L hSmooth).eigenvalues_nonneg i
  have h1 : hS.eigenvalues i ≤ 1 := by
    have hi := norm_le_pi_norm hS.eigenvalues i
    rw [Real.norm_of_nonneg h0,
      PaperLib.Matrix.IsHermitian.norm_eigenvalues_eq_l2_opNorm hS] at hi
    exact hi.trans (l2_opNorm_smootherMatrix_le_one L hSmooth)
  nlinarith [show hS.eigenvalues i ^ 2 ≤ 1 by nlinarith, sq_nonneg (hS.eigenvalues i)]

private lemma hasSubgaussianMGF_inner_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P)
    {v : EuclideanSpace ℝ (Fin T)} (hv : ‖v‖ ≤ 1) :
    HasSubgaussianMGF (fun ω ↦ inner ℝ v (xi ω)) 1 P := by
  have hvec := PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.of_hasLaw_stdGaussian hxi
  refine ⟨fun t ↦ by simpa only [sub_zero, real_inner_smul_left] using (hvec.2 (t • v)).1,
    fun t ↦ ?_⟩
  rw [mgf, show (∫ ω, Real.exp (t * inner ℝ v (xi ω)) ∂P) =
    ∫ ω, Real.exp (inner ℝ (t • v) (xi ω - 0)) ∂P from
    integral_congr_ae (.of_forall fun ω ↦ by simp [real_inner_smul_left])]
  refine (hvec.2 (t • v)).2.trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, NNReal.coe_one, one_mul, one_pow, mul_one]
  nlinarith [show ‖v‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg v], sq_nonneg t]

private lemma inner_profileProjSqrt_symm {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) (a b : EuclideanSpace ℝ (Fin T)) :
    inner ℝ a ((profileProjSqrt L hSmooth).toEuclideanLin b) =
      inner ℝ ((profileProjSqrt L hSmooth).toEuclideanLin a) b := by
  let Psqrt := profileProjSqrt L hSmooth
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Psqrt *ᵥ b.ofLp) ⬝ᵥ a.ofLp = b.ofLp ⬝ᵥ (Psqrt *ᵥ a.ofLp)
  calc (Psqrt *ᵥ b.ofLp) ⬝ᵥ a.ofLp = a.ofLp ⬝ᵥ (Psqrt *ᵥ b.ofLp) := dotProduct_comm _ _
    _ = (a.ofLp ᵥ* Psqrt) ⬝ᵥ b.ofLp := Matrix.dotProduct_mulVec _ _ _
    _ = (Psqrtᵀ *ᵥ a.ofLp) ⬝ᵥ b.ofLp := by rw [Matrix.mulVec_transpose]
    _ = (Psqrt *ᵥ a.ofLp) ⬝ᵥ b.ofLp := by rw [profileProjSqrt_transpose L hSmooth]
    _ = b.ofLp ⬝ᵥ (Psqrt *ᵥ a.ofLp) := dotProduct_comm _ _

private lemma effectiveNoise_corr_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T m : ℕ} (hT_pos : 0 < T) (L : Matrix (Fin m) (Fin T) ℝ) (M : Matrix (Fin T) (Fin T) ℝ)
    (hCol : ∀ j : Fin T, ‖designColumn M j‖ ≤ 1) {lamSmooth sigma : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (hSigma : 0 ≤ sigma) {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    P.real {ω | ∀ j : Fin T, |inner ℝ (designColumn M j)
      ((profileProjSqrt L hSmooth).toEuclideanLin (sigma • xi ω))| ≤
      2 * sigma * √(Real.log (T : ℝ))}ᶜ ≤ 2 / (T : ℝ) := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hxi
  have hT_gt0 : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_ne0 : (T : ℝ) ≠ 0 := hT_gt0.ne'
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hT_pos)
  let Psqrt := profileProjSqrt L hSmooth
  let B : Fin T → Set Ω := fun j ↦ {ω | 2 * sigma * √(Real.log (T : ℝ)) <
    |inner ℝ (designColumn M j) (Psqrt.toEuclideanLin (sigma • xi ω))|}
  have hsub_union : {ω | ∀ j : Fin T, |inner ℝ (designColumn M j)
      (Psqrt.toEuclideanLin (sigma • xi ω))| ≤ 2 * sigma * √(Real.log (T : ℝ))}ᶜ ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin T)), B j := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨j, hj⟩ := hω; exact Set.mem_biUnion (Finset.mem_univ j) hj
  have hBj_le : ∀ j : Fin T, P.real (B j) ≤ 2 / ((T : ℝ) * (T : ℝ)) := fun j ↦ by
    rcases hSigma.eq_or_lt with rfl | hSigma_pos
    · rw [show B j = ∅ from by ext ω; simp [B], measureReal_empty]; positivity
    · let v : EuclideanSpace ℝ (Fin T) := Psqrt.toEuclideanLin (designColumn M j)
      have hv_norm : ‖v‖ ≤ 1 :=
        (norm_profileProjSqrt_mulVec_le L hSmooth (designColumn M j)).trans (hCol j)
      let eps : ℝ := 2 * √(Real.log (T : ℝ)); have heps_nn : 0 ≤ eps := by positivity
      let Bp : Set Ω := {ω | eps ≤ inner ℝ v (xi ω)}
      let Bn : Set Ω := {ω | eps ≤ -inner ℝ v (xi ω)}
      have hB_sub : B j ⊆ Bp ∪ Bn := fun ω hω ↦ by
        have hinner : inner ℝ (designColumn M j) (Psqrt.toEuclideanLin (sigma • xi ω)) =
            sigma * inner ℝ v (xi ω) := by
          rw [map_smul, real_inner_smul_right, inner_profileProjSqrt_symm L hSmooth]
        simp only [B, Set.mem_ofPred_eq, hinner, abs_mul, abs_of_nonneg hSigma_pos.le] at hω
        have hlt : eps < |inner ℝ v (xi ω)| := lt_of_mul_lt_mul_left
          (by calc sigma * eps = 2 * sigma * √(Real.log (T : ℝ)) := by dsimp [eps]; ring
                _ < sigma * |inner ℝ v (xi ω)| := hω) hSigma_pos.le
        exact (lt_abs.mp hlt).imp (fun hp ↦ hp.le) (fun hn ↦ hn.le)
      have hsg := hasSubgaussianMGF_inner_unit hxi hv_norm
      have hexp_eq : Real.exp (-eps ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) = 1 / ((T : ℝ) * (T : ℝ)) := by
        rw [show -eps ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -Real.log ((T : ℝ) * (T : ℝ)) from by
          dsimp [eps]; rw [mul_pow, Real.sq_sqrt hlog_nn, Real.log_mul hT_ne0 hT_ne0]; ring,
          Real.exp_neg, Real.exp_log (mul_pos hT_gt0 hT_gt0), one_div]
      calc P.real (B j) ≤ P.real (Bp ∪ Bn) := measureReal_mono hB_sub (measure_ne_top P _)
        _ ≤ P.real Bp + P.real Bn := measureReal_union_le Bp Bn
        _ ≤ 1 / ((T : ℝ) * (T : ℝ)) + 1 / ((T : ℝ) * (T : ℝ)) := add_le_add
            ((hsg.measure_ge_le heps_nn).trans_eq hexp_eq)
            ((hsg.neg.measure_ge_le heps_nn).trans_eq hexp_eq)
        _ = 2 / ((T : ℝ) * (T : ℝ)) := by ring
  refine (measureReal_mono hsub_union (measure_ne_top P _)).trans
    (((measureReal_biUnion_finset_le Finset.univ B).trans
      (Finset.sum_le_sum fun j _ ↦ hBj_le j)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hT_ne0]))

private lemma smoother_norm_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T m : ℕ} (hT_pos : 0 < T) (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth sigma : ℝ}
    (hSmooth : 0 ≤ lamSmooth) (hSigma : 0 ≤ sigma) {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    P.real {ω | ‖(smootherMatrix L lamSmooth).toEuclideanLin (sigma • xi ω)‖ ≤
      sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ)))}ᶜ ≤
      1 / (T : ℝ) := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hxi
  have hT_gt0 : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hT_pos)
  let S := smootherMatrix L lamSmooth; let t : ℝ := Real.log (T : ℝ)
  let c : ℝ := (Sᵀ * S).trace + 2 * √(((Sᵀ * S) ^ 2).trace * t) + 2 * ‖Sᵀ * S‖ * t
  have hSS_eq : Sᵀ * S = S ^ 2 := by rw [smootherMatrix_transpose L hSmooth, sq]
  have hc_le : c ≤ (√((S ^ 2).trace) + √(2 * t)) ^ 2 := by
    have htr_nn : 0 ≤ (S ^ 2).trace := by
      rw [trace_pow_smootherMatrix L hSmooth 2]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htr_le : ((Sᵀ * S) ^ 2).trace ≤ (S ^ 2).trace := by
      rw [hSS_eq, ← pow_mul]; exact trace_smootherMatrix_pow_four_le_sq L hSmooth
    have hnorm_le : ‖Sᵀ * S‖ ≤ 1 := by
      rw [hSS_eq, sq]; exact (Matrix.l2_opNorm_mul S S).trans (by
        have := l2_opNorm_smootherMatrix_le_one L hSmooth; nlinarith [norm_nonneg S])
    have hsqrt_le : √(((Sᵀ * S) ^ 2).trace * t) ≤ √((S ^ 2).trace) * √(2 * t) := by
      rw [← Real.sqrt_mul htr_nn]; exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right htr_le
        hlog_nn).trans (mul_le_mul_of_nonneg_left (by linarith) htr_nn))
    have hnorm_t : ‖Sᵀ * S‖ * t ≤ t := mul_le_of_le_one_left hlog_nn hnorm_le
    dsimp only [c]; rw [add_sq, Real.sq_sqrt htr_nn, Real.sq_sqrt (by positivity), hSS_eq]
    rw [hSS_eq] at hsqrt_le hnorm_t; linarith
  have hsub_quad : {ω | ‖S.toEuclideanLin (sigma • xi ω)‖ ≤
      sigma * (√((S ^ 2).trace) + √(2 * t))}ᶜ ⊆
      {ω | ‖WithLp.toLp 2 (S *ᵥ (xi ω).ofLp)‖ ^ 2 > c} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    rcases hSigma.eq_or_lt with rfl | hSigma_pos
    · simp only [zero_smul, map_zero, norm_zero, zero_mul] at hω; exact False.elim (lt_irrefl 0 hω)
    · have hnorm_gt : √((S ^ 2).trace) + √(2 * t) < ‖S.toEuclideanLin (xi ω)‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hSigma_pos.le] at hω
        exact lt_of_mul_lt_mul_left hω hSigma_pos.le
      exact lt_of_le_of_lt hc_le (pow_lt_pow_left₀ hnorm_gt (by positivity) two_ne_zero)
  have htail :=
    PaperLib.ProbabilityTheory.measureReal_quadForm_gt_le_of_hasLaw_stdGaussian hxi S hlog_nn
  have hexp_t : Real.exp (-t) = 1 / (T : ℝ) := by
    dsimp [t]; rw [Real.exp_neg, Real.exp_log hT_gt0, one_div]
  exact (measureReal_mono hsub_quad (measure_ne_top P _)).trans (htail.trans_eq hexp_t)

/-- **Gaussian Effective-Noise and Smoother Concentration Bound (`Step 2 + Step 4`)**:
for an isotropic standard Gaussian vector `xi ~ N(0, I_T)`, column-normalized design `M`, and
smoothing parameter `0 ≤ lamSmooth`, with probability at least `1 - 3 / T` both
`‖Mᵀ P^{1/2} (sigma • xi)‖_∞ ≤ 2 * sigma * √(log T)` and
`‖S_λ (sigma • xi)‖₂ ≤ sigma * (√(tr(S_λ²)) + √(2 * log T))` hold simultaneously. -/
theorem effectiveNoise_and_smoother_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ) (M : Matrix (Fin T) (Fin T) ℝ)
    (hCol : ∀ j : Fin T, ‖designColumn M j‖ ≤ 1) {lamSmooth sigma : ℝ} (hSmooth : 0 ≤ lamSmooth)
    (hSigma : 0 ≤ sigma) {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    1 - 3 / (T : ℝ) ≤ P.real {ω |
      (∀ j : Fin T, |inner ℝ (designColumn M j)
        ((profileProjSqrt L hSmooth).toEuclideanLin (sigma • xi ω))| ≤
        2 * sigma * √(Real.log (T : ℝ))) ∧
      ‖(smootherMatrix L lamSmooth).toEuclideanLin (sigma • xi ω)‖ ≤
        sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ)))} := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hxi
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · have huniv : {ω : Ω |
        (∀ j : Fin 0, |inner ℝ (designColumn M j)
          ((profileProjSqrt L hSmooth).toEuclideanLin (sigma • xi ω))| ≤
          2 * sigma * √(Real.log ((0 : ℕ) : ℝ))) ∧
        ‖(smootherMatrix L lamSmooth).toEuclideanLin (sigma • xi ω)‖ ≤
          sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) +
            √(2 * Real.log ((0 : ℕ) : ℝ)))} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
      rw [show sigma • xi ω = 0 from Subsingleton.elim _ 0, map_zero, norm_zero]; positivity
    rw [huniv, probReal_univ]; norm_num
  let E₁ : Set Ω := {ω | ∀ j : Fin T, |inner ℝ (designColumn M j)
    ((profileProjSqrt L hSmooth).toEuclideanLin (sigma • xi ω))| ≤
    2 * sigma * √(Real.log (T : ℝ))}
  let E₂ : Set Ω := {ω | ‖(smootherMatrix L lamSmooth).toEuclideanLin (sigma • xi ω)‖ ≤
    sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ)))}
  have huniv_eq : (E₁ ∩ E₂) ∪ (E₁ᶜ ∪ E₂ᶜ) = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  have hcomb : 1 ≤ P.real (E₁ ∩ E₂) + P.real (E₁ᶜ ∪ E₂ᶜ) := by
    rw [← probReal_univ (μ := P), ← huniv_eq]; exact measureReal_union_le (E₁ ∩ E₂) (E₁ᶜ ∪ E₂ᶜ)
  have hunion_compl : P.real (E₁ᶜ ∪ E₂ᶜ) ≤ 3 / (T : ℝ) :=
    (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by
      linarith [effectiveNoise_corr_compl_le hT_pos L M hCol hSmooth hSigma hxi,
        smoother_norm_compl_le hT_pos L hSmooth hSigma hxi,
        show (2 : ℝ) / (T : ℝ) + 1 / (T : ℝ) = 3 / (T : ℝ) by ring])
  change 1 - 3 / (T : ℝ) ≤ P.real (E₁ ∩ E₂); linarith

end GaussianEffectiveNoiseAndSmoother

/-! ### Support recovery and baseline error decomposition (`thm:identifiability`) -/

section MainIdentifiabilityTheorem

/-- **Support Recovery, Sign Recovery, and Baseline Error Decomposition (`thm:identifiability`)**:
under `AssumptionA` and `‖A‖₂ ≤ rhoA` with isotropic Gaussian noise `sigma • xi`, with probability
at least `1 - 3 / T`:
(a) the profiled Lasso solution `xSpecHat` is unique and `supp(xSpecHat) ⊆ S`;
(b) `‖xSpecHat_S - xSpecStar_S‖₂ ≤ 2 * lam1 * √|S| / kappa`;
(c) under the `β`-min condition `∀ j ∈ S, 2 * lam1 * √|S| / kappa < |xSpecStar j|`,
    `sign(xSpecHat) = sign(xSpecStar)`;
(d) the joint contextual deconvolution estimator `(xBaseHat, xSpecHat)` is unique and satisfies
    `‖xBaseHat - xBaseStar‖₂ ≤ √lamSmooth * epsL + rhoA * (2 * lam1 * √|S| / kappa) +
      sigma * (√(tr(S_λ²)) + √(2 * log T))`. -/
theorem identifiability_and_baseline_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T)) (S : Finset (Fin T))
    (lamSmooth lam1 sigma epsL gamma kappa rhoA : ℝ) (hA : AssumptionA A L xBaseStar
      xSpecStar S lamSmooth lam1 sigma epsL gamma kappa) (hrhoA : ‖A‖ ≤ rhoA)
    {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    1 - 3 / (T : ℝ) ≤ P.real {ω |
      (∃! xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
        hA.smooth_pos.le).toEuclideanLin (xBaseStar + A.toEuclideanLin xSpecStar + sigma • xi ω))
        (profiledDesign A L hA.smooth_pos.le) lam1) Set.univ xSpecHat) ∧
      (∀ xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
          hA.smooth_pos.le).toEuclideanLin (xBaseStar + A.toEuclideanLin xSpecStar + sigma • xi ω))
          (profiledDesign A L hA.smooth_pos.le) lam1) Set.univ xSpecHat →
        (∀ j : Fin T, j ∉ S → xSpecHat j = 0) ∧ ‖restrictSupport S xSpecHat -
          restrictSupport S xSpecStar‖ ≤ 2 * lam1 * √(S.card : ℝ) / kappa ∧ ((∀ j ∈ S,
          2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) → ∀ j : Fin T, Real.sign
          (xSpecHat j) = Real.sign (xSpecStar j))) ∧
      (∃! p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T), IsMinOn
        (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦ cdObjective
          (xBaseStar + A.toEuclideanLin xSpecStar + sigma • xi ω) A L lamSmooth lam1 q.1 q.2)
        Set.univ p) ∧
      (∀ xBaseHat xSpecHat, IsMinOn (fun q : EuclideanSpace ℝ (Fin T) ×
          EuclideanSpace ℝ (Fin T) ↦ cdObjective (xBaseStar + A.toEuclideanLin xSpecStar +
            sigma • xi ω) A L lamSmooth lam1 q.1 q.2) Set.univ (xBaseHat, xSpecHat) →
        ‖xBaseHat - xBaseStar‖ ≤ √lamSmooth * epsL + rhoA * (2 * lam1 * √(S.card : ℝ) / kappa) +
          sigma * (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ))))} := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hxi
  have hSmooth : 0 ≤ lamSmooth := hA.smooth_pos.le
  let M : Matrix (Fin T) (Fin T) ℝ := profiledDesign A L hSmooth
  let Psqrt : Matrix (Fin T) (Fin T) ℝ := profileProjSqrt L hSmooth
  let Smat : Matrix (Fin T) (Fin T) ℝ := smootherMatrix L lamSmooth
  have hprob := effectiveNoise_and_smoother_prob_bound L M hA.a2_colNorm hSmooth hA.sigma_nonneg hxi
  refine hprob.trans
    (measureReal_mono (fun ω ⟨hnoise_corr, hsmoother_norm⟩ ↦ ?_) (measure_ne_top P _))
  simp only [Set.mem_ofPred_eq]
  let eps : EuclideanSpace ℝ (Fin T) := sigma • xi ω
  let b : EuclideanSpace ℝ (Fin T) := xBaseStar + A.toEuclideanLin xSpecStar + eps
  let w : EuclideanSpace ℝ (Fin T) := Psqrt.toEuclideanLin eps + Psqrt.toEuclideanLin xBaseStar
  have hy_eq : Psqrt.toEuclideanLin b = M.toEuclideanLin xSpecStar + w :=
    effectiveNoise_decomp xBaseStar xSpecStar eps A L hSmooth
  have hw_bound : ∀ j : Fin T, |inner ℝ (designColumn M j) w| ≤ gamma * lam1 / 4 := fun j ↦ by
    have hgamma_pos : 0 < gamma := hA.gamma_mem.1; have ha5 := hA.a5_regLevel
    rw [← le_div_iff₀' (by positivity : 0 < 4 / gamma)] at ha5
    have h3 : 2 * sigma * √(Real.log (T : ℝ)) + √lamSmooth * epsL ≤ gamma * lam1 / 4 :=
      ha5.trans_eq (by field_simp [hgamma_pos.ne'])
    have h2 : |inner ℝ (designColumn M j) (Psqrt.toEuclideanLin xBaseStar)| ≤ √lamSmooth * epsL :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hA.a2_colNorm j)
        (smoothingBias_norm_le L hSmooth xBaseStar hA.a1_smooth) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    rw [show inner ℝ (designColumn M j) w = inner ℝ (designColumn M j) (Psqrt.toEuclideanLin eps) +
      inner ℝ (designColumn M j) (Psqrt.toEuclideanLin xBaseStar) from by
      dsimp [w]; rw [inner_add_right]]
    exact (abs_add_le _ _).trans (by linarith [hnoise_corr j])
  obtain ⟨huniq_spec, hrec_spec⟩ := lasso_primal_dual_recovery M xSpecStar w S hA.sparse_pos
    hA.gamma_mem hA.kappa_pos hA.support_sub hA.a3_incoherence hA.quadForm_le hw_bound
  rw [← hy_eq] at huniq_spec hrec_spec
  refine ⟨huniq_spec, hrec_spec, ?_, ?_⟩
  · obtain ⟨xSpecHat, hxSpecHat_min, hxSpecHat_uniq⟩ := huniq_spec
    let xBaseHat : EuclideanSpace ℝ (Fin T) := Smat.toEuclideanLin (b - A.toEuclideanLin xSpecHat)
    refine ⟨(xBaseHat, xSpecHat), (isMinOn_cdObjective_iff_profiled b A L hSmooth lam1 xBaseHat
      xSpecHat).mpr ⟨hxSpecHat_min, rfl⟩, fun ⟨xBase', xSpec'⟩ hmin' ↦ ?_⟩
    obtain ⟨hxSpec'_min, hxBase'_eq⟩ :=
      (isMinOn_cdObjective_iff_profiled b A L hSmooth lam1 xBase' xSpec').mp hmin'
    have hxSpec_eq : xSpec' = xSpecHat := hxSpecHat_uniq xSpec' hxSpec'_min
    exact Prod.ext (by rw [hxBase'_eq, hxSpec_eq]) hxSpec_eq
  · intro xBaseHat xSpecHat hmin
    obtain ⟨hxSpecHat_min, hxBaseHat_eq⟩ :=
      (isMinOn_cdObjective_iff_profiled b A L hSmooth lam1 xBaseHat xSpecHat).mp hmin
    obtain ⟨hsupp_hat, hl2_hat, _⟩ := hrec_spec xSpecHat hxSpecHat_min
    have hdecomp : xBaseHat - xBaseStar =
        -((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
          Smat.toEuclideanLin (A.toEuclideanLin (xSpecStar - xSpecHat)) +
          Smat.toEuclideanLin eps := by
      have hP_eq : -((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) =
          Smat.toEuclideanLin xBaseStar - xBaseStar := by
        rw [profileProjMatrix_def]
        change -((1 - Smat).toEuclideanLin xBaseStar) = Smat.toEuclideanLin xBaseStar - xBaseStar
        rw [map_sub, LinearMap.sub_apply,
          show (1 : Matrix (Fin T) (Fin T) ℝ).toEuclideanLin xBaseStar = xBaseStar from by
            ext i; simp]; abel
      rw [hxBaseHat_eq, show b - A.toEuclideanLin xSpecHat =
        xBaseStar + A.toEuclideanLin (xSpecStar - xSpecHat) + eps from by
        dsimp [b]; rw [map_sub]; abel, map_add, map_add, hP_eq]; abel
    have hterm1 : ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar)‖ ≤
        √lamSmooth * epsL := by
      rw [norm_neg]; exact (norm_profileProjMatrix_mulVec_le L hSmooth xBaseStar).trans
        (smoothingBias_norm_le L hSmooth xBaseStar hA.a1_smooth)
    have hterm2 : ‖Smat.toEuclideanLin (A.toEuclideanLin (xSpecStar - xSpecHat))‖ ≤
        rhoA * (2 * lam1 * √(S.card : ℝ) / kappa) := by
      have hpad : padSupport S (restrictSupport S (xSpecStar - xSpecHat)) =
          xSpecStar - xSpecHat := padSupport_restrictSupport S fun j hj ↦ by
        simp [hA.support_sub j hj, hsupp_hat j hj]
      have h3 : ‖xSpecStar - xSpecHat‖ ≤ 2 * lam1 * √(S.card : ℝ) / kappa := by
        rw [show ‖xSpecStar - xSpecHat‖ =
          ‖restrictSupport S xSpecHat - restrictSupport S xSpecStar‖ from by
          conv_lhs => rw [← hpad, norm_padSupport]
          rw [show restrictSupport S (xSpecStar - xSpecHat) =
            -(restrictSupport S xSpecHat - restrictSupport S xSpecStar) by ext i; simp, norm_neg]]
        exact hl2_hat
      calc ‖Smat.toEuclideanLin (A.toEuclideanLin (xSpecStar - xSpecHat))‖
          ≤ ‖A.toEuclideanLin (xSpecStar - xSpecHat)‖ := norm_smootherMatrix_mulVec_le L hSmooth _
        _ ≤ ‖A‖ * ‖xSpecStar - xSpecHat‖ := Matrix.l2_opNorm_mulVec A (xSpecStar - xSpecHat)
        _ ≤ rhoA * (2 * lam1 * √(S.card : ℝ) / kappa) :=
            mul_le_mul hrhoA h3 (norm_nonneg _) ((norm_nonneg A).trans hrhoA)
    rw [hdecomp]
    calc ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
            Smat.toEuclideanLin (A.toEuclideanLin (xSpecStar - xSpecHat)) +
            Smat.toEuclideanLin eps‖
        ≤ ‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar) +
            Smat.toEuclideanLin (A.toEuclideanLin (xSpecStar - xSpecHat))‖ +
            ‖Smat.toEuclideanLin eps‖ := norm_add_le _ _
      _ ≤ (‖-((profileProjMatrix L lamSmooth).toEuclideanLin xBaseStar)‖ +
            ‖Smat.toEuclideanLin (A.toEuclideanLin (xSpecStar - xSpecHat))‖) +
            ‖Smat.toEuclideanLin eps‖ := by gcongr; exact norm_add_le _ _
      _ ≤ √lamSmooth * epsL + rhoA * (2 * lam1 * √(S.card : ℝ) / kappa) +
            sigma * (√((Smat ^ 2).trace) + √(2 * Real.log (T : ℝ))) := by
          linarith [hterm1, hterm2, hsmoother_norm]

/-- Specialization of `identifiability_and_baseline_error` to a context-modulated banded
operator `A = contextModulatedOp n f phi` with binary/unit-interval features `f m i ∈ [0, 1]`,
bounding the shock-propagation factor by `rhoA = ∑ m, ∑ k ≤ n, |phi m k|`. -/
theorem identifiability_and_baseline_error_contextModulated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K T m : ℕ} (n : ℕ) (f : Fin K → Fin T → ℝ) (phi : Fin K → ℕ → ℝ)
    (hf : ∀ m i, f m i ∈ Set.Icc (0 : ℝ) 1) (L : Matrix (Fin m) (Fin T) ℝ)
    (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin T)) (S : Finset (Fin T))
    (lamSmooth lam1 sigma epsL gamma kappa : ℝ) (hA : AssumptionA (contextModulatedOp n f phi)
      L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa)
    {xi : Ω → EuclideanSpace ℝ (Fin T)}
    (hxi : HasLaw xi (stdGaussian (EuclideanSpace ℝ (Fin T))) P) :
    1 - 3 / (T : ℝ) ≤ P.real {ω |
      (∃! xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
        hA.smooth_pos.le).toEuclideanLin (xBaseStar + (contextModulatedOp n f
          phi).toEuclideanLin xSpecStar + sigma • xi ω)) (profiledDesign (contextModulatedOp n f
          phi) L hA.smooth_pos.le) lam1) Set.univ xSpecHat) ∧
      (∀ xSpecHat, IsMinOn (profiledLassoObjective ((profileProjSqrt L
          hA.smooth_pos.le).toEuclideanLin (xBaseStar + (contextModulatedOp n f
            phi).toEuclideanLin xSpecStar + sigma • xi ω)) (profiledDesign (contextModulatedOp n f
            phi) L hA.smooth_pos.le) lam1) Set.univ xSpecHat →
        (∀ j : Fin T, j ∉ S → xSpecHat j = 0) ∧ ‖restrictSupport S xSpecHat -
          restrictSupport S xSpecStar‖ ≤ 2 * lam1 * √(S.card : ℝ) / kappa ∧ ((∀ j ∈ S,
          2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) → ∀ j : Fin T, Real.sign
          (xSpecHat j) = Real.sign (xSpecStar j))) ∧
      (∃! p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T), IsMinOn
        (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦ cdObjective (xBaseStar +
          (contextModulatedOp n f phi).toEuclideanLin xSpecStar + sigma • xi ω)
          (contextModulatedOp n f phi) L lamSmooth lam1 q.1 q.2) Set.univ p) ∧
      (∀ xBaseHat xSpecHat, IsMinOn (fun q : EuclideanSpace ℝ (Fin T) ×
          EuclideanSpace ℝ (Fin T) ↦ cdObjective (xBaseStar + (contextModulatedOp n f
            phi).toEuclideanLin xSpecStar + sigma • xi ω) (contextModulatedOp n f phi) L lamSmooth
          lam1 q.1 q.2) Set.univ (xBaseHat, xSpecHat) →
        ‖xBaseHat - xBaseStar‖ ≤ √lamSmooth * epsL + (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1),
          |phi m k|) * (2 * lam1 * √(S.card : ℝ) / kappa) + sigma *
          (√((smootherMatrix L lamSmooth ^ 2).trace) + √(2 * Real.log (T : ℝ))))} :=
  identifiability_and_baseline_error (contextModulatedOp n f phi) L xBaseStar xSpecStar
    S lamSmooth lam1 sigma epsL gamma kappa
    (∑ m : Fin K, ∑ k ∈ Finset.range (n + 1), |phi m k|) hA
    (l2_opNorm_contextModulatedOp_le_l1 n f phi hf) hxi

/-- Non-vacuity witness for `AssumptionA` and the `β`-min sign-recovery regime on a nontrivial
finite-difference horizon (`T = 3`, `L = firstDiffMatrix 3`, `A = I₃`, `S = {0}`). -/
theorem exists_assumptionA_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (L : Matrix (Fin 2) (Fin 3) ℝ)
      (xBaseStar xSpecStar : EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin 3))
      (lamSmooth lam1 sigma epsL gamma kappa : ℝ),
      AssumptionA A L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa ∧
      (∀ j ∈ S, 2 * lam1 * √(S.card : ℝ) / kappa < |xSpecStar j|) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1; let L : Matrix (Fin 2) (Fin 3) ℝ := firstDiffMatrix 3
  let xBaseStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let xSpecStar : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (300 : ℝ)
  let S : Finset (Fin 3) := {0}; let lamSmooth : ℝ := 1; let sigma : ℝ := 1; let epsL : ℝ := 0
  let gamma : ℝ := 1 / 3; let kappa : ℝ := 3 / 8; let lam1 : ℝ := 24 * √(Real.log (3 : ℝ)) + 1
  have hSmooth : 0 < lamSmooth := zero_lt_one
  have hGamma : gamma ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hSupp : ∀ j : Fin 3, j ∉ S → xSpecStar j = 0 := fun j hj ↦ by
    simp [xSpecStar, show j ≠ 0 from by simpa [S] using hj]
  have hA1 : ‖L.toEuclideanLin xBaseStar‖ ≤ epsL := by rw [show L.toEuclideanLin xBaseStar = 0 from
    by ext i; exact congr_fun (firstDiffMatrix_mulVec_const 3 1) i, norm_zero]
  have hA2 : ∀ j : Fin 3, ‖designColumn (profiledDesign A L hSmooth.le) j‖ ≤ 1 :=
    colNorm_profiledDesign_le A L hSmooth.le fun j ↦ (sq_le_one_iff₀ (norm_nonneg _)).mp (by
      rw [EuclideanSpace.real_norm_sq_eq]; fin_cases j <;> simp [A, Matrix.one_apply])
  let Smat : Matrix (Fin 3) (Fin 3) ℝ := smootherMatrix L lamSmooth
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1 + lamSmooth • (Lᵀ * L)
  have hSmat_col0 : ∀ i : Fin 3, Smat i 0 = ![5 / 8, 2 / 8, 1 / 8] i := fun i ↦ by
    let v0 : Fin 3 → ℝ := ![5 / 8, 2 / 8, 1 / 8]
    have hBv : B *ᵥ v0 = Pi.single 0 1 := by
      ext k; fin_cases k <;> simp [B, L, lamSmooth, v0, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.one_apply] <;> norm_num
    have hSv : Smat *ᵥ (Pi.single 0 1 : Fin 3 → ℝ) = v0 := by
      rw [← hBv, Matrix.mulVec_mulVec, smootherMatrix_mul_one_add L hSmooth.le, Matrix.one_mulVec]
    simpa [v0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hSv i
  have hSmat_symm : Smatᵀ = Smat := smootherMatrix_transpose L hSmooth.le
  let M : Matrix (Fin 3) (Fin 3) ℝ := profiledDesign A L hSmooth.le
  have hMM_eq : Mᵀ * M = 1 - Smat := by
    rw [show Mᵀ * M = profileProjSqrt L hSmooth.le * profileProjSqrt L hSmooth.le from by
      change (profileProjSqrt L hSmooth.le * 1)ᵀ * (profileProjSqrt L hSmooth.le * 1) = _
      rw [Matrix.mul_one, profileProjSqrt_transpose L hSmooth.le],
      profileProjSqrt_mul_self L hSmooth.le, profileProjMatrix_def]
  have hMM0 : ∀ j : Fin 3, (Mᵀ * M) 0 j = ![3 / 8, -2 / 8, -1 / 8] j := fun j ↦ by
    rw [hMM_eq, Matrix.sub_apply, Matrix.one_apply, ← Matrix.transpose_apply Smat j 0, hSmat_symm,
      hSmat_col0 j]; fin_cases j <;> norm_num
  let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
  have hS_uniq : ∀ i : S, i = i0 := fun i ↦ Subtype.ext (Finset.mem_singleton.mp i.2)
  have hsum_S : ∀ g : S → ℝ, (∑ i : S, g i) = g i0 := fun g ↦ Finset.sum_eq_single i0
    (fun i _ hi ↦ False.elim (hi (hS_uniq i))) (fun hi ↦ False.elim (hi (Finset.mem_univ i0)))
  let M_S : Matrix (Fin 3) S ℝ := supportSubmatrix M S
  have hGram_entry : ∀ a b : S, (M_Sᵀ * M_S) a b = 3 / 8 := fun a b ↦ by
    rw [hS_uniq a, hS_uniq b, show (M_Sᵀ * M_S) i0 i0 = (Mᵀ * M) 0 0 from by
      simp [M_S, i0, Matrix.mul_apply], hMM0 0]; norm_num
  have hA4 : ∀ u : S → ℝ, kappa * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((M_Sᵀ * M_S) *ᵥ u) := fun u ↦ by
    rw [show u ⬝ᵥ u = u i0 * u i0 from hsum_S fun i ↦ u i * u i,
      show u ⬝ᵥ ((M_Sᵀ * M_S) *ᵥ u) = (3 / 8 : ℝ) * (u i0 * u i0) from by
        change ∑ a : S, u a * ∑ b : S, (M_Sᵀ * M_S) a b * u b = _
        rw [hsum_S fun a ↦ u a * ∑ b : S, (M_Sᵀ * M_S) a b * u b,
          hsum_S fun b ↦ (M_Sᵀ * M_S) i0 b * u b, hGram_entry i0 i0]; ring]
  have hGram_inv : (M_Sᵀ * M_S)⁻¹ = Matrix.of fun _ _ : S ↦ (8 / 3 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext a b; rw [hS_uniq a, hS_uniq b, Matrix.mul_apply,
      hsum_S fun c ↦ (M_Sᵀ * M_S) i0 c * (Matrix.of fun _ _ : S ↦ (8 / 3 : ℝ)) c i0]
    simp [hGram_entry i0 i0]
  have hA3 : ∀ j : Fin 3, j ∉ S → ∑ i : S,
      |((M_Sᵀ * M_S)⁻¹ *ᵥ (M_Sᵀ *ᵥ (designColumn M j).ofLp)) i| ≤ 1 - gamma := fun j hj ↦ by
    have hj0 : j ≠ 0 := by simpa [S] using hj
    rw [hsum_S, show ((M_Sᵀ * M_S)⁻¹ *ᵥ (M_Sᵀ *ᵥ (designColumn M j).ofLp)) i0 =
      (8 / 3 : ℝ) * (Mᵀ * M) 0 j from by rw [hGram_inv, Matrix.mulVec, dotProduct, hsum_S]; simp
      [show (M_Sᵀ *ᵥ (designColumn M j).ofLp) i0 = (Mᵀ * M) 0 j from by
        simp [M_S, i0, Matrix.mulVec, dotProduct, Matrix.mul_apply]], hMM0 j]
    fin_cases j <;> [exact False.elim (hj0 rfl); (dsimp [gamma]; norm_num);
      (dsimp [gamma]; norm_num)]
  have hA5 : (4 / gamma) * (2 * sigma * √(Real.log (3 : ℝ)) + √lamSmooth * epsL) ≤ lam1 := by
    dsimp [gamma, sigma, epsL, lam1]; rw [Real.sqrt_one, mul_zero, add_zero]; linarith
  refine ⟨A, L, xBaseStar, xSpecStar, S, lamSmooth, lam1, sigma, epsL, gamma, kappa,
    AssumptionA.of_quadForm A L xBaseStar xSpecStar S lamSmooth lam1 sigma epsL gamma kappa
      hSmooth (by positivity) zero_le_one hGamma (by norm_num) hSupp hA1 hA2 hA3 hA4 hA5,
    fun j hj ↦ ?_⟩
  rcases Finset.mem_singleton.mp hj with rfl
  have hsqrt_le : √(Real.log (3 : ℝ)) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by positivity, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]⟩
  rw [Finset.card_singleton 0, show |xSpecStar 0| = 300 from by simp [xSpecStar]]
  dsimp [lam1, kappa]; norm_num; linarith

end MainIdentifiabilityTheorem

end Papers.arxiv_2607_25664

end
