module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Duk Park, Won-Yong Shin, "Memory Is No
   Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering",
   arXiv:2606.21540 (v1), https://arxiv.org/abs/2606.21540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Papers.arxiv_2606_21540.MemGF

/-!
# Zero-Error Krylov Guarantees, High-Order Filter Designs, and Complexity

Formalization of Section IV.B.2–IV.B.4 and Section V.E (Table V / RQ5) of Jin-Duk Park and
Won-Yong Shin, *"Memory Is No Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable
Collaborative Filtering"* (`arXiv:2606.21540v1`), proved under standard Lean axioms on canonical
`Mathlib` and `PaperLib` matrix, Krylov, and sparsity carriers:

1. **Zero-error Krylov subspace guarantees**: monomial Lanczos representation
   $\tilde{P}^n r_u = \|r_u\|_2 Q_u T_u^n e_1$ for $n < K$, exact polynomial graph filter
   reproduction `memGFScore_eq_polyGraphFilter_mulVec` for $N < K$, spectral `graphConvolution`
   and orthonormal `IsLanczosDecomp` formulations for symmetric similarity matrices, sufficiency
   of $K = N + 1$, and sharpness counterexample for $K \le N$.
2. **High-order polynomial graph filter designs**: Gaussian frequency response
   `gaussianFilterResponse` ($h(\lambda) = e^{-\tau \lambda^2}$) and the four predefined low-pass
   polynomial filters `memGF1Filter` ($T_u$), `memGF2Filter` ($2 T_u - T_u^2$ with spectral
   response $1 - \lambda^2$), `memGF3Filter`, and fifth-order `memGF5Filter`, together with exact
   zero-error Krylov thresholds $K \ge 2, 3, 4, 6$.
3. **Space and time complexity analysis**: exact support and nonzero preservation
   $\mathrm{nnz}(\bar{R}) = \mathrm{nnz}(R)$ under $R \ge 0$ and $s \ne 0$, two-hop item
   co-interaction characterization and quadratic fill-in witness for $\tilde{P} = \bar{R}^\top
   \bar{R}$, per-user working-set footprint `memGFSpaceFootprint` and tridiagonal bound
   $\mathrm{nnz}(T_u) \le 3 K$, sparse support-sum multiplication `mulVec_eq_sum_rowSupport`,
   Horner tridiagonal evaluation `hornerFilterVec_eq_polyGraphFilter_mulVec`, and linear-scaling
   operation bounds `memGFTotalOps_adjustedInteraction_le` and
   `memGFTridiagOps_adjustedInteraction_le`.
4. **Joint intended-domain non-vacuity witness**: sparse binary $3 \times 4$ user–item matrix
   `benchmarkInteraction` satisfying nonnegativity, $\mathrm{nnz}(\bar{R}) = \mathrm{nnz}(R)$,
   full $K = 3$ Krylov dimension without breakdown, orthonormal Galerkin projection, and exact
   degree-$2$ `Mem-GF-2` score reproduction.

## Main declarations

- `pow_mulVec_eq_userKrylovBasis_mulVec`, `memGFScore_eq_polyGraphFilter_mulVec`,
  `memGFScore_eq_graphConvolution_one_sub`, `isLanczosDecomp_userKrylovBasis`,
  `isLanczosDecomp_and_memGFScore_eq`,
  `cachedMemGFScore_eq_polyGraphFilter_mulVec_of_isLanczosDecomp`,
  `memGFAllScores_eq_polyGraphFilter_mulVec`, `memGFScore_succ_eq_polyGraphFilter_mulVec`,
  `exists_memGFScore_ne_polyGraphFilter_mulVec_of_le`
- `gaussianFilterResponse`, `isKLowPass_gaussianFilterResponse`, `memGF1Coeffs`, `memGF1Filter`,
  `memGF2Coeffs`, `memGF2Filter`, `memGF2_freqResponse_eq`, `memGF3Coeffs`, `memGF3Filter`,
  `memGF5Coeffs`, `memGF5Filter`
- `supportPattern_normalizedInteraction`, `supportPattern_adjustedInteraction`,
  `nnz_adjustedInteraction_eq`, `memGFSimilarity_ne_zero_iff`, `exists_twoHop_nnz_quadratic`
- `rowSupport`, `mulVec_eq_sum_rowSupport`, `sum_card_rowSupport_eq_nnz`,
  `nnz_isTridiagonal_le`, `memGFSpaceFootprint`, `memGFSpaceFootprint_adjustedInteraction_eq`,
  `hornerFilterVec`, `hornerFilterVec_eq_polyGraphFilter_mulVec`, `memGFLanczosOps`,
  `memGFReconstructionOps`, `memGFTotalOps`, `memGFTridiagOps`,
  `memGFTridiagOps_adjustedInteraction_le`
- `benchmarkInteraction`, `benchmarkInteraction_joint_guarantees`

## Source correspondence

- `arXiv:2606.21540v1`, Section IV.B.2, Theorem IV.1 (`\label{thm:polynomial_approx}`) &
  Section V.E (`\label{app:exp_thm}`, Table V `\label{tab:theorem_exp}`):
  - Monomial Krylov identity: `pow_mulVec_eq_userKrylovBasis_mulVec`,
    `pow_mulVec_mem_and_eq_userKrylovBasis`.
  - Theorem IV.1 & $K = N + 1$ corollary: `memGFScore_eq_polyGraphFilter_mulVec`,
    `memGFScore_eq_graphConvolution_one_sub`, `isLanczosDecomp_and_memGFScore_eq`,
    `cachedMemGFScore_eq_polyGraphFilter_mulVec_of_isLanczosDecomp`,
    `memGFAllScores_eq_polyGraphFilter_mulVec`, `memGFScore_succ_eq_polyGraphFilter_mulVec`,
    `memGFAllScores_succ_eq_polyGraphFilter_mulVec`.
  - Sharpness when $K \le N$: `exists_memGFScore_ne_polyGraphFilter_mulVec_of_le`.
- `arXiv:2606.21540v1`, Section IV.B.3, Eq. (15) (`\label{5th_pgf}`) & Fig. 2
  (`\label{fig;polyfit}`):
  `gaussianFilterResponse`, `isKLowPass_gaussianFilterResponse`, `memGF1Coeffs`, `memGF1Filter`,
  `memGF2Coeffs`, `memGF2Filter`, `memGF2_freqResponse_eq`, `memGF3Coeffs`, `memGF3Filter`,
  `memGF5Coeffs`, `memGF5Filter`, `memGFScore_memGF1_eq`, `memGFScore_memGF2_eq`,
  `memGFScore_memGF3_eq`, `memGFScore_memGF5_eq`.
- `arXiv:2606.21540v1`, Section IV.B.4 (`\label{sec 3.2.4}`), Eqs. (16)–(17):
  `supportPattern_adjustedInteraction`, `nnz_adjustedInteraction_eq`,
  `memGFSimilarity_ne_zero_iff`, `exists_twoHop_nnz_quadratic`, `memGFSpaceFootprint`,
  `memGFSpaceFootprint_adjustedInteraction_eq`, `nnz_userProjectedTridiag_le`,
  `mulVec_eq_sum_rowSupport`, `sum_card_rowSupport_eq_nnz`,
  `hornerFilterVec_eq_polyGraphFilter_mulVec`, `memGFTotalOps_adjustedInteraction_le`,
  `memGFTridiagOps_adjustedInteraction_le`.
-/

public section

namespace Papers.arxiv_2606_21540

open Matrix Polynomial

/-! ### Zero-Error Guarantees in Krylov Subspaces -/

section ZeroErrorGuarantees

section ItemSpace
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Monomial Krylov representation: for every exponent $n < K$, the matrix power action
$P^n r_u$ equals $\|r_u\|_2 Q_u (T_u^n e_0)$ in the $K$-step Lanczos basis. -/
theorem pow_mulVec_eq_userKrylovBasis_mulVec (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {n K : ℕ} [NeZero K] (hnK : n < K) :
    (P ^ n) *ᵥ r_u.ofLp =
      ‖r_u‖ • (userKrylovBasis P r_u K *ᵥ
        ((userProjectedTridiag P r_u K ^ n) *ᵥ Pi.single 0 1)) := by
  rw [userKrylovBasis_def, userProjectedTridiag_def]
  exact Matrix.lanczos_pow_mulVec_eq P r_u hnK

/-- Every monomial iterate $P^n r_u$ with $n < K$ both belongs to `matrixKrylovSubspace P r_u K`
and admits the reduced tridiagonal coordinate representation $\|r_u\|_2 Q_u (T_u^n e_0)$. -/
theorem pow_mulVec_mem_and_eq_userKrylovBasis (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {n K : ℕ} [NeZero K] (hnK : n < K) :
    (P ^ n) *ᵥ r_u.ofLp ∈ matrixKrylovSubspace P r_u.ofLp K ∧
      (P ^ n) *ᵥ r_u.ofLp =
        ‖r_u‖ • (userKrylovBasis P r_u K *ᵥ
          ((userProjectedTridiag P r_u K ^ n) *ᵥ Pi.single 0 1)) :=
  ⟨pow_mulVec_mem_matrixKrylovSubspace P r_u.ofLp hnK,
    pow_mulVec_eq_userKrylovBasis_mulVec P r_u hnK⟩

/-- Zero-error polynomial filtering guarantee for `Mem-GF`: whenever the polynomial degree $N$
satisfies $N < K$, the reduced Lanczos score `memGFScore P r_u K a N` reproduces
`polyGraphFilter P a N *ᵥ r_u.ofLp` with zero approximation error under exact arithmetic. -/
theorem memGFScore_eq_polyGraphFilter_mulVec (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} [NeZero K] (a : ℕ → ℝ) {N : ℕ} (hNK : N < K) :
    memGFScore P r_u K a N = polyGraphFilter P a N *ᵥ r_u.ofLp := by
  rw [memGFScore_def, polyGraphFilter_def, polyGraphFilter_def, sum_mulVec, sum_mulVec,
    mulVec_sum, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun n hn ↦ ?_).symm
  have hnK : n < K := Nat.lt_of_lt_of_le (Finset.mem_range.mp hn) hNK
  rw [smul_mulVec, smul_mulVec, mulVec_smul, smul_comm ‖r_u‖ (a n),
    pow_mulVec_eq_userKrylovBasis_mulVec P r_u hnK]

/-- Spectral graph-convolution form of the zero-error Krylov guarantee for symmetric `P`
with respect to the shifted Laplacian $I - P$. -/
theorem memGFScore_eq_graphConvolution_one_sub {P : Matrix I I ℝ} (hP : P.IsSymm)
    (r_u : EuclideanSpace ℝ I) {K : ℕ} [NeZero K] (a : ℕ → ℝ) {N : ℕ} (hNK : N < K) :
    memGFScore P r_u K a N =
      graphConvolution (Matrix.isHermitian_one.sub (Matrix.isHermitian_iff_isSymm.mpr hP))
        (fun lam ↦ ∑ m ∈ Finset.range (N + 1), a m * (1 - lam) ^ m) r_u.ofLp := by
  rw [memGFScore_eq_polyGraphFilter_mulVec P r_u a hNK,
    polyGraphFilter_eq_graphFilter_one_sub (Matrix.isHermitian_iff_isSymm.mpr hP),
    graphConvolution_eq_mulVec]

/-- Under symmetry of `P` and full $K$-dimensional Krylov subspace rank, the constructive
per-user Lanczos pair `(userKrylovBasis P r_u K, userProjectedTridiag P r_u K)` forms an
orthonormal tridiagonal Lanczos decomposition of `P`. -/
theorem isLanczosDecomp_userKrylovBasis {P : Matrix I I ℝ} (hP : P.IsSymm)
    {r_u : EuclideanSpace ℝ I} {K : ℕ}
    (hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K) :
    P.IsLanczosDecomp (userKrylovBasis P r_u K) (userProjectedTridiag P r_u K)
      (Matrix.lanczosSubdiag P r_u (K - 1)) (Matrix.lanczosVec P r_u K) := by
  rw [userKrylovBasis_def, userProjectedTridiag_def]
  exact Matrix.isLanczosDecomp_lanczos (Matrix.isHermitian_iff_isSymm.mpr hP)
    (by rwa [← euclideanKrylovSubspace_def])

/-- Bundled symmetric non-breakdown Lanczos guarantee combining orthonormal Lanczos
decomposition, Galerkin tridiagonal compression $Q_u^\top P Q_u = T_u$, and exact polynomial
score reproduction for $N < K$. -/
theorem isLanczosDecomp_and_memGFScore_eq {P : Matrix I I ℝ} (hP : P.IsSymm)
    {r_u : EuclideanSpace ℝ I} {K : ℕ} [NeZero K]
    (hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K)
    (a : ℕ → ℝ) {N : ℕ} (hNK : N < K) :
    P.IsLanczosDecomp (userKrylovBasis P r_u K) (userProjectedTridiag P r_u K)
        (Matrix.lanczosSubdiag P r_u (K - 1)) (Matrix.lanczosVec P r_u K) ∧
      (userKrylovBasis P r_u K)ᵀ * P * userKrylovBasis P r_u K =
        userProjectedTridiag P r_u K ∧
      memGFScore P r_u K a N = polyGraphFilter P a N *ᵥ r_u.ofLp :=
  ⟨isLanczosDecomp_userKrylovBasis hP hdim,
    transpose_userKrylovBasis_mul_mul (Matrix.isHermitian_iff_isSymm.mpr hP) hdim,
    memGFScore_eq_polyGraphFilter_mulVec P r_u a hNK⟩

/-- Abstract orthonormal Lanczos decomposition form of the zero-error polynomial filter
guarantee: for any `(Q_u, T_u)` satisfying `P.IsLanczosDecomp Q_u T_u β_sub q_next` with aligned
first basis column $\|r_u\|_2 Q_u e_0 = r_u$, one has $T_u = Q_u^\top P Q_u$ and exact score
recovery for every polynomial filter of order $N < K$. -/
theorem cachedMemGFScore_eq_polyGraphFilter_mulVec_of_isLanczosDecomp
    {P : Matrix I I ℝ} {K : ℕ} [NeZero K]
    {Q_u : Matrix I (Fin K) ℝ} {T_u : Matrix (Fin K) (Fin K) ℝ}
    {β_sub : ℝ} {q_next r_u : EuclideanSpace ℝ I}
    (hLan : P.IsLanczosDecomp Q_u T_u β_sub q_next)
    (hr : ‖r_u‖ • (Q_u *ᵥ Pi.single 0 1) = r_u.ofLp)
    (a : ℕ → ℝ) {N : ℕ} (hNK : N < K) :
    Q_uᵀ * P * Q_u = T_u ∧
      cachedMemGFScore ‖r_u‖ Q_u T_u a N = polyGraphFilter P a N *ᵥ r_u.ofLp := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hLan.conjTranspose_mul_mul
  · rw [cachedMemGFScore_def, polyGraphFilter_eq_aeval_filterPoly,
      polyGraphFilter_eq_aeval_filterPoly]
    exact (hLan.aeval_mulVec_eq_smul hr (filterPoly_mem_degreeLT a hNK)).symm

/-- Setting $K = N + 1$ suffices to eliminate polynomial filter approximation error in
`memGFScore` under exact arithmetic. -/
theorem memGFScore_succ_eq_polyGraphFilter_mulVec (P : Matrix I I ℝ)
    (r_u : EuclideanSpace ℝ I) (a : ℕ → ℝ) (N : ℕ) :
    memGFScore P r_u (N + 1) a N = polyGraphFilter P a N *ᵥ r_u.ofLp :=
  memGFScore_eq_polyGraphFilter_mulVec P r_u a (Nat.lt_succ_self N)

end ItemSpace

section DatasetGuarantees
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Dataset-wide zero-error guarantee: for $N < K$, `memGFAllScores` coincides with applying
`polyGraphFilter (memGFSimilarity R γ s) a N` to `userSignal R u` for every user `u`. -/
theorem memGFAllScores_eq_polyGraphFilter_mulVec (R : Matrix U I ℝ) (γ s : ℝ)
    {K : ℕ} [NeZero K] (a : ℕ → ℝ) {N : ℕ} (hNK : N < K) (u : U) :
    memGFAllScores R γ s K a N u =
      polyGraphFilter (memGFSimilarity R γ s) a N *ᵥ userSignal R u := by
  rw [memGFAllScores_def, ← userSignalEuclidean_ofLp]
  exact memGFScore_eq_polyGraphFilter_mulVec (memGFSimilarity R γ s)
    (userSignalEuclidean R u) a hNK

/-- Dataset-wide exactness at the minimal sufficient Krylov dimension $K = N + 1$. -/
theorem memGFAllScores_succ_eq_polyGraphFilter_mulVec (R : Matrix U I ℝ) (γ s : ℝ)
    (a : ℕ → ℝ) (N : ℕ) (u : U) :
    memGFAllScores R γ s (N + 1) a N u =
      polyGraphFilter (memGFSimilarity R γ s) a N *ᵥ userSignal R u :=
  memGFAllScores_eq_polyGraphFilter_mulVec R γ s a (Nat.lt_succ_self N) u

end DatasetGuarantees
end ZeroErrorGuarantees

/-! ### High-Order Polynomial Graph Filter Designs -/

section PredefinedFilters

/-- Target Gaussian graph filter frequency response $h_\tau(\lambda) = e^{-\tau \lambda^2}$
with damping parameter $\tau \in \mathbb{R}$. -/
noncomputable def gaussianFilterResponse (τ lam : ℝ) : ℝ :=
  Real.exp (-τ * lam ^ 2)

theorem gaussianFilterResponse_def (τ : ℝ) :
    gaussianFilterResponse τ = fun lam ↦ Real.exp (-τ * lam ^ 2) := by rfl

@[simp, grind =] theorem gaussianFilterResponse_apply (τ lam : ℝ) :
    gaussianFilterResponse τ lam = Real.exp (-τ * lam ^ 2) := by rfl

/-- Unit DC gain $h_\tau(0) = 1$ of the Gaussian frequency response at zero frequency. -/
theorem gaussianFilterResponse_zero_right (τ : ℝ) :
    gaussianFilterResponse τ 0 = 1 := by simp

/-- Positivity of the Gaussian frequency response $e^{-\tau \lambda^2} > 0$. -/
theorem gaussianFilterResponse_pos (τ lam : ℝ) : 0 < gaussianFilterResponse τ lam :=
  Real.exp_pos _

/-- For $\tau \ge 0$, the Gaussian frequency response is bounded above by $1$. -/
theorem gaussianFilterResponse_le_one {τ : ℝ} (hτ : 0 ≤ τ) (lam : ℝ) :
    gaussianFilterResponse τ lam ≤ 1 := by
  rw [gaussianFilterResponse_apply, Real.exp_le_one_iff]
  nlinarith [sq_nonneg lam]

/-- For every positive semidefinite Laplacian `L` and $\tau \ge 0$, `gaussianFilterResponse τ`
is a $k$-low-pass graph filter for all $1 \le k < |\mathcal{V}|$. -/
theorem isKLowPass_gaussianFilterResponse {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < Fintype.card V) :
    IsKLowPass hL.isHermitian (gaussianFilterResponse τ) k hk1 hklt :=
  isKLowPass_gaussian hL hτ hk1 hklt

/-- Coefficient sequence of the first-order linear low-pass filter `Mem-GF-1` ($a_1 = 1$). -/
def memGF1Coeffs (n : ℕ) : ℝ := if n = 1 then 1 else 0

theorem memGF1Coeffs_def : memGF1Coeffs = fun n ↦ if n = 1 then 1 else 0 := by rfl

@[simp, grind =] theorem memGF1Coeffs_apply (n : ℕ) :
    memGF1Coeffs n = if n = 1 then 1 else 0 := by rfl

/-- Matrix action of the first-order filter `Mem-GF-1`: $f_1(M) = M$. -/
def memGF1Filter {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ := M

theorem memGF1Filter_def (n : Type*) : memGF1Filter (n := n) = fun M ↦ M := by rfl

@[simp, grind =] theorem memGF1Filter_apply {n : Type*} (M : Matrix n n ℝ) :
    memGF1Filter M = M := by rfl

/-- Coefficient sequence of the second-order low-pass filter `Mem-GF-2`
($a_1 = 2$, $a_2 = -1$). -/
def memGF2Coeffs (n : ℕ) : ℝ := if n = 1 then 2 else if n = 2 then -1 else 0

theorem memGF2Coeffs_def :
    memGF2Coeffs = fun n ↦ if n = 1 then 2 else if n = 2 then -1 else 0 := by rfl

@[simp, grind =] theorem memGF2Coeffs_apply (n : ℕ) :
    memGF2Coeffs n = if n = 1 then 2 else if n = 2 then -1 else 0 := by rfl

/-- Matrix action of the second-order filter `Mem-GF-2`: $f_2(M) = 2 M - M^2$. -/
def memGF2Filter {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 : ℝ) • M - M ^ 2

theorem memGF2Filter_def (n : Type*) [Fintype n] [DecidableEq n] :
    memGF2Filter (n := n) = fun M ↦ (2 : ℝ) • M - M ^ 2 := by rfl

@[simp, grind =] theorem memGF2Filter_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : memGF2Filter M = (2 : ℝ) • M - M ^ 2 := by rfl

/-- Exact shifted-Laplacian frequency response identity for `Mem-GF-2`:
$2 (1 - \lambda) - (1 - \lambda)^2 = 1 - \lambda^2$. -/
theorem memGF2_freqResponse_eq (lam : ℝ) :
    2 * (1 - lam) - (1 - lam) ^ 2 = 1 - lam ^ 2 := by ring

/-- Coefficient sequence of the third-order ideal-LPF approximation `Mem-GF-3`
($a_1 = 71/100$, $a_2 = 1/10$, $a_3 = -1/100$). -/
noncomputable def memGF3Coeffs (n : ℕ) : ℝ :=
  if n = 1 then 71 / 100 else if n = 2 then 1 / 10 else if n = 3 then -(1 / 100) else 0

theorem memGF3Coeffs_def :
    memGF3Coeffs = fun n ↦
      if n = 1 then 71 / 100 else if n = 2 then 1 / 10 else if n = 3 then -(1 / 100) else 0 := by
  rfl

@[simp, grind =] theorem memGF3Coeffs_apply (n : ℕ) :
    memGF3Coeffs n =
      if n = 1 then 71 / 100 else if n = 2 then 1 / 10 else if n = 3 then -(1 / 100) else 0 := by
  rfl

/-- Matrix action of the third-order filter `Mem-GF-3`:
$f_3(M) = M + \frac{1}{100}(-M^3 + 10 M^2 - 29 M)$. -/
noncomputable def memGF3Filter {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : Matrix n n ℝ :=
  M + (1 / 100 : ℝ) • (-M ^ 3 + (10 : ℝ) • M ^ 2 - (29 : ℝ) • M)

theorem memGF3Filter_def (n : Type*) [Fintype n] [DecidableEq n] :
    memGF3Filter (n := n) =
      fun M ↦ M + (1 / 100 : ℝ) • (-M ^ 3 + (10 : ℝ) • M ^ 2 - (29 : ℝ) • M) := by rfl

@[simp, grind =] theorem memGF3Filter_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    memGF3Filter M = M + (1 / 100 : ℝ) • (-M ^ 3 + (10 : ℝ) • M ^ 2 - (29 : ℝ) • M) := by rfl

/-- Coefficient sequence of the fifth-order Gaussian-approximating filter `Mem-GF-5`
($a_1 = 8$, $a_2 = 3.1$, $a_3 = -11.2$, $a_4 = 6.2$, $a_5 = -1.1$). -/
noncomputable def memGF5Coeffs (n : ℕ) : ℝ :=
  if n = 1 then 8
  else if n = 2 then 31 / 10
  else if n = 3 then -(112 / 10)
  else if n = 4 then 62 / 10
  else if n = 5 then -(11 / 10)
  else 0

theorem memGF5Coeffs_def :
    memGF5Coeffs = fun n ↦
      if n = 1 then 8
      else if n = 2 then 31 / 10
      else if n = 3 then -(112 / 10)
      else if n = 4 then 62 / 10
      else if n = 5 then -(11 / 10)
      else 0 := by rfl

@[simp, grind =] theorem memGF5Coeffs_apply (n : ℕ) :
    memGF5Coeffs n =
      if n = 1 then 8
      else if n = 2 then 31 / 10
      else if n = 3 then -(112 / 10)
      else if n = 4 then 62 / 10
      else if n = 5 then -(11 / 10)
      else 0 := by rfl

/-- Matrix action of the fifth-order Gaussian-approximating filter `Mem-GF-5`:
$f_5(M) = 8 M + 3.1 M^2 - 11.2 M^3 + 6.2 M^4 - 1.1 M^5$. -/
noncomputable def memGF5Filter {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (8 : ℝ) • M + (31 / 10 : ℝ) • M ^ 2 - (112 / 10 : ℝ) • M ^ 3 +
    (62 / 10 : ℝ) • M ^ 4 - (11 / 10 : ℝ) • M ^ 5

theorem memGF5Filter_def (n : Type*) [Fintype n] [DecidableEq n] :
    memGF5Filter (n := n) = fun M ↦
      (8 : ℝ) • M + (31 / 10 : ℝ) • M ^ 2 - (112 / 10 : ℝ) • M ^ 3 +
        (62 / 10 : ℝ) • M ^ 4 - (11 / 10 : ℝ) • M ^ 5 := by rfl

@[simp, grind =] theorem memGF5Filter_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    memGF5Filter M =
      (8 : ℝ) • M + (31 / 10 : ℝ) • M ^ 2 - (112 / 10 : ℝ) • M ^ 3 +
        (62 / 10 : ℝ) • M ^ 4 - (11 / 10 : ℝ) • M ^ 5 := by rfl

section FilterIdentities
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Evaluating `polyGraphFilter` with `memGF1Coeffs` at order $1$ recovers `memGF1Filter`. -/
theorem polyGraphFilter_memGF1Coeffs (M : Matrix I I ℝ) :
    polyGraphFilter M memGF1Coeffs 1 = memGF1Filter M := by
  ext i j; simp [polyGraphFilter_def, Finset.sum_range_succ]

/-- Spectral `graphFilter` representation of `Mem-GF-1` with response $1 - \lambda$. -/
theorem polyGraphFilter_memGF1Coeffs_eq_graphFilter {P : Matrix I I ℝ} (hP : P.IsHermitian) :
    polyGraphFilter P memGF1Coeffs 1 =
      graphFilter (Matrix.isHermitian_one.sub hP) (fun lam ↦ 1 - lam) := by
  rw [polyGraphFilter_memGF1Coeffs, memGF1Filter_apply]
  exact linearFilter_eq_graphFilter_one_sub hP

/-- Exact zero-error Krylov reproduction of `Mem-GF-1` for all $K \ge 2$. -/
theorem memGFScore_memGF1_eq (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) :
    memGFScore P r_u K memGF1Coeffs 1 = memGF1Filter P *ᵥ r_u.ofLp := by
  rw [memGFScore_eq_polyGraphFilter_mulVec P r_u memGF1Coeffs (by omega),
    polyGraphFilter_memGF1Coeffs]

/-- Evaluating `polyGraphFilter` with `memGF2Coeffs` at order $2$ recovers `memGF2Filter`. -/
theorem polyGraphFilter_memGF2Coeffs (M : Matrix I I ℝ) :
    polyGraphFilter M memGF2Coeffs 2 = memGF2Filter M := by
  ext i j
  simp [polyGraphFilter_def, Finset.sum_range_succ, pow_one]
  ring

/-- Spectral `graphFilter` representation of `Mem-GF-2` with exact response $1 - \lambda^2$. -/
theorem polyGraphFilter_memGF2Coeffs_eq_graphFilter {P : Matrix I I ℝ} (hP : P.IsHermitian) :
    polyGraphFilter P memGF2Coeffs 2 =
      graphFilter (Matrix.isHermitian_one.sub hP) (fun lam ↦ 1 - lam ^ 2) := by
  rw [polyGraphFilter_eq_graphFilter_one_sub hP]
  refine graphFilter_congr (Matrix.isHermitian_one.sub hP) fun k ↦ ?_
  simp [Finset.sum_range_succ]
  ring

/-- Exact zero-error Krylov reproduction of `Mem-GF-2` for all $K \ge 3$. -/
theorem memGFScore_memGF2_eq (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} [NeZero K] (hK : 3 ≤ K) :
    memGFScore P r_u K memGF2Coeffs 2 = memGF2Filter P *ᵥ r_u.ofLp := by
  rw [memGFScore_eq_polyGraphFilter_mulVec P r_u memGF2Coeffs (by omega),
    polyGraphFilter_memGF2Coeffs]

/-- Evaluating `polyGraphFilter` with `memGF3Coeffs` at order $3$ recovers `memGF3Filter`. -/
theorem polyGraphFilter_memGF3Coeffs (M : Matrix I I ℝ) :
    polyGraphFilter M memGF3Coeffs 3 = memGF3Filter M := by
  ext i j
  simp [polyGraphFilter_def, Finset.sum_range_succ, pow_one]
  ring

/-- Spectral `graphFilter` representation of `Mem-GF-3` on $I - P$. -/
theorem polyGraphFilter_memGF3Coeffs_eq_graphFilter {P : Matrix I I ℝ} (hP : P.IsHermitian) :
    polyGraphFilter P memGF3Coeffs 3 =
      graphFilter (Matrix.isHermitian_one.sub hP) (fun lam ↦
        (1 - lam) + (1 / 100) * (-(1 - lam) ^ 3 + 10 * (1 - lam) ^ 2 - 29 * (1 - lam))) := by
  rw [polyGraphFilter_eq_graphFilter_one_sub hP]
  refine graphFilter_congr (Matrix.isHermitian_one.sub hP) fun k ↦ ?_
  simp [Finset.sum_range_succ]
  ring

/-- Exact zero-error Krylov reproduction of `Mem-GF-3` for all $K \ge 4$. -/
theorem memGFScore_memGF3_eq (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} [NeZero K] (hK : 4 ≤ K) :
    memGFScore P r_u K memGF3Coeffs 3 = memGF3Filter P *ᵥ r_u.ofLp := by
  rw [memGFScore_eq_polyGraphFilter_mulVec P r_u memGF3Coeffs (by omega),
    polyGraphFilter_memGF3Coeffs]

/-- Evaluating `polyGraphFilter` with `memGF5Coeffs` at order $5$ recovers `memGF5Filter`. -/
theorem polyGraphFilter_memGF5Coeffs (M : Matrix I I ℝ) :
    polyGraphFilter M memGF5Coeffs 5 = memGF5Filter M := by
  ext i j
  simp [polyGraphFilter_def, Finset.sum_range_succ, pow_one]
  ring

/-- Spectral `graphFilter` representation of `Mem-GF-5` on $I - P$. -/
theorem polyGraphFilter_memGF5Coeffs_eq_graphFilter {P : Matrix I I ℝ} (hP : P.IsHermitian) :
    polyGraphFilter P memGF5Coeffs 5 =
      graphFilter (Matrix.isHermitian_one.sub hP) (fun lam ↦
        8 * (1 - lam) + (31 / 10) * (1 - lam) ^ 2 - (112 / 10) * (1 - lam) ^ 3 +
          (62 / 10) * (1 - lam) ^ 4 - (11 / 10) * (1 - lam) ^ 5) := by
  rw [polyGraphFilter_eq_graphFilter_one_sub hP]
  refine graphFilter_congr (Matrix.isHermitian_one.sub hP) fun k ↦ ?_
  simp [Finset.sum_range_succ]
  ring

/-- Exact zero-error Krylov reproduction of `Mem-GF-5` for all $K \ge 6$. -/
theorem memGFScore_memGF5_eq (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} [NeZero K] (hK : 6 ≤ K) :
    memGFScore P r_u K memGF5Coeffs 5 = memGF5Filter P *ᵥ r_u.ofLp := by
  rw [memGFScore_eq_polyGraphFilter_mulVec P r_u memGF5Coeffs (by omega),
    polyGraphFilter_memGF5Coeffs]

end FilterIdentities
end PredefinedFilters

/-! ### Space and Time Complexity Analysis -/

section ComplexityAnalysis

section SparsityPreservation
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Strict positivity of `normalizedInteraction R γ u i` at every positive entry of a
nonnegative interaction matrix `R`. -/
theorem normalizedInteraction_pos_of_pos {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    {u : U} {i : I} (hui : 0 < R u i) (γ : ℝ) :
    0 < normalizedInteraction R γ u i := by
  have hdu : 0 < userDegreeVec R u := by
    rw [userDegreeVec_apply]
    exact lt_of_lt_of_le hui
      (Finset.single_le_sum (fun j _ ↦ hR u j) (Finset.mem_univ i))
  have hdi : 0 < itemDegreeVec R i := by
    rw [itemDegreeVec_apply]
    exact lt_of_lt_of_le hui
      (Finset.single_le_sum (fun v _ ↦ hR v i) (Finset.mem_univ u))
  rw [normalizedInteraction_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hdu γ) hui) (Real.rpow_pos_of_pos hdi (1 - γ))

/-- Zero-entry equivalence for `normalizedInteraction` on nonnegative interaction matrices. -/
theorem normalizedInteraction_eq_zero_iff {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) (u : U) (i : I) :
    normalizedInteraction R γ u i = 0 ↔ R u i = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hne
  exact (ne_of_gt (normalizedInteraction_pos_of_pos hR
    (lt_of_le_of_ne (hR u i) (Ne.symm hne)) γ)) h0

/-- Degree normalization preserves the exact sparsity pattern of nonnegative interaction
matrices. -/
theorem supportPattern_normalizedInteraction {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) : (normalizedInteraction R γ).supportPattern = R.supportPattern := by
  ext ⟨u, i⟩
  rw [Matrix.mem_supportPattern_iff, Matrix.mem_supportPattern_iff, not_iff_not]
  exact normalizedInteraction_eq_zero_iff hR γ u i

/-- Degree normalization preserves the exact nonzero count $\mathrm{nnz}(\tilde{R}) =
\mathrm{nnz}(R)$ for nonnegative `R`. -/
theorem nnz_normalizedInteraction_eq {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) (γ : ℝ) :
    (normalizedInteraction R γ).nnz = R.nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def, supportPattern_normalizedInteraction hR γ]

/-- Strict positivity of `adjustedInteraction R γ s u i` at every positive entry of a
nonnegative interaction matrix `R`. -/
theorem adjustedInteraction_pos_of_pos {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    {u : U} {i : I} (hui : 0 < R u i) (γ s : ℝ) :
    0 < adjustedInteraction R γ s u i := by
  rw [adjustedInteraction_apply]
  exact Real.rpow_pos_of_pos (normalizedInteraction_pos_of_pos hR hui γ) s

/-- Zero-entry equivalence for `adjustedInteraction` under $R \ge 0$ and $s \ne 0$. -/
theorem adjustedInteraction_eq_zero_iff {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (u : U) (i : I) :
    adjustedInteraction R γ s u i = 0 ↔ R u i = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne
    exact (ne_of_gt (adjustedInteraction_pos_of_pos hR
      (lt_of_le_of_ne (hR u i) (Ne.symm hne)) γ s)) h0
  · rw [adjustedInteraction_apply, (normalizedInteraction_eq_zero_iff hR γ u i).mpr h0,
      Real.zero_rpow hs]

/-- Hadamard power adjustment preserves the exact sparsity pattern of nonnegative interaction
matrices whenever $s \ne 0$. -/
theorem supportPattern_adjustedInteraction {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (adjustedInteraction R γ s).supportPattern = R.supportPattern := by
  ext ⟨u, i⟩
  rw [Matrix.mem_supportPattern_iff, Matrix.mem_supportPattern_iff, not_iff_not]
  exact adjustedInteraction_eq_zero_iff hR γ hs u i

/-- Exact nonzero preservation $\mathrm{nnz}(\bar{R}) = \mathrm{nnz}(R)$ under $R \ge 0$ and
$s \ne 0$. -/
theorem nnz_adjustedInteraction_eq {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (adjustedInteraction R γ s).nnz = R.nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def, supportPattern_adjustedInteraction hR γ hs]

/-- Two-hop positivity characterization of `memGFSimilarity`: under $R \ge 0$ and $s \ne 0$,
$\tilde{P}_{i_1, i_2} > 0$ if and only if some user interacts with both $i_1$ and $i_2$. -/
theorem memGFSimilarity_pos_iff {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (i₁ i₂ : I) :
    0 < memGFSimilarity R γ s i₁ i₂ ↔ ∃ u : U, R u i₁ ≠ 0 ∧ R u i₂ ≠ 0 := by
  rw [memGFSimilarity_apply]
  have hterm_nonneg : ∀ u : U,
      0 ≤ adjustedInteraction R γ s u i₁ * adjustedInteraction R γ s u i₂ := fun u ↦
    mul_nonneg (adjustedInteraction_nonneg hR γ s u i₁)
      (adjustedInteraction_nonneg hR γ s u i₂)
  rw [Finset.sum_pos_iff_of_nonneg fun u _ ↦ hterm_nonneg u]
  refine ⟨fun ⟨u, _, hpos⟩ ↦ ⟨u, ?_, ?_⟩, fun ⟨u, hi₁, hi₂⟩ ↦ ⟨u, Finset.mem_univ u, ?_⟩⟩
  · intro h0
    rw [(adjustedInteraction_eq_zero_iff hR γ hs u i₁).mpr h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · intro h0
    rw [(adjustedInteraction_eq_zero_iff hR γ hs u i₂).mpr h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact mul_pos
      (adjustedInteraction_pos_of_pos hR (lt_of_le_of_ne (hR u i₁) (Ne.symm hi₁)) γ s)
      (adjustedInteraction_pos_of_pos hR (lt_of_le_of_ne (hR u i₂) (Ne.symm hi₂)) γ s)

/-- Two-hop support characterization of `memGFSimilarity`: under $R \ge 0$ and $s \ne 0$,
$\tilde{P}_{i_1, i_2} \ne 0$ if and only if items $i_1$ and $i_2$ share an interacting user. -/
theorem memGFSimilarity_ne_zero_iff {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (i₁ i₂ : I) :
    memGFSimilarity R γ s i₁ i₂ ≠ 0 ↔ ∃ u : U, R u i₁ ≠ 0 ∧ R u i₂ ≠ 0 := by
  refine ⟨fun hne ↦ (memGFSimilarity_pos_iff hR γ hs i₁ i₂).mp
    (lt_of_le_of_ne (memGFSimilarity_nonneg hR γ s i₁ i₂) (Ne.symm hne)),
    fun h ↦ ne_of_gt ((memGFSimilarity_pos_iff hR γ hs i₁ i₂).mpr h)⟩

end SparsityPreservation

/-- Two-hop quadratic fill-in witness: for every item count $n \ge 2$, $\gamma \in \mathbb{R}$,
and $s \ne 0$, a single user interacting with all $n$ items satisfies $\mathrm{nnz}(R) = n$
while $\mathrm{nnz}(\tilde{P}) = n^2 > \mathrm{nnz}(R)$. -/
theorem exists_twoHop_nnz_quadratic (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ∃ R : Matrix (Fin 1) (Fin n) ℝ,
      (∀ u i, 0 ≤ R u i) ∧ R.nnz = n ∧ (memGFSimilarity R γ s).nnz = n ^ 2 ∧
        R.nnz < (memGFSimilarity R γ s).nnz := by
  let R : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have hR : ∀ u i, 0 ≤ R u i := fun _ _ ↦ zero_le_one
  have hR_supp : R.supportPattern = Set.univ := by
    ext ⟨u, i⟩; simp [R, Matrix.mem_supportPattern_iff]
  have hP_supp : (memGFSimilarity R γ s).supportPattern = Set.univ := by
    ext ⟨i₁, i₂⟩
    simp only [Matrix.mem_supportPattern_iff, Set.mem_univ, iff_true,
      memGFSimilarity_ne_zero_iff hR γ hs]
    exact ⟨0, by simp [R]⟩
  have hR_nnz : R.nnz = n := by
    rw [Matrix.nnz_def, hR_supp, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      one_mul]
  have hP_nnz : (memGFSimilarity R γ s).nnz = n ^ 2 := by
    rw [Matrix.nnz_def, hP_supp, Set.ncard_univ, Nat.card_prod, Nat.card_fin, ← sq]
  exact ⟨R, hR, hR_nnz, hP_nnz, by rw [hR_nnz, hP_nnz]; nlinarith⟩

section SpaceAndTimeModels

/-- Nonzero column support $\{j \mid M_{i,j} \ne 0\}$ of row `i` of a real matrix `M`. -/
noncomputable def rowSupport {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) : Finset n :=
  by classical exact Finset.univ.filter fun j : n ↦ M i j ≠ 0

theorem rowSupport_def {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) :
    rowSupport M i = (by classical exact Finset.univ.filter fun j : n ↦ M i j ≠ 0) := by rfl

@[simp, grind =] theorem mem_rowSupport_iff {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) :
    j ∈ rowSupport M i ↔ M i j ≠ 0 := by
  classical simp [rowSupport_def]

/-- Sparse matrix–vector product identity: entry `i` of `M *ᵥ x` sums strictly over the
nonzero row support `rowSupport M i`. -/
theorem mulVec_eq_sum_rowSupport {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (x : n → ℝ) (i : m) :
    (M *ᵥ x) i = ∑ j ∈ rowSupport M i, M i j * x j := by
  rw [mulVec, dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [mem_rowSupport_iff, not_not] at hj
  rw [hj, zero_mul]

/-- Summing row-support cardinalities over all rows equals the matrix nonzero count `M.nnz`. -/
theorem sum_card_rowSupport_eq_nnz {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    (∑ i : m, (rowSupport M i).card) = M.nnz := by
  classical
  rw [Matrix.nnz_def, Set.ncard_eq_toFinset_card' M.supportPattern, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, mem_rowSupport_iff, true_and] at hp
    simpa [Matrix.mem_supportPattern_iff] using hp
  · cases p₁; cases p₂; simpa using h
  · have hq' : M q.1 q.2 ≠ 0 := by simpa [Matrix.mem_supportPattern_iff] using hq
    exact ⟨⟨q.1, q.2⟩, by simp [hq'], rfl⟩

/-- Any $K \times K$ tridiagonal matrix has at most $3 K$ nonzero entries. -/
theorem nnz_isTridiagonal_le {K : ℕ} {T : Matrix (Fin K) (Fin K) ℝ}
    (hT : T.IsTridiagonal) : T.nnz ≤ 3 * K := by
  rw [← sum_card_rowSupport_eq_nnz]
  have hrow : ∀ i : Fin K, (rowSupport T i).card ≤ 3 := fun i ↦ by
    have hsub : (rowSupport T i).map ⟨Fin.val, Fin.val_injective⟩ ⊆
        Finset.Icc ((i : ℕ) - 1) ((i : ℕ) + 1) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      rw [mem_rowSupport_iff] at hj
      have hband : ¬ ((i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) :=
        fun h ↦ hj (Matrix.isTridiagonal_iff.mp hT i j h)
      simp only [Function.Embedding.coeFn_mk, Finset.mem_Icc]
      omega
    calc (rowSupport T i).card
        = ((rowSupport T i).map ⟨Fin.val, Fin.val_injective⟩).card := (Finset.card_map _).symm
      _ ≤ (Finset.Icc ((i : ℕ) - 1) ((i : ℕ) + 1)).card := Finset.card_le_card hsub
      _ ≤ 3 := by rw [Nat.card_Icc]; omega
  calc ∑ i : Fin K, (rowSupport T i).card
      ≤ ∑ _i : Fin K, 3 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = 3 * K := by simp [mul_comm]

/-- Nonzero count bound for the Lanczos tridiagonal projection `userProjectedTridiag`. -/
theorem nnz_userProjectedTridiag_le {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) :
    (userProjectedTridiag P r_u K).nnz ≤ 3 * K :=
  nnz_isTridiagonal_le (isTridiagonal_userProjectedTridiag P r_u K)

/-- Per-user working-set scalar storage count $\mathrm{nnz}(\bar{R}) + |\mathcal{I}| K + K^2$
of `Mem-GF` storing sparse $\bar{R}$, basis $Q_u \in \mathbb{R}^{|\mathcal{I}| \times K}$, and
projected matrix $T_u \in \mathbb{R}^{K \times K}$. -/
noncomputable def memGFSpaceFootprint {U I : Type*} [Fintype I]
    (Rbar : Matrix U I ℝ) (K : ℕ) : ℕ :=
  Rbar.nnz + Fintype.card I * K + K ^ 2

theorem memGFSpaceFootprint_def {U I : Type*} [Fintype I] (Rbar : Matrix U I ℝ) :
    memGFSpaceFootprint Rbar = fun K ↦ Rbar.nnz + Fintype.card I * K + K ^ 2 := by rfl

@[simp, grind =] theorem memGFSpaceFootprint_apply {U I : Type*} [Fintype I]
    (Rbar : Matrix U I ℝ) (K : ℕ) :
    memGFSpaceFootprint Rbar K = Rbar.nnz + Fintype.card I * K + K ^ 2 := by rfl

/-- Exact space footprint identity $\mathrm{nnz}(R) + |\mathcal{I}| K + K^2$ for `Mem-GF`
under $R \ge 0$ and $s \ne 0$. -/
theorem memGFSpaceFootprint_adjustedInteraction_eq {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (K : ℕ) :
    memGFSpaceFootprint (adjustedInteraction R γ s) K =
      R.nnz + Fintype.card I * K + K ^ 2 := by
  rw [memGFSpaceFootprint_apply, nnz_adjustedInteraction_eq hR γ hs]

/-- Strict memory savings of `Mem-GF` over dense $|\mathcal{I}|^2$ similarity storage whenever
$\mathrm{nnz}(R) + |\mathcal{I}| K + K^2 < |\mathcal{I}|^2$. -/
theorem memGFSpaceFootprint_adjustedInteraction_lt_card_sq {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) {K : ℕ}
    (hsparse : R.nnz + Fintype.card I * K + K ^ 2 < Fintype.card I ^ 2) :
    memGFSpaceFootprint (adjustedInteraction R γ s) K < Fintype.card I ^ 2 := by
  rwa [memGFSpaceFootprint_adjustedInteraction_eq hR γ hs K]

/-- Recursive Horner accumulator evaluating $\sum_{j=0}^m a_{N-m+j} M^j x$ using one matrix–vector
product with `M` per step. -/
def hornerFilterVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ)
    (x : n → ℝ) : ℕ → (n → ℝ)
  | 0 => a N • x
  | m + 1 => a (N - (m + 1)) • x + M *ᵥ hornerFilterVec M a N x m

@[simp, grind =] theorem hornerFilterVec_zero {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (a : ℕ → ℝ) (N : ℕ) (x : n → ℝ) :
    hornerFilterVec M a N x 0 = a N • x := by rfl

@[simp, grind =] theorem hornerFilterVec_succ {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (a : ℕ → ℝ) (N : ℕ) (x : n → ℝ) (m : ℕ) :
    hornerFilterVec M a N x (m + 1) =
      a (N - (m + 1)) • x + M *ᵥ hornerFilterVec M a N x m := by rfl

private lemma hornerFilterVec_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) (x : n → ℝ) :
    ∀ {m : ℕ}, m ≤ N →
      hornerFilterVec M a N x m =
        ∑ j ∈ Finset.range (m + 1), a (N - m + j) • ((M ^ j) *ᵥ x)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [hornerFilterVec_succ, hornerFilterVec_eq_sum M a N x (Nat.le_of_succ_le hm), mulVec_sum,
      Finset.sum_range_succ' _ (m + 1), pow_zero, one_mulVec, add_zero, add_comm]
    refine congrArg (· + a (N - (m + 1)) • x) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hidx : N - m + j = N - (m + 1) + (j + 1) := by omega
    rw [mulVec_smul, mulVec_mulVec, ← pow_succ', hidx]

/-- After $N$ matrix–vector multiplications with `M`, `hornerFilterVec M a N x N` equals
`polyGraphFilter M a N *ᵥ x`. -/
theorem hornerFilterVec_eq_polyGraphFilter_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) (x : n → ℝ) :
    hornerFilterVec M a N x N = polyGraphFilter M a N *ᵥ x := by
  rw [hornerFilterVec_eq_sum M a N x le_rfl, polyGraphFilter_def, sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.sub_self, zero_add, smul_mulVec]

/-- Sparse nonzero multiply-add count $\mathrm{nnz}(\bar{R}) + \mathrm{nnz}(\bar{R}^\top)$ of one
matrix-free Gram product `gramMulVec Rbar q = Rbarᵀ *ᵥ (Rbar *ᵥ q)`. -/
noncomputable def gramMulVecSparseOps {U I : Type*} (Rbar : Matrix U I ℝ) : ℕ :=
  Rbar.nnz + Rbarᵀ.nnz

theorem gramMulVecSparseOps_def {U I : Type*} (Rbar : Matrix U I ℝ) :
    gramMulVecSparseOps Rbar = Rbar.nnz + Rbarᵀ.nnz := by rfl

@[simp, grind =] theorem gramMulVecSparseOps_eq_two_mul_nnz {U I : Type*}
    (Rbar : Matrix U I ℝ) :
    gramMulVecSparseOps Rbar = 2 * Rbar.nnz := by
  rw [gramMulVecSparseOps_def, Matrix.nnz_transpose, two_mul]

/-- Stage-1 arithmetic work count of $K$-step matrix-free Lanczos across $|\mathcal{U}|$ users:
$|\mathcal{U}| K (2\,\mathrm{nnz}(\bar{R}) + |\mathcal{I}|)$. -/
noncomputable def memGFLanczosOps {U I : Type*} [Fintype U] [Fintype I]
    (Rbar : Matrix U I ℝ) (K : ℕ) : ℕ :=
  Fintype.card U * K * (gramMulVecSparseOps Rbar + Fintype.card I)

theorem memGFLanczosOps_def {U I : Type*} [Fintype U] [Fintype I]
    (Rbar : Matrix U I ℝ) (K : ℕ) :
    memGFLanczosOps Rbar K =
      Fintype.card U * K * (gramMulVecSparseOps Rbar + Fintype.card I) := by rfl

/-- Stage-2 reduced dense-filter and score-reconstruction operation count across $|\mathcal{U}|$
users: $|\mathcal{U}| (N K^2 + |\mathcal{I}| K)$. -/
def memGFReconstructionOps (U I : Type*) [Fintype U] [Fintype I] (K N : ℕ) : ℕ :=
  Fintype.card U * (N * K ^ 2 + Fintype.card I * K)

theorem memGFReconstructionOps_def (U I : Type*) [Fintype U] [Fintype I] (K N : ℕ) :
    memGFReconstructionOps U I K N = Fintype.card U * (N * K ^ 2 + Fintype.card I * K) := by rfl

/-- Total preprocessing operation count combining $K$-step Lanczos construction and dense
reduced-space polynomial filtering with reconstruction. -/
noncomputable def memGFTotalOps {U I : Type*} [Fintype U] [Fintype I]
    (Rbar : Matrix U I ℝ) (K N : ℕ) : ℕ :=
  memGFLanczosOps Rbar K + memGFReconstructionOps U I K N

theorem memGFTotalOps_def {U I : Type*} [Fintype U] [Fintype I]
    (Rbar : Matrix U I ℝ) (K N : ℕ) :
    memGFTotalOps Rbar K N = memGFLanczosOps Rbar K + memGFReconstructionOps U I K N := by rfl

/-- Total preprocessing operation count using $N$-step tridiagonal Horner evaluation
(`nnz(T_u) ≤ 3 K`) and $Q_u$ score reconstruction across $|\mathcal{U}|$ users. -/
noncomputable def memGFTridiagOps {U I : Type*} [Fintype U] [Fintype I]
    (Rbar : Matrix U I ℝ) (K N : ℕ) : ℕ :=
  memGFLanczosOps Rbar K + Fintype.card U * (3 * N * K + Fintype.card I * K)

theorem memGFTridiagOps_def {U I : Type*} [Fintype U] [Fintype I]
    (Rbar : Matrix U I ℝ) (K N : ℕ) :
    memGFTridiagOps Rbar K N =
      memGFLanczosOps Rbar K + Fintype.card U * (3 * N * K + Fintype.card I * K) := by rfl

section AdjustedComplexityBounds
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Exact Stage-1 Lanczos operation count in terms of $\mathrm{nnz}(R)$ for $R \ge 0$ and
$s \ne 0$. -/
theorem memGFLanczosOps_adjustedInteraction_eq {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (K : ℕ) :
    memGFLanczosOps (adjustedInteraction R γ s) K =
      Fintype.card U * K * (2 * R.nnz + Fintype.card I) := by
  rw [memGFLanczosOps_def, gramMulVecSparseOps_eq_two_mul_nnz, nnz_adjustedInteraction_eq hR γ hs]

/-- Linear-scaling upper bound $\le 3 |\mathcal{U}| K (\mathrm{nnz}(R) + |\mathcal{I}|)$ on
`memGFTotalOps` whenever $R \ge 0$, $s \ne 0$, and $N K \le |\mathcal{I}|$. -/
theorem memGFTotalOps_adjustedInteraction_le {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) {K N : ℕ} (hNKI : N * K ≤ Fintype.card I) :
    memGFTotalOps (adjustedInteraction R γ s) K N ≤
      3 * Fintype.card U * K * (R.nnz + Fintype.card I) := by
  rw [memGFTotalOps_def, memGFLanczosOps_adjustedInteraction_eq hR γ hs,
    memGFReconstructionOps_def]
  have hNK2 : N * K ^ 2 ≤ Fintype.card I * K := by
    calc N * K ^ 2 = (N * K) * K := by ring
      _ ≤ Fintype.card I * K := Nat.mul_le_mul_right K hNKI
  have hperUser :
      K * (2 * R.nnz + Fintype.card I) + (N * K ^ 2 + Fintype.card I * K) ≤
        3 * K * (R.nnz + Fintype.card I) := by
    have h1 : K * (2 * R.nnz + Fintype.card I) = 2 * (K * R.nnz) + Fintype.card I * K := by ring
    have h2 : 3 * K * (R.nnz + Fintype.card I) = 3 * (K * R.nnz) + 3 * (Fintype.card I * K) := by
      ring
    omega
  calc Fintype.card U * K * (2 * R.nnz + Fintype.card I) +
          Fintype.card U * (N * K ^ 2 + Fintype.card I * K)
      = Fintype.card U *
          (K * (2 * R.nnz + Fintype.card I) + (N * K ^ 2 + Fintype.card I * K)) := by ring
    _ ≤ Fintype.card U * (3 * K * (R.nnz + Fintype.card I)) :=
        Nat.mul_le_mul_left (Fintype.card U) hperUser
    _ = 3 * Fintype.card U * K * (R.nnz + Fintype.card I) := by ring

/-- Linear-scaling upper bound $\le 5 |\mathcal{U}| K (\mathrm{nnz}(R) + |\mathcal{I}|)$ on
tridiagonal-Horner `memGFTridiagOps` in the zero-error regime $N < K \le |\mathcal{I}|$. -/
theorem memGFTridiagOps_adjustedInteraction_le {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (γ : ℝ) {s : ℝ} (hs : s ≠ 0) {K N : ℕ} (hNK : N < K) (hKI : K ≤ Fintype.card I) :
    memGFTridiagOps (adjustedInteraction R γ s) K N ≤
      5 * Fintype.card U * K * (R.nnz + Fintype.card I) := by
  rw [memGFTridiagOps_def, memGFLanczosOps_adjustedInteraction_eq hR γ hs]
  have hNI : N ≤ Fintype.card I := Nat.le_of_lt (lt_of_lt_of_le hNK hKI)
  have h3NK : 3 * N * K ≤ 3 * (Fintype.card I * K) := by
    calc 3 * N * K = 3 * (N * K) := by ring
      _ ≤ 3 * (Fintype.card I * K) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right K hNI)
  have hperUser :
      K * (2 * R.nnz + Fintype.card I) + (3 * N * K + Fintype.card I * K) ≤
        5 * K * (R.nnz + Fintype.card I) := by
    have h1 : K * (2 * R.nnz + Fintype.card I) = 2 * (K * R.nnz) + Fintype.card I * K := by ring
    have h2 : 5 * K * (R.nnz + Fintype.card I) = 5 * (K * R.nnz) + 5 * (Fintype.card I * K) := by
      ring
    omega
  calc Fintype.card U * K * (2 * R.nnz + Fintype.card I) +
          Fintype.card U * (3 * N * K + Fintype.card I * K)
      = Fintype.card U *
          (K * (2 * R.nnz + Fintype.card I) + (3 * N * K + Fintype.card I * K)) := by ring
    _ ≤ Fintype.card U * (5 * K * (R.nnz + Fintype.card I)) :=
        Nat.mul_le_mul_left (Fintype.card U) hperUser
    _ = 5 * Fintype.card U * K * (R.nnz + Fintype.card I) := by ring

end AdjustedComplexityBounds
end SpaceAndTimeModels
end ComplexityAnalysis

/-! ### Sharpness of `N < K` and Joint Intended-Domain Non-Vacuity Witness -/

section SharpnessAndWitness

private def sharpnessInteraction : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun u i ↦ if (i : ℕ) = (u : ℕ) ∨ (u : ℕ) = (i : ℕ) + 1 then 1 else 0

private lemma sharpnessInteraction_nonneg (u i : Fin 3) : 0 ≤ sharpnessInteraction u i := by
  simp only [sharpnessInteraction, of_apply]; split_ifs <;> norm_num

/-- Sharpness of the hypothesis $N < K$: there exists a nonnegative $3 \times 3$ user–item
interaction matrix `R` whose similarity matrix $P = \mathrm{memGFSimilarity}\;R\;(1/2)\;1$ has
full $K = 2$ Krylov dimension without breakdown at user `0`, yet for degree $N = 2$ ($K \le N$),
`memGFScore P (userSignalEuclidean R 0) 2 memGF2Coeffs 2` fails to equal
`polyGraphFilter P memGF2Coeffs 2 *ᵥ userSignal R 0`. -/
theorem exists_memGFScore_ne_polyGraphFilter_mulVec_of_le :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3),
      (∀ v i, 0 ≤ R v i) ∧
      let P := memGFSimilarity R (1 / 2) 1
      let r_u := userSignalEuclidean R u
      Module.finrank ℝ (euclideanKrylovSubspace P r_u 2) = 2 ∧
      memGFScore P r_u 2 memGF2Coeffs 2 ≠ polyGraphFilter P memGF2Coeffs 2 *ᵥ userSignal R u := by
  refine ⟨sharpnessInteraction, 0, sharpnessInteraction_nonneg, ?_⟩
  dsimp only
  let P := memGFSimilarity sharpnessInteraction (1 / 2) 1
  let r_u := userSignalEuclidean sharpnessInteraction 0
  have hP20 : P 2 0 = 0 := by
    by_contra hne
    obtain ⟨v, hv2, hv0⟩ :=
      (memGFSimilarity_ne_zero_iff sharpnessInteraction_nonneg (1 / 2) one_ne_zero 2 0).mp hne
    fin_cases v <;> simp [sharpnessInteraction] at hv2 hv0
  have hP10 : 0 < P 1 0 :=
    (memGFSimilarity_pos_iff sharpnessInteraction_nonneg (1 / 2) one_ne_zero 1 0).mpr
      ⟨1, by simp [sharpnessInteraction], by simp [sharpnessInteraction]⟩
  have hP21 : 0 < P 2 1 :=
    (memGFSimilarity_pos_iff sharpnessInteraction_nonneg (1 / 2) one_ne_zero 2 1).mpr
      ⟨2, by simp [sharpnessInteraction], by simp [sharpnessInteraction]⟩
  have hr0 : r_u.ofLp 0 = 1 := by simp [r_u, sharpnessInteraction]
  have hr1 : r_u.ofLp 1 = 0 := by simp [r_u, sharpnessInteraction]
  have hr2 : r_u.ofLp 2 = 0 := by simp [r_u, sharpnessInteraction]
  have hPr1 : (P *ᵥ r_u.ofLp) 1 = P 1 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, hr0, hr1, hr2]
  have hPr2 : (P *ᵥ r_u.ofLp) 2 = 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, hr0, hr1, hr2, hP20]
  have hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u 2) = 2 := by
    rw [finrank_euclideanKrylovSubspace_eq]
    refine le_antisymm
      ((finrank_matrixKrylovSubspace_le P r_u.ofLp 2).trans (by simp)) ?_
    let b : Fin 2 → matrixKrylovSubspace P r_u.ofLp 2 := fun k ↦
      ⟨(P ^ (k : ℕ)) *ᵥ r_u.ofLp, pow_mulVec_mem_matrixKrylovSubspace P r_u.ofLp k.isLt⟩
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval := congrArg Subtype.val hc
      rw [Fin.sum_univ_two] at hval
      have hc1 : c 1 = 0 := by
        have h1 := congr_fun hval 1
        simp only [b, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one, hr1, hPr1, smul_eq_mul,
          mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt hP10)
      have hc0 : c 0 = 0 := by
        have h0 := congr_fun hval 0
        simp only [b, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one, hr0, hc1, smul_eq_mul,
          mul_one, zero_mul, add_zero] at h0
        exact h0
      intro k; fin_cases k <;> assumption
    simpa using hli.fintype_card_le_finrank
  refine ⟨hdim, fun heq ↦ ?_⟩
  have hq0_1 : (Matrix.lanczosVec P r_u 0).ofLp 1 = 0 := by
    rw [lanczosVec_zero_eq]; simp [hr1]
  have hq0_2 : (Matrix.lanczosVec P r_u 0).ofLp 2 = 0 := by
    rw [lanczosVec_zero_eq]; simp [hr2]
  have hPq0_2 : (P.toEuclideanLin (Matrix.lanczosVec P r_u 0)).ofLp 2 = 0 := by
    change (P *ᵥ (Matrix.lanczosVec P r_u 0).ofLp) 2 = 0
    simp only [mulVec, dotProduct, Fin.sum_univ_three, hP20, hq0_1, hq0_2, zero_mul, mul_zero,
      add_zero]
  have hres0_2 : (Matrix.lanczosRes P r_u 0).ofLp 2 = 0 := by
    rw [Matrix.lanczosRes_zero]
    change (P.toEuclideanLin (Matrix.lanczosVec P r_u 0)).ofLp 2 -
      Matrix.lanczosDiag P r_u 0 * (Matrix.lanczosVec P r_u 0).ofLp 2 = 0
    rw [hPq0_2, hq0_2, mul_zero, sub_zero]
  have hq1_2 : (Matrix.lanczosVec P r_u 1).ofLp 2 = 0 := by
    rw [Matrix.lanczosVec_succ]
    change (Matrix.lanczosSubdiag P r_u 0)⁻¹ * (Matrix.lanczosRes P r_u 0).ofLp 2 = 0
    rw [hres0_2, mul_zero]
  have hmem2 : memGFScore P r_u 2 memGF2Coeffs 2 2 = 0 := by
    rw [memGFScore_def]
    simp only [Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two, userKrylovBasis_apply,
      Fin.val_zero, Fin.val_one, hq0_2, hq1_2, zero_mul, add_zero, smul_zero]
  have hpoly2 :
      (polyGraphFilter P memGF2Coeffs 2 *ᵥ userSignal sharpnessInteraction 0) 2 < 0 := by
    rw [← userSignalEuclidean_ofLp, polyGraphFilter_memGF2Coeffs, memGF2Filter_apply, sub_mulVec,
      smul_mulVec, sq, ← mulVec_mulVec]
    have hP2r_2 : (P *ᵥ (P *ᵥ r_u.ofLp)) 2 = P 2 1 * P 1 0 := by
      rw [mulVec, dotProduct, Fin.sum_univ_three, hP20, hPr1, hPr2]
      ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hPr2, hP2r_2]
    nlinarith [mul_pos hP21 hP10]
  rw [heq] at hmem2
  exact (ne_of_lt hpoly2) hmem2

/-- Sparse binary $3 \times 4$ collaborative filtering interaction matrix in which user `u`
interacts with items `u` and `u + 1`, inducing a connected two-hop item chain on `Fin 4`. -/
def benchmarkInteraction : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun u i ↦ if (i : ℕ) = (u : ℕ) ∨ (i : ℕ) = (u : ℕ) + 1 then 1 else 0

theorem benchmarkInteraction_def :
    benchmarkInteraction =
      Matrix.of fun (u : Fin 3) (i : Fin 4) ↦
        if (i : ℕ) = (u : ℕ) ∨ (i : ℕ) = (u : ℕ) + 1 then 1 else 0 := by rfl

@[simp, grind =] theorem benchmarkInteraction_apply (u : Fin 3) (i : Fin 4) :
    benchmarkInteraction u i =
      if (i : ℕ) = (u : ℕ) ∨ (i : ℕ) = (u : ℕ) + 1 then 1 else 0 := by rfl

/-- Entrywise nonnegativity of `benchmarkInteraction`. -/
theorem benchmarkInteraction_nonneg (u : Fin 3) (i : Fin 4) :
    0 ≤ benchmarkInteraction u i := by
  rw [benchmarkInteraction_apply]; split_ifs <;> norm_num

/-- Joint intended-domain verification on `benchmarkInteraction` ($\gamma = 1/2$, $s = 1$,
$K = 3$, $N = 2$ with `Mem-GF-2` at user `0`): nonnegativity, exact sparsity preservation
$\mathrm{nnz}(\bar{R}) = \mathrm{nnz}(R)$, positive semidefinite symmetric similarity, full
three-dimensional Krylov basis without Lanczos breakdown, orthonormal Galerkin tridiagonal
compression, exact zero-error `Mem-GF-2` score reproduction, and linear-scaling complexity. -/
theorem benchmarkInteraction_joint_guarantees :
    (∀ u i, 0 ≤ benchmarkInteraction u i) ∧
      (adjustedInteraction benchmarkInteraction (1 / 2) 1).nnz = benchmarkInteraction.nnz ∧
      let P := memGFSimilarity benchmarkInteraction (1 / 2) 1
      let r₀ := userSignalEuclidean benchmarkInteraction 0
      P.IsSymm ∧ P.PosSemidef ∧
      Module.finrank ℝ (euclideanKrylovSubspace P r₀ 3) = 3 ∧
      (userKrylovBasis P r₀ 3)ᵀ * userKrylovBasis P r₀ 3 = 1 ∧
      (userKrylovBasis P r₀ 3)ᵀ * P * userKrylovBasis P r₀ 3 = userProjectedTridiag P r₀ 3 ∧
      memGFAllScores benchmarkInteraction (1 / 2) 1 3 memGF2Coeffs 2 0 =
        polyGraphFilter P memGF2Coeffs 2 *ᵥ userSignal benchmarkInteraction 0 ∧
      memGFTridiagOps (adjustedInteraction benchmarkInteraction (1 / 2) 1) 3 2 ≤
        5 * Fintype.card (Fin 3) * 3 *
          (benchmarkInteraction.nnz + Fintype.card (Fin 4)) := by
  refine ⟨benchmarkInteraction_nonneg,
    nnz_adjustedInteraction_eq benchmarkInteraction_nonneg (1 / 2) one_ne_zero, ?_⟩
  dsimp only
  let P := memGFSimilarity benchmarkInteraction (1 / 2) 1
  let r₀ := userSignalEuclidean benchmarkInteraction 0
  have hP20 : P 2 0 = 0 := by
    by_contra hne
    obtain ⟨u, hu2, hu0⟩ :=
      (memGFSimilarity_ne_zero_iff benchmarkInteraction_nonneg (1 / 2) one_ne_zero 2 0).mp hne
    fin_cases u <;> simp at hu2 hu0
  have hP30 : P 3 0 = 0 := by
    by_contra hne
    obtain ⟨u, hu3, hu0⟩ :=
      (memGFSimilarity_ne_zero_iff benchmarkInteraction_nonneg (1 / 2) one_ne_zero 3 0).mp hne
    fin_cases u <;> simp at hu3 hu0
  have hP31 : P 3 1 = 0 := by
    by_contra hne
    obtain ⟨u, hu3, hu1⟩ :=
      (memGFSimilarity_ne_zero_iff benchmarkInteraction_nonneg (1 / 2) one_ne_zero 3 1).mp hne
    fin_cases u <;> simp at hu3 hu1
  have hP21 : 0 < P 2 1 :=
    (memGFSimilarity_pos_iff benchmarkInteraction_nonneg (1 / 2) one_ne_zero 2 1).mpr
      ⟨1, by simp, by simp⟩
  have hP32 : 0 < P 3 2 :=
    (memGFSimilarity_pos_iff benchmarkInteraction_nonneg (1 / 2) one_ne_zero 3 2).mpr
      ⟨2, by simp, by simp⟩
  have hr0 : r₀.ofLp 0 = 1 := by simp [r₀]
  have hr1 : r₀.ofLp 1 = 1 := by simp [r₀]
  have hr2 : r₀.ofLp 2 = 0 := by simp [r₀]
  have hr3 : r₀.ofLp 3 = 0 := by simp [r₀]
  have hPr2 : (P *ᵥ r₀.ofLp) 2 = P 2 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_four, hr0, hr1, hr2, hr3, hP20]
  have hPr3 : (P *ᵥ r₀.ofLp) 3 = 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_four, hr0, hr1, hr2, hr3, hP30, hP31]
  have hP2r3 : ((P ^ 2) *ᵥ r₀.ofLp) 3 = P 3 2 * P 2 1 := by
    rw [sq, ← mulVec_mulVec, mulVec, dotProduct, Fin.sum_univ_four, hP30, hP31, hPr2, hPr3]
    ring
  have hdim : Module.finrank ℝ (euclideanKrylovSubspace P r₀ 3) = 3 := by
    rw [finrank_euclideanKrylovSubspace_eq]
    refine le_antisymm
      ((finrank_matrixKrylovSubspace_le P r₀.ofLp 3).trans (by simp)) ?_
    let b : Fin 3 → matrixKrylovSubspace P r₀.ofLp 3 := fun k ↦
      ⟨(P ^ (k : ℕ)) *ᵥ r₀.ofLp, pow_mulVec_mem_matrixKrylovSubspace P r₀.ofLp k.isLt⟩
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval := congrArg Subtype.val hc
      rw [Fin.sum_univ_three] at hval
      have hc2 : c 2 = 0 := by
        have h3 := congr_fun hval 3
        simp only [b, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one, Fin.val_two, hr3, hPr3, hP2r3,
          smul_eq_mul, mul_zero, zero_add] at h3
        exact (mul_eq_zero.mp h3).resolve_right (ne_of_gt (mul_pos hP32 hP21))
      have hc1 : c 1 = 0 := by
        have h2 := congr_fun hval 2
        simp only [b, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one, Fin.val_two, hr2, hPr2, hc2,
          smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_right (ne_of_gt hP21)
      have hc0 : c 0 = 0 := by
        have h0 := congr_fun hval 0
        simp only [b, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one, Fin.val_two, hr0, hc1, hc2,
          smul_eq_mul, mul_one, zero_mul, add_zero] at h0
        exact h0
      intro k; fin_cases k <;> assumption
    simpa using hli.fintype_card_le_finrank
  have hP_herm : P.IsHermitian := isHermitian_memGFSimilarity benchmarkInteraction (1 / 2) 1
  exact ⟨isSymm_memGFSimilarity benchmarkInteraction (1 / 2) 1,
    posSemidef_memGFSimilarity benchmarkInteraction (1 / 2) 1,
    hdim,
    transpose_userKrylovBasis_mul_self hP_herm hdim,
    transpose_userKrylovBasis_mul_mul hP_herm hdim,
    memGFAllScores_eq_polyGraphFilter_mulVec benchmarkInteraction (1 / 2) 1 memGF2Coeffs
      (by omega) 0,
    memGFTridiagOps_adjustedInteraction_le benchmarkInteraction_nonneg (1 / 2) one_ne_zero
      (by omega) (by decide)⟩

end SharpnessAndWitness

end Papers.arxiv_2606_21540
