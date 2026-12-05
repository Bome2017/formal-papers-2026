module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Virginie Ehrlacher,
   "Model order reduction for parametrized variational inequalities: application to crowd
   motion", arXiv:2605.04037, https://arxiv.org/abs/2605.04037. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Papers.arxiv_2605_04037.CrowdContactModel

/-!
# Linear and Nonlinear Reduced-Order Modeling, Dual Greedy Cones, and Hyper-Reduction

This module formalizes Section 3 of `arXiv:2605.04037`:

1. **Primal reduced space and dual reduced cone**: reduced primal subspace
$\hat{\mathcal{V}}_N$, POD relative
   squared error $E_k$, dual non-negative cone $\hat{\mathcal{W}}_R^+$, non-negativity
   preservation, Modified Cone Projected Greedy, and Greedy Index Selection with exact
   Pythagorean coordinate-truncation residuals and single-step
   greedy optimality.
2. **Projection-based ROM, inf-sup stability, and PGA supremizer enrichment (`\label{eq:DCPred}`,
   `\label{eq:DCM_ROM1}`--`\label{eq:DCM_ROM3}`)**: Galerkin reduced operators, equivalence with
   constrained
   least-squares under orthonormal primal modes, reduced Uzawa convergence, vanishing of the cone
   inf-sup constant under non-trivial dual nullspace vectors, and exact dual-norm preservation on
   the supremizer-enriched primal space $\hat{\mathcal{V}}_N + S_R(\sigma)$.
3. **Hyper-reduction and ML-corrected ROM**:
   Empirical Interpolation Method interpolation exactness and subspace
   reproduction, Empirical Quadrature unweighted
   decomposition exactness and NNOMP Gramian positive semidefiniteness, and ML-corrected ROM
   drift reconstruction.

## Main declarations

* `Papers.arxiv_2605_04037.primalReducedSubspace`,
  `Papers.arxiv_2605_04037.dualReducedCone`, `Papers.arxiv_2605_04037.podRelativeError`,
  `Papers.arxiv_2605_04037.IsMCPGFeasibleCoeff`, `Papers.arxiv_2605_04037.mCPGBasisVec`,
  `Papers.arxiv_2605_04037.gISProjection`,
  `Papers.arxiv_2605_04037.euclidNormSq_sub_gISProjection`,
  `Papers.arxiv_2605_04037.gISProjection_greedy_step_minimal`.
* `Papers.arxiv_2605_04037.reducedSpontVel`, `Papers.arxiv_2605_04037.reducedContactMatrix`,
  `Papers.arxiv_2605_04037.reducedDistVec`,
  `Papers.arxiv_2605_04037.reduced_galerkin_leastSquares_iff_kkt`,
  `Papers.arxiv_2605_04037.reduced_uzawa_converges_of_step_lt`.
* `Papers.arxiv_2605_04037.hfConeInfSup`,
  `Papers.arxiv_2605_04037.hfConeInfSup_eq_zero_of_kernel_vec`,
  `Papers.arxiv_2605_04037.supremizerSubspace`,
  `Papers.arxiv_2605_04037.exists_supremizer_in_enrichedSubspace`.
* `Papers.arxiv_2605_04037.eimSubmatrix`, `Papers.arxiv_2605_04037.eim_exact_on_span`,
  `Papers.arxiv_2605_04037.eqOnlineSpontVel`, `Papers.arxiv_2605_04037.eqOnlineContactMatrix`,
  `Papers.arxiv_2605_04037.eqOnlineDistVec`, `Papers.arxiv_2605_04037.eqGramian`,
  `Papers.arxiv_2605_04037.posSemidef_eqGramian`, `Papers.arxiv_2605_04037.mlCorrectedVel`.

## Source correspondence

* `paper.tex`, lines 303-673.

## Formalization Notes

None.
-/

public section

open Filter Matrix PaperLib Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2605_04037

/-! ### Primal reduced space, POD relative error, and dual reduced cone -/

/-- Primal reduced subspace $\hat{\mathcal{V}}_N = \mathrm{Span}\{\boldsymbol{\varphi}_1, \dots,
\boldsymbol{\varphi}_N\} \subset \mathbb{R}^\iota$ spanned by the columns of `vHat`. -/
def primalReducedSubspace {ι : Type*} {N : ℕ}
    (vHat : Matrix ι (Fin N) ℝ) : Submodule ℝ (ι → ℝ) :=
  LinearMap.range vHat.mulVecLin

/-- Dual reduced non-negative cone $\hat{\mathcal{W}}_R^+ = \mathrm{Span}^+\{\boldsymbol{\psi}_1,
\dots, \boldsymbol{\psi}_R\} = \{ \hat{W}_R^+ \boldsymbol{\beta} \mid
\boldsymbol{\beta} \ge 0 \}$. -/
def dualReducedCone {κ : Type*} {R : ℕ} (wHat : Matrix κ (Fin R) ℝ) : Set (κ → ℝ) :=
  {w | ∃ beta : Fin R → ℝ, (∀ r : Fin R, 0 ≤ beta r) ∧ w = wHat *ᵥ beta}

/-- Primal velocity reconstruction $\hat{\mathbf{u}}^{N,R} = \hat{V}_N \boldsymbol{\alpha}$ from
generalized coordinates $\boldsymbol{\alpha} \in \mathbb{R}^N$. -/
def reconstructPrimal {ι : Type*} {N : ℕ} (vHat : Matrix ι (Fin N) ℝ)
    (alpha : Fin N → ℝ) : ι → ℝ :=
  vHat *ᵥ alpha

@[simp]
lemma reconstructPrimal_apply {ι : Type*} {N : ℕ} (vHat : Matrix ι (Fin N) ℝ)
    (alpha : Fin N → ℝ) :
    reconstructPrimal vHat alpha = vHat *ᵥ alpha := by rfl

/-- Dual multiplier reconstruction $\hat{\boldsymbol{\lambda}}^{N,R} = \hat{W}_R^+
\boldsymbol{\beta}$ from generalized coordinates $\boldsymbol{\beta} \in \mathbb{R}_+^R$. -/
def reconstructDual {κ : Type*} {R : ℕ} (wHat : Matrix κ (Fin R) ℝ)
    (beta : Fin R → ℝ) : κ → ℝ :=
  wHat *ᵥ beta

@[simp]
lemma reconstructDual_apply {κ : Type*} {R : ℕ} (wHat : Matrix κ (Fin R) ℝ)
    (beta : Fin R → ℝ) :
    reconstructDual wHat beta = wHat *ᵥ beta := by rfl

/-- Non-negativity preservation of the dual reduced cone: if the dual basis matrix `wHat` has
non-negative entries, every element of `dualReducedCone wHat` lies in $\mathbb{R}_+^\kappa$. -/
theorem nonneg_of_mem_dualReducedCone {κ : Type*} {R : ℕ} {wHat : Matrix κ (Fin R) ℝ}
    (hwHat : ∀ (ℓ : κ) (r : Fin R), 0 ≤ wHat ℓ r) {w : κ → ℝ}
    (hw : w ∈ dualReducedCone wHat) (ℓ : κ) :
    0 ≤ w ℓ := by
  rcases hw with ⟨beta, hbeta, rfl⟩
  rw [mulVec, dotProduct]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hwHat ℓ r) (hbeta r)

/-- Truncated POD relative squared error $E_k = \frac{\sum_{j \ge k} \ell_j}{\sum_j \ell_j}$
for a `0`-indexed eigenvalue vector `eig : Fin M → ℝ` retaining the first `k` modes. -/
noncomputable def podRelativeError {M : ℕ} (eig : Fin M → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1), eig j) / ∑ j : Fin M, eig j

/-- Equivalence between `podRelativeError` and the ratio of `ReducedOrder.podResidualEnergy` to
`ReducedOrder.podTotalEnergy`. -/
theorem podRelativeError_eq_podResidual_div_total {M : ℕ} (eig : Fin M → ℝ) (k : ℕ) :
    podRelativeError eig k =
      ReducedOrder.podResidualEnergy eig k / ReducedOrder.podTotalEnergy eig := by
  unfold podRelativeError
  rw [ReducedOrder.podResidualEnergy_def, ReducedOrder.podTotalEnergy_def]

/-- Monotone decay and $[0, 1]$ bounds of `podRelativeError` for non-negative POD eigenvalues
with positive total energy. -/
theorem podRelativeError_bounds_and_antitone {M : ℕ} {eig : Fin M → ℝ}
    (heig : ∀ j : Fin M, 0 ≤ eig j) (htot : 0 < ∑ j : Fin M, eig j) :
    Antitone (podRelativeError eig) ∧
      (∀ k : ℕ, 0 ≤ podRelativeError eig k ∧ podRelativeError eig k ≤ 1) ∧
      podRelativeError eig 0 = 1 ∧ podRelativeError eig M = 0 := by
  refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold podRelativeError
    refine div_le_div_of_nonneg_right ?_ htot.le
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ heig j
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hk.trans hj
  · unfold podRelativeError
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ heig j) htot.le
  · unfold podRelativeError
    rw [div_le_one htot]
    exact Finset.sum_le_univ_sum_of_nonneg heig
  · unfold podRelativeError
    simp [div_self htot.ne']
  · unfold podRelativeError
    have hempty : Finset.univ.filter (fun j : Fin M ↦ M ≤ j.1) = ∅ := by
      ext j
      simp [Nat.not_le_of_lt j.2]
    simp [hempty]

/-! ### Modified Cone Projected Greedy (`alg:mCPG`) and Greedy Index Selection (`alg:gIS`) -/

/-- Feasibility of non-negative expansion coefficients $\boldsymbol{k} \in \mathbb{R}_+^r$ in
the Modified Cone Projected Greedy (mCPG) residual step: $\boldsymbol{k} \ge 0$ and
$\boldsymbol{\lambda} - \hat{W}_r^+ \boldsymbol{k} \ge 0$. -/
def IsMCPGFeasibleCoeff {κ : Type*} {r : ℕ} (wHat : Matrix κ (Fin r) ℝ)
    (lam : κ → ℝ) (k : Fin r → ℝ) : Prop :=
  (∀ i : Fin r, 0 ≤ k i) ∧ ∀ ℓ : κ, 0 ≤ lam ℓ - (wHat *ᵥ k) ℓ

/-- For any non-negative snapshot $\boldsymbol{\lambda} \ge 0$, $\boldsymbol{k} = 0$ satisfies
`IsMCPGFeasibleCoeff`. -/
theorem zero_isMCPGFeasibleCoeff {κ : Type*} {r : ℕ} (wHat : Matrix κ (Fin r) ℝ)
    {lam : κ → ℝ} (hlam : ∀ ℓ : κ, 0 ≤ lam ℓ) :
    IsMCPGFeasibleCoeff wHat lam 0 :=
  ⟨fun _ ↦ le_rfl, fun ℓ ↦ by simpa using hlam ℓ⟩

/-- Normalized residual basis vector $\boldsymbol{\psi}_r = \frac{\boldsymbol{\lambda} -
\boldsymbol{\gamma}_r}{\|\boldsymbol{\lambda} - \boldsymbol{\gamma}_r\|_{\mathcal{W}}}$
in the Modified Cone Projected Greedy (mCPG) procedure. -/
noncomputable def mCPGBasisVec {κ : Type*} [Fintype κ] (lam gamma : κ → ℝ) : κ → ℝ :=
  (Real.sqrt (euclidNormSq (lam - gamma)))⁻¹ • (lam - gamma)

/-- Every `mCPGBasisVec` produced from a feasible non-exact mCPG coefficient vector is
non-negative and has unit Euclidean norm. -/
theorem mCPGBasisVec_nonneg_and_norm_one {κ : Type*} [Fintype κ] {r : ℕ}
    {wHat : Matrix κ (Fin r) ℝ} {lam : κ → ℝ} {k : Fin r → ℝ}
    (hfeas : IsMCPGFeasibleCoeff wHat lam k) (hne : lam ≠ wHat *ᵥ k) :
    (∀ ℓ : κ, 0 ≤ mCPGBasisVec lam (wHat *ᵥ k) ℓ) ∧
      euclidNormSq (mCPGBasisVec lam (wHat *ᵥ k)) = 1 := by
  have hpos_sq : 0 < euclidNormSq (lam - wHat *ᵥ k) := by
    refine lt_of_le_of_ne (euclidNormSq_nonneg _) ?_
    intro hzero
    apply hne
    ext ℓ
    have hsum : ∑ m : κ, (lam m - (wHat *ᵥ k) m) ^ 2 = 0 := by
      simpa [euclidNormSq_eq_dotProduct, dotProduct, sq] using hzero.symm
    have hle := Finset.single_le_sum
      (fun m _ ↦ sq_nonneg (lam m - (wHat *ᵥ k) m)) (Finset.mem_univ ℓ)
    nlinarith [sq_nonneg (lam ℓ - (wHat *ᵥ k) ℓ)]
  have hsqrt_pos : 0 < Real.sqrt (euclidNormSq (lam - wHat *ᵥ k)) :=
    Real.sqrt_pos.mpr hpos_sq
  refine ⟨fun ℓ ↦ ?_, ?_⟩
  · simp only [mCPGBasisVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (hfeas.2 ℓ)
  · have hsmul : euclidNormSq (mCPGBasisVec lam (wHat *ᵥ k)) =
        ((Real.sqrt (euclidNormSq (lam - wHat *ᵥ k)))⁻¹) ^ 2 *
          euclidNormSq (lam - wHat *ᵥ k) := by
      simp only [mCPGBasisVec, euclidNormSq_eq_dotProduct, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hsmul, inv_pow, Real.sq_sqrt hpos_sq.le, inv_mul_cancel₀ hpos_sq.ne']

/-- Coordinate-truncation projection $\sum_{i \in I} \lambda_i \mathbf{e}_i$ onto a selected
contact-index subset $I$ in Greedy Index Selection (gIS). -/
def gISProjection {κ : Type*} [DecidableEq κ] (I : Finset κ) (lam : κ → ℝ) : κ → ℝ :=
  fun ℓ ↦ if ℓ ∈ I then lam ℓ else 0

@[simp]
lemma gISProjection_apply {κ : Type*} [DecidableEq κ] (I : Finset κ) (lam : κ → ℝ) (ℓ : κ) :
    gISProjection I lam ℓ = if ℓ ∈ I then lam ℓ else 0 := by rfl

/-- Decomposition of `gISProjection` into standard basis vectors $\sum_{i \in I} \lambda_i
\mathbf{e}_i$. -/
theorem gISProjection_eq_sum_single {κ : Type*} [DecidableEq κ] (I : Finset κ) (lam : κ → ℝ) :
    gISProjection I lam = ∑ i ∈ I, lam i • Pi.single i (1 : ℝ) := by
  ext ℓ
  simp only [gISProjection_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hℓ : ℓ ∈ I
  · simp only [hℓ, ↓reduceIte]
    rw [Finset.sum_eq_single ℓ]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hnot
      exact (hnot hℓ).elim
  · simp only [hℓ, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : ℓ ≠ i := fun h ↦ hℓ (h ▸ hi)
    simp [hne]

/-- Non-negativity preservation of `gISProjection` on $\mathbb{R}_+^\kappa$. -/
theorem gISProjection_nonneg {κ : Type*} [DecidableEq κ] (I : Finset κ) {lam : κ → ℝ}
    (hlam : ∀ ℓ : κ, 0 ≤ lam ℓ) (ℓ : κ) :
    0 ≤ gISProjection I lam ℓ := by
  rw [gISProjection_apply]
  split_ifs
  · exact hlam ℓ
  · exact le_rfl

/-- Exact Pythagorean residual identity for Greedy Index Selection:
$\|\boldsymbol{\lambda} - \sum_{i \in I} \lambda_i \mathbf{e}_i\|_{\mathcal{W}}^2 =
\sum_{\ell \notin I} \lambda_\ell^2$. -/
theorem euclidNormSq_sub_gISProjection {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : Finset κ) (lam : κ → ℝ) :
    euclidNormSq (lam - gISProjection I lam) = ∑ ℓ ∈ Finset.univ \ I, lam ℓ ^ 2 := by
  have hlhs : euclidNormSq (lam - gISProjection I lam) =
      ∑ ℓ : κ, (if ℓ ∈ I then (0 : ℝ) else lam ℓ ^ 2) := by
    simp only [euclidNormSq_eq_dotProduct, dotProduct, Pi.sub_apply, gISProjection_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs <;> ring
  rw [hlhs, Finset.sum_sdiff_eq_sub (Finset.subset_univ I)]
  have hsplit := Finset.sum_ite_mem Finset.univ I (fun ℓ ↦ lam ℓ ^ 2)
  rw [Finset.univ_inter] at hsplit
  have hcomp : ∑ ℓ : κ, (if ℓ ∈ I then (0 : ℝ) else lam ℓ ^ 2) +
      ∑ ℓ ∈ I, lam ℓ ^ 2 = ∑ ℓ : κ, lam ℓ ^ 2 := by
    rw [← hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Selecting a largest remaining coordinate $i^\star \in \arg\max_{i \notin I} \lambda_i$
minimizes the single-step residual squared norm among all candidate indices $j \notin I$ for
non-negative multipliers $\boldsymbol{\lambda} \ge 0$. -/
theorem gISProjection_greedy_step_minimal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : Finset κ) {lam : κ → ℝ} (hlam : ∀ ℓ : κ, 0 ≤ lam ℓ)
    {iStar j : κ} (hiStar : iStar ∉ I) (hj : j ∉ I)
    (hmax : ∀ m : κ, m ∉ I → lam m ≤ lam iStar) :
    euclidNormSq (lam - gISProjection (insert iStar I) lam) ≤
      euclidNormSq (lam - gISProjection (insert j I) lam) := by
  have hdrop : ∀ m : κ, m ∉ I →
      euclidNormSq (lam - gISProjection (insert m I) lam) =
        euclidNormSq (lam - gISProjection I lam) - lam m ^ 2 := by
    intro m hm
    rw [euclidNormSq_sub_gISProjection, euclidNormSq_sub_gISProjection]
    have hm_mem : m ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩
    have hsdiff : Finset.univ \ insert m I = (Finset.univ \ I).erase m := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [hsdiff, Finset.sum_erase_eq_sub hm_mem]
  rw [hdrop iStar hiStar, hdrop j hj]
  have hsq : lam j ^ 2 ≤ lam iStar ^ 2 :=
    sq_le_sq' (by linarith [hlam j, hlam iStar]) (hmax j hj)
  linarith

/-- When every active coordinate of $\boldsymbol{\lambda}$ has been selected
(`{ℓ | lam ℓ ≠ 0} ⊆ I`), the Greedy Index Selection residual vanishes identically. -/
theorem euclidNormSq_sub_gISProjection_eq_zero_of_support_subset {κ : Type*} [Fintype κ]
    [DecidableEq κ] {I : Finset κ} {lam : κ → ℝ} (hsupp : ∀ ℓ : κ, lam ℓ ≠ 0 → ℓ ∈ I) :
    euclidNormSq (lam - gISProjection I lam) = 0 := by
  rw [euclidNormSq_sub_gISProjection]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  rw [Finset.mem_sdiff] at hℓ
  have hzero : lam ℓ = 0 := by
    by_contra hne
    exact hℓ.2 (hsupp ℓ hne)
  simp [hzero]

/-! ### Projection-based ROM (`eq:DCPred`), Galerkin optimality, and reduced Uzawa -/

/-- Reduced spontaneous velocity $\hat{\boldsymbol{\upsilon}}_{\mathbf{q}}^N := \hat{V}_N^T
\boldsymbol{\upsilon}_{\mathbf{q}} \in \mathbb{R}^N$. -/
def reducedSpontVel {ι : Type*} [Fintype ι] {N : ℕ}
    (vHat : Matrix ι (Fin N) ℝ) (upsilon : ι → ℝ) : Fin N → ℝ :=
  vHatᵀ *ᵥ upsilon

@[simp]
lemma reducedSpontVel_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (vHat : Matrix ι (Fin N) ℝ) (upsilon : ι → ℝ) :
    reducedSpontVel vHat upsilon = vHatᵀ *ᵥ upsilon := by rfl

/-- Reduced contact constraint matrix $\hat{\mathbf{B}}_{\mathbf{q}}^{N,R} :=
(\hat{W}_R^+)^T \mathbf{B}_{\mathbf{q}} \hat{V}_N \in \mathbb{R}^{R \times N}$. -/
def reducedContactMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {N R : ℕ}
    (wHat : Matrix κ (Fin R) ℝ) (B : Matrix κ ι ℝ) (vHat : Matrix ι (Fin N) ℝ) :
    Matrix (Fin R) (Fin N) ℝ :=
  wHatᵀ * B * vHat

@[simp]
lemma reducedContactMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {N R : ℕ}
    (wHat : Matrix κ (Fin R) ℝ) (B : Matrix κ ι ℝ) (vHat : Matrix ι (Fin N) ℝ) :
    reducedContactMatrix wHat B vHat = wHatᵀ * B * vHat := by rfl

/-- Reduced contact distance vector $\hat{\mathbf{d}}_{\mathbf{q}}^R :=
(\hat{W}_R^+)^T \mathbf{d}_{\mathbf{q}} \in \mathbb{R}^R$. -/
def reducedDistVec {κ : Type*} [Fintype κ] {R : ℕ}
    (wHat : Matrix κ (Fin R) ℝ) (d : κ → ℝ) : Fin R → ℝ :=
  wHatᵀ *ᵥ d

@[simp]
lemma reducedDistVec_apply {κ : Type*} [Fintype κ] {R : ℕ}
    (wHat : Matrix κ (Fin R) ℝ) (d : κ → ℝ) :
    reducedDistVec wHat d = wHatᵀ *ᵥ d := by rfl

/-- When the primal POD basis matrix `vHat` has orthonormal columns (`vHatᵀ * vHat = 1`),
minimizing the full-space velocity error $\|\hat{V}_N \boldsymbol{\alpha} -
\boldsymbol{\upsilon}\|_2^2$ subject to $\hat{\mathbf{B}} \boldsymbol{\alpha} \le \hat{\mathbf{d}}$
is equivalent to solving the reduced KKT saddle-point system. -/
theorem reduced_galerkin_leastSquares_iff_kkt {ι κ : Type*} [Fintype ι] [Fintype κ] {N R : ℕ}
    {vHat : Matrix ι (Fin N) ℝ} (hortho : vHatᵀ * vHat = 1)
    (wHat : Matrix κ (Fin R) ℝ) (B : Matrix κ ι ℝ) (d : κ → ℝ) (upsilon : ι → ℝ)
    (alpha : Fin N → ℝ) :
    ((∀ r : Fin R, (reducedContactMatrix wHat B vHat *ᵥ alpha) r ≤ reducedDistVec wHat d r) ∧
      ∀ gamma : Fin N → ℝ,
        (∀ r : Fin R, (reducedContactMatrix wHat B vHat *ᵥ gamma) r ≤ reducedDistVec wHat d r) →
        euclidNormSq (reconstructPrimal vHat alpha - upsilon) ≤
          euclidNormSq (reconstructPrimal vHat gamma - upsilon)) ↔
    ∃ beta : Fin R → ℝ,
      IsDCPKKTSol (reducedContactMatrix wHat B vHat) (reducedDistVec wHat d)
        (reducedSpontVel vHat upsilon) alpha beta := by
  have hpyth : ∀ c : Fin N → ℝ,
      euclidNormSq (reconstructPrimal vHat c - upsilon) =
        euclidNormSq (c - reducedSpontVel vHat upsilon) +
          (euclidNormSq upsilon - euclidNormSq (reducedSpontVel vHat upsilon)) := by
    intro c
    have hiso : (vHat *ᵥ c) ⬝ᵥ (vHat *ᵥ c) = c ⬝ᵥ c := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hortho, one_mulVec]
    have hcross : (vHat *ᵥ c) ⬝ᵥ upsilon = c ⬝ᵥ (vHatᵀ *ᵥ upsilon) := by
      simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp1 : euclidNormSq (reconstructPrimal vHat c - upsilon) =
        (vHat *ᵥ c) ⬝ᵥ (vHat *ᵥ c) - 2 * ((vHat *ᵥ c) ⬝ᵥ upsilon) + upsilon ⬝ᵥ upsilon := by
      simp only [reconstructPrimal_apply, euclidNormSq_eq_dotProduct, dotProduct, Pi.sub_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp2 : euclidNormSq (c - reducedSpontVel vHat upsilon) =
        c ⬝ᵥ c - 2 * (c ⬝ᵥ (vHatᵀ *ᵥ upsilon)) + (vHatᵀ *ᵥ upsilon) ⬝ᵥ (vHatᵀ *ᵥ upsilon) := by
      simp only [reducedSpontVel_apply, euclidNormSq_eq_dotProduct, dotProduct, Pi.sub_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hexp1, hiso, hcross, hexp2, euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct,
      reducedSpontVel_apply]
    ring
  rw [← isDCPPrimalSol_iff_exists_isDCPKKTSol, isDCPPrimalSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun gamma ↦ imp_congr_right fun _ ↦ ?_
  rw [hpyth alpha, hpyth gamma]
  constructor <;> intro h <;> linarith

/-- Convergence of the reduced Uzawa iteration to a reduced KKT solution whenever the reduced
velocity polyhedron is nonempty and $0 < \rho < 2 / \|\hat{\mathbf{B}}_{\mathbf{q}}^{N,R}\|_2^2$. -/
theorem reduced_uzawa_converges_of_step_lt {ι κ : Type*} [Fintype ι] [Fintype κ] {N R : ℕ}
    (wHat : Matrix κ (Fin R) ℝ) (B : Matrix κ ι ℝ) (vHat : Matrix ι (Fin N) ℝ)
    (d : κ → ℝ) (upsilon : ι → ℝ) {rho : ℝ}
    (hrho_pos : 0 < rho)
    (hrho_lt : rho * matrixSpectralNorm (reducedContactMatrix wHat B vHat) ^ 2 < 2)
    (hfeas : ∃ alpha₀ : Fin N → ℝ,
      ∀ r : Fin R, (reducedContactMatrix wHat B vHat *ᵥ alpha₀) r ≤ reducedDistVec wHat d r) :
    ∃ (alphaStar : Fin N → ℝ) (betaStar : Fin R → ℝ),
      IsDCPPrimalSol (reducedContactMatrix wHat B vHat) (reducedDistVec wHat d)
        (reducedSpontVel vHat upsilon) alphaStar ∧
      IsDCPKKTSol (reducedContactMatrix wHat B vHat) (reducedDistVec wHat d)
        (reducedSpontVel vHat upsilon) alphaStar betaStar ∧
      Tendsto (uzawaPrimalSeq (reducedContactMatrix wHat B vHat) (reducedDistVec wHat d)
        (reducedSpontVel vHat upsilon) rho) atTop (nhds alphaStar) ∧
      Tendsto (uzawaDualSeq (reducedContactMatrix wHat B vHat) (reducedDistVec wHat d)
        (reducedSpontVel vHat upsilon) rho) atTop (nhds betaStar) :=
  uzawa_converges_of_step_lt _ _ _ hrho_pos hrho_lt hfeas

/-! ### Inf-sup stability constant (`eq:HF_infsup`) and PGA supremizer enrichment -/

/-- High-fidelity cone inf-sup constant:
$\gamma^{\mathrm{HF}} = \inf_{\boldsymbol{\lambda} \in \mathcal{W}^+ \setminus \{0\}}
\sup_{\mathbf{u} \in \mathcal{V} \setminus \{0\}}
\frac{\boldsymbol{\lambda}^T \mathbf{B} \mathbf{u}}{\|\mathbf{u}\|_{\mathcal{V}}
\|\boldsymbol{\lambda}\|_{\mathcal{W}}}$. -/
noncomputable def hfConeInfSup {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) : ℝ :=
  ⨅ (lam : {w : κ → ℝ // (∀ ℓ : κ, 0 ≤ w ℓ) ∧ w ≠ 0}),
    ⨆ (u : {v : ι → ℝ // v ≠ 0}),
      (lam.1 ⬝ᵥ (B *ᵥ u.1)) /
        (Real.sqrt (euclidNormSq u.1) * Real.sqrt (euclidNormSq lam.1))

/-- Whenever the transposed constraint operator $\boldsymbol{\lambda} \mapsto \mathbf{B}^T
\boldsymbol{\lambda}$ has a non-zero kernel vector in the non-negative cone $\mathcal{W}^+$, the
cone inf-sup constant `hfConeInfSup B` evaluates to $0$. -/
theorem hfConeInfSup_eq_zero_of_kernel_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix κ ι ℝ} (hV : ∃ u₀ : ι → ℝ, u₀ ≠ 0)
    {lam₀ : κ → ℝ} (hlam_nn : ∀ ℓ : κ, 0 ≤ lam₀ ℓ) (hlam_ne : lam₀ ≠ 0)
    (hker : Bᵀ *ᵥ lam₀ = 0) :
    hfConeInfSup B = 0 := by
  have hneV : Nonempty {v : ι → ℝ // v ≠ 0} := by
    obtain ⟨u₀, hu₀⟩ := hV
    exact ⟨⟨u₀, hu₀⟩⟩
  let lamSub : {w : κ → ℝ // (∀ ℓ : κ, 0 ≤ w ℓ) ∧ w ≠ 0} := ⟨lam₀, hlam_nn, hlam_ne⟩
  have hneW : Nonempty {w : κ → ℝ // (∀ ℓ : κ, 0 ≤ w ℓ) ∧ w ≠ 0} := ⟨lamSub⟩
  have hpair_eq : ∀ (w : κ → ℝ) (v : ι → ℝ), w ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ w) ⬝ᵥ v := by
    intro w v
    simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsup_nonneg : ∀ lam : {w : κ → ℝ // (∀ ℓ : κ, 0 ≤ w ℓ) ∧ w ≠ 0},
      0 ≤ ⨆ (u : {v : ι → ℝ // v ≠ 0}),
        (lam.1 ⬝ᵥ (B *ᵥ u.1)) /
          (Real.sqrt (euclidNormSq u.1) * Real.sqrt (euclidNormSq lam.1)) := by
    intro lam
    obtain ⟨u₀, hu₀⟩ := hV
    let uPos : {v : ι → ℝ // v ≠ 0} := ⟨u₀, hu₀⟩
    let uNeg : {v : ι → ℝ // v ≠ 0} := ⟨-u₀, neg_ne_zero.mpr hu₀⟩
    have hbdd : BddAbove (Set.range fun u : {v : ι → ℝ // v ≠ 0} ↦
        (lam.1 ⬝ᵥ (B *ᵥ u.1)) /
          (Real.sqrt (euclidNormSq u.1) * Real.sqrt (euclidNormSq lam.1))) := by
      refine ⟨Real.sqrt (euclidNormSq (Bᵀ *ᵥ lam.1)) / Real.sqrt (euclidNormSq lam.1), ?_⟩
      rintro _ ⟨u, rfl⟩
      dsimp only
      rw [hpair_eq]
      have hcs : (Bᵀ *ᵥ lam.1) ⬝ᵥ u.1 ≤
          Real.sqrt (euclidNormSq (Bᵀ *ᵥ lam.1)) * Real.sqrt (euclidNormSq u.1) := by
        have hinner : (Bᵀ *ᵥ lam.1) ⬝ᵥ u.1 =
            ⟪WithLp.toLp 2 (Bᵀ *ᵥ lam.1), WithLp.toLp 2 u.1⟫_ℝ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hinner, euclidNormSq_eq_norm_sq, euclidNormSq_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        exact real_inner_le_norm _ _
      have hden : 0 ≤ Real.sqrt (euclidNormSq u.1) * Real.sqrt (euclidNormSq lam.1) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hu_pos : 0 < Real.sqrt (euclidNormSq u.1) := by
        rw [euclidNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        exact norm_pos_iff.mpr (by intro h; exact u.2 (congr_arg WithLp.ofLp h))
      have hlam_pos : 0 < Real.sqrt (euclidNormSq lam.1) := by
        rw [euclidNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        exact norm_pos_iff.mpr (by intro h; exact lam.2.2 (congr_arg WithLp.ofLp h))
      rw [div_le_div_iff₀ (mul_pos hu_pos hlam_pos) hlam_pos]
      nlinarith
    by_cases hsign : 0 ≤ lam.1 ⬝ᵥ (B *ᵥ u₀)
    · have h0 : 0 ≤ (lam.1 ⬝ᵥ (B *ᵥ uPos.1)) /
          (Real.sqrt (euclidNormSq uPos.1) * Real.sqrt (euclidNormSq lam.1)) :=
        div_nonneg hsign
          (mul_nonneg (Real.sqrt_nonneg (euclidNormSq uPos.1))
            (Real.sqrt_nonneg (euclidNormSq lam.1)))
      exact h0.trans (le_ciSup hbdd uPos)
    · push Not at hsign
      have hneg_pos : 0 ≤ lam.1 ⬝ᵥ (B *ᵥ uNeg.1) := by
        change 0 ≤ lam.1 ⬝ᵥ (B *ᵥ (-u₀))
        rw [mulVec_neg, dotProduct_neg]
        linarith
      have h0 : 0 ≤ (lam.1 ⬝ᵥ (B *ᵥ uNeg.1)) /
          (Real.sqrt (euclidNormSq uNeg.1) * Real.sqrt (euclidNormSq lam.1)) :=
        div_nonneg hneg_pos
          (mul_nonneg (Real.sqrt_nonneg (euclidNormSq uNeg.1))
            (Real.sqrt_nonneg (euclidNormSq lam.1)))
      exact h0.trans (le_ciSup hbdd uNeg)
  have hzero_at_lam₀ :
      (⨆ (u : {v : ι → ℝ // v ≠ 0}),
        (lamSub.1 ⬝ᵥ (B *ᵥ u.1)) /
          (Real.sqrt (euclidNormSq u.1) * Real.sqrt (euclidNormSq lamSub.1))) = 0 := by
    have hconst : (fun u : {v : ι → ℝ // v ≠ 0} ↦
        (lamSub.1 ⬝ᵥ (B *ᵥ u.1)) /
          (Real.sqrt (euclidNormSq u.1) * Real.sqrt (euclidNormSq lamSub.1))) = fun _ ↦ 0 := by
      ext u
      rw [hpair_eq, show lamSub.1 = lam₀ from rfl, hker, zero_dotProduct, zero_div]
    rw [hconst, ciSup_const]
  unfold hfConeInfSup
  apply le_antisymm
  · exact (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨lam, rfl⟩; exact hsup_nonneg lam⟩ lamSub).trans_eq
      hzero_at_lam₀
  · exact le_ciInf hsup_nonneg

/-- Supremizer subspace $S_R(\sigma) := \mathrm{Span}\{\mathbf{B}^T \boldsymbol{\psi}_r\}_{r=1}^R$
for Projected Gradient Algorithm (PGA) primal space enrichment. -/
def supremizerSubspace {ι κ : Type*} [Fintype κ] {R : ℕ}
    (B : Matrix κ ι ℝ) (wHat : Matrix κ (Fin R) ℝ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (Set.range fun r : Fin R ↦ Bᵀ *ᵥ fun ℓ ↦ wHat ℓ r)

/-- For every reduced multiplier $\hat{\boldsymbol{\lambda}} \in \hat{\mathcal{W}}_R^+$, its exact
Riesz supremizer $\mathbf{B}^T \hat{\boldsymbol{\lambda}}$ lies in the PGA-enriched primal space
$\hat{\mathcal{V}}_N + S_R(\sigma)$ and achieves equality in Cauchy-Schwarz
$\hat{\boldsymbol{\lambda}}^T \mathbf{B} (\mathbf{B}^T \hat{\boldsymbol{\lambda}}) =
\|\mathbf{B}^T \hat{\boldsymbol{\lambda}}\|_2^2$. -/
theorem exists_supremizer_in_enrichedSubspace {ι κ : Type*} [Fintype ι] [Fintype κ] {N R : ℕ}
    (vHat : Matrix ι (Fin N) ℝ) (wHat : Matrix κ (Fin R) ℝ) (B : Matrix κ ι ℝ)
    {lamHat : κ → ℝ} (hlam : lamHat ∈ dualReducedCone wHat) :
    Bᵀ *ᵥ lamHat ∈ primalReducedSubspace vHat ⊔ supremizerSubspace B wHat ∧
      lamHat ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ lamHat)) = euclidNormSq (Bᵀ *ᵥ lamHat) := by
  refine ⟨Submodule.mem_sup_right ?_, ?_⟩
  · rcases hlam with ⟨beta, _, rfl⟩
    have hdecomp : Bᵀ *ᵥ (wHat *ᵥ beta) =
        ∑ r : Fin R, beta r • (Bᵀ *ᵥ fun ℓ ↦ wHat ℓ r) := by
      ext j
      simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hdecomp]
    exact sum_mem fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · let w : ι → ℝ := Bᵀ *ᵥ lamHat
    have hlhs : lamHat ⬝ᵥ (B *ᵥ w) = ∑ ℓ : κ, ∑ j : ι, lamHat ℓ * (B ℓ j * w j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    have hrhs : euclidNormSq w = ∑ j : ι, ∑ ℓ : κ, (B ℓ j * lamHat ℓ) * w j := by
      simp only [euclidNormSq_eq_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : w j = ∑ ℓ : κ, B ℓ j * lamHat ℓ := by
        simp [w, mulVec, dotProduct, transpose_apply]
      nth_rw 1 [hw]
      rw [Finset.sum_mul]
    change lamHat ⬝ᵥ (B *ᵥ w) = euclidNormSq w
    rw [hlhs, hrhs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-! ### Empirical Interpolation, Empirical Quadrature, and ML-corrected ROM -/

/-- Row-restricted Empirical Interpolation Method (EIM) matrix $\mathbf{G}_{k, \mathcal{I}_k}$ at
selected row indices `idx : Fin m → Fin p`. -/
def eimSubmatrix {p m : ℕ} (gModes : Matrix (Fin p) (Fin m) ℝ)
    (idx : Fin m → Fin p) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ gModes (idx a) b

/-- Exactness of the EIM approximation $\sum_{b=1}^m c_b \mathbf{g}^{(b)}$ at the interpolation
indices `idx`, and exact global reproduction on $\mathrm{Span}\{\mathbf{g}^{(b)}\}$ when
`eimSubmatrix gModes idx` is nonsingular. -/
theorem eim_exact_on_span {p m : ℕ} (gModes : Matrix (Fin p) (Fin m) ℝ)
    (idx : Fin m → Fin p) (s : Fin p → ℝ) (c : Fin m → ℝ)
    (hsolve : eimSubmatrix gModes idx *ᵥ c = fun a ↦ s (idx a)) :
    (∀ a : Fin m, (gModes *ᵥ c) (idx a) = s (idx a)) ∧
      (IsUnit (eimSubmatrix gModes idx).det →
        (∃ c₀ : Fin m → ℝ, s = gModes *ᵥ c₀) → gModes *ᵥ c = s) := by
  refine ⟨fun a ↦ ?_, fun hdet ⟨c₀, hs⟩ ↦ ?_⟩
  · simpa [eimSubmatrix, mulVec, dotProduct] using congr_fun hsolve a
  · subst hs
    have heq_sub : eimSubmatrix gModes idx *ᵥ c = eimSubmatrix gModes idx *ᵥ c₀ := by
      rw [hsolve]
      ext a
      simp [eimSubmatrix, mulVec, dotProduct]
    have hc_eq : c = c₀ := by
      have hmul := congrArg ((eimSubmatrix gModes idx)⁻¹ *ᵥ ·) heq_sub
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec,
        mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at hmul
    rw [hc_eq]

/-- Online Empirical Quadrature sparse approximation for the projected spontaneous velocity:
$\sum_{i \in \mathcal{I}_1} w_1^{(i)} s_{1,i} (\hat{V}_N)_{i,:}^T$. -/
def eqOnlineSpontVel {ι : Type*} {N : ℕ} (I₁ : Finset ι) (w₁ : ι → ℝ)
    (s₁ : ι → ℝ) (vHat : Matrix ι (Fin N) ℝ) : Fin N → ℝ :=
  ∑ i ∈ I₁, (w₁ i * s₁ i) • fun n ↦ vHat i n

/-- Online Empirical Quadrature sparse approximation for the projected contact matrix:
$\sum_{\ell \in \mathcal{I}_2} w_2^{(\ell)} (\hat{W}_R^+)_{\ell,:}^T \otimes (b_\ell \hat{V}_N)$. -/
def eqOnlineContactMatrix {ι κ : Type*} [Fintype ι] {N R : ℕ} (I₂ : Finset κ)
    (w₂ : κ → ℝ) (B : Matrix κ ι ℝ) (wHat : Matrix κ (Fin R) ℝ)
    (vHat : Matrix ι (Fin N) ℝ) : Matrix (Fin R) (Fin N) ℝ :=
  ∑ ℓ ∈ I₂, w₂ ℓ • Matrix.of fun r n ↦ wHat ℓ r * ∑ j : ι, B ℓ j * vHat j n

/-- Online Empirical Quadrature sparse approximation for the projected distance vector:
$\sum_{\ell \in \mathcal{I}_3} w_3^{(\ell)} s_{3,\ell} (\hat{W}_R^+)_{\ell,:}^T$. -/
def eqOnlineDistVec {κ : Type*} {R : ℕ} (I₃ : Finset κ) (w₃ : κ → ℝ)
    (s₃ : κ → ℝ) (wHat : Matrix κ (Fin R) ℝ) : Fin R → ℝ :=
  ∑ ℓ ∈ I₃, (w₃ ℓ * s₃ ℓ) • fun r ↦ wHat ℓ r

/-- Exact Empirical Quadrature decomposition: with unit weights on the full index set `Finset.univ`,
the three online quadrature sums reproduce `reducedSpontVel`, `reducedContactMatrix`, and
`reducedDistVec` identically. -/
theorem eqOnline_univ_unitWeights_exact {ι κ : Type*} [Fintype ι] [Fintype κ] {N R : ℕ}
    (vHat : Matrix ι (Fin N) ℝ) (wHat : Matrix κ (Fin R) ℝ)
    (B : Matrix κ ι ℝ) (s₁ : ι → ℝ) (s₃ : κ → ℝ) :
    eqOnlineSpontVel Finset.univ (fun _ ↦ 1) s₁ vHat = reducedSpontVel vHat s₁ ∧
      eqOnlineContactMatrix Finset.univ (fun _ ↦ 1) B wHat vHat =
        reducedContactMatrix wHat B vHat ∧
      eqOnlineDistVec Finset.univ (fun _ ↦ 1) s₃ wHat = reducedDistVec wHat s₃ := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [eqOnlineSpontVel, reducedSpontVel_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, one_mul, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · ext r n
    simp only [eqOnlineContactMatrix, reducedContactMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, one_mul, Matrix.mul_apply, transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · ext r
    simp only [eqOnlineDistVec, reducedDistVec_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, one_mul, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _

/-- Offline Empirical Quadrature Gramian matrix $\mathbf{H}_k = \sum_{\sigma \in
\mathcal{S}_{\mathrm{train}}} \mathbf{G}_k(\sigma)^T \mathbf{G}_k(\sigma)$. -/
def eqGramian {σ : Type*} [Fintype σ] {q p : ℕ}
    (gSnap : σ → Matrix (Fin q) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ s : σ, (gSnap s)ᵀ * gSnap s

/-- Offline Empirical Quadrature correlation vector $\mathbf{c}_k = \sum_{\sigma \in
\mathcal{S}_{\mathrm{train}}} \mathbf{G}_k(\sigma)^T \boldsymbol{\Pi}_k(\sigma)$. -/
def eqCorrelation {σ : Type*} [Fintype σ] {q p : ℕ}
    (gSnap : σ → Matrix (Fin q) (Fin p) ℝ) (piSnap : σ → Fin q → ℝ) : Fin p → ℝ :=
  ∑ s : σ, (gSnap s)ᵀ *ᵥ piSnap s

/-- Positive semidefiniteness of the Empirical Quadrature Gramian matrix `eqGramian` and exact
snapshot-residual quadratic expansion. -/
theorem posSemidef_eqGramian {σ : Type*} [Fintype σ] {q p : ℕ}
    (gSnap : σ → Matrix (Fin q) (Fin p) ℝ) (piSnap : σ → Fin q → ℝ) :
    (eqGramian gSnap).PosSemidef ∧
      ∀ w : Fin p → ℝ,
        (∑ s : σ, euclidNormSq (gSnap s *ᵥ w - piSnap s)) =
          w ⬝ᵥ (eqGramian gSnap *ᵥ w) - 2 * (eqCorrelation gSnap piSnap ⬝ᵥ w) +
            ∑ s : σ, euclidNormSq (piSnap s) := by
  have hquad : ∀ w : Fin p → ℝ,
      w ⬝ᵥ (eqGramian gSnap *ᵥ w) = ∑ s : σ, euclidNormSq (gSnap s *ᵥ w) := by
    intro w
    simp only [eqGramian, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [euclidNormSq_eq_dotProduct]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_, fun w ↦ ?_⟩
  · ext i j
    simp only [eqGramian, conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.mul_apply,
      transpose_apply]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  · simp only [star_trivial, hquad]
    exact Finset.sum_nonneg fun s _ ↦ euclidNormSq_nonneg _
  · have hcorr : eqCorrelation gSnap piSnap ⬝ᵥ w =
        ∑ s : σ, (gSnap s *ᵥ w) ⬝ᵥ piSnap s := by
      simp only [eqCorrelation, sum_dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad, hcorr]
    have hterm : ∀ s : σ, euclidNormSq (gSnap s *ᵥ w - piSnap s) =
        euclidNormSq (gSnap s *ᵥ w) - 2 * ((gSnap s *ᵥ w) ⬝ᵥ piSnap s) +
          euclidNormSq (piSnap s) := by
      intro s
      simp only [euclidNormSq_eq_dotProduct, dotProduct, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Machine-learning-corrected ROM velocity reconstruction:
$\hat{\mathbf{u}}(\sigma) = \sum_{i=1}^n \bigl(\alpha_i^{N,R}(\sigma) +
\Psi_i(\boldsymbol{\alpha}^{N,R}(\sigma), \sigma)\bigr) \boldsymbol{\varphi}_i$. -/
def mlCorrectedVel {ι : Type*} {n : ℕ} (phi : Fin n → ι → ℝ)
    (alpha : Fin n → ℝ) (psiCorr : Fin n → ℝ) : ι → ℝ :=
  ∑ i : Fin n, (alpha i + psiCorr i) • phi i

/-- The ML-corrected velocity lies in the truncated $n$-dimensional primal subspace
$\hat{\mathcal{V}}_n = \mathrm{Span}\{\boldsymbol{\varphi}_1, \dots, \boldsymbol{\varphi}_n\}$,
and recovers the exact $n$-mode orthogonal projection when `psiCorr` equals the Galerkin-to-FOM
coordinate drift. -/
theorem mlCorrectedVel_mem_span_and_exact_drift {ι : Type*} [Fintype ι] {n : ℕ}
    (phi : Fin n → ι → ℝ) (alpha : Fin n → ℝ) (psiCorr : Fin n → ℝ) (uExact : ι → ℝ) :
    mlCorrectedVel phi alpha psiCorr ∈ Submodule.span ℝ (Set.range phi) ∧
      (psiCorr = (fun i ↦ (uExact ⬝ᵥ phi i) - alpha i) →
        mlCorrectedVel phi alpha psiCorr = ∑ i : Fin n, (uExact ⬝ᵥ phi i) • phi i) := by
  refine ⟨sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  rintro rfl
  unfold mlCorrectedVel
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end Papers.arxiv_2605_04037
