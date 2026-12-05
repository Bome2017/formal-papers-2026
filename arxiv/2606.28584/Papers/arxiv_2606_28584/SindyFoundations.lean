module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Amaral, Geovani N. Grapiglia, Cassio
   M. Oishi, "Robust Sparse Identification of Nonlinear Dynamics via Least Trimmed Squares",
   arXiv:2606.28584, https://arxiv.org/abs/2606.28584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SINDy Foundations, Sequentially Thresholded Least Squares, Trimmed SINDy, and Ensemble SINDy

Mathematical foundations of Sparse Identification of Nonlinear Dynamics (SINDy) and its classical
robust variants from Amaral, Grapiglia, and Oishi (`arXiv:2606.28584`), formalized in Lean with
standard axioms. Given state trajectories $x(t) \in \mathbb{R}^N$ and a candidate library
$\{\theta_j\}_{j=1}^d$ of nonlinear functions $\theta_j : \mathbb{R}^N \to \mathbb{R}$, this module
develops the continuous-time ODE representation, uniform-grid central and boundary finite-difference
schemes, unconditional multivariate least-squares minimization, Sequentially Thresholded Least
Squares (STLS), soft-trimmed composite regression, and Ensemble SINDy (`E-SINDy`) median bragging.

## Main declarations

- `Papers.arxiv_2606_28584.sindyRhs`, `Papers.arxiv_2606_28584.IsSindySolution`: library-linear
  vector field $\sum_j \alpha_{i,j} \theta_j(x)$ and `HasDerivAt` trajectory predicate, with
  linearity in $\alpha$ and derivative evaluation APIs.
- `Papers.arxiv_2606_28584.libraryMatrix`, `Papers.arxiv_2606_28584.centralFiniteDiff`:
  $(m+1) \times d$ candidate library matrix $A_{\ell,j} = \theta_j(x(t_\ell))$ and boundary/interior
  finite-difference operator, with linearity, 3-point stencil locality, exact derivative evaluation
  on affine trajectories at all grid points, and exact interior derivative evaluation (with explicit
  boundary remainder $c_2 \Delta t$) on quadratic trajectories.
- `Papers.arxiv_2606_28584.sindyLsObjective`, `Papers.arxiv_2606_28584.olsMinSolution`,
  `Papers.arxiv_2606_28584.exists_isMinOn_sindyLsObjective`: half-squared-residual objective
  $\frac{1}{2}\|A \alpha - b\|_2^2$, bridge to `ProbabilityTheory.olsObjective`, unconditional
  global minimizer existence via orthogonal projection in `EuclideanSpace ℝ (Fin n)`, normal
  equations, and full-column-rank agreement with `ProbabilityTheory.multipleOlsEstimate`.
- `Papers.arxiv_2606_28584.selectionMatrix`, `Papers.arxiv_2606_28584.stlsRestrictedFit`,
  `Papers.arxiv_2606_28584.stlsThresholdSet`, `Papers.arxiv_2606_28584.stlsActiveSeq`,
  `Papers.arxiv_2606_28584.stlsCoeffSeq`, `Papers.arxiv_2606_28584.stls`: active-column
  isometry $U^{\mathsf{T}} U = I$, restricted least-squares lifting, STLS iteration, monotonic
  active-set contraction, finite termination in at most $d$ steps, support-restricted optimality,
  and exact noiseless sparse recovery under `Function.Injective A.mulVec`.
- `Papers.arxiv_2606_28584.trimmedSindyConstraint`,
  `Papers.arxiv_2606_28584.trimmedSindyObjective`, `Papers.arxiv_2606_28584.l0Penalty`,
  `Papers.arxiv_2606_28584.l1Penalty`: soft-inlier simplex-box constraint
  $0 \le v_\ell \le 1$, $\sum_\ell v_\ell = p$, convexity and feasibility characterization,
  composite trimmed objective, and $\ell_0$/$\ell_1$ sparsity penalties.
- `Papers.arxiv_2606_28584.inclusionProb`, `Papers.arxiv_2606_28584.ensembleActiveSet`,
  `Papers.arxiv_2606_28584.sampleMedian`, `Papers.arxiv_2606_28584.ensembleBragging`:
  ensemble inclusion probabilities in $[0, 1]$, order-statistic median via `Tuple.sort` with
  permutation invariance, min/max bounds, affine equivariance, and strict-majority consensus
  robustness, together with exact majority-consensus coordinate and vector recovery for bragging.

## Source correspondence

From `arxiv_version.tex`:

- `\label{sec:1}` and `\label{eq:sindy_problem}` (Section 1, lines 150--158): `sindyRhs`,
  `IsSindySolution`, `libraryMatrix_mulVec_sampled_eq_deriv`.
- Section 2.1 and `\label{eq:sindy_LS}` (lines 188--235): `libraryMatrix`, `centralFiniteDiff`,
  `centralFiniteDiff_affine`, `centralFiniteDiff_quadratic_interior`, `sindyLsObjective`,
  `exists_isMinOn_sindyLsObjective`, `olsMinSolution`.
- Algorithm 1 (`STLS`, lines 236--266): `selectionMatrix`, `stlsRestrictedFit`, `stlsThresholdSet`,
  `stlsActiveSeq`, `stlsCoeffSeq`, `stls`, `stlsActiveSeq_subset_succ`,
  `exists_stlsActiveSeq_fixed`, `stls_eq_stlsCoeffSeq_of_fixed`,
  `sindyLsObjective_stls_le_of_support_subset`, `stls_exact_recovery_of_injective`.
- Section 2.2 and `\label{eq:sindy_trimmed}` (lines 270--289): `trimmedSindyConstraint`,
  `convex_trimmedSindyConstraint`, `trimmedSindyObjective`, `l0Penalty`, `l1Penalty`.
- Section 2.3 (lines 290--309): `inclusionProb`, `ensembleActiveSet`, `sampleMedian`,
  `sampleMedian_comp_perm`, `sampleMedian_eq_of_majority`, `ensembleBragging`,
  `ensembleBragging_eq_of_majority`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_28584

/-! ### SINDy ODE Formulation -/

section SindyODE

/-- Right-hand side $\sum_{j=1}^d \alpha_{i,j}\,\theta_j(x)$ of a SINDy dynamical system with
candidate library `θ : Fin d → (Fin N → ℝ) → ℝ` and coefficient matrix
`α : Matrix (Fin N) (Fin d) ℝ`. -/
def sindyRhs {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α : Matrix (Fin N) (Fin d) ℝ)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin d, α i j * θ j x

lemma sindyRhs_def {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α : Matrix (Fin N) (Fin d) ℝ)
    (x : Fin N → ℝ) :
    sindyRhs θ α x = fun i ↦ ∑ j : Fin d, α i j * θ j x := rfl

@[simp, grind =]
lemma sindyRhs_apply {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α : Matrix (Fin N) (Fin d) ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    sindyRhs θ α x i = ∑ j : Fin d, α i j * θ j x := rfl

@[simp]
lemma sindyRhs_zero {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    sindyRhs θ (0 : Matrix (Fin N) (Fin d) ℝ) x = 0 := by
  ext i; simp [sindyRhs_apply]

/-- Additivity of `sindyRhs` with respect to the coefficient matrix `α`. -/
lemma sindyRhs_add {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α₁ α₂ : Matrix (Fin N) (Fin d) ℝ)
    (x : Fin N → ℝ) :
    sindyRhs θ (α₁ + α₂) x = sindyRhs θ α₁ x + sindyRhs θ α₂ x := by
  ext i; simp [sindyRhs_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `sindyRhs` with respect to the coefficient matrix `α`. -/
lemma sindyRhs_smul {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (c : ℝ)
    (α : Matrix (Fin N) (Fin d) ℝ) (x : Fin N → ℝ) :
    sindyRhs θ (c • α) x = c • sindyRhs θ α x := by
  ext i; simp [sindyRhs_apply, mul_assoc, Finset.mul_sum]

lemma sindyRhs_sub {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α₁ α₂ : Matrix (Fin N) (Fin d) ℝ)
    (x : Fin N → ℝ) :
    sindyRhs θ (α₁ - α₂) x = sindyRhs θ α₁ x - sindyRhs θ α₂ x := by
  ext i; simp [sindyRhs_apply, sub_mul, Finset.sum_sub_distrib]

/-- A state trajectory `x : ℝ → Fin N → ℝ` solves the SINDy ODE system generated by library `θ`
and coefficient matrix `α` when each state coordinate has derivative `sindyRhs θ α (x t) i` at
every time `t`. -/
def IsSindySolution {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α : Matrix (Fin N) (Fin d) ℝ)
    (x : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun τ ↦ x τ i) (sindyRhs θ α (x t) i) t

lemma isSindySolution_def {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α : Matrix (Fin N) (Fin d) ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsSindySolution θ α x =
      (∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun τ ↦ x τ i) (sindyRhs θ α (x t) i) t) := rfl

@[simp, grind =]
lemma isSindySolution_iff {N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ) (α : Matrix (Fin N) (Fin d) ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsSindySolution θ α x ↔
      ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun τ ↦ x τ i) (sindyRhs θ α (x t) i) t := Iff.rfl

/-- Pointwise `deriv` identity along a trajectory satisfying `IsSindySolution θ α x`. -/
lemma IsSindySolution.deriv_eq {N d : ℕ} {θ : Fin d → (Fin N → ℝ) → ℝ}
    {α : Matrix (Fin N) (Fin d) ℝ} {x : ℝ → Fin N → ℝ} (hx : IsSindySolution θ α x)
    (t : ℝ) (i : Fin N) :
    deriv (fun τ ↦ x τ i) t = sindyRhs θ α (x t) i :=
  (hx t i).deriv

end SindyODE

/-! ### Library Matrix and Central/Boundary Finite Differences -/

section LibraryAndFiniteDiff

/-- Candidate library matrix $A \in \mathbb{R}^{(m+1) \times d}$ with entries
$A_{\ell,j} = \theta_j(x_\ell)$ evaluated at sampled state vectors
`x : Fin (m + 1) → Fin N → ℝ`. -/
def libraryMatrix {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (x : Fin (m + 1) → Fin N → ℝ) : Matrix (Fin (m + 1)) (Fin d) ℝ :=
  Matrix.of fun ℓ j ↦ θ j (x ℓ)

lemma libraryMatrix_def {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (x : Fin (m + 1) → Fin N → ℝ) :
    libraryMatrix θ x = Matrix.of fun ℓ j ↦ θ j (x ℓ) := rfl

@[simp, grind =]
lemma libraryMatrix_apply {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (x : Fin (m + 1) → Fin N → ℝ) (ℓ : Fin (m + 1)) (j : Fin d) :
    libraryMatrix θ x ℓ j = θ j (x ℓ) := rfl

/-- Multiplying `libraryMatrix θ x` by the `i`-th coefficient row `α i` evaluates
`sindyRhs θ α (x ℓ) i` at each sample index `ℓ`. -/
theorem libraryMatrix_mulVec_apply {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (x : Fin (m + 1) → Fin N → ℝ) (α : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (ℓ : Fin (m + 1)) :
    (libraryMatrix θ x *ᵥ α i) ℓ = sindyRhs θ α (x ℓ) i := by
  simp only [Matrix.mulVec, dotProduct, libraryMatrix_apply, sindyRhs_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (θ j (x ℓ)) (α i j)

/-- Along any trajectory satisfying `IsSindySolution θ α x` sampled at times
`t : Fin (m + 1) → ℝ`, `(libraryMatrix θ (fun ℓ ↦ x (t ℓ)) *ᵥ α i) ℓ` equals the exact time
derivative `deriv (fun τ ↦ x τ i) (t ℓ)`. -/
theorem libraryMatrix_mulVec_sampled_eq_deriv {m N d : ℕ} {θ : Fin d → (Fin N → ℝ) → ℝ}
    {α : Matrix (Fin N) (Fin d) ℝ} {x : ℝ → Fin N → ℝ} (hx : IsSindySolution θ α x)
    (t : Fin (m + 1) → ℝ) (i : Fin N) (ℓ : Fin (m + 1)) :
    (libraryMatrix θ (fun k ↦ x (t k)) *ᵥ α i) ℓ = deriv (fun τ ↦ x τ i) (t ℓ) := by
  rw [libraryMatrix_mulVec_apply, hx.deriv_eq]

/-- Forward/central/backward finite-difference approximation of $\dot{x}_i(t_\ell)$ on a uniform
grid of `m + 1` samples with step `Δt` (totalized to `0` when `m = 0`). -/
noncomputable def centralFiniteDiff {m N : ℕ} (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) (ℓ : Fin (m + 1)) : ℝ :=
  if h0 : 0 < m then
    if _ : ℓ.val = 0 then
      (x ⟨1, Nat.succ_lt_succ h0⟩ i - x ⟨0, Nat.zero_lt_succ m⟩ i) / Δt
    else if h : ℓ.val < m then
      (x ⟨ℓ.val + 1, Nat.succ_lt_succ h⟩ i - x ⟨ℓ.val - 1, by omega⟩ i) / (2 * Δt)
    else
      (x ⟨m, Nat.lt_succ_self m⟩ i - x ⟨m - 1, by omega⟩ i) / Δt
  else 0

lemma centralFiniteDiff_of_eq_zero {N : ℕ} (Δt : ℝ) (x : Fin 1 → Fin N → ℝ)
    (i : Fin N) (ℓ : Fin 1) :
    centralFiniteDiff Δt x i ℓ = 0 := by
  simp [centralFiniteDiff]

/-- Forward difference formula at the left boundary `ℓ = 0` when `0 < m`. -/
lemma centralFiniteDiff_zero {m N : ℕ} (hm : 0 < m) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) :
    centralFiniteDiff Δt x i 0 = (x ⟨1, Nat.succ_lt_succ hm⟩ i - x 0 i) / Δt := by
  simp [centralFiniteDiff, hm]

/-- Central difference formula at interior grid indices `0 < ℓ.val` and `ℓ.val < m`. -/
lemma centralFiniteDiff_interior {m N : ℕ} (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) {ℓ : Fin (m + 1)} (hpos : 0 < ℓ.val) (hlt : ℓ.val < m) :
    centralFiniteDiff Δt x i ℓ =
      (x ⟨ℓ.val + 1, Nat.succ_lt_succ hlt⟩ i - x ⟨ℓ.val - 1, by omega⟩ i) / (2 * Δt) := by
  have hm : 0 < m := lt_trans hpos hlt
  simp [centralFiniteDiff, hm, Nat.ne_of_gt hpos, hlt]

/-- Backward difference formula at the right boundary `Fin.last m` when `0 < m`. -/
lemma centralFiniteDiff_last {m N : ℕ} (hm : 0 < m) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) :
    centralFiniteDiff Δt x i (Fin.last m) =
      (x (Fin.last m) i - x ⟨m - 1, by omega⟩ i) / Δt := by
  simp [centralFiniteDiff, hm, hm.ne', Fin.last]

@[simp]
lemma centralFiniteDiff_zero_traj {m N : ℕ} (Δt : ℝ) (i : Fin N) (ℓ : Fin (m + 1)) :
    centralFiniteDiff Δt (0 : Fin (m + 1) → Fin N → ℝ) i ℓ = 0 := by
  unfold centralFiniteDiff; split_ifs <;> simp

/-- Additivity of `centralFiniteDiff` with respect to the sampled trajectory `x`. -/
theorem centralFiniteDiff_add {m N : ℕ} (Δt : ℝ) (x y : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) (ℓ : Fin (m + 1)) :
    centralFiniteDiff Δt (x + y) i ℓ =
      centralFiniteDiff Δt x i ℓ + centralFiniteDiff Δt y i ℓ := by
  unfold centralFiniteDiff; split_ifs <;> (try dsimp only [Pi.add_apply]) <;> ring

/-- Scalar homogeneity of `centralFiniteDiff` with respect to the sampled trajectory `x`. -/
theorem centralFiniteDiff_smul {m N : ℕ} (Δt c : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) (ℓ : Fin (m + 1)) :
    centralFiniteDiff Δt (c • x) i ℓ = c * centralFiniteDiff Δt x i ℓ := by
  unfold centralFiniteDiff; split_ifs <;> (try dsimp only [Pi.smul_apply, smul_eq_mul]) <;> ring

theorem centralFiniteDiff_sub {m N : ℕ} (Δt : ℝ) (x y : Fin (m + 1) → Fin N → ℝ)
    (i : Fin N) (ℓ : Fin (m + 1)) :
    centralFiniteDiff Δt (x - y) i ℓ =
      centralFiniteDiff Δt x i ℓ - centralFiniteDiff Δt y i ℓ := by
  unfold centralFiniteDiff; split_ifs <;> (try dsimp only [Pi.sub_apply]) <;> ring

/-- Three-point stencil locality: `centralFiniteDiff Δt x i ℓ` depends only on `x k i` at indices
`k` within unit distance of `ℓ`. -/
theorem centralFiniteDiff_congr_stencil {m N : ℕ} (Δt : ℝ) {x y : Fin (m + 1) → Fin N → ℝ}
    {i : Fin N} {ℓ : Fin (m + 1)}
    (hxy : ∀ k : Fin (m + 1), k.val ≤ ℓ.val + 1 → ℓ.val ≤ k.val + 1 → x k i = y k i) :
    centralFiniteDiff Δt x i ℓ = centralFiniteDiff Δt y i ℓ := by
  unfold centralFiniteDiff
  split_ifs with hm h0 hlt
  · rw [hxy ⟨1, Nat.succ_lt_succ hm⟩ (by dsimp; omega) (by dsimp; omega),
      hxy ⟨0, Nat.zero_lt_succ m⟩ (by dsimp; omega) (by dsimp; omega)]
  · rw [hxy ⟨ℓ.val + 1, Nat.succ_lt_succ hlt⟩ (by dsimp; omega) (by dsimp; omega),
      hxy ⟨ℓ.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  · rw [hxy ⟨m, Nat.lt_succ_self m⟩ (by dsimp; omega) (by dsimp; omega),
      hxy ⟨m - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  · rfl

/-- Constant sampled trajectories have zero finite difference everywhere. -/
theorem centralFiniteDiff_const {m N : ℕ} (Δt c₀ : ℝ) {x : Fin (m + 1) → Fin N → ℝ} {i : Fin N}
    (hx : ∀ k : Fin (m + 1), x k i = c₀) (ℓ : Fin (m + 1)) :
    centralFiniteDiff Δt x i ℓ = 0 := by
  unfold centralFiniteDiff; split_ifs <;> simp [hx]

/-- Exact derivative recovery at all grid indices `ℓ : Fin (m + 1)` (interior and both boundaries)
for affine trajectories $x_i(t_\ell) = c_0 + c_1 (t_0 + \ell\,\Delta t)$ when `Δt ≠ 0` and
`0 < m`. -/
theorem centralFiniteDiff_affine {m N : ℕ} {Δt : ℝ} (hΔt : Δt ≠ 0) (hm : 0 < m)
    (c₀ c₁ t₀ : ℝ) {x : Fin (m + 1) → Fin N → ℝ} {i : Fin N}
    (hx : ∀ k : Fin (m + 1), x k i = c₀ + c₁ * (t₀ + (k.val : ℝ) * Δt))
    (ℓ : Fin (m + 1)) :
    centralFiniteDiff Δt x i ℓ = c₁ := by
  have h2Δt : 2 * Δt ≠ 0 := mul_ne_zero two_ne_zero hΔt
  by_cases h0 : ℓ.val = 0
  · have hℓ : ℓ = 0 := Fin.ext h0
    rw [hℓ, centralFiniteDiff_zero hm, hx, hx]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
    field_simp [hΔt]; ring
  · by_cases hlt : ℓ.val < m
    · have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero h0
      rw [centralFiniteDiff_interior Δt x i hpos hlt, hx, hx]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pred hpos]
      field_simp [h2Δt]; ring
    · have hlast : ℓ = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast, centralFiniteDiff_last hm, hx, hx]
      simp only [Fin.val_last, Nat.cast_pred hm]
      field_simp [hΔt]; ring

/-- Exact second-order interior derivative recovery for quadratic trajectories
$x_i(t_\ell) = c_0 + c_1 t_\ell + c_2 t_\ell^2$ on $t_\ell = t_0 + \ell\,\Delta t$ at interior
grid points `0 < ℓ.val`, `ℓ.val < m`. -/
theorem centralFiniteDiff_quadratic_interior {m N : ℕ} {Δt : ℝ} (hΔt : Δt ≠ 0)
    (c₀ c₁ c₂ t₀ : ℝ) {x : Fin (m + 1) → Fin N → ℝ} {i : Fin N}
    (hx : ∀ k : Fin (m + 1),
      x k i = c₀ + c₁ * (t₀ + (k.val : ℝ) * Δt) + c₂ * (t₀ + (k.val : ℝ) * Δt) ^ 2)
    {ℓ : Fin (m + 1)} (hpos : 0 < ℓ.val) (hlt : ℓ.val < m) :
    centralFiniteDiff Δt x i ℓ = c₁ + 2 * c₂ * (t₀ + (ℓ.val : ℝ) * Δt) := by
  have h2Δt : 2 * Δt ≠ 0 := mul_ne_zero two_ne_zero hΔt
  rw [centralFiniteDiff_interior Δt x i hpos hlt, hx, hx]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pred hpos]
  field_simp [h2Δt]; ring

/-- First-order left-boundary remainder for quadratic trajectories at `ℓ = 0`: the forward
difference equals the exact derivative $c_1 + 2 c_2 t_0$ plus the truncation remainder
$c_2 \Delta t$. -/
theorem centralFiniteDiff_quadratic_zero {m N : ℕ} {Δt : ℝ} (hΔt : Δt ≠ 0) (hm : 0 < m)
    (c₀ c₁ c₂ t₀ : ℝ) {x : Fin (m + 1) → Fin N → ℝ} {i : Fin N}
    (hx : ∀ k : Fin (m + 1),
      x k i = c₀ + c₁ * (t₀ + (k.val : ℝ) * Δt) + c₂ * (t₀ + (k.val : ℝ) * Δt) ^ 2) :
    centralFiniteDiff Δt x i 0 = c₁ + 2 * c₂ * t₀ + c₂ * Δt := by
  rw [centralFiniteDiff_zero hm, hx, hx]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
  field_simp [hΔt]; ring

/-- First-order right-boundary remainder for quadratic trajectories at `Fin.last m`: the backward
difference equals $c_1 + 2 c_2 (t_0 + m \Delta t) - c_2 \Delta t$. -/
theorem centralFiniteDiff_quadratic_last {m N : ℕ} {Δt : ℝ} (hΔt : Δt ≠ 0) (hm : 0 < m)
    (c₀ c₁ c₂ t₀ : ℝ) {x : Fin (m + 1) → Fin N → ℝ} {i : Fin N}
    (hx : ∀ k : Fin (m + 1),
      x k i = c₀ + c₁ * (t₀ + (k.val : ℝ) * Δt) + c₂ * (t₀ + (k.val : ℝ) * Δt) ^ 2) :
    centralFiniteDiff Δt x i (Fin.last m) =
      c₁ + 2 * c₂ * (t₀ + (m : ℝ) * Δt) - c₂ * Δt := by
  rw [centralFiniteDiff_last hm, hx, hx]
  simp only [Fin.val_last, Nat.cast_pred hm]
  field_simp [hΔt]; ring

end LibraryAndFiniteDiff

/-! ### SINDy Least-Squares Objective and Unconditional Minimizer -/

section SindyLeastSquares

/-- SINDy half-squared-residual objective
$\frac{1}{2} \|A \alpha - b\|_2^2 = \frac{1}{2} \sum_{\ell} (\langle A_\ell, \alpha \rangle
- b_\ell)^2$, polymorphic in the sample dimension `n` and library dimension `d`. -/
noncomputable def sindyLsObjective {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ℓ : Fin n, (A ℓ ⬝ᵥ α - b ℓ) ^ 2

lemma sindyLsObjective_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) :
    sindyLsObjective A b α = (1 / 2 : ℝ) * ∑ ℓ : Fin n, (A ℓ ⬝ᵥ α - b ℓ) ^ 2 := rfl

@[simp, grind =]
lemma sindyLsObjective_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) :
    sindyLsObjective A b α = (1 / 2 : ℝ) * ∑ ℓ : Fin n, (A ℓ ⬝ᵥ α - b ℓ) ^ 2 := rfl

/-- Bridge to `ProbabilityTheory.olsObjective`: `sindyLsObjective` equals half the standard sum of
squared residuals. -/
theorem sindyLsObjective_eq_half_olsObjective {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (α : Fin d → ℝ) :
    sindyLsObjective A b α = (1 / 2 : ℝ) * ProbabilityTheory.olsObjective A b α := by
  rw [sindyLsObjective_def, ProbabilityTheory.olsObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change (A ℓ ⬝ᵥ α - b ℓ) ^ 2 = (b ℓ - A ℓ ⬝ᵥ α) ^ 2; ring

/-- `sindyLsObjective` is unconditionally nonnegative. -/
lemma sindyLsObjective_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) :
    0 ≤ sindyLsObjective A b α := by
  rw [sindyLsObjective_eq_half_olsObjective]
  exact mul_nonneg (by positivity) (ProbabilityTheory.olsObjective_nonneg A b α)

/-- `sindyLsObjective A b α = 0` holds if and only if `A *ᵥ α = b`. -/
lemma sindyLsObjective_eq_zero_iff {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) :
    sindyLsObjective A b α = 0 ↔ A *ᵥ α = b := by
  rw [sindyLsObjective_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ sq_nonneg (A ℓ ⬝ᵥ α - b ℓ)),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ funext h, fun h ℓ ↦ congrFun h ℓ⟩

/-- Minimizing `sindyLsObjective A b` on `Set.univ` is equivalent to minimizing
`ProbabilityTheory.olsObjective A b` on `Set.univ`. -/
theorem isMinOn_sindyLsObjective_iff_isMinOn_olsObjective {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (α₀ : Fin d → ℝ) :
    IsMinOn (sindyLsObjective A b) Set.univ α₀ ↔
      IsMinOn (ProbabilityTheory.olsObjective A b) Set.univ α₀ := by
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · have hle := h hα
    change sindyLsObjective A b α₀ ≤ sindyLsObjective A b α at hle
    rw [sindyLsObjective_eq_half_olsObjective, sindyLsObjective_eq_half_olsObjective] at hle
    change ProbabilityTheory.olsObjective A b α₀ ≤ ProbabilityTheory.olsObjective A b α
    linarith
  · have hle := h hα
    change ProbabilityTheory.olsObjective A b α₀ ≤ ProbabilityTheory.olsObjective A b α at hle
    change sindyLsObjective A b α₀ ≤ sindyLsObjective A b α
    rw [sindyLsObjective_eq_half_olsObjective, sindyLsObjective_eq_half_olsObjective]
    linarith

/-- Variational characterization of SINDy least-squares minimizers via the normal equations
`gramMatrix A *ᵥ α₀ = Aᵀ *ᵥ b`. -/
theorem isMinOn_sindyLsObjective_iff_normalEq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (α₀ : Fin d → ℝ) :
    IsMinOn (sindyLsObjective A b) Set.univ α₀ ↔
      ProbabilityTheory.gramMatrix A *ᵥ α₀ = Aᵀ *ᵥ b := by
  rw [isMinOn_sindyLsObjective_iff_isMinOn_olsObjective,
    ProbabilityTheory.isMinOn_olsObjective_iff_normalEq]

/-- Every real matrix `A : Matrix (Fin n) (Fin d) ℝ` and target vector `b : Fin n → ℝ` admit at
least one global least-squares minimizer `α₀ : Fin d → ℝ`, regardless of column rank. -/
theorem exists_isMinOn_sindyLsObjective {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) :
    ∃ α₀ : Fin d → ℝ, IsMinOn (sindyLsObjective A b) Set.univ α₀ := by
  let T : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp A.mulVecLin
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range T
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Fin d → ℝ, T α₀ = K.starProjection y :=
    LinearMap.mem_range.mp (Submodule.starProjection_apply_mem K y)
  refine ⟨α₀, (isMinOn_sindyLsObjective_iff_normalEq A b α₀).mpr ?_⟩
  ext j
  have hmem : T (Pi.single j 1) ∈ K := LinearMap.mem_range_self T (Pi.single j 1)
  have horth : inner ℝ (y - K.starProjection y) (T (Pi.single j 1)) = 0 :=
    Submodule.starProjection_inner_eq_zero y (T (Pi.single j 1)) hmem
  rw [← hα₀, PiLp.inner_apply] at horth
  have hsum : (∑ ℓ : Fin n, (A *ᵥ Pi.single j 1) ℓ * (b ℓ - (A *ᵥ α₀) ℓ)) = 0 := by
    simpa [T, y, real_inner_eq_re_inner] using horth
  have hcol : ∀ ℓ : Fin n, (A *ᵥ Pi.single j 1) ℓ = A ℓ j := fun ℓ ↦ by simp [Matrix.mulVec_single]
  simp_rw [hcol, mul_sub, Finset.sum_sub_distrib] at hsum
  have hgram : (ProbabilityTheory.gramMatrix A *ᵥ α₀) j = ∑ ℓ : Fin n, A ℓ j * (A *ᵥ α₀) ℓ := by
    rw [ProbabilityTheory.gramMatrix_def, ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
  have hAt : (Aᵀ *ᵥ b) j = ∑ ℓ : Fin n, A ℓ j * b ℓ := by simp [Matrix.mulVec, dotProduct]
  linarith

/-- Unconditional global least-squares minimizer selected for any `A : Matrix (Fin n) (Fin d) ℝ`
and `b : Fin n → ℝ` (agreeing with the unique OLS estimator whenever `A` has full column rank). -/
noncomputable def olsMinSolution {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) : Fin d → ℝ :=
  Classical.choose (exists_isMinOn_sindyLsObjective A b)

lemma olsMinSolution_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    olsMinSolution A b = Classical.choose (exists_isMinOn_sindyLsObjective A b) := rfl

/-- `olsMinSolution A b` globally minimizes `sindyLsObjective A b` on `Set.univ`. -/
theorem isMinOn_sindyLsObjective_olsMinSolution {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) :
    IsMinOn (sindyLsObjective A b) Set.univ (olsMinSolution A b) :=
  Classical.choose_spec (exists_isMinOn_sindyLsObjective A b)

/-- Pointwise optimality bound for `olsMinSolution A b`. -/
theorem sindyLsObjective_olsMinSolution_le {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (α : Fin d → ℝ) :
    sindyLsObjective A b (olsMinSolution A b) ≤ sindyLsObjective A b α :=
  isMinOn_sindyLsObjective_olsMinSolution A b (Set.mem_univ α)

/-- `olsMinSolution A b` also globally minimizes `ProbabilityTheory.olsObjective A b`. -/
theorem isMinOn_olsObjective_olsMinSolution {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective A b) Set.univ (olsMinSolution A b) :=
  (isMinOn_sindyLsObjective_iff_isMinOn_olsObjective A b (olsMinSolution A b)).mp
    (isMinOn_sindyLsObjective_olsMinSolution A b)

/-- `olsMinSolution A b` unconditionally satisfies the normal equations
`gramMatrix A *ᵥ olsMinSolution A b = Aᵀ *ᵥ b`. -/
theorem gramMatrix_mulVec_olsMinSolution {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) :
    ProbabilityTheory.gramMatrix A *ᵥ olsMinSolution A b = Aᵀ *ᵥ b :=
  (isMinOn_sindyLsObjective_iff_normalEq A b (olsMinSolution A b)).mp
    (isMinOn_sindyLsObjective_olsMinSolution A b)

/-- When `gramMatrix A` has invertible determinant, `olsMinSolution A b` equals the closed-form
estimator `ProbabilityTheory.multipleOlsEstimate A b`. -/
theorem olsMinSolution_eq_multipleOlsEstimate {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : IsUnit (ProbabilityTheory.gramMatrix A).det) (b : Fin n → ℝ) :
    olsMinSolution A b = ProbabilityTheory.multipleOlsEstimate A b :=
  (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hA b
    (olsMinSolution A b)).mp (isMinOn_olsObjective_olsMinSolution A b)

/-- Under full column rank (`Function.Injective A.mulVec`), `olsMinSolution A b` coincides with
`ProbabilityTheory.multipleOlsEstimate A b`. -/
theorem olsMinSolution_eq_of_injective {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : Function.Injective A.mulVec) (b : Fin n → ℝ) :
    olsMinSolution A b = ProbabilityTheory.multipleOlsEstimate A b :=
  olsMinSolution_eq_multipleOlsEstimate
    ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective A).mpr hA) b

/-- Under full column rank, `olsMinSolution A b` is the unique global minimizer of
`sindyLsObjective A b`. -/
theorem isMinOn_sindyLsObjective_iff_eq_olsMinSolution_of_injective {n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} (hA : Function.Injective A.mulVec)
    (b : Fin n → ℝ) (α : Fin d → ℝ) :
    IsMinOn (sindyLsObjective A b) Set.univ α ↔ α = olsMinSolution A b := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix A).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective A).mpr hA
  rw [isMinOn_sindyLsObjective_iff_isMinOn_olsObjective,
    ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit,
    olsMinSolution_eq_multipleOlsEstimate hunit]

/-- Exact noiseless parameter recovery for `olsMinSolution` under full column rank. -/
theorem olsMinSolution_mulVec_of_injective {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : Function.Injective A.mulVec) (α : Fin d → ℝ) :
    olsMinSolution A (A *ᵥ α) = α := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix A).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective A).mpr hA
  rw [olsMinSolution_eq_multipleOlsEstimate hunit,
    ProbabilityTheory.multipleOlsEstimate_mulVec hunit]

end SindyLeastSquares

/-! ### Sequentially Thresholded Least Squares (`STLS`) -/

section STLS

/-- Column-selection matrix $U_{\mathcal{A}} = [e_{j_1}, \ldots, e_{j_s}] \in
\mathbb{R}^{d \times s}$ for an active index set `𝒜 : Finset (Fin d)` ordered via
`𝒜.orderEmbOfFin rfl`. -/
def selectionMatrix {d : ℕ} (𝒜 : Finset (Fin d)) : Matrix (Fin d) (Fin 𝒜.card) ℝ :=
  Matrix.of fun i r ↦ if i = 𝒜.orderEmbOfFin rfl r then 1 else 0

lemma selectionMatrix_def {d : ℕ} (𝒜 : Finset (Fin d)) :
    selectionMatrix 𝒜 = Matrix.of fun i r ↦ if i = 𝒜.orderEmbOfFin rfl r then 1 else 0 := rfl

@[simp, grind =]
lemma selectionMatrix_apply {d : ℕ} (𝒜 : Finset (Fin d)) (i : Fin d) (r : Fin 𝒜.card) :
    selectionMatrix 𝒜 i r = if i = 𝒜.orderEmbOfFin rfl r then 1 else 0 := rfl

@[simp]
theorem transpose_selectionMatrix_mulVec_apply {d : ℕ} (𝒜 : Finset (Fin d)) (α : Fin d → ℝ)
    (r : Fin 𝒜.card) :
    ((selectionMatrix 𝒜)ᵀ *ᵥ α) r = α (𝒜.orderEmbOfFin rfl r) := by
  simp [Matrix.mulVec, dotProduct, selectionMatrix_apply]

/-- Columns of `selectionMatrix 𝒜` are orthonormal:
`(selectionMatrix 𝒜)ᵀ * selectionMatrix 𝒜 = 1`. -/
@[simp]
theorem transpose_selectionMatrix_mul_self {d : ℕ} (𝒜 : Finset (Fin d)) :
    (selectionMatrix 𝒜)ᵀ * selectionMatrix 𝒜 = 1 := by
  ext r s; simp [Matrix.mul_apply, selectionMatrix_apply, Matrix.one_apply, eq_comm]

/-- `selectionMatrix 𝒜` defines an injective linear lifting `ℝ^{|𝒜|} → ℝ^d`. -/
theorem selectionMatrix_mulVec_injective {d : ℕ} (𝒜 : Finset (Fin d)) :
    Function.Injective (selectionMatrix 𝒜).mulVec := by
  intro β₁ β₂ h
  have hleft : (selectionMatrix 𝒜)ᵀ *ᵥ (selectionMatrix 𝒜 *ᵥ β₁) =
      (selectionMatrix 𝒜)ᵀ *ᵥ (selectionMatrix 𝒜 *ᵥ β₂) := congrArg _ h
  simpa [Matrix.mulVec_mulVec, transpose_selectionMatrix_mul_self] using hleft

/-- Every lifted vector `selectionMatrix 𝒜 *ᵥ β` vanishes outside `𝒜`. -/
theorem selectionMatrix_mulVec_of_notMem {d : ℕ} (𝒜 : Finset (Fin d)) (β : Fin 𝒜.card → ℝ)
    {j : Fin d} (hj : j ∉ 𝒜) :
    (selectionMatrix 𝒜 *ᵥ β) j = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : j ≠ 𝒜.orderEmbOfFin rfl r := fun heq ↦ hj (heq ▸ Finset.orderEmbOfFin_mem 𝒜 rfl r)
  simp [selectionMatrix_apply, hne]

@[simp]
theorem selectionMatrix_mulVec_orderEmbOfFin {d : ℕ} (𝒜 : Finset (Fin d)) (β : Fin 𝒜.card → ℝ)
    (r : Fin 𝒜.card) :
    (selectionMatrix 𝒜 *ᵥ β) (𝒜.orderEmbOfFin rfl r) = β r := by
  simp [Matrix.mulVec, dotProduct, selectionMatrix_apply]

/-- Projecting and lifting back via `selectionMatrix 𝒜` acts as the identity on any vector `α`
supported inside `𝒜`. -/
theorem selectionMatrix_mulVec_transpose_mulVec_of_support {d : ℕ} {𝒜 : Finset (Fin d)}
    {α : Fin d → ℝ} (hα : ∀ j ∉ 𝒜, α j = 0) :
    selectionMatrix 𝒜 *ᵥ ((selectionMatrix 𝒜)ᵀ *ᵥ α) = α := by
  ext j
  by_cases hj : j ∈ 𝒜
  · have hmem : j ∈ Set.range (𝒜.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    rcases hmem with ⟨r, rfl⟩; simp
  · rw [selectionMatrix_mulVec_of_notMem 𝒜 _ hj, hα j hj]

/-- The image of `(selectionMatrix 𝒜).mulVec` is precisely the coordinate subspace of vectors
vanishing outside `𝒜`. -/
theorem range_selectionMatrix_mulVec {d : ℕ} (𝒜 : Finset (Fin d)) :
    Set.range (selectionMatrix 𝒜).mulVec = {α : Fin d → ℝ | ∀ j ∉ 𝒜, α j = 0} := by
  ext α
  refine ⟨?_, fun hα ↦ ⟨(selectionMatrix 𝒜)ᵀ *ᵥ α,
    selectionMatrix_mulVec_transpose_mulVec_of_support hα⟩⟩
  rintro ⟨β, rfl⟩ j hj
  exact selectionMatrix_mulVec_of_notMem 𝒜 β hj

/-- Evaluating `sindyLsObjective` on the column-restricted matrix `A * selectionMatrix 𝒜` equals
evaluating `sindyLsObjective A b` on the lifted vector `selectionMatrix 𝒜 *ᵥ β`. -/
theorem sindyLsObjective_mul_selectionMatrix {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (𝒜 : Finset (Fin d)) (β : Fin 𝒜.card → ℝ) :
    sindyLsObjective (A * selectionMatrix 𝒜) b β =
      sindyLsObjective A b (selectionMatrix 𝒜 *ᵥ β) := by
  simp only [sindyLsObjective_def]; congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hrow : (A * selectionMatrix 𝒜) ℓ ⬝ᵥ β = A ℓ ⬝ᵥ (selectionMatrix 𝒜 *ᵥ β) := by
    change ((A * selectionMatrix 𝒜) *ᵥ β) ℓ = (A *ᵥ (selectionMatrix 𝒜 *ᵥ β)) ℓ
    rw [Matrix.mulVec_mulVec]
  rw [hrow]

/-- Column restriction via `selectionMatrix 𝒜` preserves full column rank. -/
theorem injective_mul_selectionMatrix {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : Function.Injective A.mulVec) (𝒜 : Finset (Fin d)) :
    Function.Injective (A * selectionMatrix 𝒜).mulVec := by
  intro β₁ β₂ h
  simp only [← Matrix.mulVec_mulVec] at h
  exact selectionMatrix_mulVec_injective 𝒜 (hA h)

/-- Restricted least-squares estimate $\alpha = U_{\mathcal{A}} \hat{\beta}_{\mathcal{A}}$ lifted
from `olsMinSolution (A * selectionMatrix 𝒜) b` back to `Fin d → ℝ`. -/
noncomputable def stlsRestrictedFit {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (𝒜 : Finset (Fin d)) : Fin d → ℝ :=
  selectionMatrix 𝒜 *ᵥ olsMinSolution (A * selectionMatrix 𝒜) b

lemma stlsRestrictedFit_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (𝒜 : Finset (Fin d)) :
    stlsRestrictedFit A b 𝒜 = selectionMatrix 𝒜 *ᵥ olsMinSolution (A * selectionMatrix 𝒜) b := rfl

/-- `stlsRestrictedFit A b 𝒜` vanishes outside the active set `𝒜`. -/
theorem stlsRestrictedFit_eq_zero_of_notMem {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (𝒜 : Finset (Fin d)) {j : Fin d} (hj : j ∉ 𝒜) :
    stlsRestrictedFit A b 𝒜 j = 0 :=
  selectionMatrix_mulVec_of_notMem 𝒜 _ hj

/-- `stlsRestrictedFit A b 𝒜` minimizes `sindyLsObjective A b` among all vectors `α : Fin d → ℝ`
supported inside `𝒜`. -/
theorem sindyLsObjective_stlsRestrictedFit_le {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (𝒜 : Finset (Fin d)) {α : Fin d → ℝ} (hα : ∀ j ∉ 𝒜, α j = 0) :
    sindyLsObjective A b (stlsRestrictedFit A b 𝒜) ≤ sindyLsObjective A b α := by
  rw [stlsRestrictedFit_def, ← sindyLsObjective_mul_selectionMatrix]
  conv_rhs => rw [← selectionMatrix_mulVec_transpose_mulVec_of_support hα,
    ← sindyLsObjective_mul_selectionMatrix]
  exact sindyLsObjective_olsMinSolution_le (A * selectionMatrix 𝒜) b ((selectionMatrix 𝒜)ᵀ *ᵥ α)

/-- Exact noiseless recovery for `stlsRestrictedFit` whenever `A.mulVec` is injective and `α_true`
is supported inside `𝒜`. -/
theorem stlsRestrictedFit_mulVec_of_injective {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : Function.Injective A.mulVec) {𝒜 : Finset (Fin d)} {α_true : Fin d → ℝ}
    (hα : ∀ j ∉ 𝒜, α_true j = 0) :
    stlsRestrictedFit A (A *ᵥ α_true) 𝒜 = α_true := by
  have hb : A *ᵥ α_true = (A * selectionMatrix 𝒜) *ᵥ ((selectionMatrix 𝒜)ᵀ *ᵥ α_true) := by
    rw [← Matrix.mulVec_mulVec, selectionMatrix_mulVec_transpose_mulVec_of_support hα]
  rw [stlsRestrictedFit_def, hb,
    olsMinSolution_mulVec_of_injective (injective_mul_selectionMatrix hA 𝒜),
    selectionMatrix_mulVec_transpose_mulVec_of_support hα]

/-- Hard-thresholding active set $\{j \in \{1,\ldots,d\} : |\alpha_j| > \lambda\}$. -/
noncomputable def stlsThresholdSet {d : ℕ} (lam : ℝ) (α : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ lam < |α j|

lemma stlsThresholdSet_def {d : ℕ} (lam : ℝ) (α : Fin d → ℝ) :
    stlsThresholdSet lam α = Finset.univ.filter fun j ↦ lam < |α j| := rfl

@[simp, grind =]
lemma mem_stlsThresholdSet {d : ℕ} (lam : ℝ) (α : Fin d → ℝ) (j : Fin d) :
    j ∈ stlsThresholdSet lam α ↔ lam < |α j| := by
  simp [stlsThresholdSet_def]

/-- Active-set sequence $\mathcal{A}^{(k)}$ produced by Sequentially Thresholded Least Squares. -/
noncomputable def stlsActiveSeq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (lam : ℝ) : ℕ → Finset (Fin d)
  | 0 => Finset.univ
  | k + 1 => stlsThresholdSet lam (stlsRestrictedFit A b (stlsActiveSeq A b lam k))

@[simp, grind =]
lemma stlsActiveSeq_zero {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (lam : ℝ) :
    stlsActiveSeq A b lam 0 = Finset.univ := rfl

@[simp, grind =]
lemma stlsActiveSeq_succ {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (lam : ℝ) (k : ℕ) :
    stlsActiveSeq A b lam (k + 1) =
      stlsThresholdSet lam (stlsRestrictedFit A b (stlsActiveSeq A b lam k)) := rfl

/-- Coefficient sequence $\alpha^{(k)} = U^{(k)} \beta^{(k)}$ produced by STLS. -/
noncomputable def stlsCoeffSeq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (lam : ℝ) (k : ℕ) : Fin d → ℝ :=
  stlsRestrictedFit A b (stlsActiveSeq A b lam k)

lemma stlsCoeffSeq_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (lam : ℝ) (k : ℕ) :
    stlsCoeffSeq A b lam k = stlsRestrictedFit A b (stlsActiveSeq A b lam k) := rfl

lemma stlsActiveSeq_succ_eq_stlsThresholdSet_stlsCoeffSeq {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (lam : ℝ) (k : ℕ) :
    stlsActiveSeq A b lam (k + 1) = stlsThresholdSet lam (stlsCoeffSeq A b lam k) := rfl

/-- Monotonic contraction of the STLS active set when `0 < lam`: discarded variables have zero
restricted-fit coefficient and therefore cannot re-enter at subsequent thresholding steps. -/
theorem stlsActiveSeq_subset_succ {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    stlsActiveSeq A b lam (k + 1) ⊆ stlsActiveSeq A b lam k := by
  intro j hj
  rw [stlsActiveSeq_succ, mem_stlsThresholdSet] at hj
  by_contra hj_not
  rw [stlsRestrictedFit_eq_zero_of_notMem A b _ hj_not, abs_zero] at hj
  linarith

/-- Once `stlsActiveSeq` reaches a fixed point at step `k`, both the active sets and the iterate
coefficients remain constant for all `m ≥ k`. -/
theorem stlsActiveSeq_eq_of_fixed {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {b : Fin n → ℝ}
    {lam : ℝ} {k : ℕ} (hfix : stlsActiveSeq A b lam (k + 1) = stlsActiveSeq A b lam k) :
    ∀ m ≥ k, stlsActiveSeq A b lam m = stlsActiveSeq A b lam k ∧
      stlsCoeffSeq A b lam m = stlsCoeffSeq A b lam k := by
  intro m hm
  have hact : ∀ t : ℕ, stlsActiveSeq A b lam (k + t) = stlsActiveSeq A b lam k := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [← add_assoc, stlsActiveSeq_succ, ih, ← stlsActiveSeq_succ, hfix]
  have hm_eq : stlsActiveSeq A b lam m = stlsActiveSeq A b lam k := by
    rw [← Nat.add_sub_of_le hm, hact (m - k)]
  exact ⟨hm_eq, by rw [stlsCoeffSeq_def, stlsCoeffSeq_def, hm_eq]⟩

/-- Finite termination of STLS in at most `d` iterations for any `0 < lam`. -/
theorem exists_stlsActiveSeq_fixed {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ k ≤ d, stlsActiveSeq A b lam (k + 1) = stlsActiveSeq A b lam k := by
  by_contra hnone; push Not at hnone
  have hcard : ∀ t : ℕ, t ≤ d + 1 → (stlsActiveSeq A b lam t).card + t ≤ d := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have hssub : stlsActiveSeq A b lam (t + 1) ⊂ stlsActiveSeq A b lam t :=
        ssubset_of_subset_of_ne (stlsActiveSeq_subset_succ A b hlam t) (hnone t (by omega))
      have hlt : (stlsActiveSeq A b lam (t + 1)).card < (stlsActiveSeq A b lam t).card :=
        Finset.card_lt_card hssub
      have prev := ih (by omega)
      omega
  have hcontra := hcard (d + 1) le_rfl
  omega

/-- At iteration `d`, the STLS active set has already stabilized for any `0 < lam`. -/
theorem stlsActiveSeq_fixed_at_dim {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    stlsActiveSeq A b lam (d + 1) = stlsActiveSeq A b lam d := by
  obtain ⟨k, hkd, hfix⟩ := exists_stlsActiveSeq_fixed A b hlam
  rw [(stlsActiveSeq_eq_of_fixed hfix (d + 1) (by omega)).1,
    (stlsActiveSeq_eq_of_fixed hfix d hkd).1]

/-- Sequentially Thresholded Least Squares (`STLS`) estimator, defined at the guaranteed
stabilization horizon `d`. -/
noncomputable def stls {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (lam : ℝ) : Fin d → ℝ :=
  stlsCoeffSeq A b lam d

lemma stls_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (lam : ℝ) :
    stls A b lam = stlsCoeffSeq A b lam d := rfl

/-- For `0 < lam`, `stls A b lam` agrees with `stlsCoeffSeq A b lam k` at any iteration `k`
satisfying the STLS convergence check `stlsActiveSeq A b lam (k + 1) = stlsActiveSeq A b lam k`. -/
theorem stls_eq_stlsCoeffSeq_of_fixed {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {b : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    (hfix : stlsActiveSeq A b lam (k + 1) = stlsActiveSeq A b lam k) :
    stls A b lam = stlsCoeffSeq A b lam k := by
  rw [stls_def]
  rcases le_or_gt k d with hkd | hdk
  · exact (stlsActiveSeq_eq_of_fixed hfix d hkd).2
  · exact ((stlsActiveSeq_eq_of_fixed (stlsActiveSeq_fixed_at_dim A b hlam) k hdk.le).2).symm

/-- For `0 < lam`, a coordinate of `stls A b lam` is nonzero if and only if it belongs to the
stabilized active set `stlsActiveSeq A b lam d`. -/
theorem stls_ne_zero_iff_mem_active {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin d) :
    stls A b lam j ≠ 0 ↔ j ∈ stlsActiveSeq A b lam d := by
  refine ⟨fun hne ↦ ?_, fun hmem hzero ↦ ?_⟩
  · by_contra hj_not
    exact hne (stlsRestrictedFit_eq_zero_of_notMem A b (stlsActiveSeq A b lam d) hj_not)
  · rw [← stlsActiveSeq_fixed_at_dim A b hlam, stlsActiveSeq_succ, mem_stlsThresholdSet] at hmem
    change lam < |stls A b lam j| at hmem
    rw [hzero, abs_zero] at hmem; linarith

/-- Every nonzero coordinate of `stls A b lam` strictly exceeds the threshold `lam` in magnitude. -/
theorem lam_lt_abs_stls_of_ne_zero {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {b : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {j : Fin d} (hne : stls A b lam j ≠ 0) :
    lam < |stls A b lam j| := by
  have hmem := (stls_ne_zero_iff_mem_active A b hlam j).mp hne
  rwa [← stlsActiveSeq_fixed_at_dim A b hlam, stlsActiveSeq_succ, mem_stlsThresholdSet] at hmem

/-- Support-restricted least-squares optimality: `stls A b lam` achieves a `sindyLsObjective A b`
value less than or equal to every vector `α` whose support is contained in the support of
`stls A b lam`. -/
theorem sindyLsObjective_stls_le_of_support_subset {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (lam : ℝ) {α : Fin d → ℝ}
    (hsupp : ∀ j : Fin d, stls A b lam j = 0 → α j = 0) :
    sindyLsObjective A b (stls A b lam) ≤ sindyLsObjective A b α :=
  sindyLsObjective_stlsRestrictedFit_le A b (stlsActiveSeq A b lam d) fun j hj ↦
    hsupp j (stlsRestrictedFit_eq_zero_of_notMem A b (stlsActiveSeq A b lam d) hj)

/-- Under full column rank (`Function.Injective A.mulVec`), `0 < lam`, and minimum-magnitude gap
`∀ j, α_true j ≠ 0 → lam < |α_true j|`, STLS recovers the exact support of `α_true` at iteration 1
and every subsequent iteration. -/
theorem stlsActiveSeq_mulVec_eq_support {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : Function.Injective A.mulVec) {lam : ℝ} (hlam : 0 < lam) {α_true : Fin d → ℝ}
    (hα : ∀ j : Fin d, α_true j ≠ 0 → lam < |α_true j|) {k : ℕ} (hk : 1 ≤ k) :
    stlsActiveSeq A (A *ᵥ α_true) lam k = Finset.univ.filter fun j ↦ α_true j ≠ 0 := by
  have hfit0 : stlsRestrictedFit A (A *ᵥ α_true) Finset.univ = α_true :=
    stlsRestrictedFit_mulVec_of_injective hA fun _ hj ↦ (hj (Finset.mem_univ _)).elim
  have hthresh : stlsThresholdSet lam α_true = Finset.univ.filter fun j ↦ α_true j ≠ 0 := by
    ext j; simp only [mem_stlsThresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hlt hzero ↦ by rw [hzero, abs_zero] at hlt; linarith, hα j⟩
  have h1 : stlsActiveSeq A (A *ᵥ α_true) lam 1 = Finset.univ.filter fun j ↦ α_true j ≠ 0 := by
    rw [stlsActiveSeq_succ, stlsActiveSeq_zero, hfit0, hthresh]
  have hfit1 : stlsRestrictedFit A (A *ᵥ α_true) (stlsActiveSeq A (A *ᵥ α_true) lam 1) =
      α_true := by
    refine stlsRestrictedFit_mulVec_of_injective hA fun j hj ↦ ?_
    rw [h1, Finset.mem_filter] at hj; push Not at hj; exact hj (Finset.mem_univ j)
  have hfix1 : stlsActiveSeq A (A *ᵥ α_true) lam 2 = stlsActiveSeq A (A *ᵥ α_true) lam 1 := by
    rw [stlsActiveSeq_succ, hfit1, hthresh, h1]
  rw [(stlsActiveSeq_eq_of_fixed hfix1 k hk).1, h1]

/-- Exact noiseless sparse recovery for STLS: if `A.mulVec` is injective, `0 < lam`, and every
nonzero entry of `α_true` has magnitude strictly above `lam`, then
`stls A (A *ᵥ α_true) lam = α_true`. -/
theorem stls_exact_recovery_of_injective {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : Function.Injective A.mulVec) {lam : ℝ} (hlam : 0 < lam) {α_true : Fin d → ℝ}
    (hα : ∀ j : Fin d, α_true j ≠ 0 → lam < |α_true j|) :
    stls A (A *ᵥ α_true) lam = α_true := by
  have h1 := stlsActiveSeq_mulVec_eq_support hA hlam hα (le_rfl : 1 ≤ 1)
  have h2 := stlsActiveSeq_mulVec_eq_support hA hlam hα (by omega : 1 ≤ 2)
  have hfix : stlsActiveSeq A (A *ᵥ α_true) lam 2 = stlsActiveSeq A (A *ᵥ α_true) lam 1 := by
    rw [h2, h1]
  rw [stls_eq_stlsCoeffSeq_of_fixed hlam hfix, stlsCoeffSeq_def]
  refine stlsRestrictedFit_mulVec_of_injective hA fun j hj ↦ ?_
  rw [h1, Finset.mem_filter] at hj; push Not at hj; exact hj (Finset.mem_univ j)

end STLS

/-! ### Trimmed SINDy Formulation -/

section TrimmedSindy

/-- Soft-inlier constraint set $0 \le v_\ell \le 1$ for all $\ell \in \{0,\ldots,m\}$ and
$\sum_{\ell=0}^m v_\ell = p$. -/
def trimmedSindyConstraint {m : ℕ} (p : ℝ) (v : Fin (m + 1) → ℝ) : Prop :=
  (∀ ℓ : Fin (m + 1), 0 ≤ v ℓ ∧ v ℓ ≤ 1) ∧ (∑ ℓ : Fin (m + 1), v ℓ) = p

lemma trimmedSindyConstraint_def {m : ℕ} (p : ℝ) (v : Fin (m + 1) → ℝ) :
    trimmedSindyConstraint p v =
      ((∀ ℓ : Fin (m + 1), 0 ≤ v ℓ ∧ v ℓ ≤ 1) ∧ (∑ ℓ : Fin (m + 1), v ℓ) = p) := rfl

@[simp, grind =]
lemma trimmedSindyConstraint_iff {m : ℕ} (p : ℝ) (v : Fin (m + 1) → ℝ) :
    trimmedSindyConstraint p v ↔
      (∀ ℓ : Fin (m + 1), 0 ≤ v ℓ ∧ v ℓ ≤ 1) ∧ (∑ ℓ : Fin (m + 1), v ℓ) = p := Iff.rfl

/-- Any feasible weight vector `v` satisfying `trimmedSindyConstraint p v` forces
`0 ≤ p ∧ p ≤ m + 1`. -/
lemma trimmedSindyConstraint_bounds {m : ℕ} {p : ℝ} {v : Fin (m + 1) → ℝ}
    (hv : trimmedSindyConstraint p v) :
    0 ≤ p ∧ p ≤ (m + 1 : ℝ) := by
  rcases hv with ⟨hbox, rfl⟩
  refine ⟨Finset.sum_nonneg fun ℓ _ ↦ (hbox ℓ).1, ?_⟩
  calc
    (∑ ℓ : Fin (m + 1), v ℓ) ≤ ∑ _ : Fin (m + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun ℓ _ ↦ (hbox ℓ).2
    _ = (m + 1 : ℝ) := by simp

/-- `trimmedSindyConstraint p` is feasible if and only if `0 ≤ p ≤ m + 1`. -/
theorem exists_trimmedSindyConstraint_iff {m : ℕ} (p : ℝ) :
    (∃ v : Fin (m + 1) → ℝ, trimmedSindyConstraint p v) ↔ 0 ≤ p ∧ p ≤ (m + 1 : ℝ) := by
  refine ⟨fun ⟨v, hv⟩ ↦ trimmedSindyConstraint_bounds hv, fun ⟨hp0, hpm⟩ ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  refine ⟨fun _ ↦ p / (m + 1 : ℝ), ⟨fun _ ↦ ⟨div_nonneg hp0 hm_pos.le,
    (div_le_one hm_pos).mpr hpm⟩, ?_⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact mul_div_cancel₀ p hm_pos.ne'

/-- Binary indicator vectors of any subset `Ω : Finset (Fin (m + 1))` satisfy
`trimmedSindyConstraint (Ω.card : ℝ)`. -/
theorem trimmedSindyConstraint_indicator {m : ℕ} (Ω : Finset (Fin (m + 1))) :
    trimmedSindyConstraint (Ω.card : ℝ) (fun ℓ ↦ if ℓ ∈ Ω then (1 : ℝ) else 0) := by
  refine ⟨fun ℓ ↦ ?_, by simp⟩
  dsimp only; split_ifs <;> constructor <;> norm_num

/-- The feasible weight set `{v | trimmedSindyConstraint p v}` is convex in `Fin (m + 1) → ℝ`. -/
theorem convex_trimmedSindyConstraint {m : ℕ} (p : ℝ) :
    Convex ℝ {v : Fin (m + 1) → ℝ | trimmedSindyConstraint p v} := by
  intro v₁ ⟨hb₁, hs₁⟩ v₂ ⟨hb₂, hs₂⟩ a b ha hb hab
  refine ⟨fun ℓ ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hb₁ ℓ).1) (mul_nonneg hb (hb₂ ℓ).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hb₁ ℓ).2, (hb₂ ℓ).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hs₁, hs₂]
    calc a * p + b * p = (a + b) * p := by ring
      _ = p := by rw [hab, one_mul]

/-- Composite objective of trimmed SINDy:
$\frac{1}{2} \sum_{\ell=0}^m v_\ell (\langle A_\ell, \alpha \rangle - b_\ell)^2
+ \gamma \mathcal{R}(\alpha)$. -/
noncomputable def trimmedSindyObjective {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (γ : ℝ) (R : (Fin d → ℝ) → ℝ)
    (α : Fin d → ℝ) (v : Fin (m + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ ℓ : Fin (m + 1), v ℓ * (A ℓ ⬝ᵥ α - b ℓ) ^ 2) + γ * R α

lemma trimmedSindyObjective_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (γ : ℝ) (R : (Fin d → ℝ) → ℝ)
    (α : Fin d → ℝ) (v : Fin (m + 1) → ℝ) :
    trimmedSindyObjective A b γ R α v =
      (1 / 2 : ℝ) * (∑ ℓ : Fin (m + 1), v ℓ * (A ℓ ⬝ᵥ α - b ℓ) ^ 2) + γ * R α := rfl

@[simp, grind =]
lemma trimmedSindyObjective_apply {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (γ : ℝ) (R : (Fin d → ℝ) → ℝ)
    (α : Fin d → ℝ) (v : Fin (m + 1) → ℝ) :
    trimmedSindyObjective A b γ R α v =
      (1 / 2 : ℝ) * (∑ ℓ : Fin (m + 1), v ℓ * (A ℓ ⬝ᵥ α - b ℓ) ^ 2) + γ * R α := rfl

/-- Nonnegativity of `trimmedSindyObjective` under nonnegative weights `v`, regularization weight
`0 ≤ γ`, and penalty value `0 ≤ R α`. -/
lemma trimmedSindyObjective_nonneg {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {R : (Fin d → ℝ) → ℝ} {α : Fin d → ℝ}
    (hR : 0 ≤ R α) {v : Fin (m + 1) → ℝ} (hv : ∀ ℓ, 0 ≤ v ℓ) :
    0 ≤ trimmedSindyObjective A b γ R α v := by
  rw [trimmedSindyObjective_def]
  exact add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hv ℓ) (sq_nonneg _))) (mul_nonneg hγ hR)

/-- With unit weights and zero regularization parameter, `trimmedSindyObjective` reduces to
`sindyLsObjective`. -/
lemma trimmedSindyObjective_ones_zero {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (R : (Fin d → ℝ) → ℝ) (α : Fin d → ℝ) :
    trimmedSindyObjective A b 0 R α (fun _ ↦ 1) = sindyLsObjective A b α := by simp

/-- On a binary subset indicator and with `γ = 0`, `trimmedSindyObjective` equals half the sum of
squared residuals over `Ω`. -/
theorem trimmedSindyObjective_indicator_zero {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (R : (Fin d → ℝ) → ℝ) (α : Fin d → ℝ)
    (Ω : Finset (Fin (m + 1))) :
    trimmedSindyObjective A b 0 R α (fun ℓ ↦ if ℓ ∈ Ω then 1 else 0) =
      (1 / 2 : ℝ) * ∑ ℓ ∈ Ω, (A ℓ ⬝ᵥ α - b ℓ) ^ 2 := by simp

/-- Counting $\ell_0$ sparsity penalty $\|\alpha\|_0 = |\{j : \alpha_j \neq 0\}|$. -/
noncomputable def l0Penalty {d : ℕ} (α : Fin d → ℝ) : ℝ :=
  ((Finset.univ.filter fun j ↦ α j ≠ 0).card : ℝ)

lemma l0Penalty_def {d : ℕ} (α : Fin d → ℝ) :
    l0Penalty α = ((Finset.univ.filter fun j ↦ α j ≠ 0).card : ℝ) := rfl

@[simp, grind =]
lemma l0Penalty_apply {d : ℕ} (α : Fin d → ℝ) :
    l0Penalty α = ((Finset.univ.filter fun j ↦ α j ≠ 0).card : ℝ) := rfl

lemma l0Penalty_nonneg {d : ℕ} (α : Fin d → ℝ) : 0 ≤ l0Penalty α := Nat.cast_nonneg _

lemma l0Penalty_le_dim {d : ℕ} (α : Fin d → ℝ) : l0Penalty α ≤ (d : ℝ) := by
  rw [l0Penalty_def]
  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin d)) _).trans_eq
    (Finset.card_fin d)

lemma l0Penalty_zero {d : ℕ} : l0Penalty (0 : Fin d → ℝ) = 0 := by simp

lemma l0Penalty_eq_zero_iff {d : ℕ} (α : Fin d → ℝ) : l0Penalty α = 0 ↔ α = 0 := by
  simp [Finset.filter_eq_empty_iff, funext_iff]

/-- Absolute-sum $\ell_1$ sparsity penalty $\|\alpha\|_1 = \sum_{j=1}^d |\alpha_j|$. -/
def l1Penalty {d : ℕ} (α : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, |α j|

lemma l1Penalty_def {d : ℕ} (α : Fin d → ℝ) :
    l1Penalty α = ∑ j : Fin d, |α j| := rfl

@[simp, grind =]
lemma l1Penalty_apply {d : ℕ} (α : Fin d → ℝ) :
    l1Penalty α = ∑ j : Fin d, |α j| := rfl

lemma l1Penalty_nonneg {d : ℕ} (α : Fin d → ℝ) : 0 ≤ l1Penalty α :=
  Finset.sum_nonneg fun j _ ↦ abs_nonneg (α j)

lemma l1Penalty_zero {d : ℕ} : l1Penalty (0 : Fin d → ℝ) = 0 := by simp

lemma l1Penalty_eq_zero_iff {d : ℕ} (α : Fin d → ℝ) : l1Penalty α = 0 ↔ α = 0 := by
  rw [l1Penalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (α j))]
  simp [funext_iff]

lemma l1Penalty_add_le {d : ℕ} (α β : Fin d → ℝ) :
    l1Penalty (α + β) ≤ l1Penalty α + l1Penalty β := by
  rw [l1Penalty_def, l1Penalty_def, l1Penalty_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (α j) (β j)

lemma l1Penalty_smul {d : ℕ} (c : ℝ) (α : Fin d → ℝ) :
    l1Penalty (c • α) = |c| * l1Penalty α := by
  simp [abs_mul, Finset.mul_sum]

/-- `l1Penalty` is convex on `Fin d → ℝ`. -/
theorem convexOn_l1Penalty {d : ℕ} : ConvexOn ℝ Set.univ (l1Penalty (d := d)) := by
  refine ⟨convex_univ, fun α _ β _ a b ha hb _ ↦ ?_⟩
  calc l1Penalty (a • α + b • β) ≤ l1Penalty (a • α) + l1Penalty (b • β) :=
        l1Penalty_add_le (a • α) (b • β)
    _ = a * l1Penalty α + b * l1Penalty β := by
        rw [l1Penalty_smul, l1Penalty_smul, abs_of_nonneg ha, abs_of_nonneg hb]

end TrimmedSindy

/-! ### Ensemble SINDy (`E-SINDy`) and Sample Median Bragging -/

section EnsembleSindy

/-- Empirical inclusion probability $p_j = \frac{1}{K} \sum_{r=1}^K \mathbf{1}(E_{r,j} \neq 0)$
across `K` ensemble realizations `E : Fin K → Fin d → ℝ` (totalized to `0` when `K = 0`). -/
noncomputable def inclusionProb {K d : ℕ} (E : Fin K → Fin d → ℝ) (j : Fin d) : ℝ :=
  ((Finset.univ.filter fun r : Fin K ↦ E r j ≠ 0).card : ℝ) / (K : ℝ)

lemma inclusionProb_def {K d : ℕ} (E : Fin K → Fin d → ℝ) (j : Fin d) :
    inclusionProb E j =
      ((Finset.univ.filter fun r : Fin K ↦ E r j ≠ 0).card : ℝ) / (K : ℝ) := rfl

@[simp, grind =]
lemma inclusionProb_apply {K d : ℕ} (E : Fin K → Fin d → ℝ) (j : Fin d) :
    inclusionProb E j =
      ((Finset.univ.filter fun r : Fin K ↦ E r j ≠ 0).card : ℝ) / (K : ℝ) := rfl

/-- `inclusionProb E j` is unconditionally nonnegative. -/
lemma inclusionProb_nonneg {K d : ℕ} (E : Fin K → Fin d → ℝ) (j : Fin d) :
    0 ≤ inclusionProb E j := by rw [inclusionProb_def]; positivity

/-- `inclusionProb E j` never exceeds `1` (including `K = 0` where `0 / 0 = 0 ≤ 1`). -/
lemma inclusionProb_le_one {K d : ℕ} (E : Fin K → Fin d → ℝ) (j : Fin d) :
    inclusionProb E j ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [inclusionProb_def, div_le_one (Nat.cast_pos.mpr hK)]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin K)) _).trans_eq
      (Finset.card_fin K)

lemma inclusionProb_bounds {K d : ℕ} (E : Fin K → Fin d → ℝ) (j : Fin d) :
    0 ≤ inclusionProb E j ∧ inclusionProb E j ≤ 1 :=
  ⟨inclusionProb_nonneg E j, inclusionProb_le_one E j⟩

/-- Ensemble active set $\mathcal{I} = \{j : p_j \ge \tau\}$ at inclusion threshold `τ`. -/
noncomputable def ensembleActiveSet {K d : ℕ} (E : Fin K → Fin d → ℝ) (τ : ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ τ ≤ inclusionProb E j

lemma ensembleActiveSet_def {K d : ℕ} (E : Fin K → Fin d → ℝ) (τ : ℝ) :
    ensembleActiveSet E τ = Finset.univ.filter fun j ↦ τ ≤ inclusionProb E j := rfl

@[simp, grind =]
lemma mem_ensembleActiveSet {K d : ℕ} (E : Fin K → Fin d → ℝ) (τ : ℝ) (j : Fin d) :
    j ∈ ensembleActiveSet E τ ↔ τ ≤ inclusionProb E j := by simp [ensembleActiveSet_def]

lemma ensembleActiveSet_antitone {K d : ℕ} (E : Fin K → Fin d → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    ensembleActiveSet E τ₂ ⊆ ensembleActiveSet E τ₁ :=
  fun j hj ↦ (mem_ensembleActiveSet E τ₁ j).mpr (hτ.trans ((mem_ensembleActiveSet E τ₂ j).mp hj))

/-- Order-statistic sample median of a nonempty tuple `u : Fin (K + 1) → ℝ`, averaging the two
middle sorted entries at indices `K / 2` and `(K + 1) / 2` (which coincide when `K + 1` is odd). -/
noncomputable def sampleMedian {K : ℕ} (u : Fin (K + 1) → ℝ) : ℝ :=
  (u (Tuple.sort u ⟨K / 2, by omega⟩) + u (Tuple.sort u ⟨(K + 1) / 2, by omega⟩)) / 2

lemma sampleMedian_def {K : ℕ} (u : Fin (K + 1) → ℝ) :
    sampleMedian u =
      (u (Tuple.sort u ⟨K / 2, by omega⟩) + u (Tuple.sort u ⟨(K + 1) / 2, by omega⟩)) / 2 := rfl

@[simp]
lemma sampleMedian_const {K : ℕ} (c : ℝ) :
    sampleMedian (fun _ : Fin (K + 1) ↦ c) = c := by rw [sampleMedian_def]; ring

/-- Permutation invariance of `sampleMedian`: reordering realizations via any
`σ : Equiv.Perm (Fin (K + 1))` leaves the median unchanged. -/
theorem sampleMedian_comp_perm {K : ℕ} (u : Fin (K + 1) → ℝ) (σ : Equiv.Perm (Fin (K + 1))) :
    sampleMedian (u ∘ σ) = sampleMedian u := by
  have hsort : (u ∘ σ) ∘ Tuple.sort (u ∘ σ) = u ∘ Tuple.sort u :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  have h1 : (u ∘ σ) (Tuple.sort (u ∘ σ) ⟨K / 2, by omega⟩) =
      u (Tuple.sort u ⟨K / 2, by omega⟩) := congrFun hsort ⟨K / 2, by omega⟩
  have h2 : (u ∘ σ) (Tuple.sort (u ∘ σ) ⟨(K + 1) / 2, by omega⟩) =
      u (Tuple.sort u ⟨(K + 1) / 2, by omega⟩) := congrFun hsort ⟨(K + 1) / 2, by omega⟩
  rw [sampleMedian_def, sampleMedian_def, h1, h2]

private lemma card_filter_comp_perm {n : ℕ} (p : ℝ → Prop) [DecidablePred p]
    (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun j ↦ p (u (σ j))).card = (Finset.univ.filter fun r ↦ p (u r)).card := by
  refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ σ.injective h) fun r hr ↦ ⟨σ.symm r, by simpa using hr, σ.apply_symm_apply r⟩

private lemma sorted_apply_mono {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ r, u r ≤ v r) (i : Fin n) :
    u (Tuple.sort u i) ≤ v (Tuple.sort v i) := by
  let a := v (Tuple.sort v i)
  change (u ∘ Tuple.sort u) i ≤ a
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort u)]
  have hi : i.val < (Finset.univ.filter fun j ↦ (v ∘ Tuple.sort v) j ≤ a).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort v)).mpr le_rfl
  calc i.val < (Finset.univ.filter fun j ↦ v (Tuple.sort v j) ≤ a).card := hi
    _ = (Finset.univ.filter fun r ↦ v r ≤ a).card := card_filter_comp_perm (· ≤ a) v (Tuple.sort v)
    _ ≤ (Finset.univ.filter fun r ↦ u r ≤ a).card := Finset.card_le_card fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact (huv r).trans hr
    _ = (Finset.univ.filter fun j ↦ (u ∘ Tuple.sort u) j ≤ a).card :=
        (card_filter_comp_perm (· ≤ a) u (Tuple.sort u)).symm

/-- Pointwise monotonicity of `sampleMedian`: if `u r ≤ v r` for all `r`, then
`sampleMedian u ≤ sampleMedian v`. -/
theorem sampleMedian_mono {K : ℕ} {u v : Fin (K + 1) → ℝ} (huv : ∀ r, u r ≤ v r) :
    sampleMedian u ≤ sampleMedian v := by
  rw [sampleMedian_def, sampleMedian_def]
  linarith [sorted_apply_mono huv ⟨K / 2, by omega⟩, sorted_apply_mono huv ⟨(K + 1) / 2, by omega⟩]

lemma le_sampleMedian_of_forall_le {K : ℕ} {u : Fin (K + 1) → ℝ} {m : ℝ} (hm : ∀ r, m ≤ u r) :
    m ≤ sampleMedian u := by simpa using sampleMedian_mono (u := fun _ ↦ m) hm

lemma sampleMedian_le_of_forall_le {K : ℕ} {u : Fin (K + 1) → ℝ} {M : ℝ} (hM : ∀ r, u r ≤ M) :
    sampleMedian u ≤ M := by simpa using sampleMedian_mono (v := fun _ ↦ M) hM

/-- `sampleMedian u` lies between the minimum and maximum sample values. -/
theorem sampleMedian_mem_Icc_inf_sup {K : ℕ} (u : Fin (K + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty u ≤ sampleMedian u ∧
      sampleMedian u ≤ Finset.univ.sup' Finset.univ_nonempty u :=
  ⟨le_sampleMedian_of_forall_le fun r ↦ Finset.inf'_le u (Finset.mem_univ r),
   sampleMedian_le_of_forall_le fun r ↦ Finset.le_sup' u (Finset.mem_univ r)⟩

/-- Positive-scale and shift equivariance of `sampleMedian`: for `0 ≤ a` and `b : ℝ`,
`sampleMedian (fun r ↦ a * u r + b) = a * sampleMedian u + b`. -/
theorem sampleMedian_affine_of_nonneg {K : ℕ} (u : Fin (K + 1) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) :
    sampleMedian (fun r ↦ a * u r + b) = a * sampleMedian u + b := by
  let w : Fin (K + 1) → ℝ := fun r ↦ a * u r + b
  have hmono : Monotone (w ∘ Tuple.sort u) := fun i j hij ↦
    add_le_add_left (mul_le_mul_of_nonneg_left (Tuple.monotone_sort u hij) ha) b
  have hsort : w ∘ Tuple.sort u = w ∘ Tuple.sort w :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  have h1 : w (Tuple.sort w ⟨K / 2, by omega⟩) = a * u (Tuple.sort u ⟨K / 2, by omega⟩) + b :=
    (congrFun hsort ⟨K / 2, by omega⟩).symm
  have h2 : w (Tuple.sort w ⟨(K + 1) / 2, by omega⟩) =
      a * u (Tuple.sort u ⟨(K + 1) / 2, by omega⟩) + b :=
    (congrFun hsort ⟨(K + 1) / 2, by omega⟩).symm
  change sampleMedian w = a * sampleMedian u + b
  rw [sampleMedian_def, sampleMedian_def, h1, h2]; ring

/-- Shift equivariance of `sampleMedian`. -/
theorem sampleMedian_add_const {K : ℕ} (u : Fin (K + 1) → ℝ) (c : ℝ) :
    sampleMedian (fun r ↦ u r + c) = sampleMedian u + c := by
  simpa using sampleMedian_affine_of_nonneg u zero_le_one c

/-- Positive-scale equivariance of `sampleMedian`. -/
theorem sampleMedian_mul_of_pos {K : ℕ} (u : Fin (K + 1) → ℝ) {a : ℝ} (ha : 0 < a) :
    sampleMedian (fun r ↦ a * u r) = a * sampleMedian u := by
  simpa using sampleMedian_affine_of_nonneg u ha.le 0

/-- Negation equivariance of `sampleMedian`. -/
theorem sampleMedian_neg {K : ℕ} (u : Fin (K + 1) → ℝ) :
    sampleMedian (fun r ↦ -u r) = -sampleMedian u := by
  let w : Fin (K + 1) → ℝ := fun r ↦ -u r
  let σ : Equiv.Perm (Fin (K + 1)) := Tuple.sort u * Fin.revPerm
  have hmono : Monotone (w ∘ σ) := fun i j hij ↦
    neg_le_neg (Tuple.monotone_sort u (Fin.rev_anti hij))
  have hsort : w ∘ σ = w ∘ Tuple.sort w := Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  have hrev1 : Fin.rev (⟨K / 2, by omega⟩ : Fin (K + 1)) = ⟨(K + 1) / 2, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  have hrev2 : Fin.rev (⟨(K + 1) / 2, by omega⟩ : Fin (K + 1)) = ⟨K / 2, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  have h1 : w (Tuple.sort w ⟨K / 2, by omega⟩) =
      -u (Tuple.sort u ⟨(K + 1) / 2, by omega⟩) := by
    have h := (congrFun hsort ⟨K / 2, by omega⟩).symm
    simpa only [Function.comp_apply, σ, Equiv.Perm.mul_apply, Fin.revPerm_apply, hrev1, w] using h
  have h2 : w (Tuple.sort w ⟨(K + 1) / 2, by omega⟩) =
      -u (Tuple.sort u ⟨K / 2, by omega⟩) := by
    have h := (congrFun hsort ⟨(K + 1) / 2, by omega⟩).symm
    simpa only [Function.comp_apply, σ, Equiv.Perm.mul_apply, Fin.revPerm_apply, hrev2, w] using h
  change sampleMedian w = -sampleMedian u
  rw [sampleMedian_def, sampleMedian_def, h1, h2]; ring

/-- Full affine equivariance of `sampleMedian` for arbitrary `a b : ℝ`. -/
theorem sampleMedian_affine {K : ℕ} (u : Fin (K + 1) → ℝ) (a b : ℝ) :
    sampleMedian (fun r ↦ a * u r + b) = a * sampleMedian u + b := by
  rcases le_or_gt 0 a with ha | ha
  · exact sampleMedian_affine_of_nonneg u ha b
  · have hneg : (fun r ↦ a * u r + b) = fun r ↦ (-a) * (-u r) + b := by ext r; ring
    rw [hneg, sampleMedian_affine_of_nonneg (fun r ↦ -u r) (by linarith) b, sampleMedian_neg]
    ring

private lemma sorted_eq_of_majority {K : ℕ} {u : Fin (K + 1) → ℝ} {c : ℝ}
    (hmaj : 2 * (Finset.univ.filter fun r ↦ u r = c).card > K + 1)
    {idx : Fin (K + 1)} (hlo : K / 2 ≤ idx.val) (hhi : idx.val ≤ (K + 1) / 2) :
    u (Tuple.sort u idx) = c := by
  set M := (Finset.univ.filter fun r ↦ u r = c).card
  have hle : (u ∘ Tuple.sort u) idx ≤ c := by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort u)]
    have hcard : M ≤ (Finset.univ.filter fun j ↦ (u ∘ Tuple.sort u) j ≤ c).card := by
      rw [Function.comp_def, card_filter_comp_perm (· ≤ c) u (Tuple.sort u)]
      exact Finset.card_le_card fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.le
    omega
  have hge : c ≤ (u ∘ Tuple.sort u) idx := by
    by_contra hlt; push Not at hlt
    rw [← Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort u),
      Function.comp_def, card_filter_comp_perm (· < c) u (Tuple.sort u)] at hlt
    have hdisj : Disjoint (Finset.univ.filter fun r ↦ u r < c)
        (Finset.univ.filter fun r ↦ u r = c) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hsum : (Finset.univ.filter fun r ↦ u r < c).card + M ≤ K + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (K + 1))
    omega
  exact le_antisymm hle hge

/-- **Majority consensus robustness of the sample median**: if strictly more than half of the
`K + 1` entries equal `c`, then `sampleMedian u = c` regardless of arbitrary corruption on the
remaining minority of entries. -/
theorem sampleMedian_eq_of_majority {K : ℕ} {u : Fin (K + 1) → ℝ} {c : ℝ}
    (hmaj : 2 * (Finset.univ.filter fun r ↦ u r = c).card > K + 1) :
    sampleMedian u = c := by
  have h1 := sorted_eq_of_majority hmaj (idx := ⟨K / 2, by omega⟩) le_rfl (by dsimp; omega)
  have h2 := sorted_eq_of_majority hmaj (idx := ⟨(K + 1) / 2, by omega⟩) (by dsimp; omega) le_rfl
  rw [sampleMedian_def, h1, h2]; ring

/-- Ensemble SINDy (`E-SINDy`) bragging estimator: coordinates in `ensembleActiveSet E τ` are
estimated by `sampleMedian` across the `K + 1` realizations, and inactive coordinates are set to
`0`. -/
noncomputable def ensembleBragging {K d : ℕ} (E : Fin (K + 1) → Fin d → ℝ) (τ : ℝ)
    (j : Fin d) : ℝ :=
  if j ∈ ensembleActiveSet E τ then sampleMedian (fun r ↦ E r j) else 0

lemma ensembleBragging_def {K d : ℕ} (E : Fin (K + 1) → Fin d → ℝ) (τ : ℝ) :
    ensembleBragging E τ =
      fun j ↦ if j ∈ ensembleActiveSet E τ then sampleMedian (fun r ↦ E r j) else 0 := rfl

@[simp, grind =]
lemma ensembleBragging_apply {K d : ℕ} (E : Fin (K + 1) → Fin d → ℝ) (τ : ℝ) (j : Fin d) :
    ensembleBragging E τ j =
      if j ∈ ensembleActiveSet E τ then sampleMedian (fun r ↦ E r j) else 0 := rfl

lemma ensembleBragging_of_mem {K d : ℕ} (E : Fin (K + 1) → Fin d → ℝ) (τ : ℝ) {j : Fin d}
    (hj : j ∈ ensembleActiveSet E τ) :
    ensembleBragging E τ j = sampleMedian (fun r ↦ E r j) := by
  simp [ensembleBragging_apply, hj]

lemma ensembleBragging_of_notMem {K d : ℕ} (E : Fin (K + 1) → Fin d → ℝ) (τ : ℝ) {j : Fin d}
    (hj : j ∉ ensembleActiveSet E τ) :
    ensembleBragging E τ j = 0 := by
  simp [ensembleBragging_apply, hj]

/-- At inclusion threshold `τ = 1 / 2`, if each coordinate `j` matches `α_true j` on a strict
majority of realizations, `ensembleActiveSet E (1 / 2)` equals the exact support of `α_true`. -/
theorem ensembleActiveSet_half_eq_support_of_majority {K d : ℕ}
    {E : Fin (K + 1) → Fin d → ℝ} {α_true : Fin d → ℝ}
    (hmaj : ∀ j : Fin d, 2 * (Finset.univ.filter fun r ↦ E r j = α_true j).card > K + 1) :
    ensembleActiveSet E (1 / 2 : ℝ) = Finset.univ.filter fun j ↦ α_true j ≠ 0 := by
  have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  ext j
  simp only [mem_ensembleActiveSet, inclusionProb_apply, Finset.mem_filter, Finset.mem_univ,
    true_and]
  set M := (Finset.univ.filter fun r ↦ E r j = α_true j).card
  have hM_real : ((K + 1 : ℕ) : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hmaj j
  by_cases hzero : α_true j = 0
  · refine ⟨fun hge ↦ ?_, fun hne ↦ (hne hzero).elim⟩
    have hdisj : Disjoint (Finset.univ.filter fun r ↦ E r j ≠ 0)
        (Finset.univ.filter fun r ↦ E r j = α_true j) :=
      Finset.disjoint_filter.mpr fun _ _ hne heq ↦ hne (heq.trans hzero)
    have hsum : (Finset.univ.filter fun r ↦ E r j ≠ 0).card + M ≤ K + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (K + 1))
    have hsum_real :
        ((Finset.univ.filter fun r ↦ E r j ≠ 0).card : ℝ) + (M : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [le_div_iff₀ hKpos] at hge; linarith
  · refine ⟨fun _ ↦ hzero, fun _ ↦ ?_⟩
    have hsub : M ≤ (Finset.univ.filter fun r ↦ E r j ≠ 0).card :=
      Finset.card_le_card fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr ▸ hzero
    have hsub_real : (M : ℝ) ≤ ((Finset.univ.filter fun r ↦ E r j ≠ 0).card : ℝ) := by
      exact_mod_cast hsub
    rw [le_div_iff₀ hKpos]; linarith

/-- **Majority-consensus coordinate recovery for E-SINDy bragging**: for any threshold `τ ≤ 1 / 2`,
if strictly more than half of the `K + 1` ensemble realizations recover `α_true j` at coordinate
`j`, then `ensembleBragging E τ j = α_true j` (both for active and zero true coordinates). -/
theorem ensembleBragging_apply_eq_of_majority {K d : ℕ} {E : Fin (K + 1) → Fin d → ℝ} {τ : ℝ}
    (hτ : τ ≤ 1 / 2) {α_true : Fin d → ℝ} {j : Fin d}
    (hmaj : 2 * (Finset.univ.filter fun r ↦ E r j = α_true j).card > K + 1) :
    ensembleBragging E τ j = α_true j := by
  have hmed : sampleMedian (fun r ↦ E r j) = α_true j := sampleMedian_eq_of_majority hmaj
  by_cases hzero : α_true j = 0
  · rw [ensembleBragging_apply, hmed, hzero]; split_ifs <;> rfl
  · have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    set M := (Finset.univ.filter fun r ↦ E r j = α_true j).card
    have hM_real : ((K + 1 : ℕ) : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hmaj
    have hsub : M ≤ (Finset.univ.filter fun r ↦ E r j ≠ 0).card :=
      Finset.card_le_card fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr ▸ hzero
    have hsub_real : (M : ℝ) ≤ ((Finset.univ.filter fun r ↦ E r j ≠ 0).card : ℝ) := by
      exact_mod_cast hsub
    have hmem : j ∈ ensembleActiveSet E τ := by
      rw [mem_ensembleActiveSet, inclusionProb_apply, le_div_iff₀ hKpos]; nlinarith
    rw [ensembleBragging_of_mem E τ hmem, hmed]

/-- **Majority-consensus vector recovery for E-SINDy bragging**: for `τ ≤ 1 / 2`, if each
coordinate `j` equals `α_true j` on a strict majority of ensemble realizations, then
`ensembleBragging E τ = α_true`. -/
theorem ensembleBragging_eq_of_majority {K d : ℕ} {E : Fin (K + 1) → Fin d → ℝ} {τ : ℝ}
    (hτ : τ ≤ 1 / 2) {α_true : Fin d → ℝ}
    (hmaj : ∀ j : Fin d, 2 * (Finset.univ.filter fun r ↦ E r j = α_true j).card > K + 1) :
    ensembleBragging E τ = α_true :=
  funext fun j ↦ ensembleBragging_apply_eq_of_majority hτ (hmaj j)

/-- If strictly more than half of the `K + 1` ensemble realizations equal `α_true` as full vectors,
then `ensembleBragging E τ = α_true` for every `τ ≤ 1 / 2`. -/
theorem ensembleBragging_eq_of_realization_majority {K d : ℕ} {E : Fin (K + 1) → Fin d → ℝ}
    {τ : ℝ} (hτ : τ ≤ 1 / 2) {α_true : Fin d → ℝ}
    (hmaj : 2 * (Finset.univ.filter fun r ↦ E r = α_true).card > K + 1) :
    ensembleBragging E τ = α_true :=
  ensembleBragging_eq_of_majority hτ fun j ↦ lt_of_lt_of_le hmaj <| Nat.mul_le_mul_left 2 <|
    Finset.card_le_card fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact congrFun hr j

end EnsembleSindy

/-! ### Concrete End-to-End SINDy Benchmark Witness -/

section BenchmarkWitness

/-- Concrete end-to-end witness on `Fin 3` uniform samples (`Δt = 1`) with quadratic library
$\theta = [1, x_0, x_0^2]$ and scalar ODE trajectory $x(t) = [2 t]$: `IsSindySolution` holds for
$\alpha = [2, 0, 0]$, `centralFiniteDiff` recovers the exact derivative `![2, 2, 2]`, the
Vandermonde `libraryMatrix` has full column rank, and `stls` with threshold `1 / 2` exactly
recovers `![2, 0, 0]`. -/
theorem sindy_vandermonde_stls_recovery_witness :
    let θ : Fin 3 → (Fin 1 → ℝ) → ℝ := ![fun _ ↦ 1, fun z ↦ z 0, fun z ↦ (z 0) ^ 2]
    let α_mat : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ ↦ ![2, 0, 0]
    let x : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 * t
    let x_grid : Fin 3 → Fin 1 → ℝ := fun ℓ ↦ x (ℓ.val : ℝ)
    let A : Matrix (Fin 3) (Fin 3) ℝ := libraryMatrix θ x_grid
    let b : Fin 3 → ℝ := centralFiniteDiff 1 x_grid 0
    IsSindySolution θ α_mat x ∧
      Function.Injective A.mulVec ∧
      b = A *ᵥ α_mat 0 ∧
      stls A b (1 / 2) = α_mat 0 := by
  intro θ α_mat x x_grid A b
  have hsol : IsSindySolution θ α_mat x := fun t i ↦ by
    rw [Subsingleton.elim i 0]
    have hrhs : sindyRhs θ α_mat (x t) 0 = 2 := by
      simp [sindyRhs_apply, Fin.sum_univ_three, θ, α_mat]
    rw [hrhs]
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hdet : A.det = 16 := by
    rw [Matrix.det_fin_three]; norm_num [A, libraryMatrix_apply, x_grid, x, θ]
  have hinj : Function.Injective A.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
    norm_num
  have hb_const : ∀ ℓ : Fin 3, b ℓ = 2 := fun ℓ ↦
    centralFiniteDiff_affine (m := 2) one_ne_zero (by omega) 0 2 0
      (x := x_grid) (i := 0) (fun k ↦ by simp [x_grid, x]) ℓ
  have hb_eq : b = A *ᵥ α_mat 0 := by
    ext ℓ; rw [hb_const ℓ, libraryMatrix_mulVec_apply]
    simp [sindyRhs_apply, Fin.sum_univ_three, θ, α_mat]
  have hgap : ∀ j : Fin 3, α_mat 0 j ≠ 0 → (1 / 2 : ℝ) < |α_mat 0 j| := fun j hj ↦ by
    fin_cases j
    · norm_num [α_mat]
    · exact (hj (by simp [α_mat])).elim
    · exact (hj (by simp [α_mat])).elim
  exact ⟨hsol, hinj, hb_eq, hb_eq ▸ stls_exact_recovery_of_injective hinj (by norm_num) hgap⟩

end BenchmarkWitness

end Papers.arxiv_2606_28584
