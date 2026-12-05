module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Valorani, "The Algebra of Units: From
   Buckingham's Pi-grec Theorem to Latent-Variable Learning", arXiv:2606.16737 (v1),
   https://arxiv.org/abs/2606.16737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Analysis.Matrix.CompactSVD
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Dimensional Analysis, the Logarithmic Bridge, and POD Gauge Invariance

This module formalizes the linear-algebraic foundation of dimensional analysis in log-space:
the null-space formulation of the Buckingham $\Pi$ theorem, the logarithmic linearisation of
monomials, the orthogonal information decomposition between physical ($\Pi$-group) and gauge
subspaces, the affine-subspace characterization of log-data matrices, and the dimensional
invariance of Proper Orthogonal Decomposition (POD) snapshots and modal coefficients.

## Main declarations

- `intToRealMatrix`: coercion of an integer dimensional exponent matrix to a real matrix.
- `IsPosVec`, `monomial`, `gaugeScale`: positive physical states, dimensional monomials, and
  the base-unit scaling action.
- `logVec`, `expVec`, `logDataMatrix`: the logarithmic bijection between positive physical states
  and Euclidean log-space.
- `piSubspace`, `gaugeSubspace`: the $\Pi$-group subspace $\ker(\alpha^T)$ and gauge subspace
  $\mathrm{col}(\alpha)$ in `EuclideanSpace ℝ (Fin k)`.
- `monomial_gaugeScale_eq_iff`: a monomial is dimensionless iff its exponent lies in `piSubspace`.
- `finrank_piSubspace_of_fullRank`: Buckingham count $\dim \ker(\alpha^T) = k - n$.
- `basis_piSubspace_mul_gl`: basis non-uniqueness under $GL_{k-n}(\mathbb{R})$.
- `gaugeSubspace_eq_orthogonal_piSubspace`, `isCompl_piSubspace_gaugeSubspace`: orthogonal
  decomposition $\mathbb{R}^k = \ker(\alpha^T) \oplus^\perp \mathrm{col}(\alpha)$.
- `rows_mem_affineSubspace_piSubspace_iff`, `homog_solutionSet_gauge_invariant`: repaired affine
  characterization and unconditional gauge-invariance / projection structure in log-space.
- `gaugeInvariant_iff_factors_through_piProjection`, `pod_snapshotMatrix_gauge_invariant`,
  `pod_modalCoeffs_gauge_invariant`: dimensional consistency of POD modes and modal surrogates.

## Source correspondence

Formalizes Sections 2 (`sec:buckingham`), 3 (`sec:log`), and 6 (`sec:paramsol`) of
`arXiv:2606.16737v1` (`paper_archiv.tex`), including Eq.
(`eq:nullspace`), Eq. (`eq:logpi`), and the repaired form of `thm:manifold`.

## Formalization notes

The compiled statement of `thm:manifold` asserts that rows of $Y = \log X$ lie in a
$(k - n)$-dimensional affine subspace with direction $\ker(\alpha^T)$ solely from a physically
homogeneous relation $F(\Pi_1, \ldots, \Pi_{k-n}) = 0$; this requires constant gauge projection
$\alpha^T y_i = c$ across experiments (see `Errata.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_16737

open scoped RealInnerProductSpace Matrix

section DimensionalSetup

variable {k n m : ℕ}

/-- Coerce an integer dimensional exponent matrix `α : Matrix (Fin k) (Fin n) ℤ` to a real
matrix entry-wise. -/
def intToRealMatrix (α : Matrix (Fin k) (Fin n) ℤ) : Matrix (Fin k) (Fin n) ℝ :=
  α.map (Int.cast : ℤ → ℝ)

theorem intToRealMatrix_def (α : Matrix (Fin k) (Fin n) ℤ) :
    intToRealMatrix α = α.map (Int.cast : ℤ → ℝ) := by rfl

@[simp]
theorem intToRealMatrix_apply (α : Matrix (Fin k) (Fin n) ℤ) (i : Fin k) (j : Fin n) :
    intToRealMatrix α i j = (α i j : ℝ) := by rfl

/-- Predicate stating that every entry of a physical variable vector is strictly positive. -/
def IsPosVec (q : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, 0 < q j

theorem isPosVec_def (q : Fin k → ℝ) : IsPosVec q ↔ ∀ j : Fin k, 0 < q j := by rfl

@[simp]
theorem isPosVec_iff (q : Fin k → ℝ) : IsPosVec q ↔ ∀ j : Fin k, 0 < q j := by rfl

/-- Evaluate the dimensional monomial $\prod_{j=1}^k q_j^{x_j}$ for real exponents `x` and
physical variable values `q`. -/
noncomputable def monomial (x q : Fin k → ℝ) : ℝ :=
  ∏ j : Fin k, (q j) ^ (x j)

theorem monomial_def (x q : Fin k → ℝ) :
    monomial x q = ∏ j : Fin k, (q j) ^ (x j) := by rfl

/-- Rescale physical variables `q` under base-unit scale factors `lam` according to the
dimensional exponent matrix `α`: `(gaugeScale α lam q) j = q j * ∏ i, (lam i) ^ (α j i)`. -/
noncomputable def gaugeScale (α : Matrix (Fin k) (Fin n) ℝ) (lam : Fin n → ℝ)
    (q : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ q j * ∏ i : Fin n, (lam i) ^ (α j i)

theorem gaugeScale_def (α : Matrix (Fin k) (Fin n) ℝ) (lam : Fin n → ℝ) (q : Fin k → ℝ) :
    gaugeScale α lam q = fun j ↦ q j * ∏ i : Fin n, (lam i) ^ (α j i) := by rfl

@[simp]
theorem gaugeScale_apply (α : Matrix (Fin k) (Fin n) ℝ) (lam : Fin n → ℝ)
    (q : Fin k → ℝ) (j : Fin k) :
    gaugeScale α lam q j = q j * ∏ i : Fin n, (lam i) ^ (α j i) := by rfl

/-- Entry-wise logarithm mapping a vector of positive quantities into Euclidean log-space. -/
noncomputable def logVec (q : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ Real.log (q j))

theorem logVec_def (q : Fin k → ℝ) :
    logVec q = WithLp.toLp 2 (fun j ↦ Real.log (q j)) := by rfl

@[simp]
theorem logVec_apply (q : Fin k → ℝ) (j : Fin k) :
    logVec q j = Real.log (q j) := by rfl

/-- Entry-wise exponential mapping a Euclidean log-space vector back to positive quantities. -/
noncomputable def expVec (y : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ :=
  fun j ↦ Real.exp (y j)

theorem expVec_def (y : EuclideanSpace ℝ (Fin k)) :
    expVec y = fun j ↦ Real.exp (y j) := by rfl

@[simp]
theorem expVec_apply (y : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    expVec y j = Real.exp (y j) := by rfl

/-- Entry-wise logarithm of an `m × k` experimental data matrix. -/
noncomputable def logDataMatrix (X : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Real.log (X i j)

theorem logDataMatrix_def (X : Matrix (Fin m) (Fin k) ℝ) :
    logDataMatrix X = Matrix.of fun i j ↦ Real.log (X i j) := by rfl

@[simp]
theorem logDataMatrix_apply (X : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    logDataMatrix X i j = Real.log (X i j) := by rfl

/-- The $\Pi$-group subspace $\ker(\alpha^T) \subseteq \mathbb{R}^k$ in Euclidean log-space. -/
noncomputable def piSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
  LinearMap.ker αᵀ.toEuclideanLin

theorem piSubspace_def (α : Matrix (Fin k) (Fin n) ℝ) :
    piSubspace α = LinearMap.ker αᵀ.toEuclideanLin := by rfl

@[simp]
theorem mem_piSubspace_iff (α : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    x ∈ piSubspace α ↔ αᵀ.toEuclideanLin x = 0 := by rfl

/-- The gauge subspace $\mathrm{col}(\alpha) \subseteq \mathbb{R}^k$ in Euclidean log-space. -/
noncomputable def gaugeSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
  LinearMap.range α.toEuclideanLin

theorem gaugeSubspace_def (α : Matrix (Fin k) (Fin n) ℝ) :
    gaugeSubspace α = LinearMap.range α.toEuclideanLin := by rfl

@[simp]
theorem mem_gaugeSubspace_iff (α : Matrix (Fin k) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    y ∈ gaugeSubspace α ↔ ∃ g : EuclideanSpace ℝ (Fin n), α.toEuclideanLin g = y := by rfl

/-- Positive vectors remain positive under positive base-unit rescaling. -/
theorem isPosVec_gaugeScale (α : Matrix (Fin k) (Fin n) ℝ) {lam : Fin n → ℝ} {q : Fin k → ℝ}
    (hlam : IsPosVec lam) (hq : IsPosVec q) : IsPosVec (gaugeScale α lam q) := by
  intro j
  rw [gaugeScale_apply]
  exact mul_pos (hq j) (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hlam i) _)

/-- Every exponential vector has strictly positive entries. -/
theorem isPosVec_expVec (y : EuclideanSpace ℝ (Fin k)) : IsPosVec (expVec y) :=
  fun j ↦ Real.exp_pos (y j)

@[simp]
theorem logVec_expVec (y : EuclideanSpace ℝ (Fin k)) : logVec (expVec y) = y := by
  ext j
  simp [Real.log_exp]

/-- Taking the exponential of the entry-wise logarithm recovers any positive vector. -/
theorem expVec_logVec {q : Fin k → ℝ} (hq : IsPosVec q) : expVec (logVec q) = q := by
  ext j
  simp [Real.exp_log (hq j)]

/-- Monomials evaluated on positive vectors are strictly positive. -/
theorem monomial_pos (x : Fin k → ℝ) {q : Fin k → ℝ} (hq : IsPosVec q) :
    0 < monomial x q :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hq j) _

/-- Logarithmic linearisation of a monomial: $\log \Pi = \langle x, \log q \rangle$. -/
theorem log_monomial_eq_inner (x : EuclideanSpace ℝ (Fin k)) {q : Fin k → ℝ} (hq : IsPosVec q) :
    Real.log (monomial x.ofLp q) = ⟪x, logVec q⟫ := by
  rw [monomial_def, Real.log_prod (fun j _ ↦ (Real.rpow_pos_of_pos (hq j) _).ne')]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, logVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_rpow (hq j), mul_comm]

/-- Exponential recovery of a monomial from its inner product in log-space. -/
theorem exp_inner_logVec_eq_monomial (x : EuclideanSpace ℝ (Fin k)) {q : Fin k → ℝ}
    (hq : IsPosVec q) :
    Real.exp ⟪x, logVec q⟫ = monomial x.ofLp q := by
  rw [← log_monomial_eq_inner x hq, Real.exp_log (monomial_pos x.ofLp hq)]

/-- Coordinate evaluation of `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_apply_coord (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin m) :
    A.toEuclideanLin x i = ∑ j : Fin k, A i j * x j := by
  change (A *ᵥ x.ofLp) i = ∑ j : Fin k, A i j * x j
  rfl

/-- In log-space, base-unit rescaling acts by translation in `gaugeSubspace α`:
$\log(g_\lambda \cdot q) = \log q + \alpha \log \lambda$. -/
theorem logVec_gaugeScale (α : Matrix (Fin k) (Fin n) ℝ) {lam : Fin n → ℝ} {q : Fin k → ℝ}
    (hlam : IsPosVec lam) (hq : IsPosVec q) :
    logVec (gaugeScale α lam q) = logVec q + α.toEuclideanLin (logVec lam) := by
  ext j
  simp only [logVec_apply, gaugeScale_apply, PiLp.add_apply, toEuclideanLin_apply_coord]
  have hprod_pos : 0 < ∏ i : Fin n, lam i ^ α j i :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hlam i) _
  rw [Real.log_mul (hq j).ne' hprod_pos.ne',
    Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (hlam i) _).ne')]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_rpow (hlam i), mul_comm]

end DimensionalSetup

section OrthogonalityAndBuckingham

variable {k n : ℕ}

/-- Adjoint identity between $\alpha$ and $\alpha^T$ on Euclidean spaces. -/
theorem inner_toEuclideanLin_eq_inner_transpose (α : Matrix (Fin k) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪α.toEuclideanLin g, x⟫ = ⟪g, αᵀ.toEuclideanLin x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    Matrix.transpose_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A vector lies in `piSubspace α` iff it is orthogonal to every vector in `gaugeSubspace α`. -/
theorem piSubspace_eq_orthogonal_gaugeSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    piSubspace α = (gaugeSubspace α)ᗮ := by
  ext x
  simp only [mem_piSubspace_iff, Submodule.mem_orthogonal, mem_gaugeSubspace_iff]
  constructor
  · intro hx y ⟨g, hg⟩
    rw [← hg, inner_toEuclideanLin_eq_inner_transpose, hx, inner_zero_right]
  · intro hx
    have h0 : ⟪αᵀ.toEuclideanLin x, αᵀ.toEuclideanLin x⟫ = 0 := by
      rw [← inner_toEuclideanLin_eq_inner_transpose]
      exact hx _ ⟨αᵀ.toEuclideanLin x, rfl⟩
    exact inner_self_eq_zero.mp h0

/-- The gauge subspace $\mathrm{col}(\alpha)$ is the orthogonal complement of $\ker(\alpha^T)$. -/
theorem gaugeSubspace_eq_orthogonal_piSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    gaugeSubspace α = (piSubspace α)ᗮ := by
  rw [piSubspace_eq_orthogonal_gaugeSubspace, Submodule.orthogonal_orthogonal]

/-- Information decomposition: `piSubspace α` and `gaugeSubspace α` are complementary
subspaces of $\mathbb{R}^k$. -/
theorem isCompl_piSubspace_gaugeSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    IsCompl (piSubspace α) (gaugeSubspace α) := by
  rw [gaugeSubspace_eq_orthogonal_piSubspace]
  exact (piSubspace α).isCompl_orthogonal

/-- Dimension of the gauge subspace equals the rank of $\alpha$. -/
theorem finrank_gaugeSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    Module.finrank ℝ (gaugeSubspace α) = α.rank := by
  rw [gaugeSubspace_def, ← Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- Dimension decomposition: $\dim \ker(\alpha^T) + \dim \mathrm{col}(\alpha) = k$. -/
theorem finrank_piSubspace_add_finrank_gaugeSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    Module.finrank ℝ (piSubspace α) + Module.finrank ℝ (gaugeSubspace α) = k := by
  have h := Submodule.finrank_add_eq_of_isCompl (isCompl_piSubspace_gaugeSubspace α)
  simpa [finrank_euclideanSpace_fin] using h

/-- Rank-nullity count for the $\Pi$-group subspace:
$\dim \ker(\alpha^T) = k - \mathrm{rank}(\alpha)$. -/
theorem finrank_piSubspace (α : Matrix (Fin k) (Fin n) ℝ) :
    Module.finrank ℝ (piSubspace α) = k - α.rank := by
  have h := finrank_piSubspace_add_finrank_gaugeSubspace α
  rw [finrank_gaugeSubspace] at h
  omega

/-- Buckingham count: when $\mathrm{rank}(\alpha) = n$, the $\Pi$-group subspace has dimension
$k - n$ and the gauge subspace has dimension $n$. -/
theorem finrank_piSubspace_of_fullRank {α : Matrix (Fin k) (Fin n) ℝ} (hrank : α.rank = n) :
    Module.finrank ℝ (piSubspace α) = k - n := by
  rw [finrank_piSubspace, hrank]

/-- Dimension of the gauge subspace when $\mathrm{rank}(\alpha) = n$. -/
theorem finrank_gaugeSubspace_of_fullRank {α : Matrix (Fin k) (Fin n) ℝ} (hrank : α.rank = n) :
    Module.finrank ℝ (gaugeSubspace α) = n := by
  rw [finrank_gaugeSubspace, hrank]

/-- Buckingham null-space criterion: for any positive reference state `q`, a monomial
$\Pi(x, q) = \prod_j q_j^{x_j}$ is invariant under all base-unit rescalings iff
$x \in \ker(\alpha^T)$. -/
theorem monomial_gaugeScale_eq_iff (α : Matrix (Fin k) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) {q : Fin k → ℝ} (hq : IsPosVec q) :
    (∀ lam : Fin n → ℝ, IsPosVec lam → monomial x.ofLp (gaugeScale α lam q) = monomial x.ofLp q) ↔
      x ∈ piSubspace α := by
  constructor
  · intro hinv
    rw [piSubspace_eq_orthogonal_gaugeSubspace, Submodule.mem_orthogonal]
    intro y hy
    rcases (mem_gaugeSubspace_iff α y).mp hy with ⟨g, rfl⟩
    have hlam : IsPosVec (expVec g) := isPosVec_expVec g
    have heq := hinv (expVec g) hlam
    have hlog := congrArg Real.log heq
    rw [log_monomial_eq_inner x (isPosVec_gaugeScale α hlam hq),
      log_monomial_eq_inner x hq, logVec_gaugeScale α hlam hq, logVec_expVec,
      inner_add_right] at hlog
    have hzero : ⟪x, α.toEuclideanLin g⟫ = 0 := by linarith
    rwa [real_inner_comm]
  · intro hx lam hlam
    have hpos1 := monomial_pos x.ofLp (isPosVec_gaugeScale α hlam hq)
    have hpos2 := monomial_pos x.ofLp hq
    apply Real.log_injOn_pos hpos1 hpos2
    rw [log_monomial_eq_inner x (isPosVec_gaugeScale α hlam hq), log_monomial_eq_inner x hq,
      logVec_gaugeScale α hlam hq, inner_add_right]
    have horth : ⟪x, α.toEuclideanLin (logVec lam)⟫ = 0 := by
      rw [real_inner_comm, inner_toEuclideanLin_eq_inner_transpose,
        (mem_piSubspace_iff α x).mp hx, inner_zero_right]
    linarith

/-- Non-uniqueness of the $\Pi$-group basis: right-multiplying a column basis `A` of
`piSubspace α` by any invertible matrix `C ∈ GL (Fin r) ℝ` yields another matrix with the
same column space `piSubspace α` and linearly independent columns. -/
theorem basis_piSubspace_mul_gl {r : ℕ} (α : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (C : Matrix.GeneralLinearGroup (Fin r) ℝ)
    (hspan : LinearMap.range A.toEuclideanLin = piSubspace α)
    (hinj : Function.Injective A.toEuclideanLin) :
    LinearMap.range (A * (C : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin = piSubspace α ∧
      Function.Injective (A * (C : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin := by
  have hmul : (A * (C : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin =
      A.toEuclideanLin.comp (C : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin := by
    ext x i
    change ((A * (C : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x.ofLp) i =
      (A *ᵥ ((C : Matrix (Fin r) (Fin r) ℝ) *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  have hmul_comp : ∀ (M N : Matrix (Fin r) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)),
      M.toEuclideanLin (N.toEuclideanLin x) = (M * N).toEuclideanLin x := by
    intro M N x
    ext i
    change (M *ᵥ (N *ᵥ x.ofLp)) i = ((M * N) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec]
  have hone : ∀ x : EuclideanSpace ℝ (Fin r),
      (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin x = x := by
    intro x
    ext i
    change ((1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ x.ofLp) i = x.ofLp i
    rw [Matrix.one_mulVec]
  have hC_bijective : Function.Bijective (C : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hinv := congrArg (↑C⁻¹ : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin hxy
      rw [hmul_comp, hmul_comp] at hinv
      have hCinv : (↑C⁻¹ : Matrix (Fin r) (Fin r) ℝ) * (C : Matrix (Fin r) (Fin r) ℝ) = 1 := by
        exact_mod_cast C.inv_mul
      rw [hCinv, hone, hone] at hinv
      exact hinv
    · intro y
      refine ⟨(↑C⁻¹ : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin y, ?_⟩
      rw [hmul_comp]
      have hCinv : (C : Matrix (Fin r) (Fin r) ℝ) * (↑C⁻¹ : Matrix (Fin r) (Fin r) ℝ) = 1 := by
        exact_mod_cast C.mul_inv
      rw [hCinv, hone]
  rw [hmul]
  refine ⟨?_, hinj.comp hC_bijective.1⟩
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hC_bijective.2, Submodule.map_top, hspan]

end OrthogonalityAndBuckingham

section LogarithmicBridgeAndManifold

variable {k n m : ℕ}

/-- Only the orthogonal projection onto `piSubspace α` contributes to any $\Pi$-group inner
product; the `gaugeSubspace α` component carries no $\Pi$-group information. -/
theorem inner_pi_eq_inner_starProjection (α : Matrix (Fin k) (Fin n) ℝ)
    {a : EuclideanSpace ℝ (Fin k)} (ha : a ∈ piSubspace α) (y : EuclideanSpace ℝ (Fin k)) :
    ⟪a, y⟫ = ⟪a, (piSubspace α).starProjection y⟫ := by
  have hdiff : y - (piSubspace α).starProjection y ∈ (piSubspace α)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have horth : ⟪a, y - (piSubspace α).starProjection y⟫ = 0 :=
    (Submodule.mem_orthogonal (piSubspace α) _).mp hdiff a ha
  rw [inner_sub_right] at horth
  linarith

/-- Two log-vectors yield the same inner product with every $a \in \ker(\alpha^T)$ iff their
difference lies in `gaugeSubspace α`. -/
theorem forall_inner_pi_eq_iff_sub_mem_gaugeSubspace (α : Matrix (Fin k) (Fin n) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin k)) :
    (∀ a ∈ piSubspace α, ⟪a, y₁⟫ = ⟪a, y₂⟫) ↔ y₁ - y₂ ∈ gaugeSubspace α := by
  rw [gaugeSubspace_eq_orthogonal_piSubspace, Submodule.mem_orthogonal]
  constructor
  · intro h a ha
    rw [inner_sub_right, h a ha, sub_self]
  · intro h a ha
    have h0 := h a ha
    rw [inner_sub_right] at h0
    linarith

/-- Two positive physical states share all dimensionless monomial values iff one is obtained from
the other by a positive base-unit gauge transformation. -/
theorem same_pi_iff_exists_gaugeScale (α : Matrix (Fin k) (Fin n) ℝ)
    {q₁ q₂ : Fin k → ℝ} (hq₁ : IsPosVec q₁) (hq₂ : IsPosVec q₂) :
    (∀ a ∈ piSubspace α, monomial a.ofLp q₁ = monomial a.ofLp q₂) ↔
      ∃ lam : Fin n → ℝ, IsPosVec lam ∧ q₁ = gaugeScale α lam q₂ := by
  constructor
  · intro hpi
    have hlog : ∀ a ∈ piSubspace α, ⟪a, logVec q₁⟫ = ⟪a, logVec q₂⟫ := by
      intro a ha
      rw [← log_monomial_eq_inner a hq₁, ← log_monomial_eq_inner a hq₂, hpi a ha]
    have hsub : logVec q₁ - logVec q₂ ∈ gaugeSubspace α :=
      (forall_inner_pi_eq_iff_sub_mem_gaugeSubspace α _ _).mp hlog
    rcases (mem_gaugeSubspace_iff α _).mp hsub with ⟨g, hg⟩
    refine ⟨expVec g, isPosVec_expVec g, ?_⟩
    have hlog_eq : logVec q₁ = logVec (gaugeScale α (expVec g) q₂) := by
      rw [logVec_gaugeScale α (isPosVec_expVec g) hq₂, logVec_expVec, hg]
      abel
    have hexp := congrArg expVec hlog_eq
    rwa [expVec_logVec hq₁, expVec_logVec (isPosVec_gaugeScale α (isPosVec_expVec g) hq₂)] at hexp
  · rintro ⟨lam, hlam, rfl⟩ a ha
    exact (monomial_gaugeScale_eq_iff α a hq₂).mpr ha lam hlam

/-- Two log-vectors have equal orthogonal projections onto `piSubspace α` iff their difference
lies in `gaugeSubspace α`. -/
theorem starProjection_piSubspace_eq_iff (α : Matrix (Fin k) (Fin n) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin k)) :
    (piSubspace α).starProjection y₁ = (piSubspace α).starProjection y₂ ↔
      y₁ - y₂ ∈ gaugeSubspace α := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff,
    gaugeSubspace_eq_orthogonal_piSubspace]

/-- Unconditional gauge-invariance of a physically homogeneous relation in log-space: if a
predicate `P` on log-space depends only on the $\Pi$-group values, then its solution set is
invariant under every gauge displacement in `gaugeSubspace α`. -/
theorem homog_solutionSet_gauge_invariant (α : Matrix (Fin k) (Fin n) ℝ)
    {P : EuclideanSpace ℝ (Fin k) → Prop}
    (hP : ∀ y₁ y₂, (∀ a ∈ piSubspace α, ⟪a, y₁⟫ = ⟪a, y₂⟫) → (P y₁ ↔ P y₂))
    {y : EuclideanSpace ℝ (Fin k)} (hy : P y) {g : EuclideanSpace ℝ (Fin n)} :
    P (y + α.toEuclideanLin g) := by
  refine (hP y (y + α.toEuclideanLin g) ?_).mp hy
  intro a ha
  rw [inner_add_right, real_inner_comm (α.toEuclideanLin g) a,
    inner_toEuclideanLin_eq_inner_transpose, (mem_piSubspace_iff α a).mp ha,
    inner_zero_right, add_zero]

/-- Extract row `i` of a matrix `Y` as a vector in `EuclideanSpace ℝ (Fin k)`. -/
def rowVec (Y : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (Y i)

theorem rowVec_def (Y : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) :
    rowVec Y i = WithLp.toLp 2 (Y i) := by rfl

@[simp]
theorem rowVec_apply (Y : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    rowVec Y i j = Y i j := by rfl

/-- Repaired affine-subspace characterization of log-data matrices: the rows of `Y` lie in an
affine subspace of $\mathbb{R}^k$ whose direction space is `piSubspace α` (of dimension $k - n$
when $\mathrm{rank}(\alpha) = n$) if and only if the gauge coordinate $\alpha^T y_i$ is constant
across all experiments $i$. -/
theorem rows_mem_affineSubspace_piSubspace_iff (α : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin k) ℝ) :
    (∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)),
        S.direction = piSubspace α ∧ ∀ i : Fin m, rowVec Y i ∈ S) ↔
      ∃ c : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, αᵀ.toEuclideanLin (rowVec Y i) = c := by
  constructor
  · rintro ⟨S, hdir, hmem⟩
    by_cases hm : Nonempty (Fin m)
    · obtain ⟨i₀⟩ := hm
      refine ⟨αᵀ.toEuclideanLin (rowVec Y i₀), fun i ↦ ?_⟩
      have hdiff : rowVec Y i -ᵥ rowVec Y i₀ ∈ S.direction :=
        AffineSubspace.vsub_mem_direction (hmem i) (hmem i₀)
      rw [hdir, mem_piSubspace_iff, vsub_eq_sub, map_sub, sub_eq_zero] at hdiff
      exact hdiff
    · refine ⟨0, fun i ↦ (hm ⟨i⟩).elim⟩
  · rintro ⟨c, hc⟩
    by_cases hm : Nonempty (Fin m)
    · obtain ⟨i₀⟩ := hm
      let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)) :=
        AffineSubspace.mk' (rowVec Y i₀) (piSubspace α)
      refine ⟨S, AffineSubspace.direction_mk' _ _, fun i ↦ ?_⟩
      rw [AffineSubspace.mem_mk', vsub_eq_sub, mem_piSubspace_iff, map_sub, hc i, hc i₀, sub_self]
    · refine ⟨(piSubspace α).toAffineSubspace, Submodule.toAffineSubspace_direction _,
        fun i ↦ (hm ⟨i⟩).elim⟩

/-- Under constant gauge coordinate $\alpha^T y_i = c$, the rows of `Y` lie in a
$(k - n)$-dimensional affine subspace with direction `piSubspace α` whenever
$\mathrm{rank}(\alpha) = n$. -/
theorem exists_affineSubspace_piSubspace_of_const_gauge {α : Matrix (Fin k) (Fin n) ℝ}
    (hrank : α.rank = n) (Y : Matrix (Fin m) (Fin k) ℝ)
    (hconst : ∃ c : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, αᵀ.toEuclideanLin (rowVec Y i) = c) :
    ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)),
      S.direction = piSubspace α ∧ Module.finrank ℝ S.direction = k - n ∧
      ∀ i : Fin m, rowVec Y i ∈ S := by
  obtain ⟨S, hdir, hmem⟩ := (rows_mem_affineSubspace_piSubspace_iff α Y).mpr hconst
  exact ⟨S, hdir, by rw [hdir, finrank_piSubspace_of_fullRank hrank], hmem⟩

end LogarithmicBridgeAndManifold

section PODSolutionSpace

variable {k n N m : ℕ}

/-- A physical quantity or field defined on positive parameter vectors is gauge-invariant if it
is unchanged under every positive base-unit rescaling. -/
def IsGaugeInvariant (α : Matrix (Fin k) (Fin n) ℝ) {β : Type*}
    (f : (Fin k → ℝ) → β) : Prop :=
  ∀ q : Fin k → ℝ, IsPosVec q → ∀ lam : Fin n → ℝ, IsPosVec lam →
    f (gaugeScale α lam q) = f q

theorem isGaugeInvariant_def (α : Matrix (Fin k) (Fin n) ℝ) {β : Type*}
    (f : (Fin k → ℝ) → β) :
    IsGaugeInvariant α f ↔
      ∀ q : Fin k → ℝ, IsPosVec q → ∀ lam : Fin n → ℝ, IsPosVec lam →
        f (gaugeScale α lam q) = f q := by rfl

/-- Parameter-space factorisation: a function on positive parameters is gauge-invariant iff it
factors through the orthogonal projection of log-parameters onto `piSubspace α`. -/
theorem gaugeInvariant_iff_factors_through_piProjection (α : Matrix (Fin k) (Fin n) ℝ)
    {β : Type*} (f : (Fin k → ℝ) → β) :
    IsGaugeInvariant α f ↔
      ∃ g : piSubspace α → β, ∀ q : Fin k → ℝ, IsPosVec q →
        f q = g ⟨(piSubspace α).starProjection (logVec q),
          Submodule.starProjection_apply_mem _ _⟩ := by
  constructor
  · intro hinv
    refine ⟨fun p ↦ f (expVec p.1), fun q hq ↦ ?_⟩
    have hdiff : logVec q - (piSubspace α).starProjection (logVec q) ∈ gaugeSubspace α := by
      rw [gaugeSubspace_eq_orthogonal_piSubspace]
      exact Submodule.sub_starProjection_mem_orthogonal (logVec q)
    rcases (mem_gaugeSubspace_iff α _).mp hdiff with ⟨d, hd⟩
    have hq_eq :
        q = gaugeScale α (expVec d) (expVec ((piSubspace α).starProjection (logVec q))) := by
      have hlog : logVec q =
          logVec (gaugeScale α (expVec d) (expVec ((piSubspace α).starProjection (logVec q)))) := by
        rw [logVec_gaugeScale α (isPosVec_expVec d) (isPosVec_expVec _),
          logVec_expVec, logVec_expVec, hd]
        abel
      have hexp := congrArg expVec hlog
      rwa [expVec_logVec hq,
        expVec_logVec (isPosVec_gaugeScale α (isPosVec_expVec d) (isPosVec_expVec _))] at hexp
    conv_lhs => rw [hq_eq]
    exact hinv _ (isPosVec_expVec _) (expVec d) (isPosVec_expVec d)
  · rintro ⟨g, hg⟩ q hq lam hlam
    rw [hg (gaugeScale α lam q) (isPosVec_gaugeScale α hlam hq), hg q hq]
    congr 1
    apply Subtype.ext
    change (piSubspace α).starProjection (logVec (gaugeScale α lam q)) =
      (piSubspace α).starProjection (logVec q)
    rw [logVec_gaugeScale α hlam hq, map_add]
    have hzero : (piSubspace α).starProjection (α.toEuclideanLin (logVec lam)) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, ← gaugeSubspace_eq_orthogonal_piSubspace]
      exact ⟨logVec lam, rfl⟩
    rw [hzero, add_zero]

/-- Assemble the `N × m` POD snapshot matrix from a spatial field `u : Fin N → (Fin k → ℝ) → ℝ`
evaluated at `m` parameter configurations `params : Fin m → (Fin k → ℝ)`. -/
def snapshotMatrix (u : Fin N → (Fin k → ℝ) → ℝ) (params : Fin m → (Fin k → ℝ)) :
    Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun x j ↦ u x (params j)

theorem snapshotMatrix_def (u : Fin N → (Fin k → ℝ) → ℝ) (params : Fin m → (Fin k → ℝ)) :
    snapshotMatrix u params = Matrix.of fun x j ↦ u x (params j) := by rfl

@[simp]
theorem snapshotMatrix_apply (u : Fin N → (Fin k → ℝ) → ℝ) (params : Fin m → (Fin k → ℝ))
    (x : Fin N) (j : Fin m) :
    snapshotMatrix u params x j = u x (params j) := by rfl

/-- POD modal-coefficient matrix $\Phi^T U \in \mathbb{R}^{N \times m}$ projecting snapshots onto
the left singular modes `D.U` of a full SVD `D` of the snapshot matrix. -/
def podModalCoeffs (D : Matrix.FullSVD N m) (U : Matrix (Fin N) (Fin m) ℝ) :
    Matrix (Fin N) (Fin m) ℝ :=
  D.Uᵀ * U

theorem podModalCoeffs_def (D : Matrix.FullSVD N m) (U : Matrix (Fin N) (Fin m) ℝ) :
    podModalCoeffs D U = D.Uᵀ * U := by rfl

/-- Gauge invariance of POD snapshots: if every spatial component of the field `u` is
gauge-invariant, then independently rescaling the base units of each snapshot leaves the
snapshot matrix `U` identically unchanged. -/
theorem pod_snapshotMatrix_gauge_invariant (α : Matrix (Fin k) (Fin n) ℝ)
    (u : Fin N → (Fin k → ℝ) → ℝ) (hu : ∀ x : Fin N, IsGaugeInvariant α (u x))
    (params : Fin m → (Fin k → ℝ)) (hpos : ∀ j, IsPosVec (params j))
    (lams : Fin m → (Fin n → ℝ)) (hlam : ∀ j, IsPosVec (lams j)) :
    snapshotMatrix u (fun j ↦ gaugeScale α (lams j) (params j)) = snapshotMatrix u params := by
  ext x j
  simp only [snapshotMatrix_apply]
  exact hu x (params j) (hpos j) (lams j) (hlam j)

/-- Dimensional consistency of POD modal coefficients: for a gauge-invariant physical field, the
modal coefficient of mode `i` on snapshot `j` (given any POD mode matrix `Φ`) is gauge-invariant
as a function of the physical parameters and therefore factors through `piSubspace α`. -/
theorem pod_modalCoeffs_gauge_invariant (α : Matrix (Fin k) (Fin n) ℝ)
    (u : Fin N → (Fin k → ℝ) → ℝ) (hu : ∀ x : Fin N, IsGaugeInvariant α (u x))
    (Φ : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    IsGaugeInvariant α (fun q ↦ ∑ x : Fin N, Φ x i * u x q) := by
  intro q hq lam hlam
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hu x q hq lam hlam]

/-- Exact modal-coefficient recovery from a full SVD `D` of the snapshot matrix `U`:
$\Phi^T U = \Sigma A^T$. -/
theorem podModalCoeffs_eq_sigmaMatrix_mul_transpose {D : Matrix.FullSVD N m}
    {U : Matrix (Fin N) (Fin m) ℝ} (hD : D.IsFullSVD U) :
    podModalCoeffs D U = D.sigmaMatrix * D.Vᵀ := by
  rw [podModalCoeffs_def]
  rcases (Matrix.FullSVD.isFullSVD_iff D U).mp hD with ⟨hU, _, _, _, rfl⟩
  rw [Matrix.FullSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
  rw [hUtU, Matrix.one_mul]

end PODSolutionSpace

end Papers.arxiv_2606_16737

end
