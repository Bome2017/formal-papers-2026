module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don Li, "On the Condition Number Upper
   Bound of the L-BFGS Inverse Hessian Approximation Matrix with a Two-Sided Geometric Envelope
   Safeguarding Mechanism", arXiv:2607.05836, https://arxiv.org/abs/2607.05836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05836.QuasiNewtonEnvelope
public import Papers.arxiv_2607_05836.ConditionNumberBound

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sections 4–5: Trajectory Conditioning, Search-Direction Alignment, and Global Convergence

This module formalizes Sections 4 and 5 of Don Li, *On the Condition Number Upper Bound of the
L-BFGS Inverse Hessian Approximation Matrix with a Two-Sided Geometric Envelope Safeguarding
Mechanism* (`arXiv:2607.05836`), together with the trajectory-level bridge to Section 3 and a full
`C^∞` trajectory witness for the intermediate spectral claims:

1. **Algorithm 3 trajectory conditioning bridges**: connects `IsExactTwoSidedState` and
   `IsTwoSidedLBFGSTrajectory` to the uniform condition number upper bound `twoSidedKappaMax` for
   `spectralCond`, `l2CondNumber`, and `opCondNumber` across all iterations (initial, accepted, and
   skipped).
2. **Search-direction cosine and Rayleigh alignment**: defines `searchDirCosine` and proves the
   uniform alignment lower bound `1 / κ(H_k) ≤ cos θ_k` and `1 / κ_max ≤ cos θ_k` directly from
   `H_k`'s extremal eigenvalues.
3. **Sublevel-set geometry, Zoutendijk inequality, and global convergence**: formalizes bounded
   sublevel sets (`HasBoundedLevelSet`), Lipschitz-continuous gradients on a sublevel set
   (`HasLipschitzGradientOn`), the partial-sum and summable Zoutendijk inequalities for Algorithm 3,
   and asymptotic global convergence `∑_k ‖∇f(x_k)‖² < ∞` and `lim_{k → ∞} ‖∇f(x_k)‖ = 0` under
   standard Lean axioms for all `n : ℕ`, `m : ℕ`, `0 < c₁ < c₂ < 1`, and `0 < ε, 0 < M`.
4. **Full `C^∞` trajectory witness for intermediate spectral claims**: constructs a genuine `C^∞`
   bump-perturbed quadratic objective on `EuclideanSpace ℝ (Fin 2)` and an infinite non-stationary
   Strong-Wolfe Algorithm 3 trajectory satisfying every hypothesis of Theorems 6 and 9 where iterate
   `k = 3` produces `H_3 = diag(101, 1)` violating both `ψ(H_3) ≤ C*` and `λ_max(H_3) ≤ M₁`, while
   `κ(H_k) ≤ κ_max` and `‖∇f(x_k)‖ → 0` both hold.
5. **Benchmark objectives and intended-domain non-vacuity**: formalizes the high-dimensional
   Rosenbrock function and modified DIXMAAN benchmark objective with positivity, minimizer, and
   `C^∞` regularity theorems, plus a packaged intended-domain joint convergence witness.

## Main declarations

- **Trajectory conditioning**: `IsExactTwoSidedState.spectralCond_invMatrix_le`,
  `IsExactTwoSidedState.l2CondNumber_invMatrix_le`,
  `IsExactTwoSidedState.opCondNumber_invMatrix_le`,
  `IsTwoSidedLBFGSTrajectory.spectralCond_invMatrix_le`,
  `IsTwoSidedLBFGSTrajectory.l2CondNumber_invMatrix_le`,
  `IsTwoSidedLBFGSTrajectory.opCondNumber_invMatrix_le`.
- **Alignment**: `searchDirCosine`, `inv_spectralCond_le_searchDirCosine`,
  `sq_inv_spectralCond_mul_norm_sq_le`,
  `IsTwoSidedLBFGSTrajectory.inv_kappaMax_le_searchDirCosine`,
  `IsTwoSidedLBFGSTrajectory.sq_inv_kappaMax_le_sq_searchDirCosine`,
  `IsTwoSidedLBFGSTrajectory.sq_inv_kappaMax_mul_norm_grad_sq_le`.
- **Section 4 convergence**: `HasBoundedLevelSet`, `HasBoundedLevelSet.bddBelow`,
  `HasBoundedLevelSet.exists_lowerBound`, `HasLipschitzGradientOn`,
  `IsTwoSidedLBFGSTrajectory.antitone_objective`, `IsTwoSidedLBFGSTrajectory.sum_zoutendijk_le`,
  `IsTwoSidedLBFGSTrajectory.summable_zoutendijk`, `summable_norm_gradient_sq_of_twoSidedLBFGS`,
  `tendsto_norm_gradient_zero_of_twoSidedLBFGS`, `tendsto_gradient_zero_of_twoSidedLBFGS`.
- **Trajectory counterexample & benchmarks**: `erratum2_trajectory_counterexample`,
  `rosenbrockObjective`, `rosenbrockObjective_eq_zero_iff`, `contDiff_rosenbrockObjective`,
  `modifiedDixmaanObjective`, `modifiedDixmaanObjective_eq_one_iff`,
  `contDiff_modifiedDixmaanObjective`, `exists_intendedDomain_twoSidedLBFGS_convergence_witness`.

## Source correspondence

Anchored to `Li_26.tex`, Sections 3–5 (lines 428–954):

- **Theorem 6 trajectory bridge** (lines 428–613): `IsExactTwoSidedState.spectralCond_invMatrix_le`,
  `IsExactTwoSidedState.l2CondNumber_invMatrix_le`,
  `IsTwoSidedLBFGSTrajectory.spectralCond_invMatrix_le`,
  `IsTwoSidedLBFGSTrajectory.l2CondNumber_invMatrix_le`, `erratum2_trajectory_counterexample`.
- **Definition 7 & Remark** (lines 619–632): `HasBoundedLevelSet`, `HasBoundedLevelSet.isCompact`,
  `HasBoundedLevelSet.bddBelow`, `HasBoundedLevelSet.exists_lowerBound`.
- **Definition 8** (lines 633–639): `HasLipschitzGradientOn`.
- **Theorem 9 & Eqs. (34)–(46)** (lines 644–875): `searchDirCosine` (Eq. 34),
  `IsTwoSidedLBFGSTrajectory.sum_zoutendijk_le` (Eq. 38),
  `IsTwoSidedLBFGSTrajectory.summable_zoutendijk` (Eq. 39),
  `inv_spectralCond_le_searchDirCosine`, `sq_inv_spectralCond_mul_norm_sq_le`,
  `IsTwoSidedLBFGSTrajectory.inv_kappaMax_le_searchDirCosine` (Eq. 42),
  `IsTwoSidedLBFGSTrajectory.sq_inv_kappaMax_le_sq_searchDirCosine` (Eq. 43),
  `summable_norm_gradient_sq_of_twoSidedLBFGS` (Eq. 45),
  `tendsto_norm_gradient_zero_of_twoSidedLBFGS` (Eq. 46).
- **Section 5, Eqs. (47)–(48)** (lines 889–921): `rosenbrockObjective` (Eq. 47),
  `modifiedDixmaanObjective` (Eq. 48).

## Formalization Notes

- For the intermediate claims `ψ(H_{k+1}) ≤ C*` and `λ_i(H_{k+1}) ∈ [m₁, M₁]` in the proof of
  Theorem 6 (`Li_26.tex`, lines 566–602), `erratum2_trajectory_counterexample` constructs an
  explicit `C^∞` non-convex objective on `EuclideanSpace ℝ (Fin 2)` and an infinite non-stationary
  Strong-Wolfe Algorithm 3 trajectory satisfying all hypotheses of Theorems 6 and 9 such that at
  iteration `k = 3`, `twoSidedLBFGSInvMatrix (st 3) = Matrix.diagonal ![101, 1]` exceeds both
  `C*(2, 2, 1, 101)` in `ψ` and `M₁(2, 2, 1, 101)` in `λ_max`, while `κ(H_k) ≤ κ_max` and
  `‖∇f(x_k)‖ → 0` both remain valid.
-/

@[expose] public section

open Filter Matrix Set
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2607_05836

/-! ### 1. Algorithm 3 Trajectory Conditioning Bridges -/

section TrajectoryConditioning

/-- Uniform spectral condition number upper bound for any exact Two-Sided L-BFGS state:
covers both the un-updated initial/all-skipped state `(st.pairs = [] ∧ st.gamma = 1)` and any
post-update state with `st.gamma ∈ [1 / M, 1 / ε]`. -/
theorem IsExactTwoSidedState.spectralCond_invMatrix_le {n m : ℕ} [NeZero n] {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (hε : 0 < ε) (hεM : ε ≤ M)
    (h : IsExactTwoSidedState m ε M st) :
    (h.isValid.posDef_invMatrix hε (lt_of_lt_of_le hε hεM)).spectralCond ≤
      twoSidedKappaMax n m ε M := by
  rcases st with ⟨pairs, gamma⟩
  rcases h.2.2 with ⟨hnil, hgamma⟩ | hmem
  · dsimp only at hnil hgamma
    subst hnil hgamma
    exact twoSidedLbfgs_spectralCond_le_nil hε hεM one_pos
  · exact twoSidedLbfgs_spectralCond_le hε hεM hmem.1 hmem.2 h.1 h.2.1

/-- Uniform Euclidean `ℓ₂` matrix condition number bound `(twoSidedLBFGSInvMatrix st).l2CondNumber
≤ twoSidedKappaMax n m ε M` for any exact Two-Sided L-BFGS state. -/
theorem IsExactTwoSidedState.l2CondNumber_invMatrix_le {n m : ℕ} [NeZero n] {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (hε : 0 < ε) (hεM : ε ≤ M)
    (h : IsExactTwoSidedState m ε M st) :
    (twoSidedLBFGSInvMatrix st).l2CondNumber ≤ twoSidedKappaMax n m ε M := by
  rw [l2CondNumber_eq_spectralCond (h.isValid.posDef_invMatrix hε (lt_of_lt_of_le hε hεM))]
  exact h.spectralCond_invMatrix_le hε hεM

/-- Operator condition number bound for `Matrix.toEuclideanCLE (twoSidedLBFGSInvMatrix st)` under
any exact Two-Sided L-BFGS state. -/
theorem IsExactTwoSidedState.opCondNumber_invMatrix_le {n m : ℕ} [NeZero n] {ε M : ℝ}
    {st : TwoSidedLBFGSState n} (hε : 0 < ε) (hεM : ε ≤ M)
    (h : IsExactTwoSidedState m ε M st) :
    let hH := h.isValid.posDef_invMatrix hε (lt_of_lt_of_le hε hεM)
    opCondNumber (Matrix.toEuclideanCLE (twoSidedLBFGSInvMatrix st) hH.det_pos.ne') ≤
      twoSidedKappaMax n m ε M := by
  intro hH
  rw [opCondNumber_toEuclideanCLE_eq_spectralCond hH]
  exact h.spectralCond_invMatrix_le hε hεM

/-- Uniform spectral condition number bound along any Two-Sided L-BFGS trajectory for every
iteration `k : ℕ` (including `k = 0`, accepted updates, and skipped updates). -/
theorem IsTwoSidedLBFGSTrajectory.spectralCond_invMatrix_le {n m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hε : 0 < ε) (hεM : ε ≤ M) (k : ℕ) :
    (htraj.posDef_invMatrix hε (lt_of_lt_of_le hε hεM) k).spectralCond ≤
      twoSidedKappaMax n m ε M :=
  (htraj.exactState hε k).spectralCond_invMatrix_le hε hεM

/-- Uniform Euclidean `ℓ₂` condition number bound along any Two-Sided L-BFGS trajectory for every
iteration `k : ℕ`. -/
theorem IsTwoSidedLBFGSTrajectory.l2CondNumber_invMatrix_le {n m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hε : 0 < ε) (hεM : ε ≤ M) (k : ℕ) :
    (twoSidedLBFGSInvMatrix (st k)).l2CondNumber ≤ twoSidedKappaMax n m ε M :=
  (htraj.exactState hε k).l2CondNumber_invMatrix_le hε hεM

/-- Uniform operator condition number bound along any Two-Sided L-BFGS trajectory for every
iteration `k : ℕ`. -/
theorem IsTwoSidedLBFGSTrajectory.opCondNumber_invMatrix_le {n m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hε : 0 < ε) (hεM : ε ≤ M) (k : ℕ) :
    let hH := htraj.posDef_invMatrix hε (lt_of_lt_of_le hε hεM) k
    opCondNumber (Matrix.toEuclideanCLE (twoSidedLBFGSInvMatrix (st k)) hH.det_pos.ne') ≤
      twoSidedKappaMax n m ε M :=
  (htraj.exactState hε k).opCondNumber_invMatrix_le hε hεM

end TrajectoryConditioning

/-! ### 2. Search-Direction Cosine and Rayleigh Alignment Bounds -/

section SearchDirectionAlignment

private lemma inner_eq_dotProduct_gc {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dotProduct_gc {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_gc]

/-- Search-direction alignment cosine `cos θ = -⟪g, p⟫_ℝ / (‖g‖ * ‖p‖)` measuring alignment of a
search direction `p` with the steepest-descent direction `-g`. -/
noncomputable def searchDirCosine {n : ℕ} (g p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪g, p⟫_ℝ / (‖g‖ * ‖p‖)

/-- Definitional unfolding of `searchDirCosine`. -/
theorem searchDirCosine_def {n : ℕ} (g p : EuclideanSpace ℝ (Fin n)) :
    searchDirCosine g p = -⟪g, p⟫_ℝ / (‖g‖ * ‖p‖) := rfl

@[simp, grind =]
theorem searchDirCosine_zero_left {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    searchDirCosine 0 p = 0 := by
  simp [searchDirCosine_def]

@[simp, grind =]
theorem searchDirCosine_zero_right {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    searchDirCosine g 0 = 0 := by
  simp [searchDirCosine_def]

/-- Steepest descent `p = -g` has unit alignment cosine `searchDirCosine g (-g) = 1` for `g ≠ 0`.
-/
theorem searchDirCosine_neg_self {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    searchDirCosine g (-g) = 1 := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rw [searchDirCosine_def, inner_neg_right, neg_neg, norm_neg, real_inner_self_eq_norm_sq,
    ← pow_two, div_self (pow_ne_zero 2 hg_pos.ne')]

/-- Cauchy–Schwarz bound `|searchDirCosine g p| ≤ 1`. -/
theorem abs_searchDirCosine_le_one {n : ℕ} (g p : EuclideanSpace ℝ (Fin n)) :
    |searchDirCosine g p| ≤ 1 := by
  by_cases hgp : ‖g‖ * ‖p‖ = 0
  · simp [searchDirCosine_def, hgp]
  · have hpos : 0 < ‖g‖ * ‖p‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Ne.symm hgp)
    rw [searchDirCosine_def, abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos]
    exact abs_real_inner_le_norm g p

/-- Squared cosine bound `searchDirCosine g p ^ 2 ≤ 1`. -/
theorem sq_searchDirCosine_le_one {n : ℕ} (g p : EuclideanSpace ℝ (Fin n)) :
    searchDirCosine g p ^ 2 ≤ 1 := by
  have h : |searchDirCosine g p| ^ 2 ≤ (1 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (searchDirCosine g p), abs_searchDirCosine_le_one g p])
      (abs_searchDirCosine_le_one g p)
  simpa [sq_abs] using h

/-- Exact Zoutendijk-numerator identity `searchDirCosine g p ^ 2 * ‖g‖ ^ 2 = ⟪g, p⟫_ℝ ^ 2 /
‖p‖ ^ 2` for all vectors `g, p : EuclideanSpace ℝ (Fin n)`. -/
theorem sq_searchDirCosine_mul_norm_sq {n : ℕ} (g p : EuclideanSpace ℝ (Fin n)) :
    searchDirCosine g p ^ 2 * ‖g‖ ^ 2 = ⟪g, p⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
  by_cases hg : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hg
    simp [hg0]
  · by_cases hp : ‖p‖ = 0
    · have hp0 : p = 0 := norm_eq_zero.mp hp
      simp [hp0]
    · rw [searchDirCosine_def]
      field_simp [hg, hp]

/-- Lower directional-slope bound `-⟪g, p⟫_ℝ ≥ λ_min(H) * ‖g‖²` for `p = -(H *ᵥ g)` and symmetric
positive definite `H`. -/
theorem minEigenvalue_mul_norm_sq_le_neg_inner {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    hH.isHermitian.isSymm.minEigenvalue * ‖g‖ ^ 2 ≤
      -⟪g, WithLp.toLp 2 (-(H *ᵥ g.ofLp))⟫_ℝ := by
  rw [norm_sq_eq_dotProduct_gc, inner_eq_dotProduct_gc]
  change hH.isHermitian.isSymm.minEigenvalue * (g.ofLp ⬝ᵥ g.ofLp) ≤ -(g.ofLp ⬝ᵥ -(H *ᵥ g.ofLp))
  rw [dotProduct_neg, neg_neg]
  exact hH.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le g.ofLp

/-- Euclidean norm bound `‖-(H *ᵥ g)‖ ≤ λ_max(H) * ‖g‖` for symmetric positive definite `H`. -/
theorem norm_neg_mulVec_le_maxEigenvalue_mul {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (-(H *ᵥ g.ofLp))‖ ≤ hH.isHermitian.isSymm.maxEigenvalue * ‖g‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hle : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (H *ᵥ g)‖ ≤ ‖H‖ * ‖g‖ :=
    H.l2_opNorm_mulVec g
  have hneg : ‖WithLp.toLp 2 (-(H *ᵥ g.ofLp))‖ =
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (H *ᵥ g)‖ := by
    change ‖-((EuclideanSpace.equiv (Fin n) ℝ).symm (H *ᵥ g))‖ = _
    rw [norm_neg]
  rw [hneg]
  have hmax : ‖H‖ = hH.isHermitian.isSymm.maxEigenvalue := by
    rw [Matrix.l2_opNorm_def]
    exact hH.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
  exact hle.trans_eq (by rw [hmax])

/-- General positive-definite Rayleigh alignment bound: for `H.PosDef`, `g ≠ 0`, and
`p = -(H *ᵥ g)`, `1 / κ₂(H) ≤ searchDirCosine g p`. -/
theorem inv_spectralCond_le_searchDirCosine {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    1 / hH.spectralCond ≤ searchDirCosine g (WithLp.toLp 2 (-(H *ᵥ g.ofLp))) := by
  set p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-(H *ᵥ g.ofLp))
  have hmin_pos : 0 < hH.isHermitian.isSymm.minEigenvalue := hH.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < hH.isHermitian.isSymm.maxEigenvalue := hH.maxEigenvalue_pos
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hinner_lo := minEigenvalue_mul_norm_sq_le_neg_inner hH g
  have hp_pos : 0 < ‖p‖ := by
    by_contra hp0
    push Not at hp0
    have hnorm0 : ‖p‖ = 0 := le_antisymm hp0 (norm_nonneg p)
    have hp_zero : p = 0 := norm_eq_zero.mp hnorm0
    change hH.isHermitian.isSymm.minEigenvalue * ‖g‖ ^ 2 ≤ -⟪g, p⟫_ℝ at hinner_lo
    rw [hp_zero, inner_zero_right, neg_zero] at hinner_lo
    have hpos : 0 < hH.isHermitian.isSymm.minEigenvalue * ‖g‖ ^ 2 :=
      mul_pos hmin_pos (sq_pos_of_pos hg_pos)
    linarith
  have hnorm_hi := norm_neg_mulVec_le_maxEigenvalue_mul hH g
  have hden_le : ‖g‖ * ‖p‖ ≤ hH.isHermitian.isSymm.maxEigenvalue * ‖g‖ ^ 2 := by
    calc
      ‖g‖ * ‖p‖ ≤ ‖g‖ * (hH.isHermitian.isSymm.maxEigenvalue * ‖g‖) :=
        mul_le_mul_of_nonneg_left hnorm_hi hg_pos.le
      _ = hH.isHermitian.isSymm.maxEigenvalue * ‖g‖ ^ 2 := by ring
  have hnum_nonneg : 0 ≤ hH.isHermitian.isSymm.minEigenvalue * ‖g‖ ^ 2 :=
    mul_nonneg hmin_pos.le (sq_nonneg _)
  have hden_pos : 0 < ‖g‖ * ‖p‖ := mul_pos hg_pos hp_pos
  rw [Matrix.PosDef.spectralCond_def, one_div_div, searchDirCosine_def]
  calc
    hH.isHermitian.isSymm.minEigenvalue / hH.isHermitian.isSymm.maxEigenvalue =
        (hH.isHermitian.isSymm.minEigenvalue * ‖g‖ ^ 2) /
          (hH.isHermitian.isSymm.maxEigenvalue * ‖g‖ ^ 2) := by
      field_simp [hg_pos.ne']
    _ ≤ (hH.isHermitian.isSymm.minEigenvalue * ‖g‖ ^ 2) / (‖g‖ * ‖p‖) :=
      div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    _ ≤ -⟪g, p⟫_ℝ / (‖g‖ * ‖p‖) := div_le_div_of_nonneg_right hinner_lo hden_pos.le

/-- Squared cosine lower bound `(1 / κ₂(H)) ^ 2 ≤ searchDirCosine g p ^ 2` for `H.PosDef` and
`g ≠ 0`. -/
theorem sq_inv_spectralCond_le_sq_searchDirCosine {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    (1 / hH.spectralCond) ^ 2 ≤ searchDirCosine g (WithLp.toLp 2 (-(H *ᵥ g.ofLp))) ^ 2 := by
  have hcond_pos : 0 < hH.spectralCond := lt_of_lt_of_le zero_lt_one hH.one_le_spectralCond
  have hinv_nn : 0 ≤ 1 / hH.spectralCond := (one_div_pos.mpr hcond_pos).le
  have hle := inv_spectralCond_le_searchDirCosine hH hg
  exact pow_le_pow_left₀ hinv_nn hle 2

/-- Zoutendijk-numerator alignment bound `(1 / κ₂(H)) ^ 2 * ‖g‖ ^ 2 ≤ ⟪g, p⟫_ℝ ^ 2 / ‖p‖ ^ 2` for
`H.PosDef`, `p = -(H *ᵥ g)`, and arbitrary `g : EuclideanSpace ℝ (Fin n)`. -/
theorem sq_inv_spectralCond_mul_norm_sq_le {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    (1 / hH.spectralCond) ^ 2 * ‖g‖ ^ 2 ≤
      ⟪g, WithLp.toLp 2 (-(H *ᵥ g.ofLp))⟫_ℝ ^ 2 / ‖WithLp.toLp 2 (-(H *ᵥ g.ofLp))‖ ^ 2 := by
  by_cases hg : g = 0
  · subst hg
    simp
  · rw [← sq_searchDirCosine_mul_norm_sq]
    exact mul_le_mul_of_nonneg_right (sq_inv_spectralCond_le_sq_searchDirCosine hH hg) (sq_nonneg _)

/-- Uniform trajectory alignment bound `1 / twoSidedKappaMax n m ε M ≤ cos θ_k` for Two-Sided
L-BFGS whenever `gradient f (x k) ≠ 0` and `0 < ε ≤ M`. -/
theorem IsTwoSidedLBFGSTrajectory.inv_kappaMax_le_searchDirCosine {n m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hε : 0 < ε) (hεM : ε ≤ M) {k : ℕ} (hg : gradient f (x k) ≠ 0) :
    1 / twoSidedKappaMax n m ε M ≤
      searchDirCosine (gradient f (x k)) (twoSidedLBFGSDir (st k) (gradient f (x k))) := by
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  have hH := htraj.posDef_invMatrix hε hM k
  have hcond_pos : 0 < hH.spectralCond := lt_of_lt_of_le zero_lt_one hH.one_le_spectralCond
  have hcond_le : hH.spectralCond ≤ twoSidedKappaMax n m ε M :=
    htraj.spectralCond_invMatrix_le hε hεM k
  have hinv_le : 1 / twoSidedKappaMax n m ε M ≤ 1 / hH.spectralCond :=
    one_div_le_one_div_of_le hcond_pos hcond_le
  rw [twoSidedLBFGSDir_eq_neg_mulVec]
  exact hinv_le.trans (inv_spectralCond_le_searchDirCosine hH hg)

/-- Uniform squared trajectory alignment bound `(1 / twoSidedKappaMax n m ε M) ^ 2 ≤ cos² θ_k`
whenever `gradient f (x k) ≠ 0` and `0 < ε ≤ M`. -/
theorem IsTwoSidedLBFGSTrajectory.sq_inv_kappaMax_le_sq_searchDirCosine {n m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hε : 0 < ε) (hεM : ε ≤ M) {k : ℕ} (hg : gradient f (x k) ≠ 0) :
    (1 / twoSidedKappaMax n m ε M) ^ 2 ≤
      searchDirCosine (gradient f (x k)) (twoSidedLBFGSDir (st k) (gradient f (x k))) ^ 2 := by
  have hn_pos : 1 ≤ n := Nat.one_le_of_lt (NeZero.pos n)
  have hkappa_pos : 0 < twoSidedKappaMax n m ε M := twoSidedKappaMax_pos hn_pos hε hεM
  have hinv_nn : 0 ≤ 1 / twoSidedKappaMax n m ε M := (one_div_pos.mpr hkappa_pos).le
  exact pow_le_pow_left₀ hinv_nn (htraj.inv_kappaMax_le_searchDirCosine hε hεM hg) 2

/-- Trajectory Zoutendijk-numerator gradient lower bound
`(1 / twoSidedKappaMax n m ε M) ^ 2 * ‖∇f(x k)‖ ^ 2 ≤ ⟪∇f(x k), p_k⟫ ^ 2 / ‖p_k‖ ^ 2` for all
`k : ℕ` when `0 < ε ≤ M`. -/
theorem IsTwoSidedLBFGSTrajectory.sq_inv_kappaMax_mul_norm_grad_sq_le {n m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hε : 0 < ε) (hεM : ε ≤ M) (k : ℕ) :
    (1 / twoSidedKappaMax n m ε M) ^ 2 * ‖gradient f (x k)‖ ^ 2 ≤
      ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ^ 2 /
        ‖twoSidedLBFGSDir (st k) (gradient f (x k))‖ ^ 2 := by
  by_cases hg : gradient f (x k) = 0
  · simp [hg]
  · rw [← sq_searchDirCosine_mul_norm_sq]
    exact mul_le_mul_of_nonneg_right
      (htraj.sq_inv_kappaMax_le_sq_searchDirCosine hε hεM hg) (sq_nonneg _)

end SearchDirectionAlignment

/-! ### 3. Bounded Level Sets, Lipschitz Gradients, Zoutendijk, and Global Convergence -/

section GlobalConvergenceAnalysis

/-- Bounded initial sublevel set predicate for `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x₀`:
`Optimization.sublevelSet f x₀ = {x | f x ≤ f x₀}` is bounded in norm. -/
def HasBoundedLevelSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  Bornology.IsBounded (Optimization.sublevelSet f x₀)

/-- Definitional unfolding of `HasBoundedLevelSet`. -/
theorem hasBoundedLevelSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasBoundedLevelSet f x₀ = Bornology.IsBounded (Optimization.sublevelSet f x₀) := rfl

@[simp, grind =]
theorem hasBoundedLevelSet_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasBoundedLevelSet f x₀ ↔ Bornology.IsBounded (Optimization.sublevelSet f x₀) := Iff.rfl

theorem HasBoundedLevelSet.isBounded {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasBoundedLevelSet f x₀) :
    Bornology.IsBounded (Optimization.sublevelSet f x₀) := h

/-- Compactness of a bounded sublevel set of a continuous objective on `EuclideanSpace ℝ (Fin n)`.
-/
theorem HasBoundedLevelSet.isCompact {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasBoundedLevelSet f x₀) (hf : Continuous f) :
    IsCompact (Optimization.sublevelSet f x₀) :=
  Optimization.isCompact_sublevelSet_of_isBounded_of_continuous hf h

/-- Lower-boundedness of a continuous objective on a bounded initial sublevel set. -/
theorem HasBoundedLevelSet.bddBelow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasBoundedLevelSet f x₀) (hf : Continuous f) :
    BddBelow (f '' Optimization.sublevelSet f x₀) :=
  Optimization.bddBelow_sublevelSet_of_isBounded_of_continuous hf h

/-- Existence of an explicit uniform finite lower bound `fStar ≤ f x` on a bounded sublevel set
`Optimization.sublevelSet f x₀` for continuous `f`. -/
theorem HasBoundedLevelSet.exists_lowerBound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : HasBoundedLevelSet f x₀) (hf : Continuous f) :
    ∃ fStar : ℝ, ∀ x ∈ Optimization.sublevelSet f x₀, fStar ≤ f x := by
  obtain ⟨fStar, hfStar⟩ := h.bddBelow hf
  exact ⟨fStar, fun x hx ↦ hfStar ⟨x, hx, rfl⟩⟩

/-- Lipschitz-continuous gradient predicate on a subset `Ω ⊆ EuclideanSpace ℝ (Fin n)` with
constant `β > 0`. -/
def HasLipschitzGradientOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) : Prop :=
  0 < β ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖

/-- Definitional unfolding of `HasLipschitzGradientOn`. -/
theorem hasLipschitzGradientOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) :
    HasLipschitzGradientOn f Ω β =
      (0 < β ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖) := rfl

@[simp, grind =]
theorem hasLipschitzGradientOn_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) :
    HasLipschitzGradientOn f Ω β ↔
      0 < β ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖ := Iff.rfl

theorem HasLipschitzGradientOn.beta_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ} (h : HasLipschitzGradientOn f Ω β) : 0 < β :=
  h.1

theorem HasLipschitzGradientOn.norm_sub_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ} (h : HasLipschitzGradientOn f Ω β)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖ :=
  h.2 x hx y hy

/-- Domain monotonicity for `HasLipschitzGradientOn`. -/
theorem HasLipschitzGradientOn.mono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ} (hsub : Ω₁ ⊆ Ω₂)
    (h : HasLipschitzGradientOn f Ω₂ β) : HasLipschitzGradientOn f Ω₁ β :=
  ⟨h.1, fun x hx y hy ↦ h.2 x (hsub hx) y (hsub hy)⟩

@[simp, grind =]
theorem twoSidedLBFGSDir_zero {n : ℕ} (st : TwoSidedLBFGSState n) :
    twoSidedLBFGSDir st 0 = 0 := by
  rw [twoSidedLBFGSDir_def]
  ext i
  simp

/-- Monotone objective decrease and sublevel-set invariance along any Two-Sided L-BFGS trajectory
with `0 < c₁`, `0 < ε`, and `0 < M`. -/
theorem IsTwoSidedLBFGSTrajectory.antitone_objective {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : Differentiable ℝ f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hε : 0 < ε) (hM : 0 < M) :
    Antitone (fun k ↦ f (x k)) ∧ ∀ k : ℕ, x k ∈ Optimization.sublevelSet f (x 0) := by
  refine Optimization.antitone_of_armijo_descent htraj.step_eq htraj.step_pos hc₁.le ?_ ?_
  · intro k
    by_cases hg : gradient f (x k) = 0
    · simp [hg]
    · exact (htraj.descent hε hM k hg).le
  · intro k
    have hd : ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ≤ 0 := by
      by_cases hg : gradient f (x k) = 0
      · simp [hg]
      · exact (htraj.descent hε hM k hg).le
    have hsw := (satisfiesStrongWolfe_line_iff_euclidean (hf (x k))
      (hf (x k + α k • twoSidedLBFGSDir (st k) (gradient f (x k)))) hd).mp
      (htraj.strongWolfe k)
    exact hsw.2.1

/-- Partial-sum Zoutendijk inequality along any Two-Sided L-BFGS trajectory for all `N : ℕ`,
handling both non-stationary and stationary iterates seamlessly. -/
theorem IsTwoSidedLBFGSTrajectory.sum_zoutendijk_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : Differentiable ℝ f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hε : 0 < ε) (hM : 0 < M)
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ^ 2 /
          ‖twoSidedLBFGSDir (st k) (gradient f (x k))‖ ^ 2 ≤
      (β / (c₁ * (1 - c₂))) * (f (x 0) - f (x N)) := by
  have hsub_mem := (htraj.antitone_objective hf hc₁ hε hM).2
  have hc_pos : 0 < c₁ * (1 - c₂) / β := div_pos (mul_pos hc₁ (sub_pos.mpr hc₂)) hlip.beta_pos
  have hsum : ∑ k ∈ Finset.range N,
      (c₁ * (1 - c₂) / β) *
        (⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ^ 2 /
          ‖twoSidedLBFGSDir (st k) (gradient f (x k))‖ ^ 2) ≤
      f (x 0) - f (x N) := by
    calc
      ∑ k ∈ Finset.range N,
          (c₁ * (1 - c₂) / β) *
            (⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ^ 2 /
              ‖twoSidedLBFGSDir (st k) (gradient f (x k))‖ ^ 2) ≤
          ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hg : gradient f (x k) = 0
        · have hx_eq : x (k + 1) = x k := by
            rw [htraj.step_eq k, hg, twoSidedLBFGSDir_zero, smul_zero, add_zero]
          simp [hg, hx_eq]
        · have hdesc : ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ < 0 :=
            htraj.descent hε hM k hg
          have hsw := (satisfiesStrongWolfe_line_iff_euclidean (hf (x k))
            (hf (x k + α k • twoSidedLBFGSDir (st k) (gradient f (x k)))) hdesc.le).mp
            (htraj.strongWolfe k)
          have harm : f (x (k + 1)) ≤ f (x k) +
              c₁ * α k * ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ := by
            rw [htraj.step_eq k]
            exact hsw.2.1
          have hcurv : c₂ * ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ≤
              ⟪gradient f (x (k + 1)), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ := by
            rw [htraj.step_eq k]
            have hlow := (abs_le.mp hsw.2.2).1
            linarith
          have hlip_k : ‖gradient f (x (k + 1)) - gradient f (x k)‖ ≤
              β * ‖x (k + 1) - x k‖ :=
            hlip.norm_sub_le (hsub_mem (k + 1)) (hsub_mem k)
          exact Optimization.zoutendijk_step_le hc₁ hc₂ hlip.beta_pos (htraj.step_pos k)
            (htraj.step_eq k) hdesc harm hcurv hlip_k
      _ = f (x 0) - f (x N) := Finset.sum_range_sub' (fun k ↦ f (x k)) N
  rw [← Finset.mul_sum] at hsum
  have hC_nn : 0 ≤ β / (c₁ * (1 - c₂)) :=
    div_nonneg hlip.beta_pos.le (mul_pos hc₁ (sub_pos.mpr hc₂)).le
  have hmul := mul_le_mul_of_nonneg_left hsum hC_nn
  have hinv : (β / (c₁ * (1 - c₂))) * (c₁ * (1 - c₂) / β) = 1 := by
    field_simp [hc₁.ne', (sub_pos.mpr hc₂).ne', hlip.beta_pos.ne']
  rwa [← mul_assoc, hinv, one_mul] at hmul

/-- Summability of the Zoutendijk series along any Two-Sided L-BFGS trajectory on a bounded
initial sublevel set. -/
theorem IsTwoSidedLBFGSTrajectory.summable_zoutendijk {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : Differentiable ℝ f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hε : 0 < ε) (hM : 0 < M)
    (hbdd : HasBoundedLevelSet f (x 0))
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) :
    Summable (fun k ↦
      ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ^ 2 /
        ‖twoSidedLBFGSDir (st k) (gradient f (x k))‖ ^ 2) := by
  obtain ⟨fStar, hfStar⟩ := hbdd.exists_lowerBound hf.continuous
  have hsub_mem := (htraj.antitone_objective hf hc₁ hε hM).2
  have hC_nn : 0 ≤ β / (c₁ * (1 - c₂)) :=
    div_nonneg hlip.beta_pos.le (mul_pos hc₁ (sub_pos.mpr hc₂)).le
  refine summable_of_sum_range_le (c := (β / (c₁ * (1 - c₂))) * (f (x 0) - fStar))
    (fun k ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun N ↦ ?_
  have hpart := htraj.sum_zoutendijk_le hf hc₁ hc₂ hε hM hlip N
  have hfN : fStar ≤ f (x N) := hfStar (x N) (hsub_mem N)
  exact hpart.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hfN _) hC_nn)

/-- Vanishing Zoutendijk limit along any Two-Sided L-BFGS trajectory on a bounded sublevel set. -/
theorem IsTwoSidedLBFGSTrajectory.tendsto_zoutendijk_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : Differentiable ℝ f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hε : 0 < ε) (hM : 0 < M)
    (hbdd : HasBoundedLevelSet f (x 0))
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) :
    Tendsto (fun k ↦
      ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ^ 2 /
        ‖twoSidedLBFGSDir (st k) (gradient f (x k))‖ ^ 2) atTop (𝓝 0) :=
  (htraj.summable_zoutendijk hf hc₁ hc₂ hε hM hbdd hlip).tendsto_atTop_zero

private lemma summable_norm_gradient_sq_of_diff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : Differentiable ℝ f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hε : 0 < ε) (hM : 0 < M)
    (hbdd : HasBoundedLevelSet f (x 0))
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) :
    Summable (fun k ↦ ‖gradient f (x k)‖ ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : ∀ k : ℕ, ‖gradient f (x k)‖ ^ 2 = 0 := fun k ↦ by
      simp [Subsingleton.elim (gradient f (x k)) 0]
    simpa only [hzero] using summable_zero
  · have : NeZero n := ⟨hn⟩
    have hzou := htraj.summable_zoutendijk hf hc₁ hc₂ hε hM hbdd hlip
    by_cases hεM : ε ≤ M
    · have hkappa_pos := twoSidedKappaMax_pos (n := n) (m := m)
        (Nat.one_le_of_lt (NeZero.pos n)) hε hεM
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (hzou.mul_left (twoSidedKappaMax n m ε M ^ 2))
      have hmul := mul_le_mul_of_nonneg_left
        (htraj.sq_inv_kappaMax_mul_norm_grad_sq_le hε hεM k) (sq_nonneg (twoSidedKappaMax n m ε M))
      have hcancel : twoSidedKappaMax n m ε M ^ 2 *
          ((1 / twoSidedKappaMax n m ε M) ^ 2 * ‖gradient f (x k)‖ ^ 2) =
          ‖gradient f (x k)‖ ^ 2 := by field_simp [hkappa_pos.ne']
      linarith
    · have hnever : ∀ j : ℕ, ¬ InTwoSidedEnvelope ε M
          (x (j + 1) - x j).ofLp (gradient f (x (j + 1)) - gradient f (x j)).ofLp :=
        fun j hacc ↦ hεM (hacc.eps_le_M hε)
      have hterm : ∀ k : ℕ,
          ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ^ 2 /
            ‖twoSidedLBFGSDir (st k) (gradient f (x k))‖ ^ 2 = ‖gradient f (x k)‖ ^ 2 := by
        intro k
        have hst_k := htraj.eq_init_of_never_accepted k fun j _ ↦ hnever j
        have hdir_k : twoSidedLBFGSDir (st k) (gradient f (x k)) = -(gradient f (x k)) := by
          rw [hst_k, twoSidedLBFGSDir_eq_neg_mulVec, twoSidedLBFGSInvMatrix_init,
            Matrix.one_mulVec]; rfl
        rw [hdir_k, inner_neg_right, norm_neg, neg_sq, real_inner_self_eq_norm_sq]
        by_cases hgn : ‖gradient f (x k)‖ = 0
        · simp [hgn]
        · field_simp [hgn]
      simp_rw [← hterm]
      exact hzou

/-- Global gradient-squared summability `Summable (fun k ↦ ‖gradient f (x k)‖ ^ 2)` for
Two-Sided L-BFGS under Strong Wolfe, bounded sublevel set, and sublevel Lipschitz gradient. -/
theorem summable_norm_gradient_sq_of_twoSidedLBFGS {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : ContDiff ℝ 1 f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hε : 0 < ε) (hM : 0 < M)
    (hbdd : HasBoundedLevelSet f (x 0))
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) :
    Summable (fun k ↦ ‖gradient f (x k)‖ ^ 2) :=
  summable_norm_gradient_sq_of_diff (hf.differentiable one_ne_zero) htraj hc₁ hc₂ hε hM hbdd hlip

/-- Differentiable-objective variant of asymptotic global convergence for Two-Sided L-BFGS:
requires only `Differentiable ℝ f` together with `HasBoundedLevelSet` and `HasLipschitzGradientOn`.
-/
theorem tendsto_norm_gradient_zero_of_twoSidedLBFGS_of_differentiable {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : Differentiable ℝ f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hε : 0 < ε) (hM : 0 < M)
    (hbdd : HasBoundedLevelSet f (x 0))
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖gradient f (x k)‖ ^ 2) atTop (𝓝 0) :=
    (summable_norm_gradient_sq_of_diff hf htraj hc₁ hc₂ hε hM hbdd hlip).tendsto_atTop_zero
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Asymptotic global convergence of Two-Sided L-BFGS to first-order stationarity:
`lim_{k → ∞} ‖∇f(x_k)‖ = 0` for any `C^1` objective with bounded sublevel set and sublevel
Lipschitz-continuous gradient under Strong Wolfe parameters `0 < c₁` and `c₂ < 1` (covering in
particular `0 < c₁ < c₂ < 1`). -/
theorem tendsto_norm_gradient_zero_of_twoSidedLBFGS {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : ContDiff ℝ 1 f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hε : 0 < ε) (hM : 0 < M)
    (hbdd : HasBoundedLevelSet f (x 0))
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_gradient_zero_of_twoSidedLBFGS_of_differentiable
    (hf.differentiable one_ne_zero) htraj hc₁ hc₂ hε hM hbdd hlip

/-- Vector-valued asymptotic stationarity `lim_{k → ∞} ∇f(x_k) = 0` for Two-Sided L-BFGS. -/
theorem tendsto_gradient_zero_of_twoSidedLBFGS {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε M c₁ c₂ β : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {st : ℕ → TwoSidedLBFGSState n}
    (hf : ContDiff ℝ 1 f)
    (htraj : IsTwoSidedLBFGSTrajectory f m ε M c₁ c₂ x α st)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hε : 0 < ε) (hM : 0 < M)
    (hbdd : HasBoundedLevelSet f (x 0))
    (hlip : HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β) :
    Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_gradient_zero_of_twoSidedLBFGS hf htraj hc₁ hc₂ hε hM hbdd hlip)

end GlobalConvergenceAnalysis

/-! ### 4. Smooth `C^∞` Algorithm 3 Trajectory Counterexample for Intermediate Claims -/

section TrajectoryCounterexample

private noncomputable def erratum2ZStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![203 / 2, 1 / 20]
private noncomputable def erratum2C0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
private noncomputable def erratum2C1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def erratum2C2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![101, -10]
private noncomputable def erratum2G0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
private noncomputable def erratum2G1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10]
private noncomputable def erratum2G2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1 / 2, -201 / 20]

private noncomputable def erratum2Bump (c : EuclideanSpace ℝ (Fin 2)) : ContDiffBump c :=
  ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

private noncomputable def erratum2BaseQuad (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖z - erratum2ZStar‖ ^ 2

private noncomputable def erratum2Affine (c g : EuclideanSpace ℝ (Fin 2)) (v : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v - erratum2BaseQuad c) + ⟪g - (c - erratum2ZStar), z - c⟫_ℝ

private noncomputable def erratum2BumpObjective (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  erratum2BaseQuad z +
    (erratum2Bump erratum2C0 z) * erratum2Affine erratum2C0 erratum2G0 100 z +
    (erratum2Bump erratum2C1 z) * erratum2Affine erratum2C1 erratum2G1 50 z +
    (erratum2Bump erratum2C2 z) * erratum2Affine erratum2C2 erratum2G2 20 z

private noncomputable def erratum2TrajX : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => erratum2C0
  | 1 => erratum2C1
  | 2 => erratum2C2
  | k + 3 => erratum2ZStar + (-((1 / 2 : ℝ) ^ (k + 1))) • WithLp.toLp 2 ![1, 0]

private noncomputable def erratum2TrajAlpha : ℕ → ℝ
  | 0 => 1
  | 1 => 101
  | 2 => 201
  | 3 => 1 / 202
  | _ + 4 => 1 / 2

private lemma hasGradientAt_erratum2BaseQuad (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt erratum2BaseQuad (z - erratum2ZStar) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - erratum2ZStar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) z :=
    (hasFDerivAt_id z).sub_const erratum2ZStar
  have hsq := ((hasStrictFDerivAt_norm_sq (z - erratum2ZStar)).hasFDerivAt.comp z
    hsub).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (((2 : ℕ) • innerSL ℝ (z - erratum2ZStar)).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (z - erratum2ZStar) := by
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
      id_eq, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  exact heq ▸ hsq

private lemma hasGradientAt_erratum2Affine (c g : EuclideanSpace ℝ (Fin 2)) (v : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (erratum2Affine c g v) (g - (c - erratum2ZStar)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ v - erratum2BaseQuad c)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    hasFDerivAt_const (v - erratum2BaseQuad c) z
  have hid := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    (g - (c - erratum2ZStar))).hasFDerivAt (x := z - c)
  have hadd := h0.fun_add (hid.comp z ((hasFDerivAt_id z).sub_const c))
  have hdual : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g - (c - erratum2ZStar))).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g - (c - erratum2ZStar)) := by
    ext w; simp
  exact hdual ▸ hadd

private lemma contDiff_erratum2BumpObjective : ContDiff ℝ ∞ erratum2BumpObjective := by
  have hbase : ContDiff ℝ ∞ erratum2BaseQuad := by
    have heq : erratum2BaseQuad = fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪z - erratum2ZStar, z - erratum2ZStar⟫_ℝ := by
      ext z; rw [erratum2BaseQuad, real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiff_const.mul
      ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
  have haff : ∀ c g v, ContDiff ℝ ∞ (erratum2Affine c g v) := fun _ _ _ ↦
    contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
  unfold erratum2BumpObjective
  exact ((hbase.add (((erratum2Bump erratum2C0).contDiff (n := ⊤)).mul (haff _ _ _))).add
    (((erratum2Bump erratum2C1).contDiff (n := ⊤)).mul (haff _ _ _))).add
    (((erratum2Bump erratum2C2).contDiff (n := ⊤)).mul (haff _ _ _))

private lemma dist_ge_abs_coord_sub {u v : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) :
    |u i - v i| ≤ dist u v := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (abs_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (u j) (v j))) (Finset.mem_univ i)
  simpa [Real.dist_eq, sq_abs] using hle

private lemma erratum2Bump_eventuallyZero_of_dist {c x : EuclideanSpace ℝ (Fin 2)}
    (hdist : (2 / 3 : ℝ) < dist x c) :
    (erratum2Bump c : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 := by
  refine Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball x (1 / 3), Metric.ball_mem_nhds x (by norm_num), fun z hz ↦ ?_⟩
  have hz_lt : dist z x < 1 / 3 := Metric.mem_ball.mp hz
  have htri : dist x c ≤ dist x z + dist z c := dist_triangle x z c
  rw [dist_comm x z] at htri
  have hrout : (erratum2Bump c).rOut = 1 / 3 := rfl
  exact (erratum2Bump c).zero_of_le_dist (by rw [hrout]; linarith)

private lemma erratum2BumpObjective_at_c0 :
    erratum2BumpObjective erratum2C0 = 100 ∧
      gradient erratum2BumpObjective erratum2C0 = erratum2G0 := by
  have hd01 : (2 / 3 : ℝ) < dist erratum2C0 erratum2C1 :=
    lt_of_lt_of_le (by norm_num [erratum2C0, erratum2C1] :
      (2 / 3 : ℝ) < |erratum2C0 0 - erratum2C1 0|) (dist_ge_abs_coord_sub 0)
  have hd02 : (2 / 3 : ℝ) < dist erratum2C0 erratum2C2 :=
    lt_of_lt_of_le (by norm_num [erratum2C0, erratum2C2] :
      (2 / 3 : ℝ) < |erratum2C0 0 - erratum2C2 0|) (dist_ge_abs_coord_sub 0)
  have hev : erratum2BumpObjective =ᶠ[𝓝 erratum2C0]
      fun z ↦ erratum2BaseQuad z + erratum2Affine erratum2C0 erratum2G0 100 z := by
    filter_upwards [(erratum2Bump erratum2C0).eventuallyEq_one,
      erratum2Bump_eventuallyZero_of_dist hd01, erratum2Bump_eventuallyZero_of_dist hd02]
      with z hz0 hz1 hz2
    simp [erratum2BumpObjective, hz0, hz1, hz2]
  refine ⟨by rw [hev.eq_of_nhds]; simp [erratum2Affine], ?_⟩
  have hg := (hasGradientAt_erratum2BaseQuad erratum2C0).hasFDerivAt.fun_add
    (hasGradientAt_erratum2Affine erratum2C0 erratum2G0 100 erratum2C0).hasFDerivAt
  have hsum : (erratum2C0 - erratum2ZStar) + (erratum2G0 - (erratum2C0 - erratum2ZStar)) =
      erratum2G0 := by abel
  rw [← map_add, hsum] at hg
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hg.congr_of_eventuallyEq hev).hasGradientAt.gradient

private lemma erratum2BumpObjective_at_c1 :
    erratum2BumpObjective erratum2C1 = 50 ∧
      gradient erratum2BumpObjective erratum2C1 = erratum2G1 := by
  have hd10 : (2 / 3 : ℝ) < dist erratum2C1 erratum2C0 :=
    lt_of_lt_of_le (by norm_num [erratum2C0, erratum2C1] :
      (2 / 3 : ℝ) < |erratum2C1 0 - erratum2C0 0|) (dist_ge_abs_coord_sub 0)
  have hd12 : (2 / 3 : ℝ) < dist erratum2C1 erratum2C2 :=
    lt_of_lt_of_le (by norm_num [erratum2C1, erratum2C2] :
      (2 / 3 : ℝ) < |erratum2C1 0 - erratum2C2 0|) (dist_ge_abs_coord_sub 0)
  have hev : erratum2BumpObjective =ᶠ[𝓝 erratum2C1]
      fun z ↦ erratum2BaseQuad z + erratum2Affine erratum2C1 erratum2G1 50 z := by
    filter_upwards [erratum2Bump_eventuallyZero_of_dist hd10,
      (erratum2Bump erratum2C1).eventuallyEq_one, erratum2Bump_eventuallyZero_of_dist hd12]
      with z hz0 hz1 hz2
    simp [erratum2BumpObjective, hz0, hz1, hz2]
  refine ⟨by rw [hev.eq_of_nhds]; simp [erratum2Affine], ?_⟩
  have hg := (hasGradientAt_erratum2BaseQuad erratum2C1).hasFDerivAt.fun_add
    (hasGradientAt_erratum2Affine erratum2C1 erratum2G1 50 erratum2C1).hasFDerivAt
  have hsum : (erratum2C1 - erratum2ZStar) + (erratum2G1 - (erratum2C1 - erratum2ZStar)) =
      erratum2G1 := by abel
  rw [← map_add, hsum] at hg
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hg.congr_of_eventuallyEq hev).hasGradientAt.gradient

private lemma erratum2BumpObjective_at_c2 :
    erratum2BumpObjective erratum2C2 = 20 ∧
      gradient erratum2BumpObjective erratum2C2 = erratum2G2 := by
  have hd20 : (2 / 3 : ℝ) < dist erratum2C2 erratum2C0 :=
    lt_of_lt_of_le (by norm_num [erratum2C0, erratum2C2] :
      (2 / 3 : ℝ) < |erratum2C2 0 - erratum2C0 0|) (dist_ge_abs_coord_sub 0)
  have hd21 : (2 / 3 : ℝ) < dist erratum2C2 erratum2C1 :=
    lt_of_lt_of_le (by norm_num [erratum2C1, erratum2C2] :
      (2 / 3 : ℝ) < |erratum2C2 0 - erratum2C1 0|) (dist_ge_abs_coord_sub 0)
  have hev : erratum2BumpObjective =ᶠ[𝓝 erratum2C2]
      fun z ↦ erratum2BaseQuad z + erratum2Affine erratum2C2 erratum2G2 20 z := by
    filter_upwards [erratum2Bump_eventuallyZero_of_dist hd20,
      erratum2Bump_eventuallyZero_of_dist hd21, (erratum2Bump erratum2C2).eventuallyEq_one]
      with z hz0 hz1 hz2
    simp [erratum2BumpObjective, hz0, hz1, hz2]
  refine ⟨by rw [hev.eq_of_nhds]; simp [erratum2Affine], ?_⟩
  have hg := (hasGradientAt_erratum2BaseQuad erratum2C2).hasFDerivAt.fun_add
    (hasGradientAt_erratum2Affine erratum2C2 erratum2G2 20 erratum2C2).hasFDerivAt
  have hsum : (erratum2C2 - erratum2ZStar) + (erratum2G2 - (erratum2C2 - erratum2ZStar)) =
      erratum2G2 := by abel
  rw [← map_add, hsum] at hg
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (hg.congr_of_eventuallyEq hev).hasGradientAt.gradient

private lemma erratum2TrajX_mem_closedBall_zStar (m : ℕ) :
    erratum2TrajX (m + 3) ∈ Metric.closedBall erratum2ZStar (1 / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  dsimp [erratum2TrajX]
  rw [add_sub_cancel_left, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1))]
  have he0_norm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_two]
  rw [he0_norm, mul_one, pow_succ]
  linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := m)]

private lemma erratum2BumpObjective_on_closedBall_zStar {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.closedBall erratum2ZStar (1 / 2)) :
    erratum2BumpObjective z = (1 / 2 : ℝ) * ‖z - erratum2ZStar‖ ^ 2 ∧
      gradient erratum2BumpObjective z = z - erratum2ZStar := by
  have hdz : dist z erratum2ZStar ≤ 1 / 2 := Metric.mem_closedBall.mp hz
  have hd_c0 : (203 / 2 : ℝ) ≤ dist erratum2ZStar erratum2C0 :=
    le_trans (by norm_num [erratum2ZStar, erratum2C0]) (dist_ge_abs_coord_sub 0)
  have hd_c1 : (201 / 2 : ℝ) ≤ dist erratum2ZStar erratum2C1 :=
    le_trans (by norm_num [erratum2ZStar, erratum2C1]) (dist_ge_abs_coord_sub 0)
  have hd_c2 : (201 / 20 : ℝ) ≤ dist erratum2ZStar erratum2C2 :=
    le_trans (by norm_num [erratum2ZStar, erratum2C2]) (dist_ge_abs_coord_sub 1)
  have htri0 := dist_triangle erratum2ZStar z erratum2C0
  have htri1 := dist_triangle erratum2ZStar z erratum2C1
  have htri2 := dist_triangle erratum2ZStar z erratum2C2
  rw [dist_comm erratum2ZStar z] at htri0 htri1 htri2
  have hev : erratum2BumpObjective =ᶠ[𝓝 z] erratum2BaseQuad := by
    filter_upwards [erratum2Bump_eventuallyZero_of_dist (c := erratum2C0) (by linarith),
      erratum2Bump_eventuallyZero_of_dist (c := erratum2C1) (by linarith),
      erratum2Bump_eventuallyZero_of_dist (c := erratum2C2) (by linarith)] with w hw0 hw1 hw2
    simp [erratum2BumpObjective, hw0, hw1, hw2]
  exact ⟨hev.eq_of_nhds, ((hasGradientAt_erratum2BaseQuad z).congr_of_eventuallyEq hev).gradient⟩

private lemma erratum2BumpObjective_outside_ball {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 200 ≤ ‖z - erratum2ZStar‖) :
    erratum2BumpObjective z = (1 / 2 : ℝ) * ‖z - erratum2ZStar‖ ^ 2 := by
  have hzStar_norm : ‖erratum2ZStar‖ ≤ 102 := by
    have hsq : ‖erratum2ZStar‖ ^ 2 ≤ 102 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num [erratum2ZStar, Fin.sum_univ_two]
    nlinarith [norm_nonneg erratum2ZStar]
  have hc1_norm : ‖erratum2C1 - erratum2ZStar‖ ≤ 101 := by
    have hsq : ‖erratum2C1 - erratum2ZStar‖ ^ 2 ≤ 101 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num [erratum2C1, erratum2ZStar, Fin.sum_univ_two]
    nlinarith [norm_nonneg (erratum2C1 - erratum2ZStar)]
  have hc2_norm : ‖erratum2C2 - erratum2ZStar‖ ≤ 11 := by
    have hsq : ‖erratum2C2 - erratum2ZStar‖ ^ 2 ≤ 11 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num [erratum2C2, erratum2ZStar, Fin.sum_univ_two]
    nlinarith [norm_nonneg (erratum2C2 - erratum2ZStar)]
  have hd0 : (1 / 3 : ℝ) ≤ dist z erratum2C0 := by
    rw [dist_eq_norm]
    have h : z - erratum2ZStar = (z - erratum2C0) - erratum2ZStar := by
      ext i; fin_cases i <;> simp [erratum2C0]
    linarith [h ▸ norm_sub_le (z - erratum2C0) erratum2ZStar]
  have hd1 : (1 / 3 : ℝ) ≤ dist z erratum2C1 := by
    rw [dist_eq_norm]
    have h := norm_add_le (z - erratum2C1) (erratum2C1 - erratum2ZStar)
    rw [sub_add_sub_cancel] at h; linarith
  have hd2 : (1 / 3 : ℝ) ≤ dist z erratum2C2 := by
    rw [dist_eq_norm]
    have h := norm_add_le (z - erratum2C2) (erratum2C2 - erratum2ZStar)
    rw [sub_add_sub_cancel] at h; linarith
  rw [erratum2BumpObjective, (erratum2Bump erratum2C0).zero_of_le_dist hd0,
    (erratum2Bump erratum2C1).zero_of_le_dist hd1,
    (erratum2Bump erratum2C2).zero_of_le_dist hd2]
  simp [erratum2BaseQuad]

private lemma bfgsInvUpdate_one_self_self_gc {n : ℕ} {s : Fin n → ℝ} (hs : s ≠ 0) :
    Optimization.bfgsInvUpdate (1 : Matrix (Fin n) (Fin n) ℝ) s s = 1 := by
  have hss : s ⬝ᵥ s ≠ 0 :=
    (by simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := s)).mpr hs :
      0 < s ⬝ᵥ s).ne'
  rw [Optimization.bfgsInvUpdate_eq_add_rankTwo, Matrix.one_mulVec, Matrix.vecMul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  field_simp [hss]
  ring

/-- Full `C^∞` non-convex Strong-Wolfe Two-Sided L-BFGS trajectory counterexample to the
intermediate potential and eigenvalue-interval claims (`ψ(H_{k+1}) ≤ C*` and
`λ_i(H_{k+1}) ∈ [m₁, M₁]`): every standing hypothesis of the uniform conditioning and global
convergence theorems holds (`ContDiff ℝ ∞ f`, bounded sublevel set, sublevel Lipschitz gradient,
`0 < c₁ < c₂ < 1`, `m = 2, ε = 1, M = 101`, `∀ k, gradient f (x k) ≠ 0`, non-convexity
`f (x 1) < f (x 0) + ⟪∇f(x 0), x 1 - x 0⟫`, accepted updates and a skipped update at `k = 1`), at
`k = 3` we have `(st 3).pairs.length = 2` and `twoSidedLBFGSInvMatrix (st 3) = Matrix.diagonal
![101, 1]` with `ψ(H_3) > C*(2, 2, 1, 101)` and `λ_max(H_3) > M₁(2, 2, 1, 101)`, while the
headline condition number bound `κ₂(H_k) ≤ κ_max` and global convergence `‖∇f(x k)‖ → 0` both
remain valid. -/
theorem erratum2_trajectory_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ)
      (st : ℕ → TwoSidedLBFGSState 2) (β : ℝ),
      ContDiff ℝ ∞ f ∧
      f (x 1) < f (x 0) + ⟪gradient f (x 0), x 1 - x 0⟫_ℝ ∧
      IsTwoSidedLBFGSTrajectory f 2 1 101 (1 / 10) (9 / 10) x α st ∧
      HasBoundedLevelSet f (x 0) ∧
      HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β ∧
      (∀ k : ℕ, gradient f (x k) ≠ 0) ∧
      st 2 = st 1 ∧
      (st 3).pairs.length = 2 ∧
      twoSidedLBFGSInvMatrix (st 3) = Matrix.diagonal ![101, 1] ∧
      traceDetBoundCStar 2 2 1 101 < byrdNocedalPsi (twoSidedLBFGSInvMatrix (st 3)) ∧
      (∃ hH3 : (twoSidedLBFGSInvMatrix (st 3)).PosDef,
        twoSidedUpperRoot 2 2 1 101 < hH3.isHermitian.isSymm.maxEigenvalue) ∧
      (∀ k : ℕ, (twoSidedLBFGSInvMatrix (st k)).l2CondNumber ≤ twoSidedKappaMax 2 2 1 101) ∧
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := erratum2BumpObjective
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := erratum2TrajX
  let α : ℕ → ℝ := erratum2TrajAlpha
  let st : ℕ → TwoSidedLBFGSState 2 :=
    Nat.rec (twoSidedLBFGSInit 2) fun k stk ↦
      twoSidedLBFGSUpdateBuffer 2 1 101 stk
        (x (k + 1) - x k).ofLp (gradient f (x (k + 1)) - gradient f (x k)).ofLp
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hf_cd : ContDiff ℝ ∞ f := contDiff_erratum2BumpObjective
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by simp)
  have hf0 : f (x 0) = 100 ∧ gradient f (x 0) = erratum2G0 := erratum2BumpObjective_at_c0
  have hf1 : f (x 1) = 50 ∧ gradient f (x 1) = erratum2G1 := erratum2BumpObjective_at_c1
  have hf2 : f (x 2) = 20 ∧ gradient f (x 2) = erratum2G2 := erratum2BumpObjective_at_c2
  have hfx_tail : ∀ m : ℕ, f (x (m + 3)) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 ∧
      gradient f (x (m + 3)) = (-((1 / 2 : ℝ) ^ (m + 1))) • e₀ := by
    intro m
    obtain ⟨hval, hgrad⟩ := erratum2BumpObjective_on_closedBall_zStar
      (erratum2TrajX_mem_closedBall_zStar m)
    have hdiff_eq : x (m + 3) - erratum2ZStar = (-((1 / 2 : ℝ) ^ (m + 1))) • e₀ := by
      dsimp [x, erratum2TrajX, e₀]; exact add_sub_cancel_left _ _
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; norm_num [e₀, Fin.sum_univ_two]
    rw [hdiff_eq] at hval hgrad
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one] at hval
    exact ⟨hval, hgrad⟩
  have hg_ne : ∀ k : ℕ, gradient f (x k) ≠ 0 := by
    intro k
    match k with
    | 0 =>
      rw [hf0.2]; intro h; have h0 := congr_fun (congrArg WithLp.ofLp h) 0
      norm_num [erratum2G0] at h0
    | 1 =>
      rw [hf1.2]; intro h; have h1 := congr_fun (congrArg WithLp.ofLp h) 1
      norm_num [erratum2G1] at h1
    | 2 =>
      rw [hf2.2]; intro h; have h0 := congr_fun (congrArg WithLp.ofLp h) 0
      norm_num [erratum2G2] at h0
    | m + 3 =>
      rw [(hfx_tail m).2]; intro h; have h0 := congr_fun (congrArg WithLp.ofLp h) 0
      norm_num [PiLp.smul_apply, e₀] at h0
  have hst0 : st 0 = twoSidedLBFGSInit 2 := rfl
  let s₀ : Fin 2 → ℝ := ![1, 0]
  let y₀ : Fin 2 → ℝ := ![1, 10]
  have hs0_eq : (x 1 - x 0).ofLp = s₀ := by
    ext i; fin_cases i <;> norm_num [x, erratum2TrajX, erratum2C0, erratum2C1, s₀]
  have hy0_eq : (gradient f (x 1) - gradient f (x 0)).ofLp = y₀ := by
    rw [hf1.2, hf0.2]; ext i; fin_cases i <;> norm_num [erratum2G0, erratum2G1, y₀]
  have henv0 : InTwoSidedEnvelope 1 101 s₀ y₀ := by
    refine ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num [s₀] at h0, ?_, ?_⟩ <;>
      norm_num [s₀, y₀, dotProduct, Fin.sum_univ_two]
  have hst1 : st 1 = ⟨[(s₀, y₀)], 1 / 101⟩ := by
    change twoSidedLBFGSUpdateBuffer 2 1 101 (st 0) _ _ = _
    rw [hst0, hs0_eq, hy0_eq, twoSidedLBFGSUpdateBuffer_of_inEnvelope 2 _ henv0]
    simp [Optimization.lbfgsPushPair_def, orenSpedicatoFactor_def, s₀, y₀, dotProduct,
      Fin.sum_univ_two]; norm_num
  have hH1 : twoSidedLBFGSInvMatrix (st 1) =
      Matrix.of ![![201 / 101, -10 / 101], ![-10 / 101, 1 / 101]] := by
    rw [hst1, twoSidedLBFGSInvMatrix_def, Optimization.lbfgsInvMatrix_cons,
      Optimization.lbfgsInvMatrix_nil]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Optimization.bfgsInvUpdate_apply, Matrix.smul_apply, Matrix.one_apply, s₀, y₀,
        vecMul, mulVec, dotProduct, Fin.sum_univ_two]
  have hs1_not : ¬ InTwoSidedEnvelope 1 101 (x 2 - x 1).ofLp
      (gradient f (x 2) - gradient f (x 1)).ofLp := by
    rw [hf2.2, hf1.2]; rintro ⟨_, hlo, _⟩
    norm_num [x, erratum2TrajX, erratum2C1, erratum2C2, erratum2G1, erratum2G2, dotProduct,
      Fin.sum_univ_two] at hlo
  have hst2 : st 2 = st 1 := twoSidedLBFGSUpdateBuffer_of_not_inEnvelope 2 (st 1) hs1_not
  let s₂ : Fin 2 → ℝ := ![0, 201 / 20]
  have hs2_eq : (x 3 - x 2).ofLp = s₂ := by
    ext i; fin_cases i <;> norm_num [x, erratum2TrajX, erratum2C2, erratum2ZStar, s₂]
  have hy2_eq : (gradient f (x 3) - gradient f (x 2)).ofLp = s₂ := by
    rw [(hfx_tail 0).2, hf2.2]; ext i; fin_cases i <;> norm_num [erratum2G2, e₀, s₂]
  have henv2 : InTwoSidedEnvelope 1 101 s₂ s₂ := by
    refine ⟨fun h ↦ by have h1 := congr_fun h 1; norm_num [s₂] at h1, ?_, ?_⟩ <;>
      norm_num [s₂, dotProduct, Fin.sum_univ_two]
  have hst3 : st 3 = ⟨[(s₂, s₂), (s₀, y₀)], 1⟩ := by
    change twoSidedLBFGSUpdateBuffer 2 1 101 (st 2) _ _ = _
    rw [hs2_eq, hy2_eq, twoSidedLBFGSUpdateBuffer_of_inEnvelope 2 _ henv2, hst2, hst1]
    simp only [Optimization.lbfgsPushPair_def, List.take_succ_cons, List.take_zero]
    congr 1; norm_num [orenSpedicatoFactor_def, s₂, dotProduct, Fin.sum_univ_two]
  have hlen3 : (st 3).pairs.length = 2 := by rw [hst3]; rfl
  have hH3 : twoSidedLBFGSInvMatrix (st 3) = Matrix.diagonal ![101, 1] := by
    rw [hst3, twoSidedLBFGSInvMatrix_def, one_smul, Optimization.lbfgsInvMatrix_cons,
      Optimization.lbfgsInvMatrix_cons, Optimization.lbfgsInvMatrix_nil]
    have h1 : Optimization.bfgsInvUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) s₀ y₀ =
        Matrix.of ![![101, -10], ![-10, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Optimization.bfgsInvUpdate_apply, s₀, y₀, vecMul, dotProduct, Fin.sum_univ_two]
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Optimization.bfgsInvUpdate_apply, s₂, vecMul, dotProduct, Fin.sum_univ_two]
  have hst_tail : ∀ m : ℕ,
      (st (m + 4)).pairs =
        [((x (m + 4) - x (m + 3)).ofLp, (x (m + 4) - x (m + 3)).ofLp),
         ((x (m + 3) - x (m + 2)).ofLp, (x (m + 3) - x (m + 2)).ofLp)] ∧
      (st (m + 4)).gamma = 1 ∧ twoSidedLBFGSInvMatrix (st (m + 4)) = 1 := by
    intro m
    induction m with
    | zero =>
      have hs3_eq : (x 4 - x 3).ofLp = ((1 / 4 : ℝ) • e₀).ofLp := by
        ext i; fin_cases i <;> norm_num [x, erratum2TrajX, erratum2ZStar, e₀]
      have hy3_eq : (gradient f (x 4) - gradient f (x 3)).ofLp = (x 4 - x 3).ofLp := by
        rw [(hfx_tail 1).2, (hfx_tail 0).2]
        ext i; fin_cases i <;> norm_num [x, erratum2TrajX, erratum2ZStar, e₀]
      have hs3_ne : (x 4 - x 3).ofLp ≠ 0 := by
        rw [hs3_eq]; intro h0; have h := congr_fun h0 0; norm_num [e₀] at h
      have hss3_pos : 0 < (x 4 - x 3).ofLp ⬝ᵥ (x 4 - x 3).ofLp :=
        by simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hs3_ne
      have henv3 : InTwoSidedEnvelope 1 101 (x 4 - x 3).ofLp
          (gradient f (x 4) - gradient f (x 3)).ofLp := by
        rw [hy3_eq, inTwoSidedEnvelope_iff, div_self hss3_pos.ne']
        exact ⟨hs3_ne, by norm_num, by norm_num⟩
      have hst4 : st 4 = ⟨[((x 4 - x 3).ofLp, (x 4 - x 3).ofLp), (s₂, s₂)], 1⟩ := by
        change twoSidedLBFGSUpdateBuffer 2 1 101 (st 3) _ _ = _
        rw [twoSidedLBFGSUpdateBuffer_of_inEnvelope 2 _ henv3, hy3_eq, hst3,
          Optimization.lbfgsPushPair_def, List.take_succ_cons, List.take_succ_cons, List.take_zero,
          orenSpedicatoFactor_def, div_self hss3_pos.ne']
      simp only [Nat.zero_add]
      refine ⟨by rw [hst4, hs2_eq], by rw [hst4], ?_⟩
      rw [hst4, twoSidedLBFGSInvMatrix_def, one_smul, Optimization.lbfgsInvMatrix_cons,
        Optimization.lbfgsInvMatrix_cons, Optimization.lbfgsInvMatrix_nil,
        bfgsInvUpdate_one_self_self_gc henv2.1, bfgsInvUpdate_one_self_self_gc hs3_ne]
    | succ m ih =>
      obtain ⟨hpairs_m, _, _⟩ := ih
      have hstep_eq : (x (m + 5) - x (m + 4)).ofLp = ((1 / 2 : ℝ) ^ (m + 3)) • e₀.ofLp := by
        ext i; dsimp [x, erratum2TrajX]; rw [add_sub_add_left_eq_sub]
        fin_cases i <;> simp [e₀, pow_succ]; ring
      have hgrad_eq : (gradient f (x (m + 5)) - gradient f (x (m + 4))).ofLp =
          (x (m + 5) - x (m + 4)).ofLp := by
        rw [(hfx_tail (m + 2)).2, (hfx_tail (m + 1)).2]
        ext i; dsimp [x, erratum2TrajX]; rw [add_sub_add_left_eq_sub]
      have hs_ne : (x (m + 5) - x (m + 4)).ofLp ≠ 0 := by
        rw [hstep_eq]; intro h0; have h := congr_fun h0 0; norm_num [e₀] at h
      have hss_pos : 0 < (x (m + 5) - x (m + 4)).ofLp ⬝ᵥ (x (m + 5) - x (m + 4)).ofLp :=
        by simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hs_ne
      have henv_m : InTwoSidedEnvelope 1 101 (x (m + 5) - x (m + 4)).ofLp
          (gradient f (x (m + 5)) - gradient f (x (m + 4))).ofLp := by
        rw [hgrad_eq, inTwoSidedEnvelope_iff, div_self hss_pos.ne']
        exact ⟨hs_ne, by norm_num, by norm_num⟩
      have hprev_ne : (x (m + 4) - x (m + 3)).ofLp ≠ 0 := by
        intro h0; have h := congr_fun h0 0
        dsimp [x, erratum2TrajX] at h; rw [add_sub_add_left_eq_sub] at h
        norm_num [pow_succ, e₀] at h
        exact (pow_ne_zero m (by norm_num) : (1 / 2 : ℝ) ^ m ≠ 0) (by linarith)
      have hst_next : st (m + 5) = ⟨[((x (m + 5) - x (m + 4)).ofLp, (x (m + 5) - x (m + 4)).ofLp),
          ((x (m + 4) - x (m + 3)).ofLp, (x (m + 4) - x (m + 3)).ofLp)], 1⟩ := by
        change twoSidedLBFGSUpdateBuffer 2 1 101 (st (m + 4)) _ _ = _
        rw [twoSidedLBFGSUpdateBuffer_of_inEnvelope 2 _ henv_m, hgrad_eq,
          Optimization.lbfgsPushPair_def, orenSpedicatoFactor_def, div_self hss_pos.ne']
        exact congrArg₂ TwoSidedLBFGSState.mk (by simp [hpairs_m]) rfl
      refine ⟨by rw [hst_next], by rw [hst_next], ?_⟩
      rw [hst_next, twoSidedLBFGSInvMatrix_def, one_smul, Optimization.lbfgsInvMatrix_cons,
        Optimization.lbfgsInvMatrix_cons, Optimization.lbfgsInvMatrix_nil,
        bfgsInvUpdate_one_self_self_gc hprev_ne, bfgsInvUpdate_one_self_self_gc hs_ne]
  have hdir : ∀ k : ℕ, twoSidedLBFGSDir (st k) (gradient f (x k)) =
      WithLp.toLp 2 (-(twoSidedLBFGSInvMatrix (st k) *ᵥ (gradient f (x k)).ofLp)) :=
    fun k ↦ twoSidedLBFGSDir_eq_neg_mulVec (st k) (gradient f (x k))
  have hstep : ∀ k : ℕ,
      x (k + 1) = x k + α k • twoSidedLBFGSDir (st k) (gradient f (x k)) := by
    intro k; rw [hdir k]
    match k with
    | 0 =>
      rw [hst0, twoSidedLBFGSInvMatrix_init, hf0.2]
      ext i; fin_cases i <;>
        norm_num [x, α, erratum2TrajX, erratum2TrajAlpha, erratum2C0, erratum2C1, erratum2G0]
    | 1 =>
      rw [hH1, hf1.2]; ext i; fin_cases i <;> norm_num [x, α, erratum2TrajX, erratum2TrajAlpha,
        erratum2C1, erratum2C2, erratum2G1, mulVec, dotProduct, Fin.sum_univ_two]
    | 2 =>
      rw [hst2, hH1, hf2.2]; ext i; fin_cases i <;> norm_num [x, α, erratum2TrajX,
        erratum2TrajAlpha, erratum2C2, erratum2ZStar, erratum2G2, mulVec, dotProduct,
        Fin.sum_univ_two]
    | 3 =>
      rw [hH3, (hfx_tail 0).2]; ext i; fin_cases i <;> norm_num [x, α, erratum2TrajX,
        erratum2TrajAlpha, erratum2ZStar, e₀, mulVec, dotProduct, Fin.sum_univ_two]
    | m + 4 =>
      rw [(hst_tail m).2.2, (hfx_tail (m + 1)).2, Matrix.one_mulVec]
      dsimp [x, α, erratum2TrajX, erratum2TrajAlpha, e₀]
      ext i; fin_cases i <;> simp [pow_succ]; ring
  have hsw : ∀ k : ℕ, Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ f (x k + t • twoSidedLBFGSDir (st k) (gradient f (x k))))
      (1 / 10) (9 / 10) (α k) := by
    intro k
    have hdir_le : ⟪gradient f (x k), twoSidedLBFGSDir (st k) (gradient f (x k))⟫_ℝ ≤ 0 := by
      rw [hdir k]
      match k with
      | 0 =>
        rw [hst0, twoSidedLBFGSInvMatrix_init, hf0.2, Matrix.one_mulVec, inner_eq_dotProduct_gc]
        norm_num [erratum2G0, dotProduct, Fin.sum_univ_two]
      | 1 =>
        rw [hH1, hf1.2, inner_eq_dotProduct_gc]
        norm_num [erratum2G1, mulVec, dotProduct, Fin.sum_univ_two]
      | 2 =>
        rw [hst2, hH1, hf2.2, inner_eq_dotProduct_gc]
        norm_num [erratum2G2, mulVec, dotProduct, Fin.sum_univ_two]
      | 3 =>
        rw [hH3, (hfx_tail 0).2, inner_eq_dotProduct_gc]
        norm_num [e₀, mulVec, dotProduct, Fin.sum_univ_two]
      | m + 4 =>
        rw [(hst_tail m).2.2, (hfx_tail (m + 1)).2, Matrix.one_mulVec, inner_eq_dotProduct_gc]
        simp only [dotProduct_neg, WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          e₀]
        norm_num [dotProduct, Fin.sum_univ_two]
    rw [satisfiesStrongWolfe_line_iff_euclidean (hf_diff (x k)) (hf_diff _) hdir_le, ← hstep k]
    match k with
    | 0 =>
      rw [hdir 0, hst0, twoSidedLBFGSInvMatrix_init, hf0.2, hf1.2, hf0.1, hf1.1, Matrix.one_mulVec]
      simp only [inner_eq_dotProduct_gc, erratum2G0, erratum2G1, α, erratum2TrajAlpha, dotProduct,
        Fin.sum_univ_two]; norm_num
    | 1 =>
      rw [hdir 1, hH1, hf1.2, hf2.2, hf1.1, hf2.1]
      simp only [inner_eq_dotProduct_gc, erratum2G1, erratum2G2, α, erratum2TrajAlpha]
      norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    | 2 =>
      rw [hdir 2, hst2, hH1, hf2.2, (hfx_tail 0).2, hf2.1, (hfx_tail 0).1]
      simp only [inner_eq_dotProduct_gc, erratum2G2, e₀, α, erratum2TrajAlpha]
      norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    | 3 =>
      rw [hdir 3, hH3, (hfx_tail 0).2, (hfx_tail 1).2, (hfx_tail 0).1, (hfx_tail 1).1]
      simp only [inner_eq_dotProduct_gc, e₀, α, erratum2TrajAlpha]
      norm_num [Matrix.diagonal_apply, mulVec, dotProduct, Fin.sum_univ_two]
    | m + 4 =>
      rw [hdir (m + 4), (hst_tail m).2.2, (hfx_tail (m + 1)).2, (hfx_tail (m + 2)).2,
        (hfx_tail (m + 1)).1, (hfx_tail (m + 2)).1, Matrix.one_mulVec]
      simp only [inner_eq_dotProduct_gc, dotProduct_neg, WithLp.ofLp_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, e₀, α, erratum2TrajAlpha]
      have hed : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
        norm_num [dotProduct, Fin.sum_univ_two]
      rw [hed]
      have hsq : ((1 / 2 : ℝ) ^ (m + 2 + 1)) ^ 2 =
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (m + 1 + 1)) ^ 2 := by rw [pow_succ]; ring
      have hpm : (1 / 2 : ℝ) ^ (m + 2 + 1) * (1 / 2 : ℝ) ^ (m + 1 + 1) =
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (m + 1 + 1)) ^ 2 := by rw [pow_succ]; ring
      have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (m + 1 + 1)) ^ 2 := sq_nonneg _
      have hpos1 : |(-(-(1 / 2 : ℝ) ^ (m + 1 + 1) * (-(1 / 2 : ℝ) ^ (m + 2 + 1) * 1)))| =
          (1 / 2 : ℝ) ^ (m + 2 + 1) * (1 / 2 : ℝ) ^ (m + 1 + 1) := by
        rw [abs_neg, mul_one, neg_mul_neg, abs_of_nonneg (by positivity)]; ring
      have hpos2 : -(-(1 / 2 : ℝ) ^ (m + 1 + 1) * (-(1 / 2 : ℝ) ^ (m + 1 + 1) * 1)) =
          -((1 / 2 : ℝ) ^ (m + 1 + 1)) ^ 2 := by ring
      refine ⟨by norm_num, by nlinarith, ?_⟩
      rw [hpos1, hpos2]; nlinarith
  have htraj : IsTwoSidedLBFGSTrajectory f 2 1 101 (1 / 10) (9 / 10) x α st :=
    ⟨hst0, hsw, hstep, fun _ ↦ rfl⟩
  have hnonconvex : f (x 1) < f (x 0) + ⟪gradient f (x 0), x 1 - x 0⟫_ℝ := by
    rw [hf0.1, hf1.1, hf0.2, inner_eq_dotProduct_gc]
    norm_num [x, erratum2TrajX, erratum2C0, erratum2C1, erratum2G0, dotProduct, Fin.sum_univ_two]
  have hsub_K : Optimization.sublevelSet f (x 0) ⊆ Metric.closedBall erratum2ZStar 200 := by
    intro z hz
    rw [Optimization.mem_sublevelSet_iff, hf0.1] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt; push Not at hgt
    have hval := erratum2BumpObjective_outside_ball hgt.le
    change erratum2BumpObjective z ≤ 100 at hz; rw [hval] at hz; nlinarith
  have hbdd : HasBoundedLevelSet f (x 0) := by
    rw [hasBoundedLevelSet_iff]
    exact Metric.isBounded_closedBall.subset hsub_K
  have hgrad_cd : ContDiff ℝ 1 (gradient f) := by
    have hf_fderiv : ContDiff ℝ 1 (fderiv ℝ f) :=
      (contDiff_succ_iff_fderiv.mp
        (show ContDiff ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) f from hf_cd.of_le (by simp))).2.2
    let toDualSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun c _ ↦ by simp
        cont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous }
    exact hf_fderiv.continuousLinearMap_comp toDualSymm
  have hlip_ex : ∃ β : ℝ, HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β := by
    obtain ⟨zMax, _, hzMax⟩ := (isCompact_closedBall erratum2ZStar 200).exists_isMaxOn
      ⟨erratum2ZStar, Metric.mem_closedBall_self (by norm_num)⟩
      ((hgrad_cd.continuous_fderiv one_ne_zero).norm.continuousOn)
    refine ⟨max ‖fderiv ℝ (gradient f) zMax‖ 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu v hv ↦ ?_⟩
    exact (convex_closedBall erratum2ZStar 200).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hgrad_cd.differentiable one_ne_zero w)
      (fun w hw ↦ (hzMax hw).trans (le_max_left _ _)) (hsub_K hv) (hsub_K hu)
  obtain ⟨β, hlip⟩ := hlip_ex
  obtain ⟨_, _, hdiag_eq, hpsi_gt, hM1_lt, _⟩ := psi_and_maxEigenvalue_exceed_cStar_and_M1_witness
  rw [hdiag_eq] at hpsi_gt
  have hH3_pd : (twoSidedLBFGSInvMatrix (st 3)).PosDef :=
    htraj.posDef_invMatrix one_pos (by norm_num) 3
  have hlam_ge : (101 : ℝ) ≤ hH3_pd.isHermitian.isSymm.maxEigenvalue := by
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have h := congr_fun h0 0; norm_num at h
    have heig : twoSidedLBFGSInvMatrix (st 3) *ᵥ (![1, 0] : Fin 2 → ℝ) =
        (101 : ℝ) • (![1, 0] : Fin 2 → ℝ) := by
      rw [hH3]; ext i; fin_cases i <;> simp [Matrix.diagonal, mulVec, dotProduct]
    exact (hH3_pd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  exact ⟨f, x, α, st, β, hf_cd, hnonconvex, htraj, hbdd, hlip, hg_ne, hst2, hlen3, hH3,
    by rw [hH3]; exact hpsi_gt, ⟨hH3_pd, lt_of_lt_of_le hM1_lt hlam_ge⟩,
    fun k ↦ htraj.l2CondNumber_invMatrix_le one_pos (by norm_num) k,
    tendsto_norm_gradient_zero_of_twoSidedLBFGS (hf_cd.of_le (by simp))
      htraj (by norm_num) (by norm_num) one_pos (by norm_num) hbdd hlip⟩

end TrajectoryCounterexample

/-! ### 5. Benchmark Objectives and Intended-Domain Joint Witness -/

section BenchmarksAndWitnesses

/-- High-dimensional Rosenbrock benchmark objective on `EuclideanSpace ℝ (Fin (n + 1))`:
`f(x) = ∑ i : Fin n, (100 * (x i.succ - x i.castSucc ^ 2) ^ 2 + (1 - x i.castSucc) ^ 2)`. -/
noncomputable def rosenbrockObjective {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin n, (100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (1 - x i.castSucc) ^ 2)

/-- Definitional unfolding of `rosenbrockObjective`. -/
theorem rosenbrockObjective_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rosenbrockObjective x =
      ∑ i : Fin n, (100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (1 - x i.castSucc) ^ 2) := rfl

/-- Nonnegativity of `rosenbrockObjective`. -/
theorem rosenbrockObjective_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ rosenbrockObjective x := by
  rw [rosenbrockObjective_def]
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (sq_nonneg _)

/-- Exact vanishing of `rosenbrockObjective` at the all-ones vector. -/
@[simp]
theorem rosenbrockObjective_ones {n : ℕ} :
    rosenbrockObjective (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))) = 0 := by
  simp [rosenbrockObjective_def]

/-- Characterization of the global minimizer of `rosenbrockObjective` for `1 ≤ n` (ambient
dimension `n + 1 ≥ 2`): `rosenbrockObjective x = 0 ↔ ∀ i, x i = 1`. -/
theorem rosenbrockObjective_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rosenbrockObjective x = 0 ↔ ∀ i : Fin (n + 1), x i = 1 := by
  constructor
  · intro hsum
    have hterm : ∀ i : Fin n,
        100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (1 - x i.castSucc) ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp hsum i (Finset.mem_univ i)
    have hcoord : ∀ k : ℕ, (hk : k < n + 1) → x ⟨k, hk⟩ = 1 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := hterm ⟨0, hn⟩
        have h1 : (1 - x (⟨0, hn⟩ : Fin n).castSucc) ^ 2 = 0 := by
          nlinarith [sq_nonneg (x (⟨0, hn⟩ : Fin n).succ - (x (⟨0, hn⟩ : Fin n).castSucc) ^ 2)]
        have heq : x (⟨0, hn⟩ : Fin n).castSucc = 1 := by linarith [sq_eq_zero_iff.mp h1]
        simpa [Fin.castSucc] using heq
      | succ k ih =>
        intro hk
        have hkn : k < n := Nat.lt_of_succ_lt_succ hk
        have ihk : x (⟨k, hkn⟩ : Fin n).castSucc = 1 := by
          simpa [Fin.castSucc] using ih (Nat.lt_succ_of_lt hkn)
        have hi := hterm ⟨k, hkn⟩
        have hsq : (x (⟨k, hkn⟩ : Fin n).succ - (x (⟨k, hkn⟩ : Fin n).castSucc) ^ 2) ^ 2 = 0 := by
          nlinarith [sq_nonneg (1 - x (⟨k, hkn⟩ : Fin n).castSucc)]
        have hsucc : x (⟨k, hkn⟩ : Fin n).succ = 1 := by linarith [sq_eq_zero_iff.mp hsq, ihk]
        simpa [Fin.succ] using hsucc
    exact fun i ↦ hcoord i.1 i.2
  · intro hx
    rw [rosenbrockObjective_def]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.succ, hx i.castSucc]

/-- Global optimality of the all-ones vector for `rosenbrockObjective`. -/
theorem isMinOn_rosenbrockObjective_ones {n : ℕ} :
    IsMinOn (rosenbrockObjective (n := n)) Set.univ
      (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))) := fun x _ ↦ by
  rw [rosenbrockObjective_ones]
  exact rosenbrockObjective_nonneg x

/-- Smoothness (`C^∞`) of `rosenbrockObjective` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem contDiff_rosenbrockObjective {n : ℕ} :
    ContDiff ℝ ⊤ (rosenbrockObjective (n := n)) := by
  unfold rosenbrockObjective
  refine ContDiff.sum fun i _ ↦ ?_
  have hs := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i.succ).contDiff (n := ⊤)
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i.castSucc).contDiff (n := ⊤)
  exact (contDiff_const.mul ((hs.sub (hc.pow 2)).pow 2)).add ((contDiff_const.sub hc).pow 2)

/-- Modified DIXMAAN benchmark objective on `EuclideanSpace ℝ (Fin (n + 1))` with parameters
`α, β : ℝ` and exponents `k₁, k₂ : ℕ`. -/
noncomputable def modifiedDixmaanObjective {n : ℕ} (α β : ℝ) (k₁ k₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  1 +
    ∑ i : Fin (n + 1), α * (x i) ^ 2 * (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₁ +
    ∑ i : Fin n, β * (x i.castSucc) ^ 2 * (x i.succ + (x i.succ) ^ 2) ^ 2 *
      (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₂

/-- Definitional unfolding of `modifiedDixmaanObjective`. -/
theorem modifiedDixmaanObjective_def {n : ℕ} (α β : ℝ) (k₁ k₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    modifiedDixmaanObjective α β k₁ k₂ x =
      1 +
        ∑ i : Fin (n + 1), α * (x i) ^ 2 * (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₁ +
        ∑ i : Fin n, β * (x i.castSucc) ^ 2 * (x i.succ + (x i.succ) ^ 2) ^ 2 *
          (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₂ := rfl

/-- Uniform lower bound `1 ≤ modifiedDixmaanObjective α β k₁ k₂ x` for `0 ≤ α` and `0 ≤ β`. -/
theorem one_le_modifiedDixmaanObjective {n : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    1 ≤ modifiedDixmaanObjective α β k₁ k₂ x := by
  rw [modifiedDixmaanObjective_def]
  have h1 : 0 ≤ ∑ i : Fin (n + 1), α * (x i) ^ 2 * (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₁ :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have h2 : 0 ≤ ∑ i : Fin n, β * (x i.castSucc) ^ 2 * (x i.succ + (x i.succ) ^ 2) ^ 2 *
      (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₂ :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  linarith

/-- Evaluation of `modifiedDixmaanObjective` at the origin `0`. -/
@[simp]
theorem modifiedDixmaanObjective_zero {n : ℕ} (α β : ℝ) (k₁ k₂ : ℕ) :
    modifiedDixmaanObjective (n := n) α β k₁ k₂ 0 = 1 := by
  simp [modifiedDixmaanObjective_def]

/-- Global optimality of `0` for `modifiedDixmaanObjective` when `0 ≤ α` and `0 ≤ β`. -/
theorem isMinOn_modifiedDixmaanObjective_zero {n : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (k₁ k₂ : ℕ) :
    IsMinOn (modifiedDixmaanObjective (n := n) α β k₁ k₂) Set.univ 0 := fun x _ ↦ by
  rw [modifiedDixmaanObjective_zero]
  exact one_le_modifiedDixmaanObjective hα hβ k₁ k₂ x

/-- Unique global minimizer characterization for `modifiedDixmaanObjective`: when `0 < α` and
`0 ≤ β`, `modifiedDixmaanObjective α β k₁ k₂ x = 1 ↔ x = 0`. -/
theorem modifiedDixmaanObjective_eq_one_iff {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    modifiedDixmaanObjective α β k₁ k₂ x = 1 ↔ x = 0 := by
  constructor
  · intro heq
    rw [modifiedDixmaanObjective_def] at heq
    have h2 : 0 ≤ ∑ i : Fin n, β * (x i.castSucc) ^ 2 * (x i.succ + (x i.succ) ^ 2) ^ 2 *
        (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₂ :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have h1 : ∑ i : Fin (n + 1), α * (x i) ^ 2 * (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₁ = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ by positivity)
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp h1 i
      (Finset.mem_univ i)
    have hwt_pos : 0 < α * (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₁ := by positivity
    have hmul : (α * (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ^ k₁) * (x i) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hwt_pos.ne')
  · rintro rfl; exact modifiedDixmaanObjective_zero α β k₁ k₂

/-- Smoothness (`C^∞`) of `modifiedDixmaanObjective` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem contDiff_modifiedDixmaanObjective {n : ℕ} (α β : ℝ) (k₁ k₂ : ℕ) :
    ContDiff ℝ ⊤ (modifiedDixmaanObjective (n := n) α β k₁ k₂) := by
  unfold modifiedDixmaanObjective
  refine (contDiff_const.add (ContDiff.sum fun i _ ↦ ?_)).add (ContDiff.sum fun i _ ↦ ?_)
  · have hxi := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i).contDiff (n := ⊤)
    exact (contDiff_const.mul (hxi.pow 2)).mul contDiff_const
  · have hxs := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i.succ).contDiff (n := ⊤)
    have hxc := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) i.castSucc).contDiff (n := ⊤)
    exact ((contDiff_const.mul (hxc.pow 2)).mul ((hxs.add (hxs.pow 2)).pow 2)).mul contDiff_const

/-- **Intended-domain joint non-vacuity witness**: demonstrates on `EuclideanSpace ℝ (Fin 2)` with
a genuine non-convex `C^∞` objective `f`, memory depth `m = 2`, envelope `[1, 101]`, and strong
Wolfe parameters `(c₁, c₂) = (1 / 10, 9 / 10)` that all hypotheses of the uniform conditioning
bound and global convergence theorem are jointly inhabited with both accepted and skipped updates,
simultaneously yielding `κ₂(H_k) ≤ κ_max`, `1 / κ_max ≤ cos θ_k`, and `lim_{k → ∞} ‖∇f(x_k)‖ = 0`.
-/
theorem exists_intendedDomain_twoSidedLBFGS_convergence_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ)
      (st : ℕ → TwoSidedLBFGSState 2) (β : ℝ),
      ContDiff ℝ ∞ f ∧
      f (x 1) < f (x 0) + ⟪gradient f (x 0), x 1 - x 0⟫_ℝ ∧
      IsTwoSidedLBFGSTrajectory f 2 1 101 (1 / 10) (9 / 10) x α st ∧
      HasBoundedLevelSet f (x 0) ∧
      HasLipschitzGradientOn f (Optimization.sublevelSet f (x 0)) β ∧
      (∀ k : ℕ, gradient f (x k) ≠ 0) ∧
      st 2 = st 1 ∧
      (st 3).pairs.length = 2 ∧
      (∀ k : ℕ, (twoSidedLBFGSInvMatrix (st k)).l2CondNumber ≤ twoSidedKappaMax 2 2 1 101) ∧
      (∀ k : ℕ, 1 / twoSidedKappaMax 2 2 1 101 ≤
        searchDirCosine (gradient f (x k)) (twoSidedLBFGSDir (st k) (gradient f (x k)))) ∧
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨f, x, α, st, β, hf, hnc, htraj, hbdd, hlip, hg, hskip, hlen3, _, _, _, hcond, hconv⟩ :=
    erratum2_trajectory_counterexample
  exact ⟨f, x, α, st, β, hf, hnc, htraj, hbdd, hlip, hg, hskip, hlen3, hcond,
    fun k ↦ htraj.inv_kappaMax_le_searchDirCosine one_pos (by norm_num) (hg k), hconv⟩

end BenchmarksAndWitnesses

end Papers.arxiv_2607_05836
