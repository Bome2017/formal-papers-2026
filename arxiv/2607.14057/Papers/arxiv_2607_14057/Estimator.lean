module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14057.Approx
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases

/-!
# Error Estimator and Refinement Indicators (`arXiv:2607.14057`, Section 6)

This module formalizes the error estimator $\mathbf{u}_{\mathrm{est}}$, the sign discrepancy in
`eq:errorestimator`, the affine least-squares and residual refinement indicators
$\mathbf{u}_{\mathrm{ls}}$ and $\mathbf{u}_{\mathrm{res}}$, the ideal forward error
$\mathbf{u}_{\mathrm{fe}}$, and the error ratio (`eq:errorratio`) from Section 6 of
*"Adaptivity in Local Kernel Based Methods for Approximating Solutions to the Poisson Equation"*
(`arXiv:2607.14057v1`).

## Main declarations

* `Papers.arxiv_2607_14057.errorEstimatorDiff`, `errorEstVec`, `errorEstimator_eq`,
  `abs_errorEstVec_sub_forwardError_le`, `errorEstimator_plusSign_counterexample`:
  error estimator, sharp repair of `eq:errorestimator`, forward-error proximity bound, and
  constructive 1D 4-node counterexample to `main.tex:564`.
* `Papers.arxiv_2607_14057.indicatorWeights`, `affineEvalMap`, `lsPlane`,
  `lsPlane_minimizes_sq`, `lsIndicatorVec`, `resIndicatorVec`, `idealForwardErrorVec`,
  `errorRatio`: alternative refinement indicators and error ratio (`eq:errorratio`).

## Source correspondence

* `main.tex` (`\label{sec:Error_Estimation}`, L560–589, plus L753
  and L766; `\label{eq:errorestimator}`).

## Formalization notes

* `main.tex:564` (`\label{eq:errorestimator}`, `arXiv:2607.14057v1`): states
  $\mathbf{u}_{n,m+\mu} - \mathbf{u}_{n,m} = \mathbf{u} - \mathbf{u}_{n,m} +
  D_{m+\mu}^{-1}\mathbf{r}_{m+\mu}$, with a plus sign instead of the minus sign on
  $D_{m+\mu}^{-1}\mathbf{r}_{m+\mu}$ implied by $\mathbf{u} - \mathbf{u}_{n,m+\mu} =
  D_{n,m+\mu}^{-1}\mathbf{r}_{n,m+\mu}$. Sharply repaired in `errorEstimator_eq` and
  counterexampled on a 1D 4-node collocation instance in `errorEstimator_plusSign_counterexample`.
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric Laplacian
open scoped Matrix RealInnerProductSpace Topology ContDiff

/-! ### 1. Error Estimator and Sign Repair for `eq:errorestimator` -/

section ErrorEstimator

/-- Difference vector $\mathbf{u}_{n,m+\mu} - \mathbf{u}_{n,m}$ comparing low-order and
high-order polynomial-augmented collocation approximations (`eq:errorestimator`, `main.tex:564`). -/
def errorEstimatorDiff {N : ℕ} (u_lo u_hi : Fin N → ℝ) : Fin N → ℝ :=
  u_hi - u_lo

/-- Definitional formula for `errorEstimatorDiff`. -/
theorem errorEstimatorDiff_def {N : ℕ} (u_lo u_hi : Fin N → ℝ) :
    errorEstimatorDiff u_lo u_hi = u_hi - u_lo := by rfl

/-- Componentwise formula for `errorEstimatorDiff`. -/
@[simp, grind =]
theorem errorEstimatorDiff_apply {N : ℕ} (u_lo u_hi : Fin N → ℝ) (k : Fin N) :
    errorEstimatorDiff u_lo u_hi k = u_hi k - u_lo k := by rfl

/-- Error estimator refinement indicator vector $\mathbf{u}_{\mathrm{est}} =
|\mathbf{u}_{n,m+\mu} - \mathbf{u}_{n,m}|$ (`main.tex:568`). -/
def errorEstVec {N : ℕ} (u_lo u_hi : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦ |u_hi k - u_lo k|

/-- Definitional formula for `errorEstVec`. -/
theorem errorEstVec_def {N : ℕ} (u_lo u_hi : Fin N → ℝ) :
    errorEstVec u_lo u_hi = fun k ↦ |u_hi k - u_lo k| := by rfl

/-- Componentwise formula for `errorEstVec`. -/
@[simp, grind =]
theorem errorEstVec_apply {N : ℕ} (u_lo u_hi : Fin N → ℝ) (k : Fin N) :
    errorEstVec u_lo u_hi k = |u_hi k - u_lo k| := by rfl

/-- Every entry of `errorEstVec` is nonnegative. -/
theorem errorEstVec_nonneg {N : ℕ} (u_lo u_hi : Fin N → ℝ) (k : Fin N) :
    0 ≤ errorEstVec u_lo u_hi k :=
  abs_nonneg _

/-- **Sharp repair of `eq:errorestimator` (`main.tex:564`)**: whenever $D_{n,m+\mu}$ is
invertible and $D_{n,m+\mu}\mathbf{u} = \mathbf{f} + \mathbf{r}_{n,m+\mu}$,
$\mathbf{u}_{n,m+\mu} - \mathbf{u}_{n,m} = (\mathbf{u} - \mathbf{u}_{n,m}) -
D_{n,m+\mu}^{-1}\mathbf{r}_{n,m+\mu}$. -/
theorem errorEstimator_eq {N : ℕ} {D_hi : Matrix (Fin N) (Fin N) ℝ} (hD_hi : IsUnit D_hi)
    (D_lo : Matrix (Fin N) (Fin N) ℝ) {uNode fNode r_hi : Fin N → ℝ}
    (hsys_hi : D_hi *ᵥ uNode = fNode + r_hi) :
    errorEstimatorDiff (globalCollocApprox D_lo fNode) (globalCollocApprox D_hi fNode) =
      (uNode - globalCollocApprox D_lo fNode) - D_hi⁻¹ *ᵥ r_hi := by
  have hfe := congrFun (forwardError_eq_inv_mulVec hD_hi hsys_hi)
  ext k; have hk := hfe k; simp only [errorEstimatorDiff_apply, Pi.sub_apply] at hk ⊢; linarith

/-- Global PDE collocation specialization of `errorEstimator_eq` comparing polynomial orders `m`
and `m + μ`. -/
theorem errorEstimator_colloc_eq {d ρ m μ N n : ℕ} (h1_hi : IsCondition1 ρ (m + μ))
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {xNodes : Fin N → EuclideanSpace ℝ (Fin d)} (hxNodes : ∀ k, xNodes k ∈ U)
    (hinjNodes : Function.Injective xNodes)
    {stencilIdx : Fin N → Fin n → Fin N}
    (hinjStencil : ∀ k, Function.Injective (stencilIdx k))
    (huni_hi : ∀ k, RadialBasis.IsPolyUnisolventOn d (m + μ) (fun a ↦ xNodes (stencilIdx k a)))
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu_hi : ContDiffOn ℝ (m + μ + 1) u U)
    (hpde_hi : ∀ k, linearDiffOp c (m + μ) u (xNodes k) = f (xNodes k))
    (hord_hi : ∀ k, ∀ α' : MvPolynomial.PrincipalLattice d (m + μ),
      c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < ρ ∨ xNodes k ∉ Set.range (fun a ↦ xNodes (stencilIdx k a)))
    (hD_hi : IsUnit (globalCollocMatrix (ρ := ρ) (m := m + μ) c xNodes stencilIdx)) :
    let D_lo := globalCollocMatrix (ρ := ρ) (m := m) c xNodes stencilIdx
    let D_hi := globalCollocMatrix (ρ := ρ) (m := m + μ) c xNodes stencilIdx
    let fNode : Fin N → ℝ := fun k ↦ f (xNodes k)
    let uNode : Fin N → ℝ := fun k ↦ u (xNodes k)
    let r_hi := globalTruncationVec (ρ := ρ) (m := m + μ) c xNodes stencilIdx u
    errorEstimatorDiff (globalCollocApprox D_lo fNode) (globalCollocApprox D_hi fNode) =
      (uNode - globalCollocApprox D_lo fNode) - D_hi⁻¹ *ᵥ r_hi :=
  errorEstimator_eq hD_hi _
    (globalCollocMatrix_mulVec_eq h1_hi c hU hconv hxNodes hinjNodes hinjStencil huni_hi
      hu_hi hpde_hi hord_hi)

/-- Pointwise proximity between the error estimator `errorEstVec u_lo u_hi k` and the true
forward error `|uNode k - u_lo k|` (`main.tex:768`). -/
theorem abs_errorEstVec_sub_forwardError_le {N : ℕ} (uNode u_lo u_hi : Fin N → ℝ)
    (k : Fin N) :
    |errorEstVec u_lo u_hi k - (|uNode k - u_lo k|)| ≤ |uNode k - u_hi k| := by
  rw [errorEstVec_apply, abs_sub_comm (uNode k) (u_hi k)]
  simpa using abs_abs_sub_abs_le_abs_sub (u_hi k - u_lo k) (uNode k - u_lo k)

/-- Collocation version of `abs_errorEstVec_sub_forwardError_le`: the discrepancy between
`errorEstVec` and the forward error is bounded by `|(D_hi⁻¹ *ᵥ r_hi) k|`. -/
theorem abs_errorEstVec_sub_forwardError_le_inv_mulVec {N : ℕ}
    {D_hi : Matrix (Fin N) (Fin N) ℝ} (hD_hi : IsUnit D_hi)
    (D_lo : Matrix (Fin N) (Fin N) ℝ) {uNode fNode r_hi : Fin N → ℝ}
    (hsys_hi : D_hi *ᵥ uNode = fNode + r_hi) (k : Fin N) :
    |errorEstVec (globalCollocApprox D_lo fNode) (globalCollocApprox D_hi fNode) k -
        (|uNode k - globalCollocApprox D_lo fNode k|)| ≤ |(D_hi⁻¹ *ᵥ r_hi) k| := by
  have hfe := congrFun (forwardError_eq_inv_mulVec hD_hi hsys_hi) k
  rw [Pi.sub_apply] at hfe
  simpa [hfe] using abs_errorEstVec_sub_forwardError_le uNode
    (globalCollocApprox D_lo fNode) (globalCollocApprox D_hi fNode) k

private lemma dist_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma euclideanPolySubspace_fin_one_three_eq {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace 1 3) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      p x = c₀ + c₁ * (x 0) + c₂ * (x 0) ^ 2 + c₃ * (x 0) ^ 3 := by
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    have hα : α.1 0 ≤ 3 := by simpa using α.2
    have hmon : ∀ x : EuclideanSpace ℝ (Fin 1),
        RadialBasis.euclideanMonomial 1 α.1 x = (x 0) ^ (α.1 0) := fun x ↦ by
      simp [RadialBasis.euclideanMonomial_def]
    rcases (by omega : α.1 0 = 0 ∨ α.1 0 = 1 ∨ α.1 0 = 2 ∨ α.1 0 = 3) with h | h | h | h
    · exact ⟨1, 0, 0, 0, fun x ↦ by dsimp only; rw [hmon, h]; ring⟩
    · exact ⟨0, 1, 0, 0, fun x ↦ by dsimp only; rw [hmon, h]; ring⟩
    · exact ⟨0, 0, 1, 0, fun x ↦ by dsimp only; rw [hmon, h]; ring⟩
    · exact ⟨0, 0, 0, 1, fun x ↦ by dsimp only; rw [hmon, h]; ring⟩
  | zero => exact ⟨0, 0, 0, 0, fun _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    rcases hf with ⟨a₀, a₁, a₂, a₃, hf⟩; rcases hg with ⟨b₀, b₁, b₂, b₃, hg⟩
    exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, fun x ↦ by simp only [Pi.add_apply, hf, hg]; ring⟩
  | smul r f _ hf =>
    rcases hf with ⟨a₀, a₁, a₂, a₃, hf⟩
    exact ⟨r * a₀, r * a₁, r * a₂, r * a₃, fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hf]; ring⟩

private lemma laplacian_fin_one_pow_zero {n : ℕ} (hn : 2 ≤ n) :
    Δ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ n) (0 : EuclideanSpace ℝ (Fin 1)) =
      if n = 2 then 2 else 0 := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ n) =
      fun x ↦ ((n : ℝ) * (π₀ x) ^ (n - 1)) • π₀ := by
    ext x v
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (π₀ z) ^ n)
        (((n : ℝ) * (π₀ x) ^ (n - 1)) • π₀) x := by
      simpa [smul_eq_mul, mul_comm] using (π₀.hasFDerivAt (x := x)).pow n
    change (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (π₀ z) ^ n) x) v = _
    rw [hd.fderiv]
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ n)) 0 := by
    rw [hfderiv]
    exact ((π₀.differentiableAt.pow (n - 1)).const_mul (n : ℝ)).smul_const π₀
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ) h2]
  simp only [Fin.sum_univ_one, EuclideanSpace.basisFun_apply]
  rw [hfderiv]
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (π₀ y) ^ (n - 1))
      ((((n - 1 : ℕ) : ℝ) * (π₀ 0) ^ (n - 1 - 1)) • π₀) 0 := by
    simpa [nsmul_eq_mul] using (π₀.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).pow (n - 1)
  have h1 : π₀ (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp [π₀]
  have hdir : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (((n : ℝ) * (π₀ y) ^ (n - 1)) • π₀) (EuclideanSpace.single 0 (1 : ℝ)))
      ((n : ℝ) • ((((n - 1 : ℕ) : ℝ) * (π₀ 0) ^ (n - 1 - 1)) • π₀)) 0 := by
    simpa [smul_apply, smul_eq_mul, h1] using
      (hp.const_mul (n : ℝ)).mul_const (π₀ (EuclideanSpace.single 0 (1 : ℝ)))
  rw [hdir.fderiv]
  have h0 : π₀ 0 = 0 := rfl
  simp only [smul_apply, smul_eq_mul, h0, h1, mul_one]
  by_cases h2n : n = 2
  · subst h2n; norm_num
  · have hne : n - 1 - 1 ≠ 0 := by omega
    simp [h2n, zero_pow hne]

private lemma isUnit_of_lower_rows_single {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (h0 : M 0 0 ≠ 0) (hrows : ∀ k : Fin N, k ≠ 0 → ∀ i : Fin N, M k i = if k = i then 1 else 0) :
    IsUnit M := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin M)).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : M *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  have htail : ∀ k : Fin N, k ≠ 0 → v k = 0 := fun k hk ↦ by
    have hkrow := congrFun hv0 k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hkrow
    rw [Finset.sum_eq_single k
      (fun i _ hi ↦ by rw [hrows k hk i, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hi),
        zero_mul])
      (fun h ↦ absurd (Finset.mem_univ k) h), hrows k hk k] at hkrow
    simpa using hkrow
  have hhead : v 0 = 0 := by
    have h0row := congrFun hv0 0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0row
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [htail i hi])
      (fun h ↦ absurd (Finset.mem_univ 0) h)] at h0row
    exact (mul_eq_zero.mp h0row).resolve_left h0
  ext k
  exact if hk : k = 0 then hk ▸ hhead else htail k hk

/-- **Source sign discrepancy (`eq:errorestimator`, `main.tex:564`, `arXiv:2607.14057v1`)**: on
the 1D 4-node configuration $\{0, 1, -1, 2\}$ with cubic PHS kernel $\varphi(r) = r^3$, polynomial
degrees $m = 2$ and $m + \mu = 3$ ($\mu = 1$), exact solution $u(x) = x^4$, interior Laplace node
$0$ and boundary Dirichlet nodes $1, 2, 3$, all standing hypotheses hold (Condition 1,
distinctness, distance-sorted stencils, polynomial unisolvence, $C^4$ regularity, collocation
equations, and invertibility of both $D_{4,2}$ and $D_{4,3}$), yet the literal `+` formula of
`main.tex:564` fails at node $0$:
$$[\mathbf{u}_{4,3} - \mathbf{u}_{4,2}]_0 = 1 - [\mathbf{u}_{4,2}]_0 \ne -1 - [\mathbf{u}_{4,2}]_0
  = [\mathbf{u} - \mathbf{u}_{4,2}]_0 + [D_{4,3}^{-1}\mathbf{r}_{4,3}]_0.$$ -/
theorem errorEstimator_plusSign_counterexample :
    let xNodes : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1], WithLp.toLp 2 ![2]]
    let stencilIdx : Fin 4 → Fin 4 → Fin 4 :=
      ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 0, 1, 3], ![3, 1, 0, 2]]
    let c : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun α x ↦ if x = xNodes 0 then laplaceCoeff 1 α x else dirichletCoeff 1 α x
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 4
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x = xNodes 0 then 0 else u x
    let D_lo := globalCollocMatrix (ρ := 3) (m := 2) c xNodes stencilIdx
    let D_hi := globalCollocMatrix (ρ := 3) (m := 3) c xNodes stencilIdx
    let uNode : Fin 4 → ℝ := fun k ↦ u (xNodes k)
    let fNode : Fin 4 → ℝ := fun k ↦ f (xNodes k)
    let r_lo := globalTruncationVec (ρ := 3) (m := 2) c xNodes stencilIdx u
    let r_hi := globalTruncationVec (ρ := 3) (m := 3) c xNodes stencilIdx u
    let u_lo := globalCollocApprox D_lo fNode
    let u_hi := globalCollocApprox D_hi fNode
    IsCondition1 3 2 ∧ IsCondition1 3 3 ∧ Function.Injective xNodes ∧
      (∀ k, Function.Injective (stencilIdx k)) ∧ (∀ k, stencilIdx k 0 = k) ∧
      (∀ k i j, i < j →
        dist (xNodes k) (xNodes (stencilIdx k i)) ≤
          dist (xNodes k) (xNodes (stencilIdx k j))) ∧
      RadialBasis.IsPolyUnisolventOn 1 2 xNodes ∧
      RadialBasis.IsPolyUnisolventOn 1 3 xNodes ∧
      ContDiff ℝ 4 u ∧
      (∀ k, linearDiffOp c 2 u (xNodes k) = f (xNodes k)) ∧
      (∀ k, linearDiffOp c 3 u (xNodes k) = f (xNodes k)) ∧
      D_lo *ᵥ uNode = fNode + r_lo ∧ D_hi *ᵥ uNode = fNode + r_hi ∧
      IsUnit D_lo ∧ IsUnit D_hi ∧
      (u_hi - u_lo) 0 ≠ (uNode - u_lo) 0 + (D_hi⁻¹ *ᵥ r_hi) 0 := by
  intro xNodes stencilIdx c u f D_lo D_hi uNode fNode r_lo r_hi u_lo u_hi
  have h1_lo : IsCondition1 3 2 := (isCondition1_iff 3 2).mpr ⟨by decide, by decide, by decide⟩
  have h1_hi : IsCondition1 3 3 := (isCondition1_iff 3 3).mpr ⟨by decide, by decide, by decide⟩
  have hx_val : xNodes 0 0 = 0 ∧ xNodes 1 0 = 1 ∧ xNodes 2 0 = -1 ∧ xNodes 3 0 = 2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hx_fn : ∀ k : Fin 4, xNodes k 0 = (![0, 1, -1, 2] : Fin 4 → ℝ) k := fun k ↦ by
    fin_cases k <;> rfl
  have hx0_zero : xNodes 0 = 0 := by ext i; fin_cases i; rfl
  have hinjNodes : Function.Injective xNodes := fun i j hij ↦ by
    have h0 : xNodes i 0 = xNodes j 0 := congrFun (congrArg WithLp.ofLp hij) 0
    rw [hx_fn i, hx_fn j] at h0
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp only [Fin.isValue] at h0; norm_num at h0)
  have hinjStencil : ∀ k, Function.Injective (stencilIdx k) := fun k i j hij ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by decide)
  have hcenter : ∀ k, stencilIdx k 0 = k := fun k ↦ by fin_cases k <;> rfl
  have hsort : ∀ k i j, i < j →
      dist (xNodes k) (xNodes (stencilIdx k i)) ≤ dist (xNodes k) (xNodes (stencilIdx k j)) := by
    intro k i j hij
    simp only [dist_fin_one, hx_fn]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [stencilIdx]; norm_num)
  have huni3 : RadialBasis.IsPolyUnisolventOn 1 3 xNodes := by
    rw [RadialBasis.isPolyUnisolventOn_iff]
    intro p hp hvan
    obtain ⟨c₀, c₁, c₂, c₃, hpc⟩ := euclideanPolySubspace_fin_one_three_eq hp
    have e0 := hvan 0; have e1 := hvan 1; have e2 := hvan 2; have e3 := hvan 3
    rw [hpc, hx_val.1] at e0; rw [hpc, hx_val.2.1] at e1
    rw [hpc, hx_val.2.2.1] at e2; rw [hpc, hx_val.2.2.2] at e3
    have ⟨hc0, hc1, hc2, hc3⟩ : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    ext x; rw [hpc x, hc0, hc1, hc2, hc3]; simp
  have huni2 : RadialBasis.IsPolyUnisolventOn 1 2 xNodes := by
    rw [RadialBasis.isPolyUnisolventOn_iff]
    intro p hp hvan
    exact huni3 p (RadialBasis.monotone_euclideanPolySubspace 1 (by decide) hp) hvan
  have hcd_u : ContDiff ℝ 4 u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 4
  have hpde : ∀ deg : ℕ, 2 ≤ deg → ∀ k, linearDiffOp c deg u (xNodes k) = f (xNodes k) := by
    intro deg hdeg k
    by_cases hk : k = 0
    · subst hk
      have hc0 : ∀ α' : MvPolynomial.PrincipalLattice 1 deg,
          c α'.1 (xNodes 0) = laplaceCoeff 1 α'.1 (xNodes 0) := fun α' ↦ by simp [c]
      simp only [f, ↓reduceIte]
      rw [linearDiffOp_def, Finset.sum_congr rfl (fun α' _ ↦ by rw [hc0 α']), ← linearDiffOp_def,
        linearDiffOp_laplaceCoeff_eq_laplacian hdeg
          ((hcd_u.of_le (by norm_cast)).contDiffAt), hx0_zero]
      exact laplacian_fin_one_pow_zero (n := 4) (by decide)
    · have hc0 : ∀ α' : MvPolynomial.PrincipalLattice 1 deg,
          c α'.1 (xNodes k) = dirichletCoeff 1 α'.1 (xNodes k) := fun α' ↦ by
        simp [c, hinjNodes.ne hk]
      rw [linearDiffOp_def, Finset.sum_congr rfl (fun α' _ ↦ by rw [hc0 α']), ← linearDiffOp_def,
        linearDiffOp_dirichletCoeff_eq]
      simp [f, hinjNodes.ne hk]
  have hpde2 := hpde 2 (by decide)
  have hpde3 := hpde 3 (by decide)
  let hstencil_equiv : ∀ k : Fin 4, Equiv.Perm (Fin 4) := fun k ↦
    Equiv.ofBijective (stencilIdx k) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinjStencil k, rfl⟩)
  have huni_st : ∀ deg : ℕ, RadialBasis.IsPolyUnisolventOn 1 deg xNodes →
      ∀ k, RadialBasis.IsPolyUnisolventOn 1 deg (fun a ↦ xNodes (stencilIdx k a)) :=
    fun deg huni k ↦ (RadialBasis.isPolyUnisolventOn_congr_equiv (hstencil_equiv k)).mpr huni
  have huni_stencil2 := huni_st 2 huni2
  have huni_stencil3 := huni_st 3 huni3
  have hord2 : ∀ k, ∀ α' : MvPolynomial.PrincipalLattice 1 2, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < 3 ∨ xNodes k ∉ Set.range (fun a ↦ xNodes (stencilIdx k a)) :=
    fun _ α' _ ↦ Or.inl (lt_of_le_of_lt (by simpa [multiIndexOrder_def] using α'.2) (by decide))
  have hord3 : ∀ k, ∀ α' : MvPolynomial.PrincipalLattice 1 3, c α'.1 (xNodes k) ≠ 0 →
      multiIndexOrder α'.1 < 3 ∨ xNodes k ∉ Set.range (fun a ↦ xNodes (stencilIdx k a)) := by
    intro k α' hcne
    refine Or.inl ?_
    by_cases hk : k = 0
    · subst hk
      have h2 : α'.1 = Pi.single 0 2 := by
        by_contra hne; exact hcne (by simp [c, laplaceCoeff_def, hne])
      simp [h2]
    · have h0 : α'.1 = 0 := by
        by_contra hne; exact hcne (by simp [c, hinjNodes.ne hk, dirichletCoeff_def, hne])
      simp [h0]
  have hsys_lo : D_lo *ᵥ uNode = fNode + r_lo :=
    globalCollocMatrix_mulVec_eq h1_lo c isOpen_univ convex_univ
      (fun _ ↦ Set.mem_univ _) hinjNodes hinjStencil huni_stencil2
      (hcd_u.contDiffOn.of_le (by norm_cast)) hpde2 hord2
  have hsys_hi : D_hi *ᵥ uNode = fNode + r_hi :=
    globalCollocMatrix_mulVec_eq h1_hi c isOpen_univ convex_univ
      (fun _ ↦ Set.mem_univ _) hinjNodes hinjStencil huni_stencil3
      (hcd_u.contDiffOn.of_le le_rfl) hpde3 hord3
  have hunit_st : ∀ deg : ℕ, 1 ≤ deg →
      (∀ k, RadialBasis.IsPolyUnisolventOn 1 deg (fun a ↦ xNodes (stencilIdx k a))) →
      ∀ k, IsUnit (RadialBasis.phsSaddleMatrix 1 3 deg
        (fun a ↦ xNodes (stencilIdx k a) - xNodes k)) := fun deg hdeg huni k ↦
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by decide) hdeg
      (fun i j hij ↦ hinjStencil k (hinjNodes (sub_left_inj.mp hij)))).mpr
      ((isPolyUnisolventOn_sub_const (xNodes k) _).mpr (huni k))
  have hunit_saddle2 := hunit_st 2 (by decide) huni_stencil2
  have hunit_saddle3 := hunit_st 3 (by decide) huni_stencil3
  have hc_eq : c = fun α x ↦ if ∃ k : Fin 4, k = 0 ∧ xNodes k = x then
      laplaceCoeff 1 α x else dirichletCoeff 1 α x := by ext α x; simp [c, eq_comm]
  have hD_eq : ∀ deg : ℕ, 2 ≤ deg →
      (∀ k, IsUnit (RadialBasis.phsSaddleMatrix 1 3 deg
        (fun a ↦ xNodes (stencilIdx k a) - xNodes k))) →
      globalCollocMatrix (ρ := 3) (m := deg) c xNodes stencilIdx =
        RadialBasis.rbfFdGlobalMatrix (fun k : Fin 4 ↦ k = 0)
          (fun k i ↦ ∑ j : Fin 4, if stencilIdx k j = i then
            RadialBasis.phsLaplacianWeights 1 3 deg (fun a ↦ xNodes (stencilIdx k a))
              (xNodes k) j else 0) := fun deg hdeg hus ↦ by
    rw [hc_eq]
    exact globalCollocMatrix_eq_rbfFdGlobalMatrix hdeg (fun k : Fin 4 ↦ k = 0)
      hinjNodes stencilIdx hus (fun k _ ↦ ⟨0, hcenter k⟩)
  have hD_lo_eq : D_lo = RadialBasis.rbfFdGlobalMatrix (fun k : Fin 4 ↦ k = 0)
      (fun k i ↦ ∑ j : Fin 4, if stencilIdx k j = i then
        RadialBasis.phsLaplacianWeights 1 3 2 (fun a ↦ xNodes (stencilIdx k a))
          (xNodes k) j else 0) := hD_eq 2 (by decide) hunit_saddle2
  have hD_hi_eq : D_hi = RadialBasis.rbfFdGlobalMatrix (fun k : Fin 4 ↦ k = 0)
      (fun k i ↦ ∑ j : Fin 4, if stencilIdx k j = i then
        RadialBasis.phsLaplacianWeights 1 3 3 (fun a ↦ xNodes (stencilIdx k a))
          (xNodes k) j else 0) := hD_eq 3 (by decide) hunit_saddle3
  have hid0 : ∀ j : Fin 4, stencilIdx 0 j = j := fun j ↦ by fin_cases j <;> rfl
  have hst0_sub : (fun a : Fin 4 ↦ xNodes (stencilIdx 0 a) - xNodes 0) = xNodes := by
    ext a i; fin_cases a <;> fin_cases i <;> simp [stencilIdx, xNodes]
  have hunit_x3 : IsUnit (RadialBasis.phsSaddleMatrix 1 3 3 xNodes) :=
    hst0_sub ▸ hunit_saddle3 0
  have hw3_eq : ∀ i : Fin 4, D_hi 0 i = RadialBasis.phsLaplacianWeights 1 3 3 xNodes 0 i :=
    fun i ↦ by
      rw [hD_hi_eq, RadialBasis.rbfFdGlobalMatrix_def]
      simp only [↓reduceIte, hid0, hx0_zero, Finset.sum_ite_eq', Finset.mem_univ]
  have hw3_vals :
      RadialBasis.phsLaplacianWeights 1 3 3 xNodes 0 0 = -2 ∧
      RadialBasis.phsLaplacianWeights 1 3 3 xNodes 0 1 = 1 ∧
      RadialBasis.phsLaplacianWeights 1 3 3 xNodes 0 2 = 1 ∧
      RadialBasis.phsLaplacianWeights 1 3 3 xNodes 0 3 = 0 := by
    let w := RadialBasis.phsLaplacianWeights 1 3 3 xNodes 0
    have heq_p : ∀ k : ℕ, k ≤ 3 →
        ∑ i : Fin 4, w i * RadialBasis.euclideanMonomial 1 (fun _ ↦ k) (xNodes i) =
          Δ (RadialBasis.euclideanMonomial 1 (fun _ ↦ k)) 0 := fun k hk ↦
      RadialBasis.sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace
        hunit_x3 0 (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simpa using hk))
    have e0 := heq_p 0 (by decide); have e1 := heq_p 1 (by decide)
    have e2 := heq_p 2 (by decide); have e3 := heq_p 3 (by decide)
    rw [RadialBasis.laplacian_euclideanMonomial_zero (by simp)] at e0 e1 e3
    have hlap2 : Δ (RadialBasis.euclideanMonomial 1 (fun _ ↦ 2)) 0 = 2 := by
      have hfun : RadialBasis.euclideanMonomial 1 (fun _ ↦ 2) =
          fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 := by
        ext x; simp [RadialBasis.euclideanMonomial_def]
      simpa [hfun] using laplacian_fin_one_pow_zero (n := 2) (le_refl 2)
    rw [hlap2] at e2
    simp only [Fin.sum_univ_four, RadialBasis.euclideanMonomial_def, Fin.prod_univ_one,
      Fin.isValue, hx_val.1, hx_val.2.1, hx_val.2.2.1, hx_val.2.2.2] at e0 e1 e2 e3
    norm_num at e0 e1 e2 e3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hD_hi_entries : ∀ k i : Fin 4, D_hi k i =
      if k = 0 then (![-2, 1, 1, 0] : Fin 4 → ℝ) i else if k = i then 1 else 0 := by
    intro k i
    by_cases hk : k = 0
    · subst hk; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hw3_eq i]
      fin_cases i <;> simp [hw3_vals]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), hD_hi_eq,
        RadialBasis.rbfFdGlobalMatrix_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  have hD_hi_unit : IsUnit D_hi := by
    refine isUnit_of_lower_rows_single (by rw [hD_hi_entries 0 0]; norm_num) fun k hk i ↦ ?_
    rw [hD_hi_entries k i, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  have hunit_x2 : IsUnit (RadialBasis.phsSaddleMatrix 1 3 2 xNodes) :=
    hst0_sub ▸ hunit_saddle2 0
  have hw2_0 : D_lo 0 0 = -7 / 2 := by
    have h00 : D_lo 0 0 = RadialBasis.phsLaplacianWeights 1 3 2 xNodes 0 0 := by
      rw [hD_lo_eq, RadialBasis.rbfFdGlobalMatrix_def]
      simp only [↓reduceIte, hid0, hx0_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rw [h00, RadialBasis.phsLaplacianWeights_def, RadialBasis.rbfFunctionalWeights_def]
    let mΦ : Fin 4 → ℝ := fun j ↦ Δ (fun z ↦ RadialBasis.polyharmonicKernel 3 z (xNodes j)) 0
    let mP : MvPolynomial.PrincipalLattice 1 2 → ℝ :=
      fun α ↦ Δ (RadialBasis.euclideanMonomial 1 α.1) 0
    let wSol : Fin 4 → ℝ := ![-7 / 2, 5 / 2, 3 / 2, -1 / 2]
    let γSol : MvPolynomial.PrincipalLattice 1 2 → ℝ := fun α ↦
      if α.1 0 = 0 then 0 else if α.1 0 = 1 then -5 / 2 else 1 / 2
    let eLat : Fin 3 ≃ MvPolynomial.PrincipalLattice 1 2 :=
      { toFun := fun k ↦ ⟨fun _ ↦ k.1, by simp [Nat.le_of_lt_succ k.isLt]⟩
        invFun := fun α ↦ ⟨α.1 0, Nat.lt_succ_of_le (by simpa using α.2)⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl) }
    have hmΦ_fn : ∀ i : Fin 4, mΦ i = (![0, 6, 6, 12] : Fin 4 → ℝ) i := by
      have hm_eq : ∀ j : Fin 4, mΦ j = 6 * |xNodes j 0| := fun j ↦ by
        dsimp [mΦ]
        rw [RadialBasis.laplacian_polyharmonicKernel_three, ← dist_eq_norm, dist_fin_one]
        norm_num
      intro i; fin_cases i
      · exact show mΦ 0 = 0 by rw [hm_eq, hx_val.1]; norm_num
      · exact show mΦ 1 = 6 by rw [hm_eq, hx_val.2.1]; norm_num
      · exact show mΦ 2 = 6 by rw [hm_eq, hx_val.2.2.1]; norm_num
      · exact show mΦ 3 = 12 by rw [hm_eq, hx_val.2.2.2]; norm_num
    have hsys_sol : RadialBasis.phsSaddleMatrix 1 3 2 xNodes *ᵥ Sum.elim wSol γSol =
        Sum.elim mΦ mP := by
      rw [RadialBasis.phsSaddleMatrix_mulVec_eq_iff]
      refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
      · have hker : ∀ j : Fin 4,
            RadialBasis.polyharmonicKernel 3 (xNodes i) (xNodes j) =
              |xNodes i 0 - xNodes j 0| ^ 3 := fun j ↦ by
          rw [RadialBasis.polyharmonicKernel_def,
            RadialBasis.polyharmonicProfile_of_odd (by decide : Odd 3),
            ← dist_eq_norm, dist_fin_one]
        have hpoly : (∑ α : MvPolynomial.PrincipalLattice 1 2,
            γSol α * RadialBasis.euclideanMonomial 1 α.1 (xNodes i)) =
            (0 : ℝ) + (-5 / 2 : ℝ) * (xNodes i 0) + (1 / 2 : ℝ) * (xNodes i 0) ^ 2 := by
          rw [← Equiv.sum_comp eLat]
          simp only [Fin.sum_univ_three, eLat, Equiv.coe_fn_mk, γSol,
            RadialBasis.euclideanMonomial_def, Fin.prod_univ_one, Fin.isValue]
          norm_num
        simp_rw [hker]
        rw [hpoly, hmΦ_fn i, Fin.sum_univ_four]
        simp only [wSol, hx_fn, Fin.isValue]
        fin_cases i <;> norm_num
      · have hmP_val : mP α = if α.1 0 = 2 then 2 else 0 := by
          by_cases h2 : α.1 0 = 2
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
            have hfun : RadialBasis.euclideanMonomial 1 α.1 =
                fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 := by
              ext x; simp [RadialBasis.euclideanMonomial_def, h2]
            simpa [mP, hfun] using laplacian_fin_one_pow_zero (n := 2) (le_refl 2)
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
            exact RadialBasis.laplacian_euclideanMonomial_zero (by simpa using h2)
        rw [hmP_val, Fin.sum_univ_four]
        have hk3 : α.1 0 < 3 := Nat.lt_succ_of_le (by simpa using α.2)
        rcases (by omega : α.1 0 = 0 ∨ α.1 0 = 1 ∨ α.1 0 = 2) with h | h | h <;>
          simp [wSol, h, RadialBasis.euclideanMonomial_def, hx_fn] <;> norm_num
    have hv_eq : (RadialBasis.phsSaddleMatrix 1 3 2 xNodes)⁻¹ *ᵥ Sum.elim mΦ mP =
        Sum.elim wSol γSol := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr hunit_x2
      rw [hsys_sol, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_x2),
        Matrix.one_mulVec]
    rw [hv_eq]; rfl
  have hD_lo_unit : IsUnit D_lo := by
    refine isUnit_of_lower_rows_single (by rw [hw2_0]; norm_num) fun k hk i ↦ ?_
    rw [hD_lo_eq, RadialBasis.rbfFdGlobalMatrix_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  have hfn_vals : ∀ k : Fin 4, fNode k = (![0, 1, 1, 16] : Fin 4 → ℝ) k := by
    have hfn : ∀ k : Fin 4, fNode k = if k = 0 then 0 else (xNodes k 0) ^ 4 := fun k ↦ by
      simp [fNode, f, u, hinjNodes.eq_iff]
    intro k; rw [hfn, hx_fn]; fin_cases k <;> simp <;> norm_num
  have hu_vals : ∀ k : Fin 4, uNode k = (![0, 1, 1, 16] : Fin 4 → ℝ) k := fun k ↦ by
    dsimp [uNode, u]; rw [hx_fn]; fin_cases k <;> simp <;> norm_num
  have hD_hi_solve : ∀ v w : Fin 4 → ℝ, D_hi *ᵥ v = w → D_hi⁻¹ *ᵥ w = v := fun v w hmw ↦ by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hD_hi_unit
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD_hi_unit),
      Matrix.one_mulVec, hmw]
  have hu_hi_val : u_hi 0 = 1 := by
    have hmul : D_hi *ᵥ (![1, 1, 1, 16] : Fin 4 → ℝ) = fNode := by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hfn_vals k]
      simp only [hD_hi_entries, Fin.isValue]; fin_cases k <;> norm_num
    have heq : u_hi = ![1, 1, 1, 16] := by
      dsimp [u_hi]; rw [globalCollocApprox_def]; exact hD_hi_solve _ _ hmul
    rw [heq]; rfl
  have hr_hi_val : r_hi = ![2, 0, 0, 0] := by
    have hdiff : r_hi = D_hi *ᵥ uNode - fNode := by
      ext k; have hk := congrFun hsys_hi k; simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢; linarith
    rw [hdiff]; ext k
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hfn_vals k]
    simp only [hD_hi_entries, hu_vals, Fin.isValue]; fin_cases k <;> norm_num
  have hinv_r_val : (D_hi⁻¹ *ᵥ r_hi) 0 = -1 := by
    have hmul : D_hi *ᵥ (![-1, 0, 0, 0] : Fin 4 → ℝ) = r_hi := by
      rw [hr_hi_val]; ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      fin_cases k <;> simp [hD_hi_entries]
    rw [hD_hi_solve _ _ hmul]; rfl
  refine ⟨h1_lo, h1_hi, hinjNodes, hinjStencil, hcenter, hsort, huni2, huni3, hcd_u,
    hpde2, hpde3, hsys_lo, hsys_hi, hD_lo_unit, hD_hi_unit, ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, hu_hi_val, hu_vals 0, hinv_r_val]
  intro hbad; dsimp at hbad; linarith

end ErrorEstimator

/-! ### 2. Alternative Refinement Indicators and Error Ratio (`main.tex:570–589, 753, 766`) -/

section AlternativeIndicators

/-- Selection indicator vector $\mathbf{w}_{k,j} \in \mathbb{R}^N$ encoding the global index
`stencilIdx k j` of the $j$-th stencil point (`main.tex:575`). -/
def indicatorWeights {N n : ℕ} (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N)
    (j : Fin n) (l : Fin N) : ℝ :=
  if stencilIdx k j = l then 1 else 0

/-- Definitional formula for `indicatorWeights`. -/
theorem indicatorWeights_def {N n : ℕ} (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N)
    (j : Fin n) :
    indicatorWeights stencilIdx k j = fun l ↦ if stencilIdx k j = l then 1 else 0 := by rfl

/-- Entrywise formula for `indicatorWeights`. -/
@[simp, grind =]
theorem indicatorWeights_apply {N n : ℕ} (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N)
    (j : Fin n) (l : Fin N) :
    indicatorWeights stencilIdx k j l = if stencilIdx k j = l then 1 else 0 := by rfl

/-- When `xNodes` is injective, `indicatorWeights stencilIdx k j l` equals `1` if and only if
$\mathbf{x}_{k,j} = \mathbf{x}_l$ (`main.tex:575`). -/
theorem indicatorWeights_eq_ite_node {d N n : ℕ}
    {xNodes : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective xNodes)
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N) (j : Fin n) (l : Fin N) :
    indicatorWeights stencilIdx k j l =
      if xNodes (stencilIdx k j) = xNodes l then 1 else 0 := by
  simp only [indicatorWeights_apply, hinj.eq_iff]

/-- Dot-product extraction $\mathbf{w}_{k,j}^T \mathbf{u} = [\mathbf{u}]_{\text{stencil}(k,j)}$
(`main.tex:571, 580`). -/
theorem indicatorWeights_dotProduct_eq {N n : ℕ} (stencilIdx : Fin N → Fin n → Fin N)
    (k : Fin N) (j : Fin n) (uHat : Fin N → ℝ) :
    indicatorWeights stencilIdx k j ⬝ᵥ uHat = uHat (stencilIdx k j) := by
  simp [dotProduct, indicatorWeights_apply]

/-- Linear evaluation map sending `(c₀, a) : ℝ × EuclideanSpace ℝ (Fin d)` to the vector
`j ↦ c₀ + ⟪a, xLoc j⟫` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def affineEvalMap {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := WithLp.toLp 2 fun j ↦ p.1 + ⟪p.2, xLoc j⟫
  map_add' p q := by
    ext j; simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, inner_add_left]; ring
  map_smul' r p := by
    ext j
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
      inner_smul_left, conj_trivial]
    ring

/-- Entrywise formula for `affineEvalMap`. -/
@[simp, grind =]
theorem affineEvalMap_apply {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    affineEvalMap xLoc p j = p.1 + ⟪p.2, xLoc j⟫ := by rfl

private lemma affineRange_exists {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) :
    ∃ p : ℝ × EuclideanSpace ℝ (Fin d),
      affineEvalMap xLoc p =
        (LinearMap.range (affineEvalMap xLoc)).starProjection (WithLp.toLp 2 y) :=
  LinearMap.mem_range.mp (Submodule.starProjection_apply_mem _ _)

/-- Affine least-squares parameters `(c₀, a)` minimizing
$\sum_{j=1}^n (y_j - (c_0 + \langle \mathbf{a}, \mathbf{x}_{k,j} \rangle))^2$
(`main.tex:571–573`). -/
noncomputable def lsPlaneCoeffs {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : ℝ × EuclideanSpace ℝ (Fin d) :=
  Classical.choose (affineRange_exists xLoc y)

/-- Affine least-squares plane $\mathcal{P}_k(\mathbf{x}) = c_0 + \langle \mathbf{a},
\mathbf{x} \rangle$ fitted to values `y` at stencil points `xLoc` (`main.tex:570–573`). -/
noncomputable def lsPlane {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lsPlaneCoeffs xLoc y).1 + ⟪(lsPlaneCoeffs xLoc y).2, x⟫

/-- Definitional formula for `lsPlane`. -/
theorem lsPlane_def {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lsPlane xLoc y x = (lsPlaneCoeffs xLoc y).1 + ⟪(lsPlaneCoeffs xLoc y).2, x⟫ := by rfl

/-- `lsPlane` is an affine function $\mathbf{x} \mapsto c_0 + \langle \mathbf{a}, \mathbf{x}
\rangle$. -/
theorem lsPlane_eq_affine {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    ∃ (c₀ : ℝ) (a : EuclideanSpace ℝ (Fin d)), ∀ x, lsPlane xLoc y x = c₀ + ⟪a, x⟫ :=
  ⟨(lsPlaneCoeffs xLoc y).1, (lsPlaneCoeffs xLoc y).2, fun _ ↦ rfl⟩

/-- `lsPlane` preserves affine combinations `t • x + (1 - t) • z`. -/
theorem lsPlane_affine_comb {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (t : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    lsPlane xLoc y (t • x + (1 - t) • z) =
      t * lsPlane xLoc y x + (1 - t) * lsPlane xLoc y z := by
  simp only [lsPlane_def, inner_add_right, inner_smul_right]; ring

/-- Evaluating `lsPlane xLoc y` on `xLoc` yields the orthogonal projection of `y` onto the range
of `affineEvalMap xLoc`. -/
theorem lsPlane_eval_eq_starProjection {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) :
    WithLp.toLp 2 (fun j ↦ lsPlane xLoc y (xLoc j)) =
      (LinearMap.range (affineEvalMap xLoc)).starProjection (WithLp.toLp 2 y) := by
  have hspec : affineEvalMap xLoc (lsPlaneCoeffs xLoc y) =
      (LinearMap.range (affineEvalMap xLoc)).starProjection (WithLp.toLp 2 y) :=
    Classical.choose_spec (affineRange_exists xLoc y)
  rw [← hspec]; ext j; rfl

/-- **Least-squares optimality**: `lsPlane xLoc y` minimizes the squared residual over all affine
functions $\mathbf{x} \mapsto b_0 + \langle \mathbf{b}, \mathbf{x} \rangle$ (`main.tex:571`). -/
theorem lsPlane_minimizes_sq_vec {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (b₀ : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin n, (y j - lsPlane xLoc y (xLoc j)) ^ 2 ≤
      ∑ j : Fin n, (y j - (b₀ + ⟪b, xLoc j⟫)) ^ 2 := by
  let U := LinearMap.range (affineEvalMap xLoc)
  let yVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  let qVec : EuclideanSpace ℝ (Fin n) := affineEvalMap xLoc (b₀, b)
  have hmem := U.sub_starProjection_mem_orthogonal yVec
  have hsub : U.starProjection yVec - qVec ∈ U :=
    U.sub_mem (Submodule.starProjection_apply_mem U yVec) ⟨(b₀, b), rfl⟩
  have ho : inner ℝ (yVec - U.starProjection yVec) (U.starProjection yVec - qVec) = 0 := by
    rw [real_inner_comm]; exact hmem _ hsub
  have hdecomp : yVec - qVec = (yVec - U.starProjection yVec) + (U.starProjection yVec - qVec) := by
    abel
  have hsq : ‖yVec - U.starProjection yVec‖ ^ 2 ≤ ‖yVec - qVec‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, ho]
    linarith [sq_nonneg ‖U.starProjection yVec - qVec‖]
  dsimp only [U] at hsq
  rw [← lsPlane_eval_eq_starProjection xLoc y, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq] at hsq
  simpa [yVec, qVec] using hsq

/-- Stencil-weighted form of `lsPlane_minimizes_sq_vec` for $y_j = \mathbf{w}_{k,j}^T
\mathbf{u}_{n,m}$ (`main.tex:571`). -/
theorem lsPlane_minimizes_sq {d N n : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N) (uHat : Fin N → ℝ) (b₀ : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    let xLoc := fun j : Fin n ↦ xNodes (stencilIdx k j)
    let y : Fin n → ℝ := fun j ↦ indicatorWeights stencilIdx k j ⬝ᵥ uHat
    ∑ j : Fin n, (indicatorWeights stencilIdx k j ⬝ᵥ uHat - lsPlane xLoc y (xLoc j)) ^ 2 ≤
      ∑ j : Fin n, (indicatorWeights stencilIdx k j ⬝ᵥ uHat - (b₀ + ⟪b, xLoc j⟫)) ^ 2 :=
  lsPlane_minimizes_sq_vec (fun j ↦ xNodes (stencilIdx k j))
    (fun j ↦ indicatorWeights stencilIdx k j ⬝ᵥ uHat) b₀ b

/-- Least-squares refinement indicator $\mathbf{u}_{\mathrm{ls}}$ (`main.tex:580`): maximum over
$j \in \mathrm{Fin}\,\tilde{n}$ ($\tilde{n} \le n$) of the deviation between local solution
increments and affine least-squares plane increments. -/
noncomputable def lsIndicatorVec {d N n nTilde : ℕ} (hn : nTilde ≤ n)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (stencilIdx : Fin N → Fin n → Fin N)
    (uHat : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦
    let xLoc := fun j : Fin n ↦ xNodes (stencilIdx k j)
    let y : Fin n → ℝ := fun j ↦ indicatorWeights stencilIdx k j ⬝ᵥ uHat
    let P := lsPlane xLoc y
    sSup (Set.range fun j : Fin nTilde ↦
      |(y (Fin.castLE hn j) - uHat k) - (P (xLoc (Fin.castLE hn j)) - P (xNodes k))|)

/-- Definitional formula for `lsIndicatorVec`. -/
theorem lsIndicatorVec_def {d N n nTilde : ℕ} (hn : nTilde ≤ n)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (stencilIdx : Fin N → Fin n → Fin N)
    (uHat : Fin N → ℝ) :
    lsIndicatorVec hn xNodes stencilIdx uHat = fun k ↦
      let xLoc := fun j : Fin n ↦ xNodes (stencilIdx k j)
      let y : Fin n → ℝ := fun j ↦ indicatorWeights stencilIdx k j ⬝ᵥ uHat
      let P := lsPlane xLoc y
      sSup (Set.range fun j : Fin nTilde ↦
        |(y (Fin.castLE hn j) - uHat k) - (P (xLoc (Fin.castLE hn j)) - P (xNodes k))|) := by
  rfl

/-- Componentwise formula for `lsIndicatorVec`. -/
theorem lsIndicatorVec_apply {d N n nTilde : ℕ} (hn : nTilde ≤ n)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (stencilIdx : Fin N → Fin n → Fin N)
    (uHat : Fin N → ℝ) (k : Fin N) :
    lsIndicatorVec hn xNodes stencilIdx uHat k =
      let xLoc := fun j : Fin n ↦ xNodes (stencilIdx k j)
      let y : Fin n → ℝ := fun j ↦ indicatorWeights stencilIdx k j ⬝ᵥ uHat
      let P := lsPlane xLoc y
      sSup (Set.range fun j : Fin nTilde ↦
        |(y (Fin.castLE hn j) - uHat k) - (P (xLoc (Fin.castLE hn j)) - P (xNodes k))|) := by
  rfl

/-- Every entry of `lsIndicatorVec` is nonnegative. -/
theorem lsIndicatorVec_nonneg {d N n nTilde : ℕ} (hn : nTilde ≤ n)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (stencilIdx : Fin N → Fin n → Fin N)
    (uHat : Fin N → ℝ) (k : Fin N) :
    0 ≤ lsIndicatorVec hn xNodes stencilIdx uHat k := by
  rw [lsIndicatorVec_apply]
  rcases Nat.eq_zero_or_pos nTilde with rfl | hn_pos
  · simp
  · exact le_trans (abs_nonneg _)
      (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self (⟨0, hn_pos⟩ : Fin nTilde)))

/-- `lsIndicatorVec` vanishes at any node `k` whose center lies in the stencil and whose nodal
values agree with an affine function on the stencil. -/
theorem lsIndicatorVec_eq_zero_of_affine {d N n nTilde : ℕ} (hn : nTilde ≤ n)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (stencilIdx : Fin N → Fin n → Fin N)
    (uHat : Fin N → ℝ) {k : Fin N} (hcenter : ∃ j₀ : Fin n, xNodes (stencilIdx k j₀) = xNodes k)
    (haff : ∃ (b₀ : ℝ) (b : EuclideanSpace ℝ (Fin d)),
      uHat k = b₀ + ⟪b, xNodes k⟫ ∧
      ∀ j : Fin n, uHat (stencilIdx k j) = b₀ + ⟪b, xNodes (stencilIdx k j)⟫) :
    lsIndicatorVec hn xNodes stencilIdx uHat k = 0 := by
  rw [lsIndicatorVec_apply]
  obtain ⟨j₀, hj₀⟩ := hcenter
  obtain ⟨b₀, b, hck, hcj⟩ := haff
  let xLoc := fun j : Fin n ↦ xNodes (stencilIdx k j)
  let y : Fin n → ℝ := fun j ↦ indicatorWeights stencilIdx k j ⬝ᵥ uHat
  let P := lsPlane xLoc y
  have hy_eq : ∀ j : Fin n, y j = b₀ + ⟪b, xLoc j⟫ := fun j ↦ by
    dsimp [y, xLoc]; rw [indicatorWeights_dotProduct_eq]; exact hcj j
  have hsum_le := lsPlane_minimizes_sq xNodes stencilIdx k uHat b₀ b
  have hrhs_zero : ∑ j : Fin n, (indicatorWeights stencilIdx k j ⬝ᵥ uHat -
      (b₀ + ⟪b, xLoc j⟫)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hsub : indicatorWeights stencilIdx k j ⬝ᵥ uHat - (b₀ + ⟪b, xLoc j⟫) = 0 := by
        rw [indicatorWeights_dotProduct_eq]; exact sub_eq_zero.mpr (hcj j)
      rw [hsub, sq, mul_zero]
  have hlhs_zero : ∑ j : Fin n, (y j - P (xLoc j)) ^ 2 = 0 :=
    le_antisymm (hrhs_zero ▸ hsum_le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hfit : ∀ j : Fin n, P (xLoc j) = y j := fun j ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (y i - P (xLoc i))).mp
      hlhs_zero j (Finset.mem_univ j)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  have hxLoc0 : xLoc j₀ = xNodes k := hj₀
  have hPk : P (xNodes k) = uHat k := by
    rw [← hxLoc0, hfit j₀, hy_eq j₀, hxLoc0, hck]
  have hterm : ∀ j : Fin nTilde,
      |(y (Fin.castLE hn j) - uHat k) - (P (xLoc (Fin.castLE hn j)) - P (xNodes k))| = 0 :=
    fun j ↦ by rw [hfit (Fin.castLE hn j), hPk]; simp
  rcases Nat.eq_zero_or_pos nTilde with rfl | hn_pos
  · simp
  · refine le_antisymm (csSup_le ⟨_, Set.mem_range_self (⟨0, hn_pos⟩ : Fin nTilde)⟩ ?_) ?_
    · rintro _ ⟨j, rfl⟩; exact (hterm j).le
    · exact le_trans (abs_nonneg _)
        (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self (⟨0, hn_pos⟩ : Fin nTilde)))

/-- Residual refinement indicator $\mathbf{u}_{\mathrm{res}} = |D_{n,m+\mu}\mathbf{u}_{n,m} -
\mathbf{f}|$ (`main.tex:586`). -/
def resIndicatorVec {N : ℕ} (D_hi : Matrix (Fin N) (Fin N) ℝ)
    (u_lo fNode : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦ |(D_hi *ᵥ u_lo - fNode) k|

/-- Definitional formula for `resIndicatorVec`. -/
theorem resIndicatorVec_def {N : ℕ} (D_hi : Matrix (Fin N) (Fin N) ℝ)
    (u_lo fNode : Fin N → ℝ) :
    resIndicatorVec D_hi u_lo fNode = fun k ↦ |(D_hi *ᵥ u_lo - fNode) k| := by rfl

/-- Componentwise formula for `resIndicatorVec`. -/
@[simp, grind =]
theorem resIndicatorVec_apply {N : ℕ} (D_hi : Matrix (Fin N) (Fin N) ℝ)
    (u_lo fNode : Fin N → ℝ) (k : Fin N) :
    resIndicatorVec D_hi u_lo fNode k = |(D_hi *ᵥ u_lo - fNode) k| := by rfl

/-- Every entry of `resIndicatorVec` is nonnegative. -/
theorem resIndicatorVec_nonneg {N : ℕ} (D_hi : Matrix (Fin N) (Fin N) ℝ)
    (u_lo fNode : Fin N → ℝ) (k : Fin N) :
    0 ≤ resIndicatorVec D_hi u_lo fNode k :=
  abs_nonneg _

/-- Identity relating `resIndicatorVec` to the higher-order truncation residual `r_hi` and forward
error `uNode - u_lo`. -/
theorem resIndicatorVec_eq_abs_sub {N : ℕ} {D_hi : Matrix (Fin N) (Fin N) ℝ}
    {uNode u_lo fNode r_hi : Fin N → ℝ} (hsys : D_hi *ᵥ uNode = fNode + r_hi) (k : Fin N) :
    resIndicatorVec D_hi u_lo fNode k = |r_hi k - (D_hi *ᵥ (uNode - u_lo)) k| := by
  rw [resIndicatorVec_apply, Matrix.mulVec_sub, hsys]
  congr 1
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Ideal forward-error refinement indicator $\mathbf{u}_{\mathrm{fe}} = |\mathbf{u} -
\mathbf{u}_{n,m}|$ (`main.tex:753`). -/
def idealForwardErrorVec {N : ℕ} (uNode u_lo : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦ |uNode k - u_lo k|

/-- Definitional formula for `idealForwardErrorVec`. -/
theorem idealForwardErrorVec_def {N : ℕ} (uNode u_lo : Fin N → ℝ) :
    idealForwardErrorVec uNode u_lo = fun k ↦ |uNode k - u_lo k| := by rfl

/-- Componentwise formula for `idealForwardErrorVec`. -/
@[simp, grind =]
theorem idealForwardErrorVec_apply {N : ℕ} (uNode u_lo : Fin N → ℝ) (k : Fin N) :
    idealForwardErrorVec uNode u_lo k = |uNode k - u_lo k| := by rfl

/-- Every entry of `idealForwardErrorVec` is nonnegative. -/
theorem idealForwardErrorVec_nonneg {N : ℕ} (uNode u_lo : Fin N → ℝ) (k : Fin N) :
    0 ≤ idealForwardErrorVec uNode u_lo k :=
  abs_nonneg _

/-- Error ratio $\max_{k} \frac{|[\mathbf{u} - \mathbf{u}_{n,m}^{(L)}]_k|}{\max\{\varepsilon,
[\mathbf{u}_{\mathrm{ref}}^{(L)}]_k\}}$ (`eq:errorratio`, `main.tex:766`). -/
noncomputable def errorRatio {N : ℕ} (ε : ℝ) (uNode u_lo u_ref : Fin N → ℝ) : ℝ :=
  sSup (Set.range fun k : Fin N ↦ |uNode k - u_lo k| / max ε (u_ref k))

/-- Definitional formula for `errorRatio`. -/
theorem errorRatio_def {N : ℕ} (ε : ℝ) (uNode u_lo u_ref : Fin N → ℝ) :
    errorRatio ε uNode u_lo u_ref =
      sSup (Set.range fun k : Fin N ↦ |uNode k - u_lo k| / max ε (u_ref k)) := by rfl

/-- Nonnegativity of `errorRatio` whenever `∀ k, 0 ≤ max ε (u_ref k)` (in particular when
`0 ≤ ε`). -/
theorem errorRatio_nonneg {N : ℕ} (ε : ℝ) (uNode u_lo u_ref : Fin N → ℝ)
    (hmax : ∀ k, 0 ≤ max ε (u_ref k)) :
    0 ≤ errorRatio ε uNode u_lo u_ref := by
  rw [errorRatio_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact le_trans (div_nonneg (abs_nonneg _) (hmax ⟨0, hN⟩))
      (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self (⟨0, hN⟩ : Fin N)))

/-- `errorRatio ≤ 1` whenever every forward error is bounded by `max ε (u_ref k) ≥ 0`. -/
theorem errorRatio_le_one_of_le {N : ℕ} (ε : ℝ) (uNode u_lo u_ref : Fin N → ℝ)
    (hmax : ∀ k, 0 ≤ max ε (u_ref k)) (hle : ∀ k, |uNode k - u_lo k| ≤ max ε (u_ref k)) :
    errorRatio ε uNode u_lo u_ref ≤ 1 := by
  rw [errorRatio_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine csSup_le ⟨_, Set.mem_range_self (⟨0, hN⟩ : Fin N)⟩ ?_
    rintro _ ⟨k, rfl⟩
    exact div_le_one_of_le₀ (hle k) (hmax k)

/-- For the ideal forward-error indicator `idealForwardErrorVec`, `errorRatio ≤ 1`. -/
theorem errorRatio_idealForwardErrorVec_le_one {N : ℕ} (ε : ℝ) (uNode u_lo : Fin N → ℝ) :
    errorRatio ε uNode u_lo (idealForwardErrorVec uNode u_lo) ≤ 1 :=
  errorRatio_le_one_of_le ε uNode u_lo (idealForwardErrorVec uNode u_lo)
    (fun _ ↦ le_trans (abs_nonneg _) (le_max_right _ _)) (fun _ ↦ le_max_right _ _)

/-- If `0 < ε` and at least one node exceeds tolerance `ε`, then `errorRatio` for
`idealForwardErrorVec` attains `1`. -/
theorem errorRatio_idealForwardErrorVec_eq_one {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (uNode u_lo : Fin N → ℝ) (hex : ∃ k : Fin N, ε ≤ |uNode k - u_lo k|) :
    errorRatio ε uNode u_lo (idealForwardErrorVec uNode u_lo) = 1 := by
  refine le_antisymm (errorRatio_idealForwardErrorVec_le_one ε uNode u_lo) ?_
  obtain ⟨k, hk⟩ := hex
  have hpos : 0 < |uNode k - u_lo k| := lt_of_lt_of_le hε hk
  have hmax : max ε (idealForwardErrorVec uNode u_lo k) = |uNode k - u_lo k| := by
    rw [idealForwardErrorVec_apply, max_eq_right hk]
  exact le_csSup (Set.finite_range _).bddAbove ⟨k, by dsimp only; rw [hmax, div_self hpos.ne']⟩

/-- Upper bound for `errorRatio` with `errorEstVec`: when `0 < ε`, the ratio exceeds `1` by at
most the maximum normalized higher-order error `|uNode k - u_hi k| / ε`. -/
theorem errorRatio_errorEstVec_le {N : ℕ} {ε : ℝ} (hε : 0 < ε) (uNode u_lo u_hi : Fin N → ℝ) :
    errorRatio ε uNode u_lo (errorEstVec u_lo u_hi) ≤
      1 + sSup (Set.range fun k : Fin N ↦ |uNode k - u_hi k| / ε) := by
  rw [errorRatio_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine csSup_le ⟨_, Set.mem_range_self (⟨0, hN⟩ : Fin N)⟩ ?_
    rintro _ ⟨k, rfl⟩
    have htri : |uNode k - u_lo k| ≤ errorEstVec u_lo u_hi k + |uNode k - u_hi k| := by
      have h := abs_errorEstVec_sub_forwardError_le uNode u_lo u_hi k
      linarith [(abs_le.mp h).1]
    have hmax_pos : 0 < max ε (errorEstVec u_lo u_hi k) := lt_of_lt_of_le hε (le_max_left _ _)
    have h1 : |uNode k - u_lo k| / max ε (errorEstVec u_lo u_hi k) ≤
        1 + |uNode k - u_hi k| / max ε (errorEstVec u_lo u_hi k) := by
      rw [div_le_iff₀ hmax_pos, add_mul, one_mul, div_mul_cancel₀ _ hmax_pos.ne']
      have hmax_le : errorEstVec u_lo u_hi k ≤ max ε (errorEstVec u_lo u_hi k) := le_max_right _ _
      linarith
    have h2 : |uNode k - u_hi k| / max ε (errorEstVec u_lo u_hi k) ≤ |uNode k - u_hi k| / ε :=
      div_le_div_of_nonneg_left (abs_nonneg _) hε (le_max_left _ _)
    have h3 : |uNode k - u_hi k| / ε ≤
        sSup (Set.range fun i : Fin N ↦ |uNode i - u_hi i| / ε) :=
      le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self k)
    linarith

end AlternativeIndicators

end Papers.arxiv_2607_14057
