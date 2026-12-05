module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.CoefficientClasses
public import Papers.arxiv_2605_20004.RadialSphericalHarmonics
public import Papers.arxiv_2605_20004.SmoothCoefficientDN

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Liouville Conductivity Counterexamples and Barycentric DN Identities

Appendix A of Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`), formalized in Lean with standard axioms. Using the Liouville
transform $\gamma_N = w_N^2$ from the radial Schrödinger ground state $w_N > 0$ on
$\overline{B}(0, 1)$, we derive the exact conductivity Dirichlet-to-Neumann eigenvalues
$\kappa_{\ell, N}^{(n)} = \mu_{\ell, N}^{(n)} - \mu_{0, N}^{(n)}$ in every dimension $n \ge 2$,
prove general barycentric DN identities, construct the three-dimensional real-analytic
counterexample $\Lambda_\gamma = \frac12 \Lambda_{\gamma_1} + \frac12 \Lambda_{\gamma_2}$ with
non-proportional conductivities, and deduce a two-valued random conductivity $\Gamma$ with
$\mathbb{E}[\Lambda_\Gamma] = \Lambda_{\gamma_*}$ while $\gamma_* \ne \mathbb{E}\Gamma$.

## Main declarations

* **General-$n$ Liouville family**: `liouvilleConductivity`, `liouvilleHarmonicSolW1p`,
  `boundaryTraceL_liouvilleHarmonicSolW1p`, `conductivityEnergyFormL_liouvilleHarmonicSolW1p`,
  `harmonicLift_liouvilleConductivity_mvPoly`, `dnMap_liouvilleConductivity_harmonicPoly`,
  `barycentric_liouvilleConductivity_dnMap`.
* **Three-dimensional counterexample**: `condCounterexample1`, `condCounterexampleMid`,
  `condCounterexample2`, `condCounterexample_pairwise_ne`, `condCounterexample_not_posSMul`,
  `condCounterexample_half_dnMap`.
* **Random conductivity expectation counterexample**: `meanConductivity`,
  `condCounterexampleMeasure`, `twoValuedRadialConductivity`,
  `weakOpExpectation_twoValuedRadialConductivity_eq`,
  `condCounterexampleMid_ne_meanConductivity`,
  `exists_twoValued_random_conductivity_mean_dn_eq_deterministic`.

## Source correspondence

* `\label{app:conductivity-DN-counterexamples}`,
  `\label{eq:kappa-N-formula}`: `liouvilleConductivity`, `liouvilleHarmonicSolW1p`,
  `dnMap_liouvilleConductivity_harmonicPoly`, `barycentric_liouvilleConductivity_dnMap`.
* `\label{prop:conductivity-DN-counterexample}`, `\label{eq:conductivity-half-counterexample}`:
  `condCounterexample1`, `condCounterexampleMid`, `condCounterexample2`,
  `condCounterexample_pairwise_ne`, `condCounterexample_half_dnMap`,
  `condCounterexample_not_posSMul`.
* `\label{cor:random-conductivity-mean-DN-deterministic}`: `meanConductivity`,
  `condCounterexampleMeasure`, `twoValuedRadialConductivity`,
  `weakOpExpectation_twoValuedRadialConductivity_eq`,
  `condCounterexampleMid_ne_meanConductivity`,
  `exists_twoValued_random_conductivity_mean_dn_eq_deterministic`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
open TopologicalSpace TauCeti TauCeti.PDE
open MvPolynomial (eval harmonicSubmodule isHomogeneous_one mem_harmonicSubmodule_iff)
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

local notation:max "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Bd " Ω:max => IsBounded (SetLike.coe Ω)
local notation:max "cl " Ω:max => closure (SetLike.coe Ω)
local notation:max "UB " n:max => (unitBallOpens n : Set (Euc n))
local notation:max "W12 " n:max => W1p volume (unitBallOpens n) 2

/-! ### 1. General-$n$ Liouville Conductivities and Weak PDE Analysis -/

section LiouvilleFamily

private lemma cd1 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ → E₂} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ContDiff ℝ 1 f := hf.of_le (by simp)

private lemma contOn_grad {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U) {u : Euc n → ℝ}
    (hu : ContDiffOn ℝ 2 u U) : ContinuousOn (∇ u) U :=
  (toDual ℝ (Euc n)).symm.continuous.comp_continuousOn
    (hu.fderiv_of_isOpen hU (m := 1) le_rfl).continuousOn

private lemma grad_eq {n : ℕ} {f : Euc n → ℝ} {x g : Euc n}
    (h : HasFDerivAt f (toDual ℝ (Euc n) g) x) : ∇ f x = g :=
  (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

private lemma grad_mul {n : ℕ} {f g : Euc n → ℝ} {x : Euc n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x :=
  grad_eq ((hf.hasFDerivAt.fun_mul hg.hasFDerivAt).congr_fderiv (by
    ext w
    simp only [add_apply, smul_apply, toDual_apply_apply, inner_add_left, real_inner_smul_left,
      inner_gradient_left, smul_eq_mul]
    ring))

private lemma grad_div_identity {n : ℕ} {f g : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    g x • ∇ (fun y ↦ f y / g y) x = ∇ f x - (f x / g x) • ∇ g x := by
  have hu : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
    simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgx)
  have heq : (fun y ↦ g y * (f y / g y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.continuousAt.eventually_ne hgx] with y hy
    exact mul_div_cancel₀ (f y) hy
  have hgrad : ∇ (fun y ↦ g y * (f y / g y)) x = ∇ f x := by
    change (toDual ℝ (Euc n)).symm (fderiv ℝ (fun y ↦ g y * (f y / g y)) x) =
      (toDual ℝ (Euc n)).symm (fderiv ℝ f x)
    rw [heq.fderiv_eq]
  rw [grad_mul hg hu] at hgrad
  exact eq_sub_of_add_eq' hgrad

private lemma memLp_ball {n : ℕ} {E : Type} [NormedAddCommGroup E] {f : Euc n → E}
    (hf : ContinuousOn f (closedBall (0 : Euc n) 1)) :
    MemLp f 2 (volume.restrict (UB n)) :=
  hf.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
    (unitBallOpens n).isOpen.measurableSet (coe_unitBallOpens n ▸ ball_subset_closedBall) 2

private def contDiffOnBallToW1p {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U)
    (hsub : closedBall (0 : Euc n) 1 ⊆ U) {f : Euc n → ℝ} (hf : ContDiffOn ℝ 2 f U) : W12 n :=
  let hv := memLp_ball (hf.continuousOn.mono hsub)
  let hg := memLp_ball ((contOn_grad hU hf).mono hsub)
  W1p.mk (hv.toLp f) (hg.toLp (∇ f)) <|
    ((hasWeakFDerivOn_gradient_of_contDiffOn
      ((hf.mono ((coe_unitBallOpens n ▸ ball_subset_closedBall).trans hsub)).of_le
        one_le_two)).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma value_contDiffOnBallToW1p_ae {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U)
    (hsub : closedBall (0 : Euc n) 1 ⊆ U) {f : Euc n → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    W1p.value (contDiffOnBallToW1p hU hsub hf) =ᵐ[volume.restrict (UB n)] f := by
  rw [contDiffOnBallToW1p, W1p.value_mk]; exact MemLp.coeFn_toLp _

private lemma gradient_contDiffOnBallToW1p_ae {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U)
    (hsub : closedBall (0 : Euc n) 1 ⊆ U) {f : Euc n → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    W1p.gradient (contDiffOnBallToW1p hU hsub hf) =ᵐ[volume.restrict (UB n)] ∇ f := by
  rw [contDiffOnBallToW1p, W1p.gradient_mk]; exact MemLp.coeFn_toLp _

private lemma clm_eq_of_contDiff {n : ℕ} (hn : 2 ≤ n) {L₁ L₂ : W12 n →L[ℝ] ℝ}
    (h : ∀ (φ : Euc n → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ),
      L₁ (contDiffToUnitBallW1p φ (cd1 hφ)) = L₂ (contDiffToUnitBallW1p φ (cd1 hφ)))
    (v : W12 n) : L₁ v = L₂ v :=
  (isClosed_eq L₁.continuous L₂.continuous).closure_subset_iff.mpr
    (by rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ)
    ((dense_contDiff_unitBallW1p hn).closure_eq.symm ▸ mem_univ v)

private lemma closure_unitBall_eq_closedBall {n : ℕ} (hn : 2 ≤ n) :
    cl (unitBallOpens n) = closedBall (0 : Euc n) 1 := by
  have : Nontrivial (Euc n) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    simpa using congrArg (fun x : Euc n ↦ x ⟨0, by omega⟩) h⟩⟩
  simpa [coe_unitBallOpens] using closure_ball (0 : Euc n) one_ne_zero

private lemma closure_unitBall_subset_closedBall (n : ℕ) :
    cl (unitBallOpens n) ⊆ closedBall (0 : Euc n) 1 :=
  closure_minimal (coe_unitBallOpens n ▸ ball_subset_closedBall) isClosed_closedBall

private def liouvilleOpen (n : ℕ) (lam : ℝ) (N : ℕ) : Set (Euc n) :=
  ball (0 : Euc n) (radialAnalyticRadius lam N) ∩
    radialHarmonicSol (n := n) lam 0 N 1 ⁻¹' Ioi 0

private lemma isOpen_liouvilleOpen {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) : IsOpen (liouvilleOpen n lam N) :=
  (contDiffOn_radialHarmonicSol (ℓ := 0) hN hlam 1).continuousOn.isOpen_inter_preimage
    isOpen_ball isOpen_Ioi

private lemma closedBall_subset_liouvilleOpen {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) :
    closedBall (0 : Euc n) 1 ⊆ liouvilleOpen n lam N := fun _ hx ↦
  ⟨closedBall_subset_ball (one_lt_radialAnalyticRadius hN hlam) hx,
    radialHarmonicSol_zero_one_pos hn hN hlam hx⟩

private lemma closure_unitBall_subset_liouvilleOpen {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) :
    cl (unitBallOpens n) ⊆ liouvilleOpen n lam N :=
  (closure_unitBall_subset_closedBall n).trans (closedBall_subset_liouvilleOpen hn hN hlam)

private lemma contDiffOn_liouvilleSol {n : ℕ} {lam : ℝ} (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x ↦
      radialHarmonicSol (n := n) lam ℓ N P x / radialHarmonicSol (n := n) lam 0 N 1 x)
      (liouvilleOpen n lam N) :=
  ((contDiffOn_radialHarmonicSol hN hlam P).mono inter_subset_left).div
    ((contDiffOn_radialHarmonicSol (ℓ := 0) hN hlam 1).mono inter_subset_left) fun _ hx ↦ hx.2.ne'

private lemma contDiffOn_liouvilleSq {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x ↦ radialHarmonicSol (n := n) lam 0 N 1 x ^ 2)
      (liouvilleOpen n lam N) :=
  ((contDiffOn_radialHarmonicSol (ℓ := 0) hN hlam 1).mono inter_subset_left).pow 2

/-- Liouville conductivity $\gamma_N = w_N^2 \in \mathcal{G}_+^\infty(B(0, 1))$ for $n \ge 2$,
$N \ge 1$, and $\lambda > 2N$, where $w_N$ is the positive radial ground state solving
$(-\Delta + Q_N) w_N = 0$ with $w_N|_{\partial B} = 1$. -/
def liouvilleConductivity {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) : SmoothPosConductivity (unitBallOpens n) :=
  SmoothPosConductivity.ofPointwisePos (isBounded_unitBallOpens n)
    (SmoothOnClosure.ofContDiffOn (isOpen_liouvilleOpen hN hlam)
      (closure_unitBall_subset_liouvilleOpen hn hN hlam)
      (fun x ↦ radialHarmonicSol (n := n) lam 0 N 1 x ^ 2)
      (contDiffOn_liouvilleSq hN hlam))
    fun x ↦ by
      rw [SmoothOnClosure.ofContDiffOn_apply]
      exact sq_pos_of_pos (radialHarmonicSol_zero_one_pos hn hN hlam
        (closure_unitBall_subset_closedBall n x.2))

@[simp, grind =]
theorem liouvilleConductivity_apply {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) (x : cl (unitBallOpens n)) :
    liouvilleConductivity hn hN hlam x = radialHarmonicSol (n := n) lam 0 N 1 x.1 ^ 2 := by
  rw [liouvilleConductivity, SmoothPosConductivity.ofPointwisePos_apply,
    SmoothOnClosure.ofContDiffOn_apply]

/-- Ambient evaluation of `liouvilleConductivity` on $\overline{B}(0, 1)$. -/
theorem liouvilleConductivity_eval_of_mem_closedBall {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {x : Euc n} (hx : x ∈ closedBall (0 : Euc n) 1) :
    (liouvilleConductivity hn hN hlam).eval x = radialHarmonicSol (n := n) lam 0 N 1 x ^ 2 := by
  have hxcl : x ∈ cl (unitBallOpens n) := (closure_unitBall_eq_closedBall hn).symm ▸ hx
  rw [SmoothPosConductivity.eval_of_mem_closure _ hxcl, liouvilleConductivity_apply]

/-- On the unit sphere $\|x\| = 1$, `liouvilleConductivity` equals $1$. -/
theorem liouvilleConductivity_eq_one_of_norm_eq_one {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) (x : cl (unitBallOpens n)) (hx : ‖x.1‖ = 1) :
    liouvilleConductivity hn hN hlam x = 1 := by
  rw [liouvilleConductivity_apply, radialHarmonicSol_zero_one_eq_one_of_norm_eq_one hn hN hlam hx,
    one_pow]

/-- Every `liouvilleConductivity` extends to a positive real-analytic function on an open
neighborhood of $\overline{B}(0, 1)$. -/
theorem exists_open_analyticOnNhd_liouvilleConductivity {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) :
    ∃ (U : Set (Euc n)) (g : Euc n → ℝ), IsOpen U ∧ closedBall (0 : Euc n) 1 ⊆ U ∧
      AnalyticOnNhd ℝ g U ∧ (∀ x ∈ U, 0 < g x) ∧
      ∀ x ∈ closedBall (0 : Euc n) 1, (liouvilleConductivity hn hN hlam).eval x = g x := by
  refine ⟨liouvilleOpen n lam N, fun x ↦ radialHarmonicSol (n := n) lam 0 N 1 x ^ 2,
    isOpen_liouvilleOpen hN hlam, closedBall_subset_liouvilleOpen hn hN hlam, ?_, ?_, ?_⟩
  · exact ((analyticOnNhd_radialHarmonicSol (ℓ := 0) hN hlam 1).mono inter_subset_left).pow 2
  · intro x hx; exact sq_pos_of_pos hx.2
  · intro x hx; exact liouvilleConductivity_eval_of_mem_closedBall hn hN hlam hx

/-- Sobolev lift $u = v_\ell / w_N \in W^{1,2}(B(0, 1))$ for the Liouville conductivity PDE
$\nabla \cdot (\gamma_N \nabla u) = 0$ with boundary polynomial $P$. -/
def liouvilleHarmonicSolW1p {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) : W12 n :=
  contDiffOnBallToW1p (isOpen_liouvilleOpen hN hlam) (closedBall_subset_liouvilleOpen hn hN hlam)
    ((contDiffOn_liouvilleSol ℓ hN hlam P).of_le (by simp))

/-- Almost everywhere value formula for `liouvilleHarmonicSolW1p` on $B(0, 1)$. -/
theorem value_liouvilleHarmonicSolW1p_ae {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (ℓ : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) :
    W1p.value (liouvilleHarmonicSolW1p hn ℓ hN hlam P) =ᵐ[volume.restrict (UB n)] fun x ↦
      radialHarmonicSol (n := n) lam ℓ N P x / radialHarmonicSol (n := n) lam 0 N 1 x :=
  value_contDiffOnBallToW1p_ae (isOpen_liouvilleOpen hN hlam)
    (closedBall_subset_liouvilleOpen hn hN hlam) _

/-- Almost everywhere gradient formula for `liouvilleHarmonicSolW1p` on $B(0, 1)$. -/
theorem gradient_liouvilleHarmonicSolW1p_ae {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (ℓ : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) :
    W1p.gradient (liouvilleHarmonicSolW1p hn ℓ hN hlam P) =ᵐ[volume.restrict (UB n)]
      ∇ (fun x ↦ radialHarmonicSol (n := n) lam ℓ N P x /
        radialHarmonicSol (n := n) lam 0 N 1 x) :=
  gradient_contDiffOnBallToW1p_ae (isOpen_liouvilleOpen hN hlam)
    (closedBall_subset_liouvilleOpen hn hN hlam) _

private lemma contDiff_one_mvPolynomial_eval (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (fun x : Euc n ↦ eval (fun i ↦ x i) P) :=
  cd1 (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap P).contDiff

/-- On $\partial B(0, 1)$, `liouvilleHarmonicSolW1p` has the same trace as $P$. -/
theorem boundaryTraceL_liouvilleHarmonicSolW1p {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (ℓ : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) :
    boundaryTraceL (unitBallOpens n) (liouvilleHarmonicSolW1p hn ℓ hN hlam P) =
      boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P) := by
  have hn0 : 0 < n := by omega
  have hLip := isBoundedLipschitzDomain_unitBallOpens hn
  rw [boundaryTraceL_eq_iff, mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hn0 hLip]
  let u : Euc n → ℝ := fun x ↦
    radialHarmonicSol (n := n) lam ℓ N P x / radialHarmonicSol (n := n) lam 0 N 1 x
  let p : Euc n → ℝ := fun x ↦ eval (fun i ↦ x i) P
  have huc : ContinuousOn u (closedBall 0 1) :=
    (contDiffOn_liouvilleSol ℓ hN hlam P).continuousOn.mono
      (closedBall_subset_liouvilleOpen hn hN hlam)
  have hpc : ContinuousOn p (closedBall 0 1) :=
    (contDiff_one_mvPolynomial_eval n P).continuous.continuousOn
  have hsub_cont : ContinuousOn (fun x ↦ u x - p x) (cl (unitBallOpens n)) :=
    ((huc.sub hpc : ContinuousOn (fun x ↦ u x - p x) (closedBall 0 1)).mono
      (closure_unitBall_subset_closedBall n))
  have hval : W1p.value (liouvilleHarmonicSolW1p hn ℓ hN hlam P - mvPolyToUnitBallW1pₗ n P)
      =ᵐ[volume.restrict (UB n)] fun x ↦ u x - p x := by
    have hsub : W1p.value (liouvilleHarmonicSolW1p hn ℓ hN hlam P - mvPolyToUnitBallW1pₗ n P) =
        W1p.value (liouvilleHarmonicSolW1p hn ℓ hN hlam P) -
          W1p.value (mvPolyToUnitBallW1pₗ n P) := by
      rw [← W1p.valueL_apply (mu := volume), map_sub, W1p.valueL_apply, W1p.valueL_apply]
    rw [hsub]
    filter_upwards [Lp.coeFn_sub (W1p.value (liouvilleHarmonicSolW1p hn ℓ hN hlam P))
        (W1p.value (mvPolyToUnitBallW1pₗ n P)),
      value_liouvilleHarmonicSolW1p_ae hn ℓ hN hlam P,
      value_mvPolyToUnitBallW1pₗ_ae n P] with x hx hu hp
    rw [hx, Pi.sub_apply, hu, hp]
  have htr := frontierTraceEuclidL_ae_eq_of_continuousOn hn0 hLip hsub_cont hval
  apply Lp.ext
  filter_upwards [htr, Lp.coeFn_zero ℝ 2 (euclideanSurfaceMeasure (UB n)),
    (euclideanSurfaceMeasure_def (UB n)).symm ▸ ae_restrict_mem isClosed_frontier.measurableSet]
    with x hx h0 hxf
  rw [hx, h0, Pi.zero_apply]
  rw [coe_unitBallOpens, frontier_ball (0 : Euc n) one_ne_zero, mem_sphere_zero_iff_norm] at hxf
  simp only [u, p, radialHarmonicSol_eq_eval_of_norm_eq_one hn hN hlam P hxf,
    radialHarmonicSol_zero_one_eq_one_of_norm_eq_one hn hN hlam hxf, div_one, sub_self]

/-- Weak Liouville conductivity energy identity against every $v \in W^{1,2}(B(0, 1))$. -/
theorem conductivityEnergyFormL_liouvilleHarmonicSolW1p {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {ℓ N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℝ ℓ) (v : W12 n) :
    conductivityEnergyFormL (Ω := unitBallOpens n)
        ((liouvilleConductivity hn hN hlam).memLp_top_eval_of_isBounded
          (isBounded_unitBallOpens n) volume)
        (liouvilleHarmonicSolW1p hn ℓ hN hlam P) v =
      radialConductivityDNEigenvalue n lam ℓ N * spherePairingLinear n ℓ P v := by
  have hU := isOpen_liouvilleOpen (n := n) hN hlam
  have hsub := closedBall_subset_liouvilleOpen hn hN hlam
  have hsub_cl := closure_unitBall_subset_liouvilleOpen hn hN hlam
  let w : Euc n → ℝ := radialHarmonicSol (n := n) lam 0 N 1
  let vL : Euc n → ℝ := radialHarmonicSol (n := n) lam ℓ N P
  let u : Euc n → ℝ := fun x ↦ vL x / w x
  have hw_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) w (liouvilleOpen n lam N) :=
    (contDiffOn_radialHarmonicSol (ℓ := 0) hN hlam 1).mono inter_subset_left
  have hv_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) vL (liouvilleOpen n lam N) :=
    (contDiffOn_radialHarmonicSol hN hlam P).mono inter_subset_left
  let L₁ : W12 n →L[ℝ] ℝ :=
    (conductivityEnergyFormL (Ω := unitBallOpens n)
      ((liouvilleConductivity hn hN hlam).memLp_top_eval_of_isBounded
        (isBounded_unitBallOpens n) volume)) (liouvilleHarmonicSolW1p hn ℓ hN hlam P)
  let L₂ : W12 n →L[ℝ] ℝ := radialConductivityDNEigenvalue n lam ℓ N • spherePairingLinear n ℓ P
  change L₁ v = L₂ v
  refine clm_eq_of_contDiff hn (fun φ hφ ↦ ?_) v
  let φW : W12 n := contDiffToUnitBallW1p φ (cd1 hφ)
  let wφW : W12 n := contDiffOnBallToW1p hU hsub ((hw_cd.mul hφ.contDiffOn).of_le (by simp))
  let vφW : W12 n := contDiffOnBallToW1p hU hsub ((hv_cd.mul hφ.contDiffOn).of_le (by simp))
  have hP0 : (1 : MvPolynomial (Fin n) ℝ) ∈ harmonicSubmodule (Fin n) ℝ 0 :=
    mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one (Fin n) ℝ, by
      simpa only [← MvPolynomial.C_1] using MvPolynomial.laplacian_C (1 : ℝ)⟩
  have hPh := (mem_harmonicSubmodule_iff.mp hP).1
  have hInt1 := integral_schrodinger_radialHarmonicSol_eq_spherePairingLinear hn hN hlam hP wφW
  have hInt2 := integral_schrodinger_radialHarmonicSol_eq_spherePairingLinear hn hN hlam hP0 vφW
  have hn0 : 0 < n := by omega
  have hLip := isBoundedLipschitzDomain_unitBallOpens hn
  have hPair1 : spherePairingLinear n ℓ P wφW = spherePairingLinear n ℓ P φW := by
    rw [spherePairingLinear_eq_integral_frontierTraceEuclidL hn hPh wφW,
      spherePairingLinear_eq_integral_frontierTraceEuclidL hn hPh φW]
    have htr1 := frontierTraceEuclidL_ae_eq_of_continuousOn hn0 hLip
      ((hw_cd.continuousOn.mul hφ.continuous.continuousOn).mono hsub_cl)
      (value_contDiffOnBallToW1p_ae hU hsub ((hw_cd.mul hφ.contDiffOn).of_le (by simp)))
    have htr2 := frontierTraceEuclidL_ae_eq_of_continuousOn hn0 hLip
      hφ.continuous.continuousOn (value_contDiffToUnitBallW1p_ae φ (cd1 hφ))
    refine integral_congr_ae ?_
    filter_upwards [htr1, htr2,
      (euclideanSurfaceMeasure_def (UB n)).symm ▸ ae_restrict_mem isClosed_frontier.measurableSet]
      with x hx1 hx2 hxf
    rw [coe_unitBallOpens, frontier_ball (0 : Euc n) one_ne_zero, mem_sphere_zero_iff_norm] at hxf
    rw [hx1, hx2]
    change (MvPolynomial.eval (fun i ↦ x.ofLp i) P) * (w x * φ x) = _
    rw [show w x = radialHarmonicSol lam 0 N 1 x from rfl,
      radialHarmonicSol_zero_one_eq_one_of_norm_eq_one hn hN hlam hxf, one_mul]
  have hPair2 : spherePairingLinear n 0 1 vφW = spherePairingLinear n ℓ P φW := by
    rw [spherePairingLinear_eq_integral_frontierTraceEuclidL hn (isHomogeneous_one (Fin n) ℝ) vφW,
      spherePairingLinear_eq_integral_frontierTraceEuclidL hn hPh φW]
    have htr1 := frontierTraceEuclidL_ae_eq_of_continuousOn hn0 hLip
      ((hv_cd.continuousOn.mul hφ.continuous.continuousOn).mono hsub_cl)
      (value_contDiffOnBallToW1p_ae hU hsub ((hv_cd.mul hφ.contDiffOn).of_le (by simp)))
    have htr2 := frontierTraceEuclidL_ae_eq_of_continuousOn hn0 hLip
      hφ.continuous.continuousOn (value_contDiffToUnitBallW1p_ae φ (cd1 hφ))
    refine integral_congr_ae ?_
    filter_upwards [htr1, htr2,
      (euclideanSurfaceMeasure_def (UB n)).symm ▸ ae_restrict_mem isClosed_frontier.measurableSet]
      with x hx1 hx2 hxf
    rw [coe_unitBallOpens, frontier_ball (0 : Euc n) one_ne_zero, mem_sphere_zero_iff_norm] at hxf
    rw [hx1, hx2, map_one, one_mul]
    change (vL x * φ x) = _
    rw [show vL x = radialHarmonicSol lam ℓ N P x from rfl,
      radialHarmonicSol_eq_eval_of_norm_eq_one hn hN hlam P hxf]
  have hAlg : L₁ φW =
      (∫ x in UB n, (⟪W1p.gradient wφW x, ∇ vL x⟫_ℝ +
        radialPotentialFun lam N x * vL x * W1p.value wφW x)) -
      (∫ x in UB n, (⟪W1p.gradient vφW x, ∇ w x⟫_ℝ +
        radialPotentialFun lam N x * w x * W1p.value vφW x)) := by
    have hi1 : IntegrableOn (fun x ↦ ⟪W1p.gradient wφW x, ∇ vL x⟫_ℝ +
        radialPotentialFun lam N x * vL x * W1p.value wφW x) (UB n) volume := by
      have hg := (contOn_grad hU (hv_cd.of_le (by simp))).mono hsub
      have hQ := ((contDiffOn_radialPotentialFun hN hlam).continuousOn.mul
        (contDiffOn_radialHarmonicSol (ℓ := ℓ) hN hlam P).continuousOn).mono
          (closedBall_subset_ball (one_lt_radialAnalyticRadius hN hlam))
      have hiG := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient wφW) ((memLp_ball hg).toLp (∇ vL))
      have hiV := L2.integrable_inner (𝕜 := ℝ) (W1p.value wφW)
        ((memLp_ball hQ).toLp (radialPotentialFun lam N * radialHarmonicSol lam ℓ N P))
      refine (hiG.add hiV).congr ?_
      filter_upwards [(memLp_ball hg).coeFn_toLp, (memLp_ball hQ).coeFn_toLp] with x hxg hxQ
      rw [Pi.add_apply, RCLike.inner_apply, RCLike.conj_to_real, real_inner_comm]
      rw [hxg, hxQ]
      rw [Pi.mul_apply, real_inner_comm (∇ vL x)]
    have hi2 : IntegrableOn (fun x ↦ ⟪W1p.gradient vφW x, ∇ w x⟫_ℝ +
        radialPotentialFun lam N x * w x * W1p.value vφW x) (UB n) volume := by
      have hg := (contOn_grad hU (hw_cd.of_le (by simp))).mono hsub
      have hQ : ContinuousOn (radialPotentialFun (n := n) lam N *
          radialHarmonicSol (n := n) lam 0 N 1) (closedBall (0 : Euc n) 1) :=
        ((contDiffOn_radialPotentialFun (n := n) hN hlam).continuousOn.mul
          (contDiffOn_radialHarmonicSol (n := n) (ℓ := 0) hN hlam 1).continuousOn).mono
            (closedBall_subset_ball (one_lt_radialAnalyticRadius hN hlam))
      have hiG := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient vφW) ((memLp_ball hg).toLp (∇ w))
      have hiV := L2.integrable_inner (𝕜 := ℝ) (W1p.value vφW)
        ((memLp_ball hQ).toLp (radialPotentialFun lam N * radialHarmonicSol lam 0 N 1))
      refine (hiG.add hiV).congr ?_
      filter_upwards [(memLp_ball hg).coeFn_toLp, (memLp_ball hQ).coeFn_toLp] with x hxg hxQ
      rw [Pi.add_apply, RCLike.inner_apply, RCLike.conj_to_real, real_inner_comm]
      rw [hxg, hxQ]
      rw [Pi.mul_apply, real_inner_comm (∇ w x)]
    dsimp only [L₁]
    rw [conductivityEnergyFormL_apply, ← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (unitBallOpens n).isOpen.measurableSet,
      gradient_liouvilleHarmonicSolW1p_ae hn ℓ hN hlam P,
      gradient_contDiffToUnitBallW1p_ae φ (cd1 hφ),
      gradient_contDiffOnBallToW1p_ae hU hsub ((hw_cd.mul hφ.contDiffOn).of_le (by simp)),
      value_contDiffOnBallToW1p_ae hU hsub ((hw_cd.mul hφ.contDiffOn).of_le (by simp)),
      gradient_contDiffOnBallToW1p_ae hU hsub ((hv_cd.mul hφ.contDiffOn).of_le (by simp)),
      value_contDiffOnBallToW1p_ae hU hsub ((hv_cd.mul hφ.contDiffOn).of_le (by simp))]
      with x hx hgu hgφ hgwφ hvwφ hgvφ hvvφ
    have hxU : x ∈ liouvilleOpen n lam N :=
      closedBall_subset_liouvilleOpen hn hN hlam
        (ball_subset_closedBall (coe_unitBallOpens n ▸ hx))
    have hwd : DifferentiableAt ℝ w x :=
      ((hw_cd.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)).differentiableAt one_ne_zero
    have hvd : DifferentiableAt ℝ vL x :=
      ((hv_cd.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)).differentiableAt one_ne_zero
    have hφd : DifferentiableAt ℝ φ x := (cd1 hφ).differentiable one_ne_zero x
    have hdiv := grad_div_identity hvd hwd hxU.2.ne'
    have hmul1 : ∇ (fun y ↦ w y * φ y) x = φ x • ∇ w x + w x • ∇ φ x := grad_mul hwd hφd
    have hmul2 : ∇ (fun y ↦ vL y * φ y) x = φ x • ∇ vL x + vL x • ∇ φ x := grad_mul hvd hφd
    have hγx : (liouvilleConductivity hn hN hlam).eval x = w x ^ 2 := by
      rw [SmoothPosConductivity.eval_of_mem _ hx, liouvilleConductivity_apply]
    have hdot : (∇ φ x).ofLp ⬝ᵥ (∇ u x).ofLp = ⟪∇ φ x, ∇ u x⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hgu, hgφ, hgwφ, hvwφ, hgvφ, hvvφ, hγx]
    change w x ^ 2 * ((∇ φ x).ofLp ⬝ᵥ (∇ u x).ofLp) = _
    rw [hdot]
    have hmain : w x ^ 2 * ⟪∇ φ x, ∇ u x⟫_ℝ =
        w x * ⟪∇ φ x, ∇ vL x⟫_ℝ - vL x * ⟪∇ φ x, ∇ w x⟫_ℝ := by
      have hw0 : w x ≠ 0 := hxU.2.ne'
      calc w x ^ 2 * ⟪∇ φ x, ∇ u x⟫_ℝ
          = w x * ⟪∇ φ x, w x • ∇ u x⟫_ℝ := by rw [real_inner_smul_right]; ring
        _ = w x * ⟪∇ φ x, ∇ vL x - (vL x / w x) • ∇ w x⟫_ℝ := by rw [hdiv]
        _ = w x * (⟪∇ φ x, ∇ vL x⟫_ℝ - (vL x / w x) * ⟪∇ φ x, ∇ w x⟫_ℝ) := by
            rw [inner_sub_right, real_inner_smul_right]
        _ = w x * ⟪∇ φ x, ∇ vL x⟫_ℝ - vL x * ⟪∇ φ x, ∇ w x⟫_ℝ := by
            field_simp [hw0]
    rw [hmain, hmul1, hmul2, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (∇ w x) (∇ vL x)]
    ring
  rw [← coe_unitBallOpens n] at hInt1 hInt2
  rw [hAlg, hInt1, hInt2, hPair1, hPair2]
  dsimp only [L₂]
  rw [smul_apply, smul_eq_mul, radialConductivityDNEigenvalue_def]
  ring

/-- Harmonic lift of a homogeneous harmonic polynomial $P \in H_\ell$ for `liouvilleConductivity`
equals `liouvilleHarmonicSolW1p`. -/
theorem harmonicLift_liouvilleConductivity_mvPoly {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ}
    {ℓ N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℝ ℓ) :
    (liouvilleConductivity hn hN hlam).harmonicLift (isBounded_unitBallOpens n)
        (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P)) =
      liouvilleHarmonicSolW1p hn ℓ hN hlam P := by
  let γ := liouvilleConductivity hn hN hlam
  let f := boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P)
  have h1 : γ.harmonicLift (isBounded_unitBallOpens n) f =
      conductivityHarmonicLift (isBounded_unitBallOpens n)
        (γ.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
        γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume) f :=
    eq_conductivityHarmonicLift_of_weak_eq_zero (isBounded_unitBallOpens n)
      (γ.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
      γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume)
      (γ.boundaryTraceL_harmonicLift (isBounded_unitBallOpens n) f)
      (γ.harmonicLift_weak_eq_zero (isBounded_unitBallOpens n) f)
  have h2 : liouvilleHarmonicSolW1p hn ℓ hN hlam P =
      conductivityHarmonicLift (isBounded_unitBallOpens n)
        (γ.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
        γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume) f := by
    refine eq_conductivityHarmonicLift_of_weak_eq_zero (isBounded_unitBallOpens n)
      (γ.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
      γ.exists_pos_lower.choose_spec.1 (γ.ae_lower_eval volume)
      (boundaryTraceL_liouvilleHarmonicSolW1p hn ℓ hN hlam P) fun v ↦ ?_
    rw [conductivityEnergyFormL_liouvilleHarmonicSolW1p hn hN hlam hP,
      spherePairingLinear_eq_zero_of_mem_w1p0Submodule hn (mem_harmonicSubmodule_iff.mp hP).1 v.2,
      mul_zero]
  exact h1.trans h2.symm

/-- Explicit DN action of `liouvilleConductivity` on a homogeneous harmonic polynomial
$P \in H_\ell$: $\langle \Lambda_{\gamma_N} P, v|_{\partial B} \rangle =
\kappa_{\ell, N}^{(n)} \int_{\partial B} P v\, d\sigma$. -/
theorem dnMap_liouvilleConductivity_harmonicPoly {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ}
    {ℓ N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℝ ℓ) (v : W12 n) :
    (liouvilleConductivity hn hN hlam).dnMap (isBounded_unitBallOpens n)
        (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v) =
      radialConductivityDNEigenvalue n lam ℓ N * spherePairingLinear n ℓ P v := by
  let γ := liouvilleConductivity hn hN hlam
  let f := boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P)
  let g := boundaryTraceL (unitBallOpens n) v
  let ug := γ.harmonicLift (isBounded_unitBallOpens n) g
  have hmem : ug - v ∈ w1p0Submodule volume (unitBallOpens n) 2 := by
    rw [← boundaryTraceL_eq_iff, SmoothPosConductivity.boundaryTraceL_harmonicLift]
  have hweak : conductivityEnergyFormL (Ω := unitBallOpens n)
      (γ.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
      (liouvilleHarmonicSolW1p hn ℓ hN hlam P) (ug - v) = 0 := by
    rw [conductivityEnergyFormL_liouvilleHarmonicSolW1p hn hN hlam hP,
      spherePairingLinear_eq_zero_of_mem_w1p0Submodule hn (mem_harmonicSubmodule_iff.mp hP).1 hmem,
      mul_zero]
  rw [SmoothPosConductivity.dnMap_apply_eq_energy,
    harmonicLift_liouvilleConductivity_mvPoly hn hN hlam hP]
  have hdiff : conductivityEnergyFormL (Ω := unitBallOpens n)
      (γ.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
      (liouvilleHarmonicSolW1p hn ℓ hN hlam P) ug -
      conductivityEnergyFormL (Ω := unitBallOpens n)
        (γ.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
        (liouvilleHarmonicSolW1p hn ℓ hN hlam P) v = 0 := by
    simpa only [map_sub] using hweak
  rw [sub_eq_zero.mp hdiff, conductivityEnergyFormL_liouvilleHarmonicSolW1p hn hN hlam hP v]

private lemma radialConductivityDNEigenvalue_barycentric {n : ℕ} {ι : Type*} (s : Finset ι)
    {lam : ℝ} (ℓ : ℕ) {N₀ : ℕ} {N : ι → ℕ} {p : ι → ℝ} (hp_sum : ∑ j ∈ s, p j = 1)
    (hsq : (N₀ : ℝ) ^ 2 = ∑ j ∈ s, p j * (N j : ℝ) ^ 2) :
    radialConductivityDNEigenvalue n lam ℓ N₀ =
      ∑ j ∈ s, p j * radialConductivityDNEigenvalue n lam ℓ (N j) := by
  set C : ℝ := 1 / (lam + 2 * (ℓ : ℝ) + (n : ℝ) - 2) - 1 / (lam + (n : ℝ) - 2)
  have hform : ∀ k : ℕ,
      radialConductivityDNEigenvalue n lam ℓ k =
        ((ℓ : ℝ) + lam ^ 2 / 2 * C) - (2 * C) * (k : ℝ) ^ 2 := fun k ↦ by
    rw [radialConductivityDNEigenvalue_eq]; dsimp only [C]; ring
  calc radialConductivityDNEigenvalue n lam ℓ N₀
      = ((ℓ : ℝ) + lam ^ 2 / 2 * C) - (2 * C) * (N₀ : ℝ) ^ 2 := hform N₀
    _ = (∑ j ∈ s, p j) * ((ℓ : ℝ) + lam ^ 2 / 2 * C) -
          (2 * C) * ∑ j ∈ s, p j * (N j : ℝ) ^ 2 := by rw [hp_sum, one_mul, hsq]
    _ = (∑ j ∈ s, p j * ((ℓ : ℝ) + lam ^ 2 / 2 * C)) -
          ∑ j ∈ s, p j * ((2 * C) * (N j : ℝ) ^ 2) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ s, (p j * ((ℓ : ℝ) + lam ^ 2 / 2 * C) - p j * ((2 * C) * (N j : ℝ) ^ 2)) := by
        rw [← Finset.sum_sub_distrib]
    _ = ∑ j ∈ s, p j * radialConductivityDNEigenvalue n lam ℓ (N j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hform (N j)]; ring

private lemma cond_dn_eq_of_eq_on_harmonicPoly {n : ℕ} (hn : 2 ≤ n)
    {T₁ T₂ : BoundaryTraceSpace (unitBallOpens n) →L[ℝ]
      StrongDual ℝ (BoundaryTraceSpace (unitBallOpens n))}
    (h : ∀ (ℓ : ℕ) {P : MvPolynomial (Fin n) ℝ},
      P ∈ harmonicSubmodule (Fin n) ℝ ℓ →
      ∀ v : W12 n,
        T₁ (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
            (boundaryTraceL (unitBallOpens n) v) =
          T₂ (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
            (boundaryTraceL (unitBallOpens n) v)) :
    T₁ = T₂ := by
  ext f g
  obtain ⟨u, hu⟩ := boundaryTraceL_surjective (unitBallOpens n) f
  obtain ⟨v, hv⟩ := boundaryTraceL_surjective (unitBallOpens n) g
  rw [← hu, ← hv]
  let gTr := boundaryTraceL (unitBallOpens n) v
  let L₁ : W12 n →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ gTr).comp T₁).comp (boundaryTraceL (unitBallOpens n))
  let L₂ : W12 n →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ gTr).comp T₂).comp (boundaryTraceL (unitBallOpens n))
  let K : Submodule ℝ (W12 n) := LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
  have hK_harm : sphericalHarmonicW1pSubmodule n ≤ K := by
    rw [sphericalHarmonicW1pSubmodule_def]
    refine iSup_le fun ℓ ↦ Submodule.map_le_iff_le_comap.mpr fun P hP ↦ ?_
    exact h ℓ hP v
  have hK_w1p0 : (w1p0Submodule volume (unitBallOpens n) 2).toSubmodule ≤ K := fun w hw ↦ by
    have htr : boundaryTraceL (unitBallOpens n) w = 0 := (boundaryTraceL_eq_zero_iff w).mpr hw
    change L₁ w = L₂ w
    dsimp only [L₁, L₂]
    simp [htr]
  have hsub : ((sphericalHarmonicW1pSubmodule n ⊔
      (w1p0Submodule volume (unitBallOpens n) 2).toSubmodule : Submodule ℝ (W12 n)) :
      Set (W12 n)) ⊆ {x | L₁ x = L₂ x} :=
    sup_le hK_harm hK_w1p0
  exact (isClosed_eq L₁.continuous L₂.continuous).closure_subset_iff.mpr hsub
    ((dense_sphericalHarmonicW1pSubmodule_sup_w1p0 hn).closure_eq.symm ▸ mem_univ u)

/-- General-dimension ($n \ge 2$) barycentric conductivity DN identity for the Liouville family:
whenever $N_0^2 = \sum_{j \in s} p_j N_j^2$ with $\sum_{j \in s} p_j = 1$ and $\lambda > 2 N_j$,
$\Lambda_{\gamma_{N_0}} = \sum_{j \in s} p_j \Lambda_{\gamma_{N_j}}$. -/
theorem barycentric_liouvilleConductivity_dnMap {n : ℕ} [NeZero n] (hn : 2 ≤ n) {ι : Type*}
    (s : Finset ι) {lam : ℝ} {N₀ : ℕ} {N : ι → ℕ} (hN₀ : 1 ≤ N₀) (hNj : ∀ j ∈ s, 1 ≤ N j)
    (hlam₀ : 2 * (N₀ : ℝ) < lam) (hlamj : ∀ j ∈ s, 2 * (N j : ℝ) < lam)
    {p : ι → ℝ} (hp_sum : ∑ j ∈ s, p j = 1)
    (hsq : (N₀ : ℝ) ^ 2 = ∑ j ∈ s, p j * (N j : ℝ) ^ 2) :
    (liouvilleConductivity hn hN₀ hlam₀).dnMap (isBounded_unitBallOpens n) =
      ∑ j ∈ s.attach, p j.1 •
        (liouvilleConductivity hn (hNj j.1 j.2) (hlamj j.1 j.2)).dnMap
          (isBounded_unitBallOpens n) := by
  refine cond_dn_eq_of_eq_on_harmonicPoly hn fun ℓ P hP v ↦ ?_
  have hlhs := dnMap_liouvilleConductivity_harmonicPoly hn hN₀ hlam₀ hP v
  refine hlhs.trans ?_
  symm
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ j : {x // x ∈ s},
      p j.1 * ((liouvilleConductivity hn (hNj j.1 j.2) (hlamj j.1 j.2)).dnMap
        (isBounded_unitBallOpens n)
        (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v)) =
      (p j.1 * radialConductivityDNEigenvalue n lam ℓ (N j.1)) *
        spherePairingLinear n ℓ P v := fun j ↦ by
    have hj := dnMap_liouvilleConductivity_harmonicPoly hn (hNj j.1 j.2) (hlamj j.1 j.2) hP v
    rw [hj, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul,
    Finset.sum_attach s fun j ↦ p j * radialConductivityDNEigenvalue n lam ℓ (N j),
    ← radialConductivityDNEigenvalue_barycentric s ℓ hp_sum hsq]

end LiouvilleFamily

/-! ### 2. Three-Dimensional Radial Conductivity Counterexample -/

section ThreeDimCounterexample

/-- First explicit conductivity $\gamma_1 = w_1^2$ on $\overline{B}(0, 1) \subset \mathbb{R}^3$
($\lambda = 16, N = 1$). -/
def condCounterexample1 : SmoothPosConductivity (unitBallOpens 3) :=
  liouvilleConductivity (n := 3) (lam := 16) (N := 1) (by omega) (by omega) (by norm_num)

/-- Middle explicit conductivity $\gamma = w^2$ on $\overline{B}(0, 1) \subset \mathbb{R}^3$
($\lambda = 16, N = 5$). -/
def condCounterexampleMid : SmoothPosConductivity (unitBallOpens 3) :=
  liouvilleConductivity (n := 3) (lam := 16) (N := 5) (by omega) (by omega) (by norm_num)

/-- Second explicit conductivity $\gamma_2 = w_2^2$ on $\overline{B}(0, 1) \subset \mathbb{R}^3$
($\lambda = 16, N = 7$). -/
def condCounterexample2 : SmoothPosConductivity (unitBallOpens 3) :=
  liouvilleConductivity (n := 3) (lam := 16) (N := 7) (by omega) (by omega) (by norm_num)

/-- Closed rational formula for $\gamma_1$ on $\overline{B}(0, 1)$. -/
theorem condCounterexample1_apply (x : cl (unitBallOpens 3)) :
    condCounterexample1 x = ((27 + 7 * ‖x.1‖ ^ 2) / (17 * (9 - 7 * ‖x.1‖ ^ 2))) ^ 2 := by
  have hxR : x.1 ∈ ball (0 : Euc 3) (radialAnalyticRadius 16 1) :=
    closedBall_subset_ball (one_lt_radialAnalyticRadius (by omega) (by norm_num))
      (closure_unitBall_subset_closedBall 3 x.2)
  rw [condCounterexample1, liouvilleConductivity_apply, radialHarmonicSol_three_sixteen_one hxR]

/-- Closed rational formula for $\gamma$ on $\overline{B}(0, 1)$. -/
theorem condCounterexampleMid_apply (x : cl (unitBallOpens 3)) :
    condCounterexampleMid x =
      ((143 + 27 * (‖x.1‖ ^ 2) ^ 5) / (17 * (13 - 3 * (‖x.1‖ ^ 2) ^ 5))) ^ 2 := by
  have hxR : x.1 ∈ ball (0 : Euc 3) (radialAnalyticRadius 16 5) :=
    closedBall_subset_ball (one_lt_radialAnalyticRadius (by omega) (by norm_num))
      (closure_unitBall_subset_closedBall 3 x.2)
  rw [condCounterexampleMid, liouvilleConductivity_apply, radialHarmonicSol_three_sixteen_five hxR]

/-- Closed rational formula for $\gamma_2$ on $\overline{B}(0, 1)$. -/
theorem condCounterexample2_apply (x : cl (unitBallOpens 3)) :
    condCounterexample2 x =
      ((225 + 13 * (‖x.1‖ ^ 2) ^ 7) / (17 * (15 - (‖x.1‖ ^ 2) ^ 7))) ^ 2 := by
  have hxR : x.1 ∈ ball (0 : Euc 3) (radialAnalyticRadius 16 7) :=
    closedBall_subset_ball (one_lt_radialAnalyticRadius (by omega) (by norm_num))
      (closure_unitBall_subset_closedBall 3 x.2)
  rw [condCounterexample2, liouvilleConductivity_apply, radialHarmonicSol_three_sixteen_seven hxR]

/-- The origin belongs to $\overline{B}(0, 1) \subset \mathbb{R}^n$. -/
theorem zero_mem_closure_unitBall (n : ℕ) : (0 : Euc n) ∈ cl (unitBallOpens n) :=
  subset_closure (coe_unitBallOpens n ▸ mem_ball_self zero_lt_one)

/-- Origin value $\gamma_1(0) = 9 / 289$. -/
theorem condCounterexample1_zero :
    condCounterexample1 ⟨0, zero_mem_closure_unitBall 3⟩ = 9 / 289 := by
  rw [condCounterexample1_apply]; norm_num

/-- Origin value $\gamma(0) = 121 / 289$. -/
theorem condCounterexampleMid_zero :
    condCounterexampleMid ⟨0, zero_mem_closure_unitBall 3⟩ = 121 / 289 := by
  rw [condCounterexampleMid_apply]; norm_num

/-- Origin value $\gamma_2(0) = 225 / 289$. -/
theorem condCounterexample2_zero :
    condCounterexample2 ⟨0, zero_mem_closure_unitBall 3⟩ = 225 / 289 := by
  rw [condCounterexample2_apply]; norm_num

/-- The three explicit conductivities $\gamma_1, \gamma, \gamma_2$ are pairwise distinct. -/
theorem condCounterexample_pairwise_ne :
    condCounterexample1 ≠ condCounterexampleMid ∧
      condCounterexample1 ≠ condCounterexample2 ∧
      condCounterexampleMid ≠ condCounterexample2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦
      γ ⟨0, zero_mem_closure_unitBall 3⟩) h
    rw [condCounterexample1_zero, condCounterexampleMid_zero] at h0; norm_num at h0
  · have h0 := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦
      γ ⟨0, zero_mem_closure_unitBall 3⟩) h
    rw [condCounterexample1_zero, condCounterexample2_zero] at h0; norm_num at h0
  · have h0 := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦
      γ ⟨0, zero_mem_closure_unitBall 3⟩) h
    rw [condCounterexampleMid_zero, condCounterexample2_zero] at h0; norm_num at h0

/-- On the unit sphere $\|x\| = 1$, all three conductivities $\gamma_1, \gamma, \gamma_2$ equal
$1$. -/
theorem condCounterexample_eq_one_of_norm_eq_one (x : cl (unitBallOpens 3)) (hx : ‖x.1‖ = 1) :
    condCounterexample1 x = 1 ∧ condCounterexampleMid x = 1 ∧ condCounterexample2 x = 1 :=
  ⟨liouvilleConductivity_eq_one_of_norm_eq_one (by omega) (by omega) (by norm_num) x hx,
    liouvilleConductivity_eq_one_of_norm_eq_one (by omega) (by omega) (by norm_num) x hx,
    liouvilleConductivity_eq_one_of_norm_eq_one (by omega) (by omega) (by norm_num) x hx⟩

/-- Non-proportionality: no positive scalar $\alpha > 0$ makes any two of $\gamma_1, \gamma,
\gamma_2$ scalar multiples of one another. -/
theorem condCounterexample_not_posSMul :
    (∀ {α : ℝ} (hα : 0 < α), condCounterexampleMid ≠ condCounterexample1.posSMul hα) ∧
      (∀ {α : ℝ} (hα : 0 < α), condCounterexample2 ≠ condCounterexample1.posSMul hα) ∧
      (∀ {α : ℝ} (hα : 0 < α), condCounterexample2 ≠ condCounterexampleMid.posSMul hα) := by
  let e₀ : Euc 3 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_cl : e₀ ∈ cl (unitBallOpens 3) := by
    rw [closure_unitBall_eq_closedBall (by omega), mem_closedBall_zero_iff, he₀_norm]
  have h1 := condCounterexample_eq_one_of_norm_eq_one ⟨e₀, he₀_cl⟩ he₀_norm
  refine ⟨fun {α} hα h ↦ ?_, fun {α} hα h ↦ ?_, fun {α} hα h ↦ ?_⟩
  · have hb := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦ γ ⟨e₀, he₀_cl⟩) h
    have h0 := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦
      γ ⟨0, zero_mem_closure_unitBall 3⟩) h
    simp only [SmoothPosConductivity.posSMul_apply, h1.1, h1.2.1, mul_one] at hb
    simp only [SmoothPosConductivity.posSMul_apply, condCounterexampleMid_zero,
      condCounterexample1_zero, ← hb, one_mul] at h0
    norm_num at h0
  · have hb := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦ γ ⟨e₀, he₀_cl⟩) h
    have h0 := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦
      γ ⟨0, zero_mem_closure_unitBall 3⟩) h
    simp only [SmoothPosConductivity.posSMul_apply, h1.1, h1.2.2, mul_one] at hb
    simp only [SmoothPosConductivity.posSMul_apply, condCounterexample2_zero,
      condCounterexample1_zero, ← hb, one_mul] at h0
    norm_num at h0
  · have hb := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦ γ ⟨e₀, he₀_cl⟩) h
    have h0 := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦
      γ ⟨0, zero_mem_closure_unitBall 3⟩) h
    simp only [SmoothPosConductivity.posSMul_apply, h1.2.1, h1.2.2, mul_one] at hb
    simp only [SmoothPosConductivity.posSMul_apply, condCounterexample2_zero,
      condCounterexampleMid_zero, ← hb, one_mul] at h0
    norm_num at h0

/-- The three conductivities $\gamma_1, \gamma, \gamma_2$ are positive and real-analytic on open
neighborhoods of $\overline{B}(0, 1)$. -/
theorem condCounterexample_analytic :
    (∃ U g, IsOpen U ∧ closedBall (0 : Euc 3) 1 ⊆ U ∧ AnalyticOnNhd ℝ g U ∧
      (∀ x ∈ U, 0 < g x) ∧ ∀ x ∈ closedBall (0 : Euc 3) 1, condCounterexample1.eval x = g x) ∧
    (∃ U g, IsOpen U ∧ closedBall (0 : Euc 3) 1 ⊆ U ∧ AnalyticOnNhd ℝ g U ∧
      (∀ x ∈ U, 0 < g x) ∧ ∀ x ∈ closedBall (0 : Euc 3) 1, condCounterexampleMid.eval x = g x) ∧
    (∃ U g, IsOpen U ∧ closedBall (0 : Euc 3) 1 ⊆ U ∧ AnalyticOnNhd ℝ g U ∧
      (∀ x ∈ U, 0 < g x) ∧ ∀ x ∈ closedBall (0 : Euc 3) 1, condCounterexample2.eval x = g x) :=
  ⟨exists_open_analyticOnNhd_liouvilleConductivity (by omega) (by omega) (by norm_num),
    exists_open_analyticOnNhd_liouvilleConductivity (by omega) (by omega) (by norm_num),
    exists_open_analyticOnNhd_liouvilleConductivity (by omega) (by omega) (by norm_num)⟩

/-- **Equal-weight conductivity DN counterexample**:
$\Lambda_\gamma = \frac12 \Lambda_{\gamma_1} + \frac12 \Lambda_{\gamma_2}$. -/
theorem condCounterexample_half_dnMap :
    condCounterexampleMid.dnMap (isBounded_unitBallOpens 3) =
      (1 / 2 : ℝ) • condCounterexample1.dnMap (isBounded_unitBallOpens 3) +
        (1 / 2 : ℝ) • condCounterexample2.dnMap (isBounded_unitBallOpens 3) := by
  refine cond_dn_eq_of_eq_on_harmonicPoly (by omega) fun ℓ P hP v ↦ ?_
  have hm : condCounterexampleMid.dnMap (isBounded_unitBallOpens 3)
      (boundaryTraceL (unitBallOpens 3) (mvPolyToUnitBallW1pₗ 3 P))
      (boundaryTraceL (unitBallOpens 3) v) =
      radialConductivityDNEigenvalue 3 16 ℓ 5 * spherePairingLinear 3 ℓ P v :=
    dnMap_liouvilleConductivity_harmonicPoly (n := 3) (by omega) (lam := 16) (N := 5)
      (by omega) (by norm_num) hP v
  have h1 : condCounterexample1.dnMap (isBounded_unitBallOpens 3)
      (boundaryTraceL (unitBallOpens 3) (mvPolyToUnitBallW1pₗ 3 P))
      (boundaryTraceL (unitBallOpens 3) v) =
      radialConductivityDNEigenvalue 3 16 ℓ 1 * spherePairingLinear 3 ℓ P v :=
    dnMap_liouvilleConductivity_harmonicPoly (n := 3) (by omega) (lam := 16) (N := 1)
      (by omega) (by norm_num) hP v
  have h2 : condCounterexample2.dnMap (isBounded_unitBallOpens 3)
      (boundaryTraceL (unitBallOpens 3) (mvPolyToUnitBallW1pₗ 3 P))
      (boundaryTraceL (unitBallOpens 3) v) =
      radialConductivityDNEigenvalue 3 16 ℓ 7 * spherePairingLinear 3 ℓ P v :=
    dnMap_liouvilleConductivity_harmonicPoly (n := 3) (by omega) (lam := 16) (N := 7)
      (by omega) (by norm_num) hP v
  simp only [add_apply, smul_apply, smul_eq_mul]
  have halg : radialConductivityDNEigenvalue 3 16 ℓ 5 * spherePairingLinear 3 ℓ P v =
      (1 / 2 : ℝ) * (radialConductivityDNEigenvalue 3 16 ℓ 1 * spherePairingLinear 3 ℓ P v) +
        (1 / 2 : ℝ) * (radialConductivityDNEigenvalue 3 16 ℓ 7 * spherePairingLinear 3 ℓ P v) := by
    simp only [radialConductivityDNEigenvalue_def, radialDNEigenvalue_def]
    have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have hden1 : (16 : ℝ) + 2 * (ℓ : ℝ) + (3 : ℝ) - 2 ≠ 0 := by linarith
    have hden2 : (16 : ℝ) + 2 * ((0 : ℕ) : ℝ) + (3 : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hden1, hden2]
    ring
  exact hm.trans (halg.trans (congrArg₂ (fun a b : ℝ ↦ (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b)
    h1.symm h2.symm))

end ThreeDimCounterexample

/-! ### 3. Random Conductivity Whose Expected DN Map Is Deterministic -/

section RandomConductivityCounterexample

/-- Pointwise expected conductivity $\overline{\gamma} = \mathbb{E}\gamma \in
\mathcal{G}_+^\infty(\Omega)$ of a uniformly bounded random smooth conductivity. -/
def meanConductivity {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hΩ : Bd Ω) {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) : SmoothPosConductivity Ω :=
  ⟨meanSmoothOnClosure hΩ hγ.toSmooth, by
    rcases hγ.2.2 with ⟨c₀, hc₀, hlo⟩
    refine ⟨c₀, hc₀, fun x ↦ ?_⟩
    rw [← (by simp : ∫ _ : 𝒳, c₀ ∂μ = c₀), meanSmoothOnClosure_apply]
    rcases hγ.toSmooth.2 0 with ⟨C, hC⟩
    have hint : Integrable (fun ω ↦ γ ω x) μ := by
      refine (integrable_const C).mono'
        ((SmoothOnClosure.continuous_apply_pt x).measurable.comp
          hγ.toSmooth.1).aestronglyMeasurable ?_
      filter_upwards [hC] with ω hω
      exact (Real.norm_eq_abs _).trans_le (((γ ω).toSmooth.abs_apply_le_cNorm hΩ 0 x).trans hω)
    exact integral_mono_ae (integrable_const c₀) hint
      (by filter_upwards [hlo] with ω hω using hω x)⟩

@[simp, grind =]
theorem meanConductivity_apply {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hΩ : Bd Ω) {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : cl Ω) :
    meanConductivity hΩ hγ x = ∫ ω, γ ω x ∂μ := by
  change meanSmoothOnClosure hΩ hγ.toSmooth x = _
  simp

/-- Fair two-point probability measure on `Bool` assigning probability $1/2$ to each outcome. -/
def condCounterexampleMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureCondCounterexampleMeasure :
    IsProbabilityMeasure condCounterexampleMeasure :=
  ⟨by simp [condCounterexampleMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Two-valued random conductivity $\Gamma$ taking values $\gamma_1$ and $\gamma_2$ with
probabilities $1/2$ and $1/2$. -/
def twoValuedRadialConductivity : Bool → SmoothPosConductivity (unitBallOpens 3) :=
  fun b ↦ cond b condCounterexample1 condCounterexample2

private lemma integrable_dirac_half (φ : Bool → ℝ) (b : Bool) :
    Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
  exact (integrable_const (max ‖φ true‖ ‖φ false‖)).mono'
    (measurable_of_finite φ).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by cases y <;> simp)

private lemma integrable_condCounterexampleMeasure (φ : Bool → ℝ) :
    Integrable φ condCounterexampleMeasure :=
  (integrable_dirac_half φ true).add_measure (integrable_dirac_half φ false)

private lemma integral_condCounterexampleMeasure (φ : Bool → ℝ) :
    ∫ b, φ b ∂condCounterexampleMeasure = (1 / 2 : ℝ) * φ true + (1 / 2 : ℝ) * φ false := by
  rw [condCounterexampleMeasure, integral_add_measure (integrable_dirac_half φ true)
    (integrable_dirac_half φ false), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]

/-- The two-valued random conductivity `twoValuedRadialConductivity` is uniformly bounded. -/
theorem isUniformlyBoundedConductivity_twoValuedRadialConductivity :
    IsUniformlyBoundedConductivity (isBounded_unitBallOpens 3) condCounterexampleMeasure
      twoValuedRadialConductivity := by
  refine ⟨measurable_of_finite _, fun N ↦ ?_, ?_⟩
  · refine ⟨max (condCounterexample1.toSmooth.cNorm (isBounded_unitBallOpens 3) N)
      (condCounterexample2.toSmooth.cNorm (isBounded_unitBallOpens 3) N),
      Eventually.of_forall fun b ↦ ?_⟩
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  · rcases condCounterexample1.exists_pos_lower with ⟨c₁, hc₁, hlo₁⟩
    rcases condCounterexample2.exists_pos_lower with ⟨c₂, hc₂, hlo₂⟩
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, Eventually.of_forall fun b x ↦ ?_⟩
    cases b
    · exact (min_le_right _ _).trans (hlo₂ x)
    · exact (min_le_left _ _).trans (hlo₁ x)

/-- The random DN map of `twoValuedRadialConductivity` has a weak operator expectation. -/
theorem hasWeakOpExpectation_twoValuedRadialConductivity :
    HasWeakOpExpectation condCounterexampleMeasure
      (fun b ↦ (twoValuedRadialConductivity b).dnMap (isBounded_unitBallOpens 3)) :=
  HasWeakOpExpectation.of_integrable_norm
    (fun _ _ ↦ (measurable_of_finite _).aestronglyMeasurable)
    ((integrable_dirac_half
        (fun b ↦ ‖(twoValuedRadialConductivity b).dnMap (isBounded_unitBallOpens 3)‖)
        true).add_measure
      (integrable_dirac_half
        (fun b ↦ ‖(twoValuedRadialConductivity b).dnMap (isBounded_unitBallOpens 3)‖)
        false))

/-- The expected DN map of `twoValuedRadialConductivity` equals $\Lambda_\gamma$. -/
theorem weakOpExpectation_twoValuedRadialConductivity_eq :
    weakOpExpectation hasWeakOpExpectation_twoValuedRadialConductivity =
      condCounterexampleMid.dnMap (isBounded_unitBallOpens 3) := by
  ext f g
  have hwe := weakOpExpectation_apply hasWeakOpExpectation_twoValuedRadialConductivity f g
  have hint := integral_condCounterexampleMeasure (fun b ↦ (twoValuedRadialConductivity b).dnMap
    (isBounded_unitBallOpens 3) f g)
  have hhalf := congrArg (fun T : BoundaryTraceSpace (unitBallOpens 3) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens 3)) ↦ T f g) condCounterexample_half_dnMap
  simp only [twoValuedRadialConductivity, Bool.cond_true, Bool.cond_false] at hint
  simp only [add_apply, smul_apply, smul_eq_mul] at hhalf
  exact hwe.trans (hint.trans hhalf.symm)

/-- The deterministic conductivity $\gamma$ differs from the mean conductivity $\mathbb{E}\Gamma$
at the origin: $\gamma(0) = 121 / 289 \ne 117 / 289 = \mathbb{E}\Gamma(0)$. -/
theorem condCounterexampleMid_ne_meanConductivity :
    condCounterexampleMid ≠ meanConductivity (isBounded_unitBallOpens 3)
      isUniformlyBoundedConductivity_twoValuedRadialConductivity := by
  intro h
  have h0 := congrArg (fun γ : SmoothPosConductivity (unitBallOpens 3) ↦
    γ ⟨0, zero_mem_closure_unitBall 3⟩) h
  rw [meanConductivity_apply, integral_condCounterexampleMeasure] at h0
  simp only [twoValuedRadialConductivity, Bool.cond_true, Bool.cond_false,
    condCounterexampleMid_zero, condCounterexample1_zero, condCounterexample2_zero] at h0
  norm_num at h0

/-- **Deterministic expected conductivity DN map with distinct mean conductivity**: there exists
a two-valued random
conductivity $\Gamma \in \mathcal{G}_+^\infty(B(0, 1))$ and a deterministic conductivity
$\gamma_* \in \mathcal{G}_+^\infty(B(0, 1))$ such that $\mathbb{E}[\Lambda_\Gamma] =
\Lambda_{\gamma_*}$ while $\gamma_* \ne \mathbb{E}\Gamma$. -/
theorem exists_twoValued_random_conductivity_mean_dn_eq_deterministic :
    ∃ (𝒳 : Type) (_ : MeasurableSpace 𝒳) (μ : Measure 𝒳) (_ : IsProbabilityMeasure μ)
      (Γ : 𝒳 → SmoothPosConductivity (unitBallOpens 3))
      (γStar : SmoothPosConductivity (unitBallOpens 3))
      (hΓ : IsUniformlyBoundedConductivity (isBounded_unitBallOpens 3) μ Γ)
      (hExp : HasWeakOpExpectation μ (fun ω ↦ (Γ ω).dnMap (isBounded_unitBallOpens 3))),
      (∃ γ₁ γ₂, γ₁ ≠ γ₂ ∧ Set.range Γ = {γ₁, γ₂}) ∧
        weakOpExpectation hExp = γStar.dnMap (isBounded_unitBallOpens 3) ∧
        γStar ≠ meanConductivity (isBounded_unitBallOpens 3) hΓ :=
  ⟨Bool, inferInstance, condCounterexampleMeasure,
    instIsProbabilityMeasureCondCounterexampleMeasure, twoValuedRadialConductivity,
    condCounterexampleMid, isUniformlyBoundedConductivity_twoValuedRadialConductivity,
    hasWeakOpExpectation_twoValuedRadialConductivity,
    ⟨condCounterexample1, condCounterexample2, condCounterexample_pairwise_ne.2.1, by
      rw [Bool.range_eq, Set.pair_comm]; rfl⟩,
    weakOpExpectation_twoValuedRadialConductivity_eq,
    condCounterexampleMid_ne_meanConductivity⟩

end RandomConductivityCounterexample

end Papers.arxiv_2605_20004
end
