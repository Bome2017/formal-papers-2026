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

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Schrödinger Eigenfunctions, Normal-Flux Green Identities, and Spherical Harmonic Density

PDE, Green-flux, and Sobolev density foundations on $B(0, 1) \subset \mathbb{R}^n$ ($n \ge 2$) for
the rational radial potential family $Q_N$, harmonic-lift solutions, and $W^{1,2}(B(0, 1))$.

## Main declarations
* `unitBallOpens`, `isBoundedLipschitzDomain_unitBallOpens`, `radialCoeffD`, `radialPotentialFun`,
  `radialDNEigenvalue`, `exists_ball_analyticOnNhd_radialPotentialFun`, `radialCoeffC`,
  `radialHarmonicSol`, `schrodinger_pde_radialHarmonicSol`, `sphericalHarmonicW1pSubmodule`,
  `dense_sphericalHarmonicW1pSubmodule_sup_w1p0`, `spherePairingLinear`,
  `integral_schrodinger_radialHarmonicSol_eq_spherePairingLinear`

## Source correspondence
* `\label{eq:QN-family}`, `\label{eq:mu-N-formula-general}`: `radialCoeffD`, `radialPotentialFun`,
  `radialDNEigenvalue`, `exists_ball_analyticOnNhd_radialPotentialFun`.
* `\label{lem:radial-affine-family}`: `radialCoeffC`, `radialHarmonicSol`,
  `inner_gradient_radialHarmonicSol_of_norm_eq_one`, `schrodinger_pde_radialHarmonicSol`,
  `dense_sphericalHarmonicW1pSubmodule_sup_w1p0`,
  `integral_schrodinger_radialHarmonicSol_eq_spherePairingLinear`.
* `\label{eq:kappa-from-mu}`, `\label{eq:kappa-N-formula}`: `radialConductivityDNEigenvalue`,
  `radialConductivityDNEigenvalue_eq`, `radialHarmonicSol_zero_one_pos`,
  `radialHarmonicSol_three_sixteen_one`, `radialHarmonicSol_three_sixteen_five`,
  `radialHarmonicSol_three_sixteen_seven`.

## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_20004
open Bornology ContinuousLinearMap Convolution Filter InnerProductSpace Laplacian MeasureTheory
  Metric Set TopologicalSpace TauCeti TauCeti.PDE
open MvPolynomial (eval aeval normSq eval_normSq harmonicSubmodule mem_harmonicSubmodule_iff
  homogeneousSubmodule homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow homogeneousComponent
  homogeneousComponent_isHomogeneous sum_homogeneousComponent eval_X eval_monomial eval₂Hom
  coe_eval₂Hom eval₂_eq monomial algHom_ext ringHom_ext fderiv_eval_euclidean_apply
  laplacian_eval_euclidean eval₂Hom_X' eval₂Hom_C)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology
local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Pol(" n ")" => MvPolynomial (Fin n) ℝ
local notation "Har(" n ", " ℓ ")" => MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ
/-- Open Euclidean unit ball $B(0, 1) \subset \mathbb{R}^n$ as an element of `Opens`. -/
def unitBallOpens (n : ℕ) : Opens Euc(n) := ⟨ball 0 1, isOpen_ball⟩
@[simp] theorem coe_unitBallOpens (n : ℕ) : (unitBallOpens n : Set Euc(n)) = ball 0 1 := by rfl
/-- The open unit ball $B(0, 1) \subset \mathbb{R}^n$ is metrically bounded. -/
theorem isBounded_unitBallOpens (n : ℕ) : IsBounded (unitBallOpens n : Set Euc(n)) := isBounded_ball
/-- For $n \ge 2$, $B(0, 1) \subset \mathbb{R}^n$ is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitBallOpens {n : ℕ} (hn : 2 ≤ n) : IsBoundedLipschitzDomain
  (unitBallOpens n : Set Euc(n)) := (isBoundedCkHolderDomain_ball hn le_rfl zero_le_one le_rfl
  zero_lt_one 0).isBoundedLipschitzDomain
local notation "uBO(" n ")" => unitBallOpens n
local notation "UB(" n ")" => (unitBallOpens n : Set Euc(n))
local notation "W12(" n ")" => W1p volume uBO(n) 2
local notation "W120(" n ")" => w1p0Submodule volume uBO(n) 2
local notation "bSurf(" n ")" => euclideanSurfaceMeasure UB(n)
local notation "bldB(" hn ")" => isBoundedLipschitzDomain_unitBallOpens hn
local notation "cB(" n ", " r ")" => closedBall (0 : Euc(n)) r
private abbrev Sph (n : ℕ) : Set Euc(n) := sphere 0 1
private abbrev μSph (n : ℕ) : Measure (Sph n) := (volume : Measure Euc(n)).toSphere
private abbrev nSq (n : ℕ) : Pol(n) := normSq (Fin n) ℝ
private abbrev fTr {n : ℕ} (hn : 2 ≤ n) := frontierTraceEuclidL (by omega : 0 < n) bldB(hn)
/-- Rational parameter $d_N = (\lambda - 2N) / (\lambda + 2N)$ for the radial potential family. -/
def radialCoeffD (lam : ℝ) (N : ℕ) : ℝ := (lam - 2 * (N : ℝ)) / (lam + 2 * (N : ℝ))
local notation "rD(" lam ", " N ")" => radialCoeffD lam N
/-- Radial potential $Q_N(x) = 8 N^2 d_N (\|x\|^2)^{N-1} / (1 - d_N (\|x\|^2)^N)^2$. -/
def radialPotentialFun {n : ℕ} (lam : ℝ) (N : ℕ) (x : Euc(n)) : ℝ := 8 * (N : ℝ) ^ 2 * rD(lam, N) *
  (‖x‖ ^ 2) ^ (N - 1) / (1 - rD(lam, N) * (‖x‖ ^ 2) ^ N) ^ 2
/-- Schrödinger DN eigenvalue $\mu_{\ell,N}^{(n)}$ for the radial potential $Q_N$. -/
def radialDNEigenvalue (n : ℕ) (lam : ℝ) (ℓ N : ℕ) : ℝ := (ℓ : ℝ) + (lam ^ 2 - 4 * (N : ℝ) ^ 2) / (2
  * (lam + 2 * (ℓ : ℝ) + (n : ℝ) - 2))
/-- Liouville conductivity DN eigenvalue $\kappa_{\ell,N}^{(n)}$ on $B(0, 1)$. -/
def radialConductivityDNEigenvalue (n : ℕ) (lam : ℝ) (ℓ N : ℕ) : ℝ := radialDNEigenvalue n lam ℓ N -
  radialDNEigenvalue n lam 0 N
/-- Pole-free analyticity radius $R_{\lambda,N} = d_N^{-1/(2N)} > 1$ when $\lambda > 2N \ge 2$. -/
def radialAnalyticRadius (lam : ℝ) (N : ℕ) : ℝ := rD(lam, N) ^ (-(1 / (2 * (N : ℝ))))
local notation "rR(" lam ", " N ")" => radialAnalyticRadius lam N
/-- Definitional equation for `radialCoeffD`. -/
theorem radialCoeffD_def (lam : ℝ) (N : ℕ) : radialCoeffD lam N =
    (lam - 2 * (N : ℝ)) / (lam + 2 * (N : ℝ)) := by rfl
/-- Pointwise formula for `radialPotentialFun`. -/
theorem radialPotentialFun_apply {n : ℕ} (lam : ℝ) (N : ℕ) (x : Euc(n)) :
    radialPotentialFun lam N x = 8 * (N : ℝ) ^ 2 * radialCoeffD lam N * (‖x‖ ^ 2) ^ (N - 1) /
      (1 - radialCoeffD lam N * (‖x‖ ^ 2) ^ N) ^ 2 := by rfl
/-- Definitional equation for `radialDNEigenvalue`. -/
theorem radialDNEigenvalue_def (n : ℕ) (lam : ℝ) (ℓ N : ℕ) : radialDNEigenvalue n lam ℓ N =
    (ℓ : ℝ) + (lam ^ 2 - 4 * (N : ℝ) ^ 2) / (2 * (lam + 2 * (ℓ : ℝ) + (n : ℝ) - 2)) := by rfl
/-- Definitional equation for `radialConductivityDNEigenvalue`. -/
theorem radialConductivityDNEigenvalue_def (n : ℕ) (lam : ℝ) (ℓ N : ℕ) :
    radialConductivityDNEigenvalue n lam ℓ N =
      radialDNEigenvalue n lam ℓ N - radialDNEigenvalue n lam 0 N := by rfl
/-- Definitional equation for `radialAnalyticRadius`. -/
theorem radialAnalyticRadius_def (lam : ℝ) (N : ℕ) : radialAnalyticRadius lam N =
    radialCoeffD lam N ^ (-(1 / (2 * (N : ℝ)))) := by rfl
/-- For $N \ge 1$ and $\lambda > 2N$, $0 < d_N$. -/
theorem radialCoeffD_pos {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) : 0 <
    radialCoeffD lam N := by
  have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); exact div_pos (by linarith) (by linarith)
/-- For $N \ge 1$ and $\lambda > 2N$, $d_N < 1$. -/
theorem radialCoeffD_lt_one {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) : radialCoeffD
    lam N < 1 := by have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); exact (div_lt_one (by
                      linarith)).mpr (by linarith)
/-- For $N \ge 1$ and $\lambda > 2N$, $1 < R_{\lambda,N}$. -/
theorem one_lt_radialAnalyticRadius {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) : 1 <
  radialAnalyticRadius lam N := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (radialCoeffD_pos hN hlam)
  (radialCoeffD_lt_one hN hlam) (neg_neg_of_pos (div_pos zero_lt_one (by positivity)))
private lemma denD_pos {n N : ℕ} {lam : ℝ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {x : Euc(n)} (hx
    : x ∈ ball 0 rR(lam, N)) : 0 < 1 - rD(lam, N) * (‖x‖ ^ 2) ^ N := by
  have hd := radialCoeffD_pos hN hlam; have h2N : (2 * (N : ℝ)) ≠ 0 := (by positivity); have hR :
    rR(lam, N) ^ (2 * N) = rD(lam, N)⁻¹ := (by
    rw [radialAnalyticRadius, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]; push_cast; rw [show -(1 /
      (2 * (N : ℝ))) * (2 * (N : ℝ)) = -1 by field_simp, Real.rpow_neg_one]); have hm :=
    mul_lt_mul_of_pos_left (pow_mul ‖x‖ 2 N ▸ hR ▸ pow_lt_pow_left₀ (mem_ball_zero_iff.mp hx)
    (norm_nonneg x) (by omega)) hd; linarith [mul_inv_cancel₀ hd.ne']
private abbrev evE {n : ℕ} (Q : Pol(n)) (x : Euc(n)) : ℝ := eval (fun i ↦ x i) Q
private lemma cd1 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {f : E₁ → E₂} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f := hf.of_le (by simp)
private lemma diff1 {n : ℕ} {f : Euc(n) → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := (cd1
  hf).differentiable one_ne_zero
private lemma cd_grad {n : ℕ} {f : Euc(n) → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (∇ f) := (toDual ℝ
  Euc(n)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
private lemma contOn_grad {n : ℕ} {U : Set Euc(n)} (hU : IsOpen U) {u : Euc(n) → ℝ} (hu : ContDiffOn
  ℝ 2 u U) : ContinuousOn (∇ u) U := (toDual ℝ Euc(n)).symm.continuous.comp_continuousOn
  (hu.fderiv_of_isOpen hU (m := 1) le_rfl).continuousOn
private lemma grad_eq {n : ℕ} {f : Euc(n) → ℝ} {x g : Euc(n)} (h : HasFDerivAt f (toDual ℝ Euc(n) g)
  x) : ∇ f x = g := (hasGradientAt_iff_hasFDerivAt.mpr h).gradient
private lemma grad_mul {n : ℕ} {f g : Euc(n) → ℝ} {x : Euc(n)} (hf : DifferentiableAt ℝ f x) (hg :
  DifferentiableAt ℝ g x) : ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x := grad_eq
  ((hf.hasFDerivAt.fun_mul hg.hasFDerivAt).congr_fderiv (by
  ext w; simp only [add_apply, smul_apply, toDual_apply_apply, inner_add_left, real_inner_smul_left,
    inner_gradient_left, smul_eq_mul]; ring))
private lemma an_evE {n : ℕ} (Q : Pol(n)) : AnalyticOnNhd ℝ (evE Q) univ :=
  AnalyticOnNhd.eval_continuousLinearMap (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap Q
private lemma cd_evE {n : ℕ} (Q : Pol(n)) : ContDiff ℝ ∞ (evE Q) := (an_evE Q).contDiff
private lemma ev_normSq {n : ℕ} (x : Euc(n)) : evE (nSq n) x = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, evE, nSq, eval_normSq]; exact Finset.sum_congr rfl fun _ _ ↦ (by
    simp [Real.norm_eq_abs, sq_abs])
private lemma an_normSq (n : ℕ) : AnalyticOnNhd ℝ (fun x : Euc(n) ↦ ‖x‖ ^ 2) univ := (funext
  ev_normSq) ▸ an_evE (nSq n)
private lemma pot_nonneg {n N : ℕ} {lam : ℝ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {x : Euc(n)}
    (hx : x ∈ ball 0 rR(lam, N)) : 0 ≤ radialPotentialFun lam N x := by
  have hd := (radialCoeffD_pos hN hlam).le; exact div_nonneg (by positivity) (pow_pos (denD_pos hN
    hlam hx) 2).le
/-- The radial potential $Q_N$ is real-analytic on $B(0, R_{\lambda,N})$. -/
theorem analyticOnNhd_radialPotentialFun {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ)
    < lam) : AnalyticOnNhd ℝ (radialPotentialFun (n := n) lam N) (ball 0 rR(lam, N)) := by
  have hns := (an_normSq n).mono (subset_univ (ball (0 : Euc(n)) rR(lam, N))); exact
    (analyticOnNhd_const.mul (hns.pow (N - 1))).div ((analyticOnNhd_const.sub
    (analyticOnNhd_const.mul (hns.pow N))).pow 2) fun _ hx ↦ pow_ne_zero 2 (denD_pos hN hlam hx).ne'
/-- The radial potential $Q_N$ is $C^\infty$ on $B(0, R_{\lambda,N})$. -/
theorem contDiffOn_radialPotentialFun {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) <
  lam) : ContDiffOn ℝ ∞ (radialPotentialFun (n := n) lam N) (ball 0 rR(lam, N)) :=
  (analyticOnNhd_radialPotentialFun hN hlam).contDiffOn isOpen_ball.uniqueDiffOn
/-- On $\overline{B}(0, 1)$, $Q_N \ge 0$. -/
theorem radialPotentialFun_nonneg_of_mem_closedBall {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2
  * (N : ℝ) < lam) {x : Euc(n)} (hx : x ∈ closedBall 0 1) : 0 ≤ radialPotentialFun lam N x :=
  pot_nonneg hN hlam (closedBall_subset_ball (one_lt_radialAnalyticRadius hN hlam) hx)
/-- Existence of $B(0, R)$ ($R > 1$) on which $Q_N$ is pole-free, analytic, smooth, and $\ge 0$. -/
theorem exists_ball_analyticOnNhd_radialPotentialFun {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam :
  2 * (N : ℝ) < lam) : ∃ R : ℝ, 1 < R ∧ (∀ x ∈ ball (0 : Euc(n)) R, 0 < 1 - rD(lam, N) * (‖x‖ ^ 2) ^
  N) ∧ AnalyticOnNhd ℝ (radialPotentialFun (n := n) lam N) (ball 0 R) ∧ ContDiffOn ℝ ∞
  (radialPotentialFun (n := n) lam N) (ball 0 R) ∧ (∀ x ∈ ball (0 : Euc(n)) R, 0 ≤
  radialPotentialFun lam N x) := ⟨rR(lam, N), one_lt_radialAnalyticRadius hN hlam, fun _ hx ↦
  denD_pos hN hlam hx, analyticOnNhd_radialPotentialFun hN hlam, contDiffOn_radialPotentialFun hN
  hlam, fun _ hx ↦ pot_nonneg hN hlam hx⟩
/-- At the origin, $Q_1(0) = 8 (\lambda - 2) / (\lambda + 2)$. -/
theorem radialPotentialFun_one_zero {n : ℕ} (lam : ℝ) : radialPotentialFun (n := n) lam 1 0 = 8 *
    ((lam - 2) / (lam + 2)) := by simp [radialPotentialFun, radialCoeffD]
/-- For $\lambda > 2$, $Q_1(0) > 0$. -/
theorem radialPotentialFun_one_zero_pos {n : ℕ} {lam : ℝ} (hlam : 2 < lam) : 0 < radialPotentialFun
  (n := n) lam 1 0 := (radialPotentialFun_one_zero (n := n) lam).symm ▸ mul_pos (by positivity)
  (div_pos (by linarith) (by linarith))
/-- For $N \ge 2$, $Q_N(0) = 0$. -/
theorem radialPotentialFun_zero_of_two_le {n : ℕ} (lam : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    radialPotentialFun (n := n) lam N 0 = 0 := by
  simp [radialPotentialFun, zero_pow (by omega : N - 1 ≠ 0)]
/-- Explicit difference formula for $\kappa_{\ell,N}^{(n)}$. -/
theorem radialConductivityDNEigenvalue_eq (n : ℕ) (lam : ℝ) (ℓ N : ℕ) :
    radialConductivityDNEigenvalue n lam ℓ N = (ℓ : ℝ) + (lam ^ 2 - 4 * (N : ℝ) ^ 2) / 2 * (1 / (lam
    + 2 * (ℓ : ℝ) + (n : ℝ) - 2) - 1 / (lam + (n : ℝ) - 2)) := by
  simp only [radialConductivityDNEigenvalue, radialDNEigenvalue, Nat.cast_zero, mul_zero, add_zero,
    div_eq_mul_inv, mul_inv]; ring
/-- Three-dimensional conductivity DN eigenvalue formula $\kappa_{\ell,N}^{(3)}$. -/
theorem radialConductivityDNEigenvalue_three_eq (lam : ℝ) (ℓ N : ℕ) : radialConductivityDNEigenvalue
    3 lam ℓ N = (ℓ : ℝ) + (lam ^ 2 - 4 * (N : ℝ) ^ 2) / 2 * (1 / (lam + 2 * (ℓ : ℝ) + 1) - 1 / (lam
    + 1)) := by rw [radialConductivityDNEigenvalue_eq]; congr 2; norm_num; ring_nf
/-- Auxiliary coefficient $c_N = d_N \frac{\ell + (n - 2)/2 - N}{\ell + (n - 2)/2 + N}$. -/
def radialCoeffC (n : ℕ) (lam : ℝ) (ℓ N : ℕ) : ℝ := rD(lam, N) * (((ℓ : ℝ) + ((n : ℝ) - 2) / 2 - (N
  : ℝ)) / ((ℓ : ℝ) + ((n : ℝ) - 2) / 2 + (N : ℝ)))
local notation "rC(" n ", " lam ", " ℓ ", " N ")" => radialCoeffC n lam ℓ N
/-- Explicit solution $u(x) = \frac{1-d_N}{1-c_N}\frac{1-c_N(\|x\|^2)^N}{1-d_N(\|x\|^2)^N} P(x)$. -/
def radialHarmonicSol {n : ℕ} (lam : ℝ) (ℓ N : ℕ) (P : Pol(n)) (x : Euc(n)) : ℝ := ((1 - rD(lam, N))
  / (1 - rC(n, lam, ℓ, N))) * ((1 - rC(n, lam, ℓ, N) * (‖x‖ ^ 2) ^ N) / (1 - rD(lam, N) * (‖x‖ ^ 2)
  ^ N)) * eval (fun i ↦ x i) P
/-- Definitional equation for `radialCoeffC`. -/
theorem radialCoeffC_def (n : ℕ) (lam : ℝ) (ℓ N : ℕ) : radialCoeffC n lam ℓ N =
    radialCoeffD lam N * (((ℓ : ℝ) + ((n : ℝ) - 2) / 2 - (N : ℝ)) /
      ((ℓ : ℝ) + ((n : ℝ) - 2) / 2 + (N : ℝ))) := by rfl
/-- Closed pointwise formula for `radialHarmonicSol`. -/
theorem radialHarmonicSol_apply {n : ℕ} (lam : ℝ) (ℓ N : ℕ) (P : Pol(n)) (x : Euc(n)) :
    radialHarmonicSol lam ℓ N P x = ((1 - radialCoeffD lam N) / (1 - radialCoeffC n lam ℓ N)) *
      ((1 - radialCoeffC n lam ℓ N * (‖x‖ ^ 2) ^ N) / (1 - radialCoeffD lam N * (‖x‖ ^ 2) ^ N)) *
      eval (fun i ↦ x i) P := by rfl
private lemma inner_grad_homog {n ℓ : ℕ} {P : Pol(n)} (hP : P.IsHomogeneous ℓ) (x : Euc(n)) : ⟪x, ∇
    (evE P) x⟫_ℝ = (ℓ : ℝ) * evE P x := by
  rw [real_inner_comm, inner_gradient_left]; change fderiv ℝ (fun y : Euc(n) ↦ eval y P) x x = _; rw
    [fderiv_eval_euclidean_apply]; have he := congrArg (eval (fun i ↦ x i)) hP.sum_X_mul_pderiv;
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul] at he; simpa [evE, mul_comm] using he
private lemma abs_c_le_d {n : ℕ} {lam : ℝ} (ℓ : ℕ) {N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (hlam : 2 * (N
    : ℝ) < lam) : |rC(n, lam, ℓ, N)| ≤ rD(lam, N) := by
  have hd := radialCoeffD_pos hN hlam; have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; have hNp
    : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hden : 0 < (ℓ : ℝ) + ((n : ℝ) - 2) / 2 + N :=
    (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]); rw [radialCoeffC, abs_mul, abs_of_pos hd, abs_div,
    abs_of_pos hden]; exact mul_le_of_le_one_right hd.le ((div_le_one hden).mpr (abs_le.mpr ⟨by
    linarith [Nat.cast_nonneg (α := ℝ) ℓ], by linarith⟩))
/-- For $n \ge 2$, $N \ge 1$, and $\lambda > 2N$, $1 - c_N > 0$. -/
theorem one_sub_radialCoeffC_pos {n : ℕ} {lam : ℝ} {ℓ N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (hlam : 2 *
    (N : ℝ) < lam) : 0 < 1 - radialCoeffC n lam ℓ N := by
  linarith [le_abs_self rC(n, lam, ℓ, N), abs_c_le_d ℓ hn hN hlam, radialCoeffD_lt_one hN hlam]
/-- The explicit harmonic-lift solution $u$ is real-analytic on $B(0, R_{\lambda,N})$. -/
theorem analyticOnNhd_radialHarmonicSol {n : ℕ} {lam : ℝ} {ℓ N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ)
    < lam) (P : Pol(n)) : AnalyticOnNhd ℝ (radialHarmonicSol lam ℓ N P) (ball 0 rR(lam, N)) := by
  have hns := (an_normSq n).mono (subset_univ (ball (0 : Euc(n)) rR(lam, N))); exact
    (analyticOnNhd_const.mul ((analyticOnNhd_const.sub (analyticOnNhd_const.mul (hns.pow N)) ).div
    (analyticOnNhd_const.sub (analyticOnNhd_const.mul (hns.pow N))) fun _ hx ↦ (denD_pos hN hlam
    hx).ne')).mul ((an_evE P).mono (subset_univ _))
/-- The explicit harmonic-lift solution $u$ is $C^\infty$ on $B(0, R_{\lambda,N})$. -/
theorem contDiffOn_radialHarmonicSol {n : ℕ} {lam : ℝ} {ℓ N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) <
  lam) (P : Pol(n)) : ContDiffOn ℝ ∞ (radialHarmonicSol lam ℓ N P) (ball 0 rR(lam, N)) :=
  (analyticOnNhd_radialHarmonicSol hN hlam P).contDiffOn isOpen_ball.uniqueDiffOn
/-- On the unit sphere $\|x\| = 1$, `radialHarmonicSol lam ℓ N P x` equals $P(x)$. -/
theorem radialHarmonicSol_eq_eval_of_norm_eq_one {n : ℕ} {lam : ℝ} {ℓ N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤
    N) (hlam : 2 * (N : ℝ) < lam) (P : Pol(n)) {x : Euc(n)} (hx : ‖x‖ = 1) : radialHarmonicSol lam ℓ
    N P x = eval (fun i ↦ x i) P := by
  have hc := (one_sub_radialCoeffC_pos (ℓ := ℓ) hn hN hlam).ne'; have hd := sub_ne_zero.mpr
    (radialCoeffD_lt_one hN hlam).ne'; rw [radialHarmonicSol, hx, one_pow, one_pow, mul_one,
    mul_one]; field_simp
private def rProf (n : ℕ) (lam : ℝ) (ℓ N : ℕ) (t : ℝ) : ℝ := ((1 - rD(lam, N)) / (1 - rC(n, lam, ℓ,
  N))) * ((1 - rC(n, lam, ℓ, N) * t ^ N) / (1 - rD(lam, N) * t ^ N))
private lemma hd_rProf {n ℓ N : ℕ} {lam t : ℝ} (ht : 1 - rD(lam, N) * t ^ N ≠ 0) : HasDerivAt (rProf
  n lam ℓ N) (((1 - rD(lam, N)) / (1 - rC(n, lam, ℓ, N))) * (((rD(lam, N) - rC(n, lam, ℓ, N)) * (N :
  ℝ) * t ^ (N - 1)) / (1 - rD(lam, N) * t ^ N) ^ 2)) t := (((HasDerivAt.const_sub 1 ((hasDerivAt_pow
  N t).const_mul rC(n, lam, ℓ, N))).div (HasDerivAt.const_sub 1 ((hasDerivAt_pow N t).const_mul
  rD(lam, N))) ht).const_mul ((1 - rD(lam, N)) / (1 - rC(n, lam, ℓ, N)))).congr_deriv (by ring)
private lemma grad_rProf {n ℓ N : ℕ} {lam : ℝ} {x : Euc(n)} (ht : 1 - rD(lam, N) * (‖x‖ ^ 2) ^ N ≠
  0) : ∇ (rProf n lam ℓ N ∘ fun y ↦ ‖y‖ ^ 2) x = (2 * deriv (rProf n lam ℓ N) (‖x‖ ^ 2)) • x :=
  grad_eq (((hd_rProf (n := n) (ℓ := ℓ) ht).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq
  x).hasFDerivAt).congr_fderiv (by ext v; rw [(hd_rProf (n := n) (ℓ := ℓ) ht).deriv]; simp
                                     [mul_assoc, mul_comm, mul_left_comm]))
/-- Outward normal derivative $\langle x,\nabla u(x)\rangle=\mu_{\ell,N}^{(n)}P(x)$ on $\|x\|=1$. -/
theorem inner_gradient_radialHarmonicSol_of_norm_eq_one {n : ℕ} {lam : ℝ} {ℓ N : ℕ} (hn : 2 ≤ n) (hN
    : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : Pol(n)} (hP : P ∈ Har(n, ℓ)) {x : Euc(n)} (hx : ‖x‖ =
    1) : ⟪x, ∇ (radialHarmonicSol lam ℓ N P) x⟫_ℝ = radialDNEigenvalue n lam ℓ N * eval (fun i ↦ x
    i) P := by
  obtain ⟨hPh, _⟩ := mem_harmonicSubmodule_iff.mp hP; set d := rD(lam, N); set c := rC(n, lam, ℓ,
    N); have hd_ne : 1 - d ≠ 0 := sub_ne_zero.mpr (radialCoeffD_lt_one hN hlam).ne'; have hc_ne : 1
    - c ≠ 0 := (one_sub_radialCoeffC_pos (ℓ := ℓ) hn hN hlam).ne'; have ht1 : 1 - rD(lam, N) * (‖x‖
    ^ 2) ^ N ≠ 0 := (by simpa [hx, d] using hd_ne); change ⟪x, ∇ (fun y ↦ (rProf n lam ℓ N ∘ fun z ↦
    ‖z‖ ^ 2) y * evE P y) x⟫_ℝ = _; rw [grad_mul (((hd_rProf ht1).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).differentiableAt) (diff1 (cd_evE P) x), grad_rProf
    ht1, Function.comp_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, inner_grad_homog hPh x, (hd_rProf (n := n) (ℓ
    := ℓ) ht1).deriv, hx, one_pow]; have hp1 : rProf n lam ℓ N 1 = 1 := (by
    rw [rProf, one_pow, mul_one, mul_one, show rD(lam, N) = d from rfl, show rC(n, lam, ℓ, N) = c
      from rfl]; field_simp); rw [hp1, one_pow, mul_one, show rD(lam, N) = d from rfl, show rC(n,
    lam, ℓ, N) = c from rfl, radialDNEigenvalue]; have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr
    hn; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hl0 : (0 : ℝ) ≤ ℓ :=
    Nat.cast_nonneg ℓ; field_simp [hd_ne, hc_ne, show lam + 2 * (ℓ : ℝ) + n - 2 ≠ 0 by linarith];
  dsimp [d, c]; rw [radialCoeffC, radialCoeffD]; field_simp [show lam + 2 * (N : ℝ) ≠ 0 by
    linarith, show (ℓ : ℝ) + ((n : ℝ) - 2) / 2 + N ≠ 0 by linarith]; dsimp [evE]; ring
/-- Exact Schrödinger PDE on $B(0, R_{\lambda,N})$: $(-\Delta + Q_N) u = 0$ for $P \in H_\ell$. -/
theorem schrodinger_pde_radialHarmonicSol {n : ℕ} {lam : ℝ} {ℓ N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) {P : Pol(n)} (hP : P ∈ Har(n, ℓ)) {x : Euc(n)} (hx : x ∈ ball 0
    rR(lam, N)) : -Δ (radialHarmonicSol lam ℓ N P) x + radialPotentialFun lam N x *
    radialHarmonicSol lam ℓ N P x = 0 := by
  obtain ⟨hPh, hPl⟩ := mem_harmonicSubmodule_iff.mp hP; let rp := rProf n lam ℓ; let q : Euc(n) → ℝ
    := fun y ↦ ‖y‖ ^ 2; set t : ℝ := q x; have ht_ne := (denD_pos hN hlam hx).ne'; have hp2 :
    ContDiffAt ℝ 2 (rp N) t := contDiffAt_const.mul ((contDiffAt_const.sub (contDiffAt_const.mul
    (contDiffAt_id.pow N))).div (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow N)))
    ht_ne); have hq2 : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt; have hΔp : Δ (evE P) x
    = 0 := (by change Δ (fun y : Euc(n) ↦ eval y P) x = 0; rw [congrFun (laplacian_eval_euclidean P)
                 x, hPl, map_zero]); have hΔu : Δ (radialHarmonicSol lam ℓ N P) x = (4 * t * deriv
    (deriv (rp N)) t + (2 * (n : ℝ) + 4 * (ℓ : ℝ)) * deriv (rp N) t) * evE P x := (by
    change Δ (fun y ↦ (rp N ∘ q) y * evE P y) x = _; rw [(hp2.comp x hq2).laplacian_fun_mul ((cd_evE
      P).of_le (by simp)).contDiffAt, hΔp, grad_rProf ht_ne, real_inner_smul_left, inner_grad_homog
      hPh x, ContDiffAt.laplacian_comp (q := q) hp2 hq2, grad_eq (g := (2 : ℝ) • x)
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext v; simp [two_smul])), show Δ q
      x = 2 * (n : ℝ) by simp [q], norm_smul, Real.norm_of_nonneg zero_le_two]; dsimp [t, q, evE];
    ring); obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩; set m : ℝ := ((M + 1 : ℕ) : ℝ);
  set d := rD(lam, M + 1); set c := rC(n, lam, ℓ, M + 1); set K := (1 - d) / (1 - c); set g₁ : ℝ → ℝ
    := fun s ↦ K * (((d - c) * m * s ^ M) / (1 - d * s ^ (M + 1)) ^ 2); have hd1 : deriv (rp (M +
    1)) =ᶠ[𝓝 t] g₁ := (by filter_upwards [(isOpen_ne_fun (continuous_const.sub (continuous_const.mul
                            (continuous_pow _))) continuous_const).mem_nhds ht_ne] with s hs; simpa
                            [rp, g₁, K, d, c, m, Nat.add_sub_cancel] using (hd_rProf (n := n) (ℓ :=
                            ℓ) hs).deriv); have hd2 : HasDerivAt g₁ (K * ((d - c) * m * ((M : ℝ) * t
    ^ (M - 1) * (1 - d * t ^ (M + 1)) + 2 * d * m * (t ^ M) ^ 2) / (1 - d * t ^ (M + 1)) ^ 3)) t :=
    (by have hdd : HasDerivAt (fun s ↦ (1 - d * s ^ (M + 1)) ^ 2) (-2 * d * m * t ^ M * (1 - d * t ^
          (M + 1))) t := ((HasDerivAt.const_sub 1 ((hasDerivAt_pow (M + 1) t).const_mul d)).pow
          2).congr_deriv (by dsimp [m]; push_cast; ring); exact ((((hasDerivAt_pow M t).const_mul
          ((d - c) * m)).div hdd (pow_ne_zero 2 ht_ne)).const_mul K).congr_deriv (by
          field_simp [ht_ne]; ring)); have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; have hνN :
    (ℓ : ℝ) + ((n : ℝ) - 2) / 2 + ((M + 1 : ℕ) : ℝ) ≠ 0 := (by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) M]); have hode : 4 * t
    * deriv (deriv (rp (M + 1))) t + (2 * (n : ℝ) + 4 * (ℓ : ℝ)) * deriv (rp (M + 1)) t =
    radialPotentialFun lam (M + 1) x * rp (M + 1) t := (by
    have hc_ne := (one_sub_radialCoeffC_pos (ℓ := ℓ) hn hN hlam).ne'; rw [hd1.deriv_eq,
      hd1.self_of_nhds, hd2.deriv, radialPotentialFun, Nat.add_sub_cancel, show rp (M + 1) t = K *
      ((1 - c * t ^ (M + 1)) / (1 - d * t ^ (M + 1))) from rfl, show ‖x‖ ^ 2 = t from rfl]; dsimp
      only [g₁, K]; field_simp [ht_ne, hc_ne]; dsimp only [c, d]; rw [radialCoeffC]; field_simp
      [hνN]; cases M <;> simp only [Nat.add_sub_cancel, pow_succ', pow_zero, Nat.cast_zero] <;>
      dsimp [m] <;> push_cast <;> ring); rw [hΔu, show radialHarmonicSol lam ℓ (M + 1) P x = rp (M +
    1) t * evE P x from rfl, hode]; ring
/-- The Liouville radial ground state $w_N$ is strictly positive on $\overline{B}(0, 1)$. -/
theorem radialHarmonicSol_zero_one_pos {n : ℕ} {lam : ℝ} {N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (hlam : 2
    * (N : ℝ) < lam) {x : Euc(n)} (hx : x ∈ closedBall 0 1) : 0 < radialHarmonicSol (n := n) lam 0 N
    1 x := by have hd1 := sub_pos.mpr (radialCoeffD_lt_one hN hlam); have hc1 :=
                one_sub_radialCoeffC_pos (ℓ := 0) hn hN hlam; have hden := denD_pos hN hlam
                (closedBall_subset_ball (one_lt_radialAnalyticRadius hN hlam) hx); have hle :=
                mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_c_le_d 0 hn hN hlam)) (by
                positivity : 0 ≤ (‖x‖ ^ 2) ^ N); have hnum : 0 < 1 - rC(n, lam, 0, N) * (‖x‖ ^ 2) ^
                N := (by linarith); rw [radialHarmonicSol, map_one, mul_one]; positivity
/-- On the unit sphere $\|x\| = 1$, the Liouville radial ground state $w_N$ equals $1$. -/
theorem radialHarmonicSol_zero_one_eq_one_of_norm_eq_one {n : ℕ} {lam : ℝ} {N : ℕ} (hn : 2 ≤ n) (hN
    : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {x : Euc(n)} (hx : ‖x‖ = 1) : radialHarmonicSol (n := n) lam
    0 N 1 x = 1 := by simpa using radialHarmonicSol_eq_eval_of_norm_eq_one hn hN hlam 1 hx
/-- Closed form $w_1(x) = \frac{27 + 7\|x\|^2}{17(9 - 7\|x\|^2)}$ on $B(0, R_{16,1})$. -/
theorem radialHarmonicSol_three_sixteen_one {x : Euc(3)} (hx : x ∈ ball 0 rR(16, 1)) :
    radialHarmonicSol 16 0 1 1 x = (27 + 7 * ‖x‖ ^ 2) / (17 * (9 - 7 * ‖x‖ ^ 2)) := by
  have hd := (denD_pos (by omega) (by norm_num) hx).ne'; rw [radialHarmonicSol, radialCoeffC,
    radialCoeffD]; norm_num; field_simp [hd, show 9 - 7 * ‖x‖ ^ 2 ≠ 0 from fun h ↦ hd (by
    norm_num [radialCoeffD]; linarith)]; ring
/-- Closed form $w_5(x) = \frac{143+27(\|x\|^2)^5}{17(13-3(\|x\|^2)^5)}$ on $B(0, R_{16,5})$. -/
theorem radialHarmonicSol_three_sixteen_five {x : Euc(3)} (hx : x ∈ ball 0 rR(16, 5)) :
    radialHarmonicSol 16 0 5 1 x = (143 + 27 * (‖x‖ ^ 2) ^ 5) / (17 * (13 - 3 * (‖x‖ ^ 2) ^ 5)) :=
    by have hd := (denD_pos (by omega) (by norm_num) hx).ne'; rw [radialHarmonicSol, radialCoeffC,
         radialCoeffD]; norm_num; field_simp [hd, show 13 - 3 * (‖x‖ ^ 2) ^ 5 ≠ 0 from fun h ↦ hd
         (by norm_num [radialCoeffD]; linarith)]; ring
/-- Closed form $w_7(x) = \frac{225+13(\|x\|^2)^7}{17(15-(\|x\|^2)^7)}$ on $B(0, R_{16,7})$. -/
theorem radialHarmonicSol_three_sixteen_seven {x : Euc(3)} (hx : x ∈ ball 0 rR(16, 7)) :
    radialHarmonicSol 16 0 7 1 x = (225 + 13 * (‖x‖ ^ 2) ^ 7) / (17 * (15 - (‖x‖ ^ 2) ^ 7)) := by
  have hd := (denD_pos (by omega) (by norm_num) hx).ne'; rw [radialHarmonicSol, radialCoeffC,
    radialCoeffD]; norm_num; field_simp [hd, show 15 - (‖x‖ ^ 2) ^ 7 ≠ 0 from fun h ↦ hd (by
    norm_num [radialCoeffD]; linarith)]; ring
private lemma memLp_ball {n : ℕ} {E : Type} [NormedAddCommGroup E] {f : Euc(n) → E} (hf :
  ContinuousOn f cB(n, 1)) : MemLp f 2 (volume.restrict UB(n)) :=
  hf.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1) uBO(n).isOpen.measurableSet
  (coe_unitBallOpens n ▸ ball_subset_closedBall) 2
/-- Canonical restriction of a whole-space $C^1$ function to an element of $W^{1,2}(B(0, 1))$. -/
def contDiffToUnitBallW1p {n : ℕ} (f : Euc(n) → ℝ) (hf : ContDiff ℝ 1 f) : W12(n) :=
  let hv := memLp_ball (n := n) hf.continuous.continuousOn
  let hg := memLp_ball (n := n) (cd_grad hf).continuousOn
  W1p.mk (hv.toLp f) (hg.toLp (∇ f)) <| ((hasWeakFDerivOn_gradient_of_contDiffOn
    hf.contDiffOn).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
    (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
local notation "toW12(" f ", " hf ")" => contDiffToUnitBallW1p f hf
theorem value_contDiffToUnitBallW1p_ae {n : ℕ} (f : Euc(n) → ℝ) (hf : ContDiff ℝ 1 f) : W1p.value
    (contDiffToUnitBallW1p f hf) =ᵐ[volume.restrict UB(n)] f := by
  rw [contDiffToUnitBallW1p, W1p.value_mk]; exact MemLp.coeFn_toLp _
theorem gradient_contDiffToUnitBallW1p_ae {n : ℕ} (f : Euc(n) → ℝ) (hf : ContDiff ℝ 1 f) :
    W1p.gradient (contDiffToUnitBallW1p f hf) =ᵐ[volume.restrict UB(n)] ∇ f := by
  rw [contDiffToUnitBallW1p, W1p.gradient_mk]; exact MemLp.coeFn_toLp _
private abbrev val_ae := @value_contDiffToUnitBallW1p_ae
private abbrev grad_ae := @gradient_contDiffToUnitBallW1p_ae
private lemma cdBall_lin {n : ℕ} (a b : ℝ) {f g h : Euc(n) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff
    ℝ 1 g) (hh : ContDiff ℝ 1 h) (heq : ∀ x, h x = a * f x + b * g x) : toW12(h, hh) = a • toW12(f,
    hf) + b • toW12(g, hg) := by
  let uf := W1p.valueL toW12(f, hf); let ug := W1p.valueL toW12(g, hg); refine W1p.ext_value ?_; rw
    [← W1p.valueL_apply (mu := volume), ← W1p.valueL_apply (mu := volume), map_add, map_smul,
    map_smul]; apply Lp.ext; filter_upwards [val_ae h hh, Lp.coeFn_add (a • uf) (b • ug),
    Lp.coeFn_smul a uf, Lp.coeFn_smul b ug, val_ae f hf, val_ae g hg] with x h1 h2 h3 h4 h5 h6; simp
    only [uf, ug, W1p.valueL_apply] at h2 h3 h4 ⊢; rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, h5, h6, heq x]
private lemma exists_delta_cdBall {n : ℕ} {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (f : Euc(n) → ℝ) (hf :
    ContDiff ℝ 1 f), (∀ x ∈ cB(n, 1), |f x| ≤ δ ∧ ‖∇ f x‖ ≤ δ) → ‖toW12(f, hf)‖ < ε := by
  have : IsFiniteMeasure (volume.restrict UB(n)) := ⟨by simp [measure_ball_lt_top]⟩; set V : ℝ :=
    (measureUnivNNReal (volume.restrict UB(n)) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹; have hVp : 0 < V + 1 :=
    (by positivity); set δ : ℝ := ε / (4 * (V + 1)); have hδ : 0 < δ := div_pos hε (by positivity);
  refine ⟨δ, hδ, fun f hf hbd ↦ ?_⟩; have hm := ae_restrict_mem (μ := volume)
    uBO(n).isOpen.measurableSet; have hv := Lp.norm_le_of_ae_bound hδ.le ((val_ae f hf).mp (hm.mono
    fun x hx hvx ↦ by rw [hvx, Real.norm_eq_abs]; exact (hbd x (ball_subset_closedBall hx)).1));
  have hg := Lp.norm_le_of_ae_bound hδ.le ((grad_ae f hf).mp (hm.mono fun x hx hgx ↦ by
    rw [hgx]; exact (hbd x (ball_subset_closedBall hx)).2)); have hle : ‖toW12(f, hf)‖ ≤ 2 * (V * δ)
    := (by linarith [W1p.norm_le_norm_value_add_norm_gradient toW12(f, hf)]); refine hle.trans_lt
    ?_; rw [show 2 * (V * δ) = ε * (V / (2 * (V + 1))) by dsimp [δ]; field_simp [hVp.ne']; ring];
  exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε).trans_eq
    (mul_one _)
/-- Linear embedding of multivariate polynomials into $W^{1,2}(B(0, 1))$. -/
def mvPolyToUnitBallW1pₗ (n : ℕ) : Pol(n) →ₗ[ℝ] W12(n) := ⟨⟨fun P ↦ toW12(evE P, cd1 (cd_evE P)),
  fun P R ↦ by simpa using cdBall_lin 1 1 (cd1 (cd_evE P)) (cd1 (cd_evE R)) (cd1 (cd_evE (P + R)))
                 fun _ ↦ by simp [evE]⟩, fun c P ↦ by
  simpa using cdBall_lin c 0 (cd1 (cd_evE P)) (cd1 (cd_evE 0)) (cd1 (cd_evE (c • P))) fun _ ↦ by
    simp [evE]⟩
local notation "pW12(" n ")" => mvPolyToUnitBallW1pₗ n
/-- Submodule of $W^{1,2}(B(0, 1))$ generated by all homogeneous harmonic polynomials. -/
def sphericalHarmonicW1pSubmodule (n : ℕ) : Submodule ℝ W12(n) := ⨆ ℓ : ℕ, Har(n, ℓ).map (pW12(n))
/-- Value characterization of `mvPolyToUnitBallW1pₗ` via `contDiffToUnitBallW1p`. -/
theorem mvPolyToUnitBallW1pₗ_apply (n : ℕ) (P : Pol(n))
    (h : ContDiff ℝ 1 (fun x : Euc(n) ↦ eval (fun i ↦ x i) P)) : mvPolyToUnitBallW1pₗ n P =
    contDiffToUnitBallW1p (fun x ↦ eval (fun i ↦ x i) P) h := by rfl
/-- Almost everywhere value formula for `mvPolyToUnitBallW1pₗ` on $B(0, 1)$. -/
theorem value_mvPolyToUnitBallW1pₗ_ae (n : ℕ) (P : Pol(n)) : W1p.value (mvPolyToUnitBallW1pₗ n P)
    =ᵐ[volume.restrict UB(n)] fun x ↦ eval (fun i ↦ x i) P := by
  exact value_contDiffToUnitBallW1p_ae _ (cd1 (cd_evE P))
/-- Almost everywhere gradient formula for `mvPolyToUnitBallW1pₗ` on $B(0, 1)$. -/
theorem gradient_mvPolyToUnitBallW1pₗ_ae (n : ℕ) (P : Pol(n)) :
    W1p.gradient (mvPolyToUnitBallW1pₗ n P) =ᵐ[volume.restrict UB(n)]
      ∇ (fun x : Euc(n) ↦ eval (fun i ↦ x i) P) := by
  exact gradient_contDiffToUnitBallW1p_ae _ (cd1 (cd_evE P))
/-- Definitional characterization of `sphericalHarmonicW1pSubmodule`. -/
theorem sphericalHarmonicW1pSubmodule_def (n : ℕ) : sphericalHarmonicW1pSubmodule n =
    ⨆ ℓ : ℕ, Har(n, ℓ).map (mvPolyToUnitBallW1pₗ n) := by rfl
private lemma dense_cc_ball {n : ℕ} (hn : 2 ≤ n) : Dense {u : W12(n) | ∃ (f : Euc(n) → ℝ) (hf :
    ContDiff ℝ ∞ f), HasCompactSupport f ∧ u = toW12(f, hf.of_le (by simp))} := by
  have hn0 : 0 < n := (by omega); let eL := euclideanSplitEquiv hn0; let e :=
    eL.toAffineIsometryEquiv; let Ω' : Opens (WithLp 2 (ℝ × Euc(n - 1))) := ⟨eL '' UB(n),
    eL.toHomeomorph.isOpenMap _ isOpen_ball⟩; have hp : (Ω' : Set _) = e.symm ⁻¹' UB(n) :=
    eL.toEquiv.image_eq_preimage_symm _; have hpi : UB(n) = e ⁻¹' (Ω' : Set _) :=
    (eL.toEquiv.preimage_image _).symm; have hmp : MeasurePreserving e (volume.restrict UB(n))
    (volume.restrict (Ω' : Set _)) := (by
    have h := eL.measurePreserving.restrict_preimage (s := (Ω' : Set _)) Ω'.isOpen.measurableSet;
    rwa [show (eL : _ → _) = e from rfl, ← hpi] at h); obtain ⟨_, hLD, hbdd⟩ :=
    IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image bldB(hn) hn0; let pB :=
    W1p.compAffineIsometryEquivL (p := 2) e hpi; let qB := W1p.compAffineIsometryEquivL (p := 2)
    e.symm hp; have hsurj : Function.Surjective pB := fun u ↦ ⟨qB u, W1p.ext_value <| Lp.ext <| by
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae (p := 2) e hpi (qB u),
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae (p := 2) e.symm hp u)]
      with x h1 h2; rw [h1, h2, e.symm_apply_apply]⟩; refine (hsurj.denseRange.comp
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := Ω') (p := 2) (by simp) hLD hbdd)
    pB.continuous).mono ?_; rintro _ ⟨φ, rfl⟩; have hf : ContDiff ℝ ∞ (fun x ↦ φ (eL x)) :=
    φ.contDiff.comp eL.contDiff; refine ⟨_, hf, φ.hasCompactSupport.comp_homeomorph eL.toHomeomorph,
    W1p.ext_value <| Lp.ext ?_⟩; filter_upwards [W1p.value_compAffineIsometryEquivL_ae (p := 2) e
    hpi (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
    hmp.quasiMeasurePreserving.ae ((W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) _).trans
    (ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ))), val_ae _ (cd1
    hf)] with x h1 h2 h3; exact h1.trans (h2.trans h3.symm)
/-- Whole-space $C^\infty(\mathbb{R}^n)$ restrictions are dense in $W^{1,2}(B(0, 1))$ ($n\ge 2$). -/
theorem dense_contDiff_unitBallW1p {n : ℕ} (hn : 2 ≤ n) : Dense {u : W12(n) | ∃ (f : Euc(n) → ℝ) (hf
    : ContDiff ℝ ∞ f), u = contDiffToUnitBallW1p f (hf.of_le (by simp))} := by
  refine (dense_cc_ball hn).mono ?_; rintro _ ⟨f, hf, _, hu⟩; exact ⟨f, hf, hu⟩
private lemma conv_approx_le {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Euc(n)
    → F} (hK : Continuous K) (hKc : HasCompactSupport K) (hK0 : ∀ y ∉ cB(n, 1), K y = 0) {g₁ g₂ :
    Euc(n) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {η δ : ℝ} (hg : ∀ z ∈ cB(n, 2), |g₁ z -
    g₂ z| ≤ η) (hη : η * ∫ y, ‖K y‖ ≤ δ / 2) {x : Euc(n)} (hx : x ∈ cB(n, 1)) {w : F} (hw : dist (∫
    y, g₂ (x - y) • K y) w ≤ δ / 2) : ‖(∫ y, g₁ (x - y) • K y) - w‖ ≤ δ := by
  have hi : ∀ {g : Euc(n) → ℝ}, Continuous g → Integrable (fun y ↦ g (x - y) • K y) volume := fun
    hg' ↦ ((hg'.comp (continuous_const.sub continuous_id) : Continuous fun y ↦ _).smul
    hK).integrable_of_hasCompactSupport hKc.smul_left
  have h1 : ‖(∫ y, g₁ (x - y) • K y) - ∫ y, g₂ (x - y) • K y‖ ≤ η * ∫ y, ‖K y‖ := by
    rw [← integral_sub (hi hg₁) (hi hg₂), ← integral_const_mul]; refine norm_integral_le_of_norm_le
      ((hK.norm.integrable_of_hasCompactSupport hKc.norm).const_mul η) (ae_of_all _ fun y ↦ ?_);
    by_cases hy : y ∈ cB(n, 1)
    · rw [← sub_smul, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hg (x - y) (by
        rw [mem_closedBall_zero_iff] at hx hy ⊢; linarith [norm_sub_le x y])) (norm_nonneg _)
    · simp [hK0 y hy]
  rw [dist_eq_norm] at hw; linarith [norm_sub_le_norm_sub_add_norm_sub (∫ y, g₁ (x - y) • K y) (∫ y,
    g₂ (x - y) • K y) w]
/-- Multivariate polynomials restricted to $B(0, 1)$ are dense in $W^{1,2}(B(0, 1))$ ($n\ge 2$). -/
theorem denseRange_mvPolyToUnitBallW1pₗ {n : ℕ} (hn : 2 ≤ n) : DenseRange (mvPolyToUnitBallW1pₗ n)
    := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ; rw [denseRange_iff]; intro u ε hε; obtain ⟨_, ⟨hvd, f, hf,
    hfc, rfl⟩⟩ := dense_iff.mp (dense_cc_ball hn) u (ε / 2) (half_pos hε); have hf1 := cd1 hf;
  obtain ⟨δ, hδ, hbd⟩ := exists_delta_cdBall (n := n) (half_pos hε); obtain ⟨δ₁, hδ₁, huc₁⟩ :=
    uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf.continuous) (δ / 2) (half_pos
    hδ); obtain ⟨δ₂, hδ₂, huc₂⟩ := uniformContinuous_iff.mp ((hfc.fderiv
    ℝ).uniformContinuous_of_continuous (hf1.continuous_fderiv one_ne_zero)) (δ / 2) (half_pos hδ);
  set r₀ : ℝ := min 1 (min δ₁ δ₂); have hr₀ : 0 < r₀ := lt_min zero_lt_one (lt_min hδ₁ hδ₂); let φ :
    ContDiffBump (0 : Euc(n)) := ⟨r₀ / 2, r₀, half_pos hr₀, half_lt_self hr₀⟩; let ψ : Euc(n) → ℝ :=
    φ.normed volume; have hψ1 : ContDiff ℝ 1 ψ := φ.contDiff_normed; have hψc : HasCompactSupport ψ
    := φ.hasCompactSupport_normed; have hψ0 : ∀ y ∉ cB(n, 1), ψ y = 0 ∧ fderiv ℝ ψ y = 0 := fun y hy
    ↦ (by have hn' : y ∉ tsupport ψ := fun hm ↦ hy (closedBall_subset_closedBall (min_le_left 1 _)
            (φ.tsupport_normed_eq (μ := volume) ▸ hm)); exact ⟨image_eq_zero_of_notMem_tsupport hn',
            image_eq_zero_of_notMem_tsupport fun hm ↦ hn' (tsupport_fderiv_subset ℝ hm)⟩); have hI₁
    : 0 ≤ ∫ y, ‖ψ y‖ := integral_nonneg fun _ ↦ norm_nonneg _; have hI₂ : 0 ≤ ∫ y, ‖fderiv ℝ ψ y‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _; set M : ℝ := (∫ y, ‖ψ y‖) + (∫ y, ‖fderiv ℝ ψ y‖) + 1;
  have hMp : 0 < M := (by linarith); set η : ℝ := δ / (2 * M); have hη : 0 < η := div_pos hδ (by
    positivity); let cC (i : Fin n) : C(Euc(n), ℝ) := ⟨fun y ↦ y i, (EuclideanSpace.proj
    i).continuous⟩; let eA : Pol(n) →ₐ[ℝ] C(Euc(n), ℝ) := aeval cC; have hev : ∀ (Q : Pol(n)) (x :
    Euc(n)), (eA Q : Euc(n) → ℝ) x = evE Q x := fun Q x ↦ (by
    change ((ContinuousMap.evalAlgHom ℝ ℝ x).comp eA) Q = aeval _ Q; congr 1; exact algHom_ext fun _
      ↦ (by simp [eA, cC]; rfl)); have hsep : eA.range.SeparatesPoints := fun x y hxy ↦ (by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp fun h ↦ hxy (PiLp.ext h); exact ⟨_, ⟨eA
      (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, by simpa [hev] using hi⟩); obtain ⟨_, ⟨Q,
    rfl⟩, hQa⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hsep ⟨f,
    hf.continuous⟩ (isCompact_closedBall 0 2) hη; have hQ : ∀ z ∈ cB(n, 2), |evE Q z - f z| ≤ η :=
    fun z hz ↦ hev Q z ▸ (by simpa [Real.norm_eq_abs] using (hQa z hz).le); let ev (y : Euc(n)) :
    C(Euc(n), ℝ) →+* ℝ := (ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom; let S : MvPolynomial (Fin n)
    C(Euc(n), ℝ) := eval₂Hom (MvPolynomial.C.comp (algebraMap ℝ C(Euc(n), ℝ))) (fun i ↦
    MvPolynomial.X i - MvPolynomial.C (cC i)) Q; have hS : ∀ x y : Euc(n), eval₂Hom (ev y) (fun i ↦
    x i) S = evE Q (x - y) := fun x y ↦ (by
    change ((eval₂Hom (ev y) _).comp (eval₂Hom _ _)) Q = eval₂Hom (RingHom.id ℝ) _ Q; congr 1; exact
      ringHom_ext (fun _ ↦ by simp [ev]) fun _ ↦ (by
      rw [RingHom.comp_apply, eval₂Hom_X', map_sub, eval₂Hom_X', eval₂Hom_C, eval₂Hom_X']; rfl));
  let R : Pol(n) := ∑ α ∈ S.support, monomial α (∫ y : Euc(n), ψ y * (S.coeff α) y); have hR : ∀ x :
    Euc(n), evE R x = (ψ ⋆[L, volume] evE Q) x := fun x ↦ (by
    have hi : ∀ α, Integrable (fun y : Euc(n) ↦ ψ y * (S.coeff α) y) volume := fun α ↦
      (hψ1.continuous.mul (S.coeff α).continuous).integrable_of_hasCompactSupport hψc.mul_right; rw
      [evE, map_sum]; simp_rw [eval_monomial, ← integral_mul_const]; rw [← integral_finsetSum
      S.support fun α _ ↦ (hi α).mul_const _, convolution_def]; refine integral_congr_ae (ae_of_all
      _ fun y ↦ ?_); dsimp only [L, lsmul_apply, smul_eq_mul]; rw [← hS x y, coe_eval₂Hom, eval₂_eq,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ (by
      rw [Finsupp.prod, show ev y (S.coeff α) = S.coeff α y from rfl]; ring)); have hR1 := cd1
    (cd_evE R); refine ⟨R, ?_⟩; have hse : pW12(n) R - toW12(f, hf1) = toW12(evE R - f, hR1.sub hf1)
    := (by rw [sub_eq_add_neg, show pW12(n) R = toW12(evE R, hR1) from rfl, ← one_smul ℝ toW12(evE
             R, _), ← neg_one_smul ℝ toW12(f, _)]; exact (cdBall_lin 1 (-1) hR1 hf1 (hR1.sub hf1)
             fun _ ↦ by simp [sub_eq_add_neg]).symm); have hηI : ∀ {A : ℝ}, A ≤ M → η * A ≤ δ / 2 :=
    fun hA ↦ (mul_le_mul_of_nonneg_left hA hη.le).trans_eq (by dsimp [η]; field_simp [hMp.ne']);
  have hQc := (cd_evE Q).continuous; have mR := min_le_right 1 (min δ₁ δ₂)
  have hns : ‖pW12(n) R - toW12(f, hf1)‖ < ε / 2 := by
    rw [hse]; refine hbd _ _ fun x hx ↦ ⟨?_, ?_⟩
    · rw [Pi.sub_apply, ← Real.norm_eq_abs, hR x, convolution_def]; simpa only [L, lsmul_apply,
        smul_eq_mul, mul_comm (ψ _)] using conv_approx_le hψ1.continuous hψc (fun y hy ↦ (hψ0 y
        hy).1) hQc hf.continuous hQ (hηI (by linarith)) hx (by
        simpa only [ψ, convolution_def, L, lsmul_apply, smul_eq_mul, mul_comm (φ.normed volume _)]
          using (φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy ↦ (huc₁
          (hy.trans_le (mR.trans (min_le_left _ _)))).le : dist ((ψ ⋆[L, volume] f) x) (f x) ≤ δ /
          2))
    · have hL' : ∀ (T : Euc(n) →L[ℝ] ℝ) (c : ℝ), (L.precompL Euc(n)) T c = c • T := fun _ _ ↦ (by
        ext; simp [L, mul_comm]); rw [norm_gradient_eq_norm_fderiv, fderiv_sub (diff1 (cd_evE R) x)
        (diff1 hf x), funext hR, (hψc.hasFDerivAt_convolution_left L hψ1 hQc.locallyIntegrable
        x).fderiv, convolution_def]; simpa only [hL'] using conv_approx_le (hψ1.continuous_fderiv
        one_ne_zero) (hψc.fderiv ℝ) (fun y hy ↦ (hψ0 y hy).2) hQc hf.continuous hQ (hηI (by
        linarith)) hx (by
        simpa only [← hL', ← convolution_def, ← (hψc.hasFDerivAt_convolution_left L hψ1
          hf.continuous.locallyIntegrable x).fderiv, (hfc.hasFDerivAt_convolution_right L
          hψ1.continuous.locallyIntegrable hf1 x).fderiv, show L.precompR Euc(n) = lsmul ℝ ℝ by
          ext; rfl] using φ.dist_normed_convolution_le (hf1.continuous_fderiv
          one_ne_zero).aestronglyMeasurable fun y hy ↦ (huc₂ (hy.trans_le (mR.trans (min_le_right _
          _)))).le)
  rw [dist_comm]; refine (dist_triangle _ toW12(f, hf1) _).trans_lt ?_; rw [dist_eq_norm]; linarith
    [mem_ball.mp hvd]
/-- For $n \ge 2$, every polynomial maps into `sphericalHarmonicW1pSubmodule n ⊔ W^{1,2}_0`. -/
theorem mvPolyToUnitBallW1pₗ_mem_sphericalHarmonic_sup_w1p0 {n : ℕ} (hn : 2 ≤ n) (P : Pol(n)) :
    mvPolyToUnitBallW1pₗ n P ∈ sphericalHarmonicW1pSubmodule n ⊔ W120(n).toSubmodule := by
  have hn0 : 0 < n := (by omega); have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩; set W :=
    sphericalHarmonicW1pSubmodule n ⊔ W120(n).toSubmodule; have hterm : ∀ (k m : ℕ) {R : Pol(n)}, R
    ∈ Har(n, m) → pW12(n) (nSq n ^ k * R) ∈ W := fun k m R hR ↦ (by
    rw [show nSq n ^ k * R = R + (nSq n ^ k - 1) * R by ring, map_add]; refine Submodule.add_mem W
      (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem m ⟨R, hR, rfl⟩)) (Submodule.mem_sup_right
      ?_); set S := (nSq n ^ k - 1) * R; change pW12(n) S ∈ W120(n); rw
      [mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hn0 bldB(hn)]; apply Lp.ext;
    filter_upwards [frontierTraceEuclidL_ae_eq_of_continuousOn hn0 bldB(hn) (cd_evE
      S).continuous.continuousOn (val_ae (evE S) (cd1 (cd_evE S))), Lp.coeFn_zero ℝ 2 bSurf(n),
      (euclideanSurfaceMeasure_def UB(n)).symm ▸ ae_restrict_mem isClosed_frontier.measurableSet]
      with x hx1 hx0 hxf; dsimp only [mvPolyToUnitBallW1pₗ]; rw [LinearMap.coe_mk, AddHom.coe_mk,
      hx1, hx0, Pi.zero_apply]; rw [coe_unitBallOpens, frontier_ball (0 : Euc(n)) one_ne_zero,
      mem_sphere_zero_iff_norm] at hxf; have hns : eval (fun i ↦ x i) (nSq n) = 1 := (by
      rw [show eval (fun i ↦ x i) (nSq n) = evE (nSq n) x from rfl, ev_normSq, hxf, one_pow]); simp
      [S, evE, hns])
  have hhom : ∀ d : ℕ, (homogeneousSubmodule (Fin n) ℝ d).map (pW12(n)) ≤ W := fun d ↦ by
    rw [homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow, Submodule.map_iSup]; refine iSup_le fun
      k ↦ ?_; rw [Submodule.map_iSup]; refine iSup_le fun _ ↦ ?_
    rintro _ ⟨_, ⟨R, hR, rfl⟩, rfl⟩; exact hterm k (d - 2 * k) hR
  rw [← P.sum_homogeneousComponent, map_sum]; exact Submodule.sum_mem W fun d _ ↦ hhom d
    ⟨P.homogeneousComponent d, homogeneousComponent_isHomogeneous d P, rfl⟩
/-- Harmonic homogeneous polynomials and $W^{1,2}_0(B(0, 1))$ span a dense subspace ($n\ge 2$). -/
theorem dense_sphericalHarmonicW1pSubmodule_sup_w1p0 {n : ℕ} (hn : 2 ≤ n) : Dense
    ((sphericalHarmonicW1pSubmodule n ⊔ W120(n).toSubmodule : Submodule ℝ W12(n)) : Set W12(n)) :=
    by refine (denseRange_mvPolyToUnitBallW1pₗ hn).mono ?_; rintro _ ⟨P, rfl⟩; exact
         mvPolyToUnitBallW1pₗ_mem_sphericalHarmonic_sup_w1p0 hn P
private lemma intOn_ball {n : ℕ} {f : Euc(n) → ℝ} (hf : ContinuousOn f cB(n, 1)) : IntegrableOn f
  (ball 0 1) volume := (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
  ball_subset_closedBall
private def pairCLM {n : ℕ} {f : Euc(n) → ℝ} {G : Euc(n) → Euc(n)} (hf : ContinuousOn f cB(n, 1))
  (hG : ContinuousOn G cB(n, 1)) : W12(n) →L[ℝ] ℝ := (innerSL ℝ ((memLp_ball (n := n) hG).toLp
  G)).comp W1p.gradientL + (innerSL ℝ ((memLp_ball (n := n) hf).toLp f)).comp W1p.valueL
private lemma pairCLM_apply {n : ℕ} {f : Euc(n) → ℝ} {G : Euc(n) → Euc(n)} (hf : ContinuousOn f
    cB(n, 1)) (hG : ContinuousOn G cB(n, 1)) (v : W12(n)) : pairCLM hf hG v = ∫ x in ball 0 1,
    (⟪W1p.gradient v x, G x⟫_ℝ + f x * W1p.value v x) := by
  simp only [pairCLM, add_apply, comp_apply, innerSL_apply_apply, W1p.gradientL_apply,
    W1p.valueL_apply]; rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _), ← coe_unitBallOpens n]; refine integral_congr_ae ?_; filter_upwards
    [(memLp_ball (n := n) hG).coeFn_toLp, (memLp_ball (n := n) hf).coeFn_toLp] with x hxG hxf; simp
    [hxG, hxf, real_inner_comm, mul_comm]
private lemma clm_eq_of_cc {n : ℕ} (hn : 2 ≤ n) {L₁ L₂ : W12(n) →L[ℝ] ℝ} (h : ∀ (φ : Euc(n) → ℝ) (hφ
  : ContDiff ℝ ∞ φ), L₁ toW12(φ, cd1 hφ) = L₂ toW12(φ, cd1 hφ)) (v : W12(n)) : L₁ v = L₂ v :=
  (isClosed_eq L₁.continuous L₂.continuous).closure_subset_iff.mpr (by
  rintro _ ⟨φ, hφ, _, rfl⟩; exact h φ hφ) ((dense_cc_ball hn).closure_eq.symm ▸ mem_univ v)
private lemma int_test_green {n : ℕ} {U : Set Euc(n)} (hU : IsOpen U) (hsub : cB(n, 1) ⊆ U) {u :
    Euc(n) → ℝ} (hu : ContDiffOn ℝ 2 u U) (φ : 𝓓(uBO(n), ℝ)) : ∫ x in ball 0 1, (⟪∇ (φ : Euc(n) → ℝ)
    x, ∇ u x⟫_ℝ + Δ u x * (φ : Euc(n) → ℝ) x) = 0 := by
  let φf : Euc(n) → ℝ := φ; have huB : ContDiffOn ℝ 2 u UB(n) := coe_unitBallOpens n ▸ hu.mono
    (ball_subset_closedBall.trans hsub); have h1 :=
    huB.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ; have h2 :=
    (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := uBO(n)) (huB.of_le
    one_le_two)).integral_laplacian_smul_eq_neg_integral_inner φ; have hgu := (contOn_grad hU
    hu).mono hsub; have hΔu := (hu.continuousOn_laplacian hU).mono hsub; have hg0 : ∀ x ∉ ball (0 :
    Euc(n)) 1, ∇ φf x = 0 := fun x hx ↦ norm_eq_zero.mp <| (by
    rw [norm_gradient_eq_norm_fderiv, image_eq_zero_of_notMem_tsupport fun hm ↦ hx
      (φ.tsupport_subset (tsupport_fderiv_subset ℝ hm)), norm_zero]); rw [integral_add (intOn_ball
    (f := fun x ↦ ⟪∇ φf x, ∇ u x⟫_ℝ) (((cd_grad (cd1 φ.contDiff)).continuousOn.inner hgu)))
    (intOn_ball (f := fun x ↦ Δ u x * φf x) (hΔu.mul φ.continuous.continuousOn)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [φf, hg0 x hx], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [φf, φ.zero_on_compl hx]]; simp only [smul_eq_mul] at h1 h2; linarith [show (∫ x, Δ u x *
    φf x) = ∫ x, φf x * Δ u x from integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)]
/-- Weak Green identity on $W^{1,2}_0(B(0, 1))$ for $u \in C^2(U)$ on $\overline{B}(0,1)\subseteq
U$. -/
theorem integral_gradient_add_laplacian_mul_eq_zero_of_mem_w1p0Submodule {n : ℕ} {U : Set Euc(n)}
    (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U) {u : Euc(n) → ℝ} (hu : ContDiffOn ℝ 2 u U) {v :
    W12(n)} (hv : v ∈ W120(n)) : ∫ x in ball 0 1, (⟪W1p.gradient v x, ∇ u x⟫_ℝ + Δ u x * W1p.value v
    x) = 0 := by
  have hgu := (contOn_grad hU hu).mono hsub; have hΔu := (hu.continuousOn_laplacian hU).mono hsub;
  rw [← pairCLM_apply hΔu hgu v]; refine w1p0Submodule_subset_of_isClosed (isClosed_ker (pairCLM hΔu
    hgu)) (fun φ ↦ ?_) hv; change pairCLM hΔu hgu (W1p.ofTestFunctionₗ volume uBO(n) 2 φ) = 0; rw
    [pairCLM_apply, ← coe_unitBallOpens n]; refine (integral_congr_ae ?_).trans (coe_unitBallOpens n
    ▸ int_test_green hU hsub hu φ); filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume)
    (Omega := uBO(n)) 2 φ, W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := uBO(n)) (p := 2) φ]
    with x hgx hvx; rw [W1p.gradient_ofTestFunctionₗ, hgx, hvx]
/-- Continuous linear boundary-pairing functional on $W^{1,2}(B(0, 1))$ for $P$. -/
def spherePairingLinear (n ℓ : ℕ) (P : Pol(n)) : W12(n) →L[ℝ] ℝ := pairCLM (f := fun x ↦ ((n : ℝ) +
  (ℓ : ℝ)) * evE P x) (G := fun x ↦ evE P x • x) (continuous_const.mul (cd_evE
  P).continuous).continuousOn ((cd_evE P).continuous.smul continuous_id).continuousOn
theorem spherePairingLinear_apply (n ℓ : ℕ) (P : Pol(n)) (v : W12(n)) : spherePairingLinear n ℓ P v
  = ∫ x in ball 0 1, ((((n : ℝ) + (ℓ : ℝ)) * eval (fun i ↦ x i) P) * W1p.value v x + eval (fun i ↦ x
  i) P * ⟪W1p.gradient v x, x⟫_ℝ) := (pairCLM_apply _ _ v).trans (setIntegral_congr_fun
  measurableSet_ball fun _ _ ↦ by rw [real_inner_smul_right]; dsimp [evE]; ring)
private lemma int_green_toSphere {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 < R) {u : Euc(n) → ℝ} (hu :
    ContDiffOn ℝ 2 u (ball 0 R)) {φ : Euc(n) → ℝ} (hφ : ContDiff ℝ ∞ φ) : ∫ x in ball 0 1, (⟪∇ φ x,
    ∇ u x⟫_ℝ + Δ u x * φ x) = ∫ θ : Sph n, φ θ.1 * ⟪θ.1, ∇ u θ.1⟫_ℝ ∂μSph n := by
  have : Nontrivial Euc(n) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    simpa using congrArg (fun x : Euc(n) ↦ x ⟨0, by omega⟩) h⟩; have hs1 : cB(n, 1) ⊆ ball 0 R :=
    closedBall_subset_ball hR; have hgu := (contOn_grad isOpen_ball hu).mono hs1; have hΔu :=
    (hu.continuousOn_laplacian isOpen_ball).mono hs1; set K : Euc(n) → ℝ := fun x ↦ ⟪∇ φ x, ∇ u x⟫_ℝ
    + Δ u x * φ x; set B : Euc(n) → ℝ := fun x ↦ φ x * ⟪x, ∇ u x⟫_ℝ; have hKc : ContinuousOn K cB(n,
    1) := ((cd_grad (cd1 hφ)).continuousOn.inner hgu).add (hΔu.mul hφ.continuous.continuousOn); have
    hBc : ContinuousOn B cB(n, 1) := hφ.continuous.continuousOn.mul (continuousOn_id.inner hgu); set
    g : ℝ → ℝ := fun r ↦ r ^ (n - 1) • ∫ θ : Sph n, K (r • θ.1) ∂μSph n; set F : ℝ → ℝ := fun r ↦ r
    ^ (n - 2) * ∫ θ : Sph n, B (r • θ.1) ∂μSph n; have hgc : ContinuousOn g (Icc 0 1) :=
    (continuousOn_pow (n - 1)).smul hKc.integral_toSphere_smul; have hFc : ContinuousOn F (Icc 0 1)
    := (continuousOn_pow (n - 2)).mul hBc.integral_toSphere_smul; have hiI : ∀ {b : ℝ → ℝ},
    ContinuousOn b (Icc 0 1) → IntegrableOn b (Ioo 0 1) volume := fun hb ↦ (hb.integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self; have hwk : HasWeakLineDerivOn volume ⟨Ioo 0 1,
    isOpen_Ioo⟩ F g 1 := (by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, (hFc.mono
      Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo, (hgc.mono
      Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo, fun ψ ↦ ?_⟩; let ψf : ℝ → ℝ := ψ;
    let ρ : Euc(n) → ℝ := fun x ↦ ψf ‖x‖; have hψ1 : ContDiff ℝ 1 ψf := cd1 ψ.contDiff; let v :
      Euc(n) → ℝ := fun x ↦ ρ x * φ x; have hψn : ContDiff ℝ ∞ ρ := (show ρ = (fun t : ℝ ↦ ψf √t /
      √t ^ 0) ∘ fun x : Euc(n) ↦ ‖x‖ ^ 2 by ext x; simp [ρ, Real.sqrt_sq (norm_nonneg x)]) ▸
      (Real.contDiff_div_sqrt_pow ψ.contDiff (ψ.tsupport_subset.trans Ioo_subset_Ioi_self) 0).comp
      (contDiff_norm_sq ℝ); have hvts : tsupport v ⊆ UB(n) := fun x hx ↦ (by
      have hss : Function.support ρ ⊆ (fun y : Euc(n) ↦ ‖y‖) ⁻¹' tsupport ψf := fun _ hy ↦
        subset_closure hy; exact mem_ball_zero_iff.mpr (ψ.tsupport_subset (closure_minimal hss
        ((isClosed_tsupport _).preimage continuous_norm) (tsupport_mul_subset_left hx))).2); let φt
      : 𝓓(uBO(n), ℝ) := ⟨v, hψn.mul hφ, HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 1) fun x hx ↦ ball_subset_closedBall (coe_unitBallOpens n ▸ hvts
      (subset_tsupport v hx)), hvts⟩; have hgr := int_test_green isOpen_ball hs1 hu φt; rw
      [TestFunction.coe_mk, setIntegral_ball_zero_eq_integral_Ioo (intOn_ball (f := fun x ↦ ⟪∇ v x,
      ∇ u x⟫_ℝ + Δ u x * v x) ((((cd_grad (cd1 (hψn.mul hφ))).continuousOn.inner hgu).add (hΔu.mul
      (hψn.mul hφ).continuous.continuousOn)))), finrank_euclideanSpace_fin] at hgr; have hpol : ∫ r
      in Ioo (0 : ℝ) 1, (ψf r * g r + deriv ψf r * F r) = 0 := (by
      refine (setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).trans hgr; have hnr : ∀ θ : Sph
        n, ‖r • θ.1‖ = r := fun θ ↦ (by rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one,
                                          Real.norm_of_nonneg hr.1.le]); have his : ∀ {S : Euc(n) →
        ℝ}, ContinuousOn S cB(n, 1) → Integrable (fun θ : Sph n ↦ S (r • θ.1)) (μSph n) := fun hS ↦
        (hS.comp_continuous (by fun_prop) fun θ ↦ by
        rw [mem_closedBall_zero_iff]; change ‖r • θ.1‖ ≤ 1; rw [hnr θ]; exact hr.2.le
          ).integrable_of_hasCompactSupport (.of_compactSpace _); dsimp only [g, F, smul_eq_mul]; rw
        [← mul_assoc (ψf r), ← mul_assoc (deriv ψf r), ← integral_const_mul, ← integral_const_mul, ←
        integral_add ((his hKc).const_mul _) ((his hBc).const_mul _), ← integral_const_mul]; refine
        integral_congr_ae (ae_of_all _ fun θ ↦ ?_); have hdn : HasFDerivAt ρ (toDual ℝ Euc(n) (deriv
        ψf r • θ.1)) (r • θ.1) := (by
        rw [show ρ = (fun t : ℝ ↦ ψf √t) ∘ fun y ↦ ‖y‖ ^ 2 by
          ext y; simp [ρ, Real.sqrt_sq (norm_nonneg y)]]; refine ((((hψ1.differentiable one_ne_zero
          √(‖r • θ.1‖ ^ 2)).hasDerivAt.comp (‖r • θ.1‖ ^ 2) (Real.hasDerivAt_sqrt (by
          rw [hnr θ]; exact (pow_pos hr.1 2).ne')) ).comp_hasFDerivAt (r • θ.1)
          (hasStrictFDerivAt_norm_sq (r • θ.1)).hasFDerivAt )).congr_fderiv ?_; rw [hnr θ,
          Real.sqrt_sq hr.1.le]; ext w; simp only [smul_apply, innerSL_apply_apply,
          toDual_apply_apply, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]; field_simp
          [hr.1.ne']; ring); dsimp only; rw [grad_mul hdn.differentiableAt (diff1 hφ _), grad_eq
        hdn, inner_add_left, real_inner_smul_left, real_inner_smul_left]; dsimp only [v, ρ, K, B];
      rw [real_inner_smul_left, real_inner_smul_left, hnr θ, show n - 1 = n - 2 + 1 by
        omega, pow_succ]; ring); rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul, ←
      setIntegral_smul_eq_integral_smul]; simp only [Opens.coe_mk, lineDeriv_one, smul_eq_mul];
    change ∫ x in Ioo 0 1, deriv ψf x * F x = -∫ x in Ioo 0 1, ψf x * g x; rw [integral_add (f :=
      fun r ↦ ψf r * g r) (g := fun r ↦ deriv ψf r * F r) (hiI (hψ1.continuous.continuousOn.mul
      hgc)) (hiI ((hψ1.continuous_deriv le_rfl).continuousOn.mul hFc))] at hpol; linarith); have
    hftc := hwk.integral_eq_sub (hiI hgc) hFc EventuallyEq.rfl ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one,
    le_rfl⟩; rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc;
  rw [setIntegral_ball_zero_eq_integral_Ioo (intOn_ball hKc), finrank_euclideanSpace_fin, hftc];
  simp [F, B, Sph, μSph]
private lemma spherePair_toSphere {n ℓ : ℕ} (hn : 2 ≤ n) {P : Pol(n)} (hP : P.IsHomogeneous ℓ) {φ :
    Euc(n) → ℝ} (hφ : ContDiff ℝ ∞ φ) : spherePairingLinear n ℓ P toW12(φ, cd1 hφ) = ∫ θ : Sph n,
    evE P θ.1 * φ θ.1 ∂μSph n := by
  let uq : Euc(n) → ℝ := (1 / 2 : ℝ) • fun x ↦ ‖x‖ ^ 2; have hug : ∀ x : Euc(n), ∇ uq x = x := fun x
    ↦ grad_eq (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ)).congr_fderiv (by
    ext w; simp)); have hul : ∀ x : Euc(n), Δ uq x = (n : ℝ) := fun x ↦ (by
    rw [laplacian_smul (𝕜 := ℝ) (1 / 2 : ℝ) (contDiff_norm_sq ℝ).contDiffAt,
      TauCeti.laplacian_norm_sq, show Module.finrank ℝ Euc(n) = n from finrank_euclideanSpace_fin,
      smul_eq_mul]; ring); have hgr := int_green_toSphere hn one_lt_two (u := uq) (((contDiff_const
    (c := (1 / 2 : ℝ))).smul (contDiff_norm_sq ℝ)).contDiffOn) ((cd_evE P).mul hφ); rw
    [spherePairingLinear_apply, ← coe_unitBallOpens n]; refine (integral_congr_ae ?_).trans <|
    coe_unitBallOpens n ▸ hgr.trans (integral_congr_ae (ae_of_all _ fun θ ↦ ?_))
  · filter_upwards [val_ae φ (cd1 hφ), grad_ae φ (cd1 hφ)] with x hvx hgx; rw [hvx, hgx, grad_mul
      (diff1 (cd_evE P) x) (diff1 hφ x), hug x, hul x, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm x (∇ (evE P) x), inner_grad_homog hP x]; dsimp [evE];
    ring
  · dsimp only; rw [hug θ.1, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ, one_pow, mul_one]
/-- For $n \ge 2$ and $\ell$-homogeneous $P$, `spherePairingLinear` equals the $\partial B$ trace.
-/
theorem spherePairingLinear_eq_integral_frontierTraceEuclidL {n ℓ : ℕ} (hn : 2 ≤ n) {P : Pol(n)} (hP
    : P.IsHomogeneous ℓ) (v : W12(n)) : spherePairingLinear n ℓ P v = ∫ x, eval (fun i ↦ x i) P *
    frontierTraceEuclidL (by omega) bldB(hn) v x ∂bSurf(n) := by
  have : IsFiniteMeasure bSurf(n) := ⟨by
    have h := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain bldB(hn); rwa
      [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self, ←
      euclideanSurfaceMeasure_univ] at h⟩; have hσ : bSurf(n) = (μSph n).map ((↑) : Sph n → Euc(n))
    := (by rw [euclideanSurfaceMeasure_def, coe_unitBallOpens, frontier_ball (0 : Euc(n))
             one_ne_zero]; exact (congrArg (fun d ↦ (μHE[d] : Measure Euc(n)).restrict (Sph n))
             (congrArg (· - 1) (show Module.finrank ℝ Euc(n) = n from
             finrank_euclideanSpace_fin).symm) ).trans (euclideanHausdorffMeasure_restrict_sphere (E
             := Euc(n)))); obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (0 : Euc(n))
    1).exists_bound_of_continuousOn (cd_evE P).continuous.continuousOn; have hmP : MemLp (evE P) 2
    bSurf(n) := MemLp.of_bound (cd_evE P).continuous.aestronglyMeasurable B₀ <|
    ((euclideanSurfaceMeasure_def UB(n)).symm ▸ ae_restrict_mem
    isClosed_frontier.measurableSet).mono fun x hxf ↦ hB₀ x (by
    rwa [coe_unitBallOpens, frontier_ball (0 : Euc(n)) one_ne_zero] at hxf); let L₂ : W12(n) →L[ℝ] ℝ
    := (innerSL ℝ (hmP.toLp (evE P))).comp (fTr hn); have hL₂ : ∀ w, L₂ w = ∫ x, evE P x * fTr hn w
    x ∂bSurf(n) := fun w ↦ (by change inner ℝ (hmP.toLp (evE P)) _ = _; rw [L2.inner_def]; exact
                                 integral_congr_ae (hmP.coeFn_toLp.mono fun x hx ↦ by
                                 simp [hx, mul_comm])); rw [show frontierTraceEuclidL (by omega)
    bldB(hn) = fTr hn from rfl, ← hL₂ v]; refine clm_eq_of_cc hn (fun φ hφ ↦ ?_) v; rw
    [spherePair_toSphere hn hP hφ, hL₂, integral_congr_ae
    ((frontierTraceEuclidL_ae_eq_of_continuousOn (by omega) bldB(hn) hφ.continuous.continuousOn
    (val_ae φ (cd1 hφ))).mono fun x hx ↦ congrArg (evE P x * ·) hx), hσ]; exact (integral_map
    measurable_subtype_coe.aemeasurable ((cd_evE P).continuous.mul
    hφ.continuous).aestronglyMeasurable).symm
/-- On $W^{1,2}_0(B(0, 1))$ ($n \ge 2$), `spherePairingLinear` vanishes for $\ell$-homogeneous $P$.
-/
theorem spherePairingLinear_eq_zero_of_mem_w1p0Submodule {n ℓ : ℕ} (hn : 2 ≤ n) {P : Pol(n)} (hP :
  P.IsHomogeneous ℓ) {v : W12(n)} (hv : v ∈ W120(n)) : spherePairingLinear n ℓ P v = 0 :=
  (spherePairingLinear_eq_integral_frontierTraceEuclidL hn hP v).trans <|
  ((mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (by omega) bldB(hn) v).mp hv) ▸
  integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 bSurf(n)).mono fun _ hx ↦ by
  dsimp only; rw [hx, Pi.zero_apply, mul_zero])
/-- Weak Schrödinger normal-flux identity against $v \in W^{1,2}(B(0, 1))$ for $P \in H_\ell$. -/
theorem integral_schrodinger_radialHarmonicSol_eq_spherePairingLinear {n : ℕ} {lam : ℝ} {ℓ N : ℕ}
    (hn : 2 ≤ n) (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : Pol(n)} (hP : P ∈ Har(n, ℓ)) (v :
    W12(n)) : ∫ x in ball 0 1, (⟪W1p.gradient v x, ∇ (radialHarmonicSol lam ℓ N P) x⟫_ℝ +
    radialPotentialFun lam N x * radialHarmonicSol lam ℓ N P x * W1p.value v x) = radialDNEigenvalue
    n lam ℓ N * spherePairingLinear n ℓ P v := by
  obtain ⟨hPh, _⟩ := mem_harmonicSubmodule_iff.mp hP; have hR := one_lt_radialAnalyticRadius hN
    hlam; set u := radialHarmonicSol lam ℓ N P; have hu2 : ContDiffOn ℝ 2 u (ball 0 rR(lam, N)) :=
    (contDiffOn_radialHarmonicSol hN hlam P).of_le (by simp); have hgu := (contOn_grad isOpen_ball
    hu2).mono (closedBall_subset_ball hR); have hQu : ContinuousOn (fun x ↦ radialPotentialFun lam N
    x * u x) cB(n, 1) := (((contDiffOn_radialPotentialFun hN hlam).continuousOn.mul
    (contDiffOn_radialHarmonicSol hN hlam P).continuousOn)).mono (closedBall_subset_ball hR); let L₂
    : W12(n) →L[ℝ] ℝ := radialDNEigenvalue n lam ℓ N • spherePairingLinear n ℓ P; rw [←
    pairCLM_apply hQu hgu v]; change pairCLM hQu hgu v = L₂ v; refine clm_eq_of_cc hn (fun φ hφ ↦
    ?_) v; dsimp only [L₂]; rw [pairCLM_apply, smul_apply, smul_eq_mul, spherePair_toSphere hn hPh
    hφ, ← coe_unitBallOpens n]; refine (integral_congr_ae ?_).trans <| (coe_unitBallOpens n ▸
    int_green_toSphere hn hR hu2 hφ).trans ?_
  · filter_upwards [grad_ae φ (cd1 hφ), val_ae φ (cd1 hφ), ae_restrict_mem
      uBO(n).isOpen.measurableSet] with x hgx hvx hx; have hpde := schrodinger_pde_radialHarmonicSol
      hn hN hlam hP (ball_subset_ball hR.le (coe_unitBallOpens n ▸ hx)); rw [hgx, hvx, show
      radialPotentialFun lam N x * u x = Δ u x by linarith]
  · rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); dsimp only [u]; rw
      [inner_gradient_radialHarmonicSol_of_norm_eq_one hn hN hlam hP (norm_eq_of_mem_sphere θ)];
    dsimp [evE]; ring
end Papers.arxiv_2605_20004
end
