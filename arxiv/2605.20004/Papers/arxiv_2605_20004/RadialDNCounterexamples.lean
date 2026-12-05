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

public import Papers.arxiv_2605_20004.RadialSphericalHarmonics
public import Papers.arxiv_2605_20004.SmoothCoefficientDN
public import Papers.arxiv_2605_20004.CoefficientClasses

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Radial Schrödinger Potentials, Affine DN Spectrum, and Counterexamples

Explicit radial Schrödinger potentials $Q_N \in \mathcal{Q}_+^\infty(B(0, 1))$, spherical-harmonic
DN diagonalization $\Lambda_{Q_N} Y_\ell = \mu_{\ell,N}^{(n)} Y_\ell$, affine dependence of
$\Lambda_{Q_N}$ on $N^2$, barycentric DN identities, and 3D two-valued random counterexamples to
mean-potential recovery from $\mathbb{E}[\Lambda_Q]$ in Lean with standard axioms for Cătălin I.
Cârstea, *"A note on several inverse problems with generally random coefficients"*
(`arXiv:2605.20004`).

## Main declarations

* `radialPotential`, `radialPotential_apply`, `radialPotential_eval_of_mem_closedBall`,
  `radialPotential_one_zero`, `radialPotential_zero_of_two_le`: smooth nonnegative radial potentials
  $Q_N \in \mathcal{Q}_+^\infty(B(0, 1))$.
* `radialHarmonicSolW1p`, `boundaryTraceL_radialHarmonicSolW1p`,
  `harmonicLift_radialPotential_mvPoly`, `dnMap_radialPotential_harmonicPoly`: $W^{1,2}$ radial
  lifts and DN eigenvalue action on spherical harmonics.
* `radialDNSlopeB`, `radialDNBaseA`, `dnMap_radialPotential_eq_sub_sq_smul`,
  `radialPotential_dnMap_affine_two`, `barycentric_radialPotential_dnMap`: affine $N^2$
  decomposition and barycentric DN identities.
* `radialSchrodPot1`, `radialSchrodPotMid`, `radialSchrodPot2`, `radialSchrodPot_pairwise_ne`,
  `radialSchrodPot_half_dnMap`: explicit 3D radial counterexample ($N = 1, 5, 7$, $\lambda = 16$).
* `fairBoolMeasure`, `twoValuedRadialPotential`,
  `exists_twoValued_random_potential_mean_dn_eq_deterministic`: two-valued random potential whose
  expected DN map equals a deterministic DN map of a potential distinct from $\mathbb{E} Q$.

## Source correspondence

* `\label{lem:radial-affine-family}`: `radialPotential`, `radialHarmonicSolW1p`,
  `harmonicLift_radialPotential_mvPoly`, `dnMap_radialPotential_harmonicPoly`.
* `\label{cor:barycentric-DN-identities}`: `dnMap_radialPotential_eq_sub_sq_smul`,
  `radialPotential_dnMap_affine_two`, `barycentric_radialPotential_dnMap`.
* `\label{prop:radial-schrodinger-counterexample}`, `\label{eq:schrodinger-half-counterexample}`:
  `radialSchrodPot1`, `radialSchrodPotMid`, `radialSchrodPot2`, `radialSchrodPot1_apply`,
  `radialSchrodPotMid_apply`, `radialSchrodPot2_apply`, `radialSchrodPot_pairwise_ne`,
  `radialSchrodPot_half_dnMap`.
* `\label{cor:random-potential-mean-DN-deterministic}`: `fairBoolMeasure`,
  `twoValuedRadialPotential`, `exists_twoValued_random_potential_mean_dn_eq_deterministic`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev clBall (n : ℕ) := closure (unitBallOpens n : Set (Euc n))

private lemma closure_unitBallOpens_subset_closedBall {n : ℕ} : clBall n ⊆ closedBall 0 1 := by
  dsimp only [clBall]
  rw [coe_unitBallOpens]
  exact isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall

private lemma mem_closure_unitBallOpens_of_mem_closedBall {n : ℕ} {x : Euc n}
    (hx : x ∈ closedBall 0 1) : x ∈ clBall n := by
  dsimp only [clBall]
  rw [coe_unitBallOpens]
  by_cases hn : n = 0
  · subst hn
    have hx0 : x = 0 := Subsingleton.elim x 0
    exact hx0 ▸ subset_closure (mem_ball_self zero_lt_one)
  · have : Nontrivial (Euc n) := ⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1,
      fun h ↦ by simpa using congrArg (fun y : Euc n ↦ y ⟨0, Nat.pos_of_ne_zero hn⟩) h⟩
    rwa [closure_ball (0 : Euc n) one_ne_zero]

private lemma memLp_unitBall {n : ℕ} {E : Type} [NormedAddCommGroup E] {f : Euc n → E}
    (hf : ContinuousOn f (closedBall 0 1)) :
    MemLp f 2 (volume.restrict (unitBallOpens n : Set (Euc n))) :=
  hf.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
    (unitBallOpens n).isOpen.measurableSet (coe_unitBallOpens n ▸ ball_subset_closedBall) 2

/-! ### 1. Radial Potential Family -/

/-- Smooth nonnegative radial potential $Q_N \in \mathcal{Q}_+^\infty(B(0, 1))$ for $N \ge 1$ and
$\lambda > 2N$. -/
def radialPotential {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) :
    SmoothNonnegPotential (unitBallOpens n) :=
  SmoothNonnegPotential.ofContDiffOn isOpen_ball
    (closure_unitBallOpens_subset_closedBall.trans
      (closedBall_subset_ball (one_lt_radialAnalyticRadius hN hlam)))
    (radialPotentialFun lam N) (contDiffOn_radialPotentialFun hN hlam)
    fun _ hx ↦ radialPotentialFun_nonneg_of_mem_closedBall hN hlam
      (closure_unitBallOpens_subset_closedBall hx)

@[simp, grind =]
theorem radialPotential_apply {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam)
    (x : closure (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n)))) :
    radialPotential (n := n) hN hlam x = radialPotentialFun lam N x.1 :=
  SmoothNonnegPotential.ofContDiffOn_apply _ _ _ _ _ x

/-- Pointwise ambient evaluation of `radialPotential` on $\overline{B}(0, 1)$. -/
theorem radialPotential_eval_of_mem_closedBall {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 1) :
    (radialPotential (n := n) hN hlam).eval x = radialPotentialFun lam N x := by
  have hxc := mem_closure_unitBallOpens_of_mem_closedBall hx
  rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, SmoothOnClosure.eval_of_mem_closure _ hxc,
    SmoothNonnegPotential.toSmooth_apply, radialPotential_apply]

/-- At the origin, $Q_1(0) = 8 (\lambda - 2) / (\lambda + 2)$. -/
theorem radialPotential_one_zero {n : ℕ} {lam : ℝ} (hlam : 2 < lam) :
    (radialPotential (n := n) le_rfl (by simpa using hlam : 2 * ((1 : ℕ) : ℝ) < lam)).eval 0 =
      8 * ((lam - 2) / (lam + 2)) := by
  rw [radialPotential_eval_of_mem_closedBall le_rfl _ (mem_closedBall_self zero_le_one),
    radialPotentialFun_one_zero]

/-- For $N \ge 2$, $Q_N(0) = 0$. -/
theorem radialPotential_zero_of_two_le {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) :
    (radialPotential (n := n) (by omega : 1 ≤ N) hlam).eval 0 = 0 := by
  rw [radialPotential_eval_of_mem_closedBall (by omega) hlam (mem_closedBall_self zero_le_one),
    radialPotentialFun_zero_of_two_le lam hN]

/-- Every `radialPotential` extends to a nonnegative real-analytic function on an open
ball $B(0, R)$ containing $\overline{B}(0, 1)$. -/
theorem exists_ball_analyticOnNhd_radialPotential {n : ℕ} {lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) :
    ∃ R : ℝ, 1 < R ∧ AnalyticOnNhd ℝ (radialPotentialFun (n := n) lam N) (ball 0 R) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, 0 ≤ radialPotentialFun lam N x) ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (radialPotential (n := n) hN hlam).eval x = radialPotentialFun lam N x := by
  obtain ⟨R, hR, _, hAn, _, hnn⟩ := exists_ball_analyticOnNhd_radialPotentialFun (n := n) hN hlam
  exact ⟨R, hR, hAn, hnn, fun _ hx ↦ radialPotential_eval_of_mem_closedBall hN hlam hx⟩

/-- The explicit radial Schrödinger solution $u_{\ell,N}(x)$ viewed as an element of
$W^{1,2}(B(0, 1))$. -/
def radialHarmonicSolW1p {n : ℕ} (lam : ℝ) (ℓ N : ℕ) (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam)
    (P : MvPolynomial (Fin n) ℝ) : W1p volume (unitBallOpens n) 2 :=
  let u := radialHarmonicSol lam ℓ N P
  let hR := one_lt_radialAnalyticRadius hN hlam
  let hu := contDiffOn_radialHarmonicSol (n := n) hN hlam P
  let hu1 : ContDiffOn ℝ 1 u (ball 0 (radialAnalyticRadius lam N)) := hu.of_le (by simp)
  let hgrad : ContinuousOn (∇ u) (closedBall 0 1) :=
    ((toDual ℝ (Euc n)).symm.continuous.comp_continuousOn
      (hu1.fderiv_of_isOpen isOpen_ball (m := 0) le_rfl).continuousOn).mono
      (closedBall_subset_ball hR)
  let hv := memLp_unitBall (hu.continuousOn.mono (closedBall_subset_ball hR))
  let hg := memLp_unitBall hgrad
  let huB : ContDiffOn ℝ 1 u (unitBallOpens n : Set (Euc n)) :=
    hu1.mono (coe_unitBallOpens n ▸ ball_subset_ball hR.le)
  W1p.mk (hv.toLp u) (hg.toLp (∇ u)) <|
    ((hasWeakFDerivOn_gradient_of_contDiffOn huB).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)

/-- Almost-everywhere value representation of `radialHarmonicSolW1p` on $B(0, 1)$. -/
theorem value_radialHarmonicSolW1p_ae {n : ℕ} (lam : ℝ) (ℓ N : ℕ) (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) :
    W1p.value (radialHarmonicSolW1p lam ℓ N hN hlam P)
      =ᵐ[volume.restrict (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n)))]
      radialHarmonicSol lam ℓ N P := by
  rw [radialHarmonicSolW1p, W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- Almost-everywhere gradient representation of `radialHarmonicSolW1p` on $B(0, 1)$. -/
theorem gradient_radialHarmonicSolW1p_ae {n : ℕ} (lam : ℝ) (ℓ N : ℕ) (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) :
    W1p.gradient (radialHarmonicSolW1p lam ℓ N hN hlam P)
      =ᵐ[volume.restrict (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n)))]
      ∇ (radialHarmonicSol lam ℓ N P) := by
  rw [radialHarmonicSolW1p, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

private lemma analytic_mvPolyEval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    AnalyticOnNhd ℝ (fun x : Euc n ↦ MvPolynomial.eval (fun i ↦ x i) P) univ :=
  AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap P

/-- `radialHarmonicSolW1p` has the same $H^{1/2}(\partial B(0, 1))$ boundary trace as `P`. -/
theorem boundaryTraceL_radialHarmonicSolW1p {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} {ℓ N : ℕ} (hN : 1 ≤ N)
    (hlam : 2 * (N : ℝ) < lam) (P : MvPolynomial (Fin n) ℝ) :
    boundaryTraceL (unitBallOpens n) (radialHarmonicSolW1p lam ℓ N hN hlam P) =
      boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P) := by
  have hn0 : 0 < n := by omega
  have hLip := isBoundedLipschitzDomain_unitBallOpens hn
  rw [boundaryTraceL_eq_iff, mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hn0 hLip,
    map_sub, sub_eq_zero]
  apply Lp.ext
  have hR := one_lt_radialAnalyticRadius hN hlam
  have hcu : ContinuousOn (radialHarmonicSol lam ℓ N P) (clBall n) :=
    (contDiffOn_radialHarmonicSol hN hlam P).continuousOn.mono
      (closure_unitBallOpens_subset_closedBall.trans (closedBall_subset_ball hR))
  have hcp : ContinuousOn (fun x : Euc n ↦ MvPolynomial.eval (fun i ↦ x i) P) (clBall n) :=
    (analytic_mvPolyEval P).continuous.continuousOn
  have htr1 := frontierTraceEuclidL_ae_eq_of_continuousOn hn0 hLip hcu
    (value_radialHarmonicSolW1p_ae lam ℓ N hN hlam P)
  have htr2 := frontierTraceEuclidL_ae_eq_of_continuousOn hn0 hLip hcp
    (value_mvPolyToUnitBallW1pₗ_ae n P)
  filter_upwards [htr1, htr2, (euclideanSurfaceMeasure_def (unitBallOpens n : Set (Euc n))).symm ▸
    ae_restrict_mem isClosed_frontier.measurableSet] with x hx1 hx2 hxf
  rw [coe_unitBallOpens, frontier_ball (0 : Euc n) one_ne_zero, mem_sphere_zero_iff_norm] at hxf
  rw [hx1, hx2, radialHarmonicSol_eq_eval_of_norm_eq_one hn hN hlam P hxf]

private lemma schrodingerEnergyFormL_radialHarmonicSolW1p {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    {ℓ N : ℕ} (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ) (v : W1p volume (unitBallOpens n) 2) :
    schrodingerEnergyFormL ((radialPotential hN hlam).memLp_top_eval_of_isBounded
      (isBounded_unitBallOpens n) volume) (radialHarmonicSolW1p lam ℓ N hN hlam P) v =
      radialDNEigenvalue n lam ℓ N * spherePairingLinear n ℓ P v := by
  have hcongr :
      ∫ x in (unitBallOpens n : Set (Euc n)),
          (W1p.gradient v x ⬝ᵥ W1p.gradient (radialHarmonicSolW1p lam ℓ N hN hlam P) x +
            (radialPotential hN hlam).eval x *
              W1p.value (radialHarmonicSolW1p lam ℓ N hN hlam P) x * W1p.value v x) =
        ∫ x in (unitBallOpens n : Set (Euc n)),
          (⟪W1p.gradient v x, ∇ (radialHarmonicSol lam ℓ N P) x⟫_ℝ +
            radialPotentialFun lam N x * radialHarmonicSol lam ℓ N P x * W1p.value v x) := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_radialHarmonicSolW1p_ae lam ℓ N hN hlam P,
      value_radialHarmonicSolW1p_ae lam ℓ N hN hlam P,
      ae_restrict_mem (unitBallOpens n).isOpen.measurableSet] with x hgx hvx hx
    rw [coe_unitBallOpens] at hx
    have hq : (radialPotential (n := n) hN hlam).eval x = radialPotentialFun lam N x :=
      radialPotential_eval_of_mem_closedBall hN hlam (ball_subset_closedBall hx)
    have hdot : W1p.gradient v x ⬝ᵥ W1p.gradient (radialHarmonicSolW1p lam ℓ N hN hlam P) x =
        ⟪W1p.gradient v x, ∇ (radialHarmonicSol lam ℓ N P) x⟫_ℝ := by
      rw [hgx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hdot, hvx, hq]
  have hrhs := integral_schrodinger_radialHarmonicSol_eq_spherePairingLinear hn hN hlam hP v
  rw [← coe_unitBallOpens n] at hrhs
  exact (schrodingerEnergyFormL_apply _ _ _).trans (hcongr.trans hrhs)

/-- For $P \in \mathcal{H}_\ell(\mathbb{R}^n)$, the $Q_N$-harmonic lift of $P|_{\partial B}$ is
`radialHarmonicSolW1p`. -/
theorem harmonicLift_radialPotential_mvPoly {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ} {ℓ N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ) :
    (radialPotential hN hlam).harmonicLift (isBounded_unitBallOpens n)
        (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P)) =
      radialHarmonicSolW1p lam ℓ N hN hlam P := by
  let q := radialPotential (n := n) hN hlam
  let f := boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P)
  have h1 : q.harmonicLift (isBounded_unitBallOpens n) f =
      schrodingerHarmonicLift (isBounded_unitBallOpens n)
        (q.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
        (Eventually.of_forall q.eval_nonneg) f :=
    eq_schrodingerHarmonicLift_of_weak_eq_zero (isBounded_unitBallOpens n)
      (q.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
      (Eventually.of_forall q.eval_nonneg)
      (q.boundaryTraceL_harmonicLift (isBounded_unitBallOpens n) f)
      (q.harmonicLift_weak_eq_zero (isBounded_unitBallOpens n) f)
  have h2 : radialHarmonicSolW1p lam ℓ N hN hlam P =
      schrodingerHarmonicLift (isBounded_unitBallOpens n)
        (q.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
        (Eventually.of_forall q.eval_nonneg) f := by
    refine eq_schrodingerHarmonicLift_of_weak_eq_zero (isBounded_unitBallOpens n) _ _
      (boundaryTraceL_radialHarmonicSolW1p hn hN hlam P) fun v ↦ ?_
    rw [schrodingerEnergyFormL_radialHarmonicSolW1p hn hN hlam hP
        (v : W1p volume (unitBallOpens n) 2),
      spherePairingLinear_eq_zero_of_mem_w1p0Submodule hn
        (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1 v.2, mul_zero]
  exact h1.trans h2.symm

/-- Diagonalization of $\Lambda_{Q_N}$ on spherical harmonics:
$\langle \Lambda_{Q_N} P|_{\partial B}, v|_{\partial B} \rangle = \mu_{\ell,N}^{(n)}
\int_{\partial B} P v\,d\sigma$. -/
theorem dnMap_radialPotential_harmonicPoly {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ} {ℓ N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ) (v : W1p volume (unitBallOpens n) 2) :
    (radialPotential hN hlam).dnMap (isBounded_unitBallOpens n)
        (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v) =
      radialDNEigenvalue n lam ℓ N * spherePairingLinear n ℓ P v := by
  let q := radialPotential (n := n) hN hlam
  let ug := q.harmonicLift (isBounded_unitBallOpens n) (boundaryTraceL (unitBallOpens n) v)
  have hmem : ug - v ∈ w1p0Submodule volume (unitBallOpens n) 2 := by
    rw [← boundaryTraceL_eq_iff, SmoothNonnegPotential.boundaryTraceL_harmonicLift]
  have hweak := schrodingerEnergyFormL_radialHarmonicSolW1p hn hN hlam hP (ug - v)
  rw [spherePairingLinear_eq_zero_of_mem_w1p0Submodule hn
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1 hmem, mul_zero, map_sub,
      sub_eq_zero] at hweak
  rw [SmoothNonnegPotential.dnMap_apply_eq_energy,
    harmonicLift_radialPotential_mvPoly hn hN hlam hP]
  change schrodingerEnergyFormL (q.memLp_top_eval_of_isBounded (isBounded_unitBallOpens n) volume)
      (radialHarmonicSolW1p lam ℓ N hN hlam P) ug = _
  rw [hweak, schrodingerEnergyFormL_radialHarmonicSolW1p hn hN hlam hP v]

/-! ### 2. Affine Dependence in $N^2$ and Barycentric Identities -/

private lemma dn_eq_of_eq_on_harmonicPoly {n : ℕ} (hn : 2 ≤ n)
    {T₁ T₂ : BoundaryTraceSpace (unitBallOpens n) →L[ℝ]
      StrongDual ℝ (BoundaryTraceSpace (unitBallOpens n))}
    (h : ∀ (ℓ : ℕ) {P : MvPolynomial (Fin n) ℝ},
      P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ →
      ∀ v : W1p volume (unitBallOpens n) 2,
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
  let L₁ : W1p volume (unitBallOpens n) 2 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ gTr).comp T₁).comp (boundaryTraceL (unitBallOpens n))
  let L₂ : W1p volume (unitBallOpens n) 2 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ gTr).comp T₂).comp (boundaryTraceL (unitBallOpens n))
  let K : Submodule ℝ (W1p volume (unitBallOpens n) 2) :=
    LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
  have hK_harm : sphericalHarmonicW1pSubmodule n ≤ K := by
    rw [sphericalHarmonicW1pSubmodule_def]
    refine iSup_le fun ℓ ↦ Submodule.map_le_iff_le_comap.mpr fun P hP ↦ ?_
    exact h ℓ hP v
  have hK_w1p0 : (w1p0Submodule volume (unitBallOpens n) 2).toSubmodule ≤ K := fun w hw ↦ by
    have hzw : boundaryTraceL (unitBallOpens n) w = 0 := (boundaryTraceL_eq_zero_iff w).mpr hw
    change L₁ w = L₂ w
    dsimp only [L₁, L₂]
    simp only [ContinuousLinearMap.comp_apply, hzw, map_zero]
  have hsub : ((sphericalHarmonicW1pSubmodule n ⊔
      (w1p0Submodule volume (unitBallOpens n) 2).toSubmodule :
        Submodule ℝ (W1p volume (unitBallOpens n) 2)) :
      Set (W1p volume (unitBallOpens n) 2)) ⊆ {x | L₁ x = L₂ x} :=
    sup_le hK_harm hK_w1p0
  exact (isClosed_eq L₁.continuous L₂.continuous).closure_subset_iff.mpr hsub
    ((dense_sphericalHarmonicW1pSubmodule_sup_w1p0 hn).closure_eq.symm ▸ mem_univ u)

/-- Slope operator $B_\lambda = \frac{1}{3}(\Lambda_{Q_1} - \Lambda_{Q_2})$ for $\lambda > 4$
(and $0$ otherwise) capturing the coefficient of $-N^2$ in $\Lambda_{Q_N} = A_\lambda -
N^2 B_\lambda$. -/
def radialDNSlopeB (n : ℕ) [NeZero n] (lam : ℝ) :
    BoundaryTraceSpace (unitBallOpens n) →L[ℝ]
      StrongDual ℝ (BoundaryTraceSpace (unitBallOpens n)) :=
  if h : 4 < lam then
    (1 / 3 : ℝ) •
      ((radialPotential (n := n) (lam := lam) (N := 1) le_rfl
            (by simp only [Nat.cast_one, mul_one]; linarith :
              2 * ((1 : ℕ) : ℝ) < lam)).dnMap (isBounded_unitBallOpens n) -
        (radialPotential (n := n) (lam := lam) (N := 2) (by omega)
            (by norm_num; linarith : 2 * ((2 : ℕ) : ℝ) < lam)).dnMap
          (isBounded_unitBallOpens n))
  else 0

/-- Base operator $A_\lambda = \Lambda_{Q_1} + B_\lambda$ for $\lambda > 2$ (and $0$ otherwise)
in the affine $N^2$-decomposition $\Lambda_{Q_N} = A_\lambda - N^2 B_\lambda$. -/
def radialDNBaseA (n : ℕ) [NeZero n] (lam : ℝ) :
    BoundaryTraceSpace (unitBallOpens n) →L[ℝ]
      StrongDual ℝ (BoundaryTraceSpace (unitBallOpens n)) :=
  if h : 2 < lam then
    (radialPotential (n := n) (lam := lam) (N := 1) le_rfl
          (by simp only [Nat.cast_one, mul_one]; linarith :
            2 * ((1 : ℕ) : ℝ) < lam)).dnMap (isBounded_unitBallOpens n) +
      radialDNSlopeB n lam
  else 0

private lemma radialDNSlopeB_eq_zero_of_not_four_lt {n : ℕ} [NeZero n] {lam : ℝ}
    (h4 : ¬ 4 < lam) : radialDNSlopeB n lam = 0 := by
  change (if h : 4 < lam then _ else 0) = 0
  split_ifs
  rfl

private lemma radialDNSlopeB_harmonicPoly {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ}
    (h4 : 4 < lam) {ℓ : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ)
    (v : W1p volume (unitBallOpens n) 2) :
    radialDNSlopeB n lam (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v) =
      (1 / 3 : ℝ) * (radialDNEigenvalue n lam ℓ 1 - radialDNEigenvalue n lam ℓ 2) *
        spherePairingLinear n ℓ P v := by
  have hB : radialDNSlopeB n lam = (1 / 3 : ℝ) •
      ((radialPotential (n := n) (lam := lam) (N := 1) le_rfl
          (by simp only [Nat.cast_one, mul_one]; linarith : 2 * ((1 : ℕ) : ℝ) < lam)).dnMap
          (isBounded_unitBallOpens n) -
        (radialPotential (n := n) (lam := lam) (N := 2) (by omega)
          (by norm_num; linarith : 2 * ((2 : ℕ) : ℝ) < lam)).dnMap
          (isBounded_unitBallOpens n)) := by
    change (if h : 4 < lam then _ else 0) = _
    split_ifs
    rfl
  have hfg := congrArg (fun T : BoundaryTraceSpace (unitBallOpens n) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens n)) ↦
      T (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v)) hB
  simp only [smul_apply, sub_apply, smul_eq_mul] at hfg
  have h1 := dnMap_radialPotential_harmonicPoly hn (N := 1) (lam := lam) le_rfl
    (by simp only [Nat.cast_one, mul_one]; linarith : 2 * ((1 : ℕ) : ℝ) < lam) hP v
  have h2 := dnMap_radialPotential_harmonicPoly hn (N := 2) (lam := lam) (by omega)
    (by norm_num; linarith : 2 * ((2 : ℕ) : ℝ) < lam) hP v
  exact hfg.trans ((congrArg₂ (fun a b : ℝ ↦ (1 / 3 : ℝ) * (a - b)) h1 h2).trans (by ring))

private lemma radialDNBaseA_harmonicPoly {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ}
    (h2 : 2 < lam) {ℓ : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ)
    (v : W1p volume (unitBallOpens n) 2) :
    radialDNBaseA n lam (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v) =
      radialDNEigenvalue n lam ℓ 1 * spherePairingLinear n ℓ P v +
        radialDNSlopeB n lam (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
          (boundaryTraceL (unitBallOpens n) v) := by
  have hA : radialDNBaseA n lam =
      (radialPotential (n := n) (lam := lam) (N := 1) le_rfl
          (by simp only [Nat.cast_one, mul_one]; linarith : 2 * ((1 : ℕ) : ℝ) < lam)).dnMap
          (isBounded_unitBallOpens n) +
        radialDNSlopeB n lam := by
    change (if h : 2 < lam then _ else 0) = _
    split_ifs
    rfl
  have hfg := congrArg (fun T : BoundaryTraceSpace (unitBallOpens n) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens n)) ↦
      T (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v)) hA
  simp only [add_apply] at hfg
  have h1 := dnMap_radialPotential_harmonicPoly hn (N := 1) (lam := lam) le_rfl
    (by simp only [Nat.cast_one, mul_one]; linarith : 2 * ((1 : ℕ) : ℝ) < lam) hP v
  exact hfg.trans (congrArg (fun a : ℝ ↦ a + radialDNSlopeB n lam
    (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
    (boundaryTraceL (unitBallOpens n) v)) h1)

/-- Affine $N^2$-decomposition $\Lambda_{Q_N} = A_\lambda - N^2 B_\lambda$ on $B(0, 1)$ for all
$n \ge 2$, $N \ge 1$, and $\lambda > 2N$. -/
theorem dnMap_radialPotential_eq_sub_sq_smul {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 2 * (N : ℝ) < lam) :
    (radialPotential (n := n) hN hlam).dnMap (isBounded_unitBallOpens n) =
      radialDNBaseA n lam - (N : ℝ) ^ 2 • radialDNSlopeB n lam := by
  have h2 : 2 < lam := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    linarith
  refine dn_eq_of_eq_on_harmonicPoly hn fun ℓ P hP v ↦ ?_
  have hN_eq := dnMap_radialPotential_harmonicPoly hn hN hlam hP v
  have hA := radialDNBaseA_harmonicPoly hn h2 hP v
  simp only [sub_apply, smul_apply, smul_eq_mul]
  by_cases h4 : 4 < lam
  · have hB := radialDNSlopeB_harmonicPoly hn h4 hP v
    refine hN_eq.trans ?_
    symm
    refine (congrArg₂ (fun a b : ℝ ↦ a - (N : ℝ) ^ 2 * b)
      (hA.trans (congrArg (radialDNEigenvalue n lam ℓ 1 * spherePairingLinear n ℓ P v + ·) hB))
      hB).trans ?_
    simp only [radialDNEigenvalue_def]
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have hden : lam + 2 * (ℓ : ℝ) + (n : ℝ) - 2 ≠ 0 := by linarith
    push_cast
    field_simp [hden]
    ring
  · have hN1 : N = 1 := by
      by_contra hne
      have h2N : (2 : ℕ) ≤ N := by omega
      have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr h2N
      linarith
    subst hN1
    have hB0 : radialDNSlopeB n lam
        (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
        (boundaryTraceL (unitBallOpens n) v) = 0 := by
      rw [radialDNSlopeB_eq_zero_of_not_four_lt h4, zero_apply, zero_apply]
    refine hN_eq.trans ?_
    symm
    refine (congrArg₂ (fun a b : ℝ ↦ a - ((1 : ℕ) : ℝ) ^ 2 * b)
      (hA.trans (by rw [hB0, add_zero])) hB0).trans ?_
    ring

private lemma radialDNEigenvalue_barycentric {n : ℕ} {ι : Type*} (s : Finset ι)
    {lam : ℝ} (ℓ : ℕ) {N₀ : ℕ} {N : ι → ℕ} {p : ι → ℝ} (hp_sum : ∑ j ∈ s, p j = 1)
    (hsq : (N₀ : ℝ) ^ 2 = ∑ j ∈ s, p j * (N j : ℝ) ^ 2) :
    radialDNEigenvalue n lam ℓ N₀ = ∑ j ∈ s, p j * radialDNEigenvalue n lam ℓ (N j) := by
  set D : ℝ := 2 * (lam + 2 * (ℓ : ℝ) + (n : ℝ) - 2)
  have hform : ∀ k : ℕ, radialDNEigenvalue n lam ℓ k =
      ((ℓ : ℝ) + lam ^ 2 / D) - (4 / D) * (k : ℝ) ^ 2 := fun k ↦ by
    rw [radialDNEigenvalue_def]; dsimp only [D]; ring
  calc radialDNEigenvalue n lam ℓ N₀
      = ((ℓ : ℝ) + lam ^ 2 / D) - (4 / D) * (N₀ : ℝ) ^ 2 := hform N₀
    _ = (∑ j ∈ s, p j) * ((ℓ : ℝ) + lam ^ 2 / D) - (4 / D) * ∑ j ∈ s, p j * (N j : ℝ) ^ 2 := by
        rw [hp_sum, one_mul, hsq]
    _ = (∑ j ∈ s, p j * ((ℓ : ℝ) + lam ^ 2 / D)) - ∑ j ∈ s, p j * ((4 / D) * (N j : ℝ) ^ 2) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ s, (p j * ((ℓ : ℝ) + lam ^ 2 / D) - p j * ((4 / D) * (N j : ℝ) ^ 2)) := by
        rw [← Finset.sum_sub_distrib]
    _ = ∑ j ∈ s, p j * radialDNEigenvalue n lam ℓ (N j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hform (N j)]; ring

/-- Two-point affine interpolation for $\Lambda_{Q_N}$ in $N^2$. -/
theorem radialPotential_dnMap_affine_two {n : ℕ} [NeZero n] (hn : 2 ≤ n) {lam t : ℝ}
    {N₀ N₁ N : ℕ} (hN₀ : 1 ≤ N₀) (hN₁ : 1 ≤ N₁) (hN : 1 ≤ N)
    (hlam₀ : 2 * (N₀ : ℝ) < lam) (hlam₁ : 2 * (N₁ : ℝ) < lam) (hlam : 2 * (N : ℝ) < lam)
    (ht : (N : ℝ) ^ 2 = (1 - t) * (N₀ : ℝ) ^ 2 + t * (N₁ : ℝ) ^ 2) :
    (radialPotential (n := n) hN hlam).dnMap (isBounded_unitBallOpens n) =
      (1 - t) • (radialPotential (n := n) hN₀ hlam₀).dnMap (isBounded_unitBallOpens n) +
        t • (radialPotential (n := n) hN₁ hlam₁).dnMap (isBounded_unitBallOpens n) := by
  refine dn_eq_of_eq_on_harmonicPoly hn fun ℓ P hP v ↦ ?_
  have hmid : (radialPotential (n := n) hN hlam).dnMap (isBounded_unitBallOpens n)
      (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
      (boundaryTraceL (unitBallOpens n) v) =
      radialDNEigenvalue n lam ℓ N * spherePairingLinear n ℓ P v :=
    dnMap_radialPotential_harmonicPoly hn hN hlam hP v
  have h0 : (radialPotential (n := n) hN₀ hlam₀).dnMap (isBounded_unitBallOpens n)
      (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
      (boundaryTraceL (unitBallOpens n) v) =
      radialDNEigenvalue n lam ℓ N₀ * spherePairingLinear n ℓ P v :=
    dnMap_radialPotential_harmonicPoly hn hN₀ hlam₀ hP v
  have h1 : (radialPotential (n := n) hN₁ hlam₁).dnMap (isBounded_unitBallOpens n)
      (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
      (boundaryTraceL (unitBallOpens n) v) =
      radialDNEigenvalue n lam ℓ N₁ * spherePairingLinear n ℓ P v :=
    dnMap_radialPotential_harmonicPoly hn hN₁ hlam₁ hP v
  simp only [add_apply, smul_apply, smul_eq_mul]
  have halg : radialDNEigenvalue n lam ℓ N * spherePairingLinear n ℓ P v =
      (1 - t) * (radialDNEigenvalue n lam ℓ N₀ * spherePairingLinear n ℓ P v) +
        t * (radialDNEigenvalue n lam ℓ N₁ * spherePairingLinear n ℓ P v) := by
    have hev := radialDNEigenvalue_barycentric (n := n) (Finset.univ : Finset (Fin 2))
      (lam := lam) ℓ (N₀ := N) (N := ![N₀, N₁]) (p := ![1 - t, t])
      (by simp [Fin.sum_univ_two]) (by simpa [Fin.sum_univ_two] using ht)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hev
    rw [hev]
    ring
  exact hmid.trans (halg.trans (congrArg₂ (fun a b : ℝ ↦ (1 - t) * a + t * b) h0.symm h1.symm))

/-- **Barycentric DN identities**: if
$N_0^2 = \sum_{j \in s} p_j N_j^2$ with $p_j > 0$, $\sum_{j \in s} p_j = 1$, and
$\lambda > 2 \max\{N_0, \max_{j \in s} N_j\}$, then
$\Lambda_{Q_{N_0}} = \sum_{j \in s} p_j \Lambda_{Q_{N_j}}$ on $B(0, 1) \subset \mathbb{R}^n$. -/
theorem barycentric_radialPotential_dnMap {n : ℕ} [NeZero n] (hn : 2 ≤ n) {ι : Type*}
    (s : Finset ι) {lam : ℝ} {N₀ : ℕ} {N : ι → ℕ} (hN₀ : 1 ≤ N₀) (hN : ∀ j ∈ s, 1 ≤ N j)
    (p : ι → ℝ) (hp_sum : ∑ j ∈ s, p j = 1)
    (hsq : (N₀ : ℝ) ^ 2 = ∑ j ∈ s, p j * (N j : ℝ) ^ 2)
    (hlam₀ : 2 * (N₀ : ℝ) < lam) (hlamj : ∀ j ∈ s, 2 * (N j : ℝ) < lam) :
    (radialPotential (n := n) hN₀ hlam₀).dnMap (isBounded_unitBallOpens n) =
      ∑ j ∈ s.attach, p j.1 •
        (radialPotential (n := n) (hN j.1 j.2) (hlamj j.1 j.2)).dnMap
          (isBounded_unitBallOpens n) := by
  refine dn_eq_of_eq_on_harmonicPoly hn fun ℓ P hP v ↦ ?_
  have hlhs := dnMap_radialPotential_harmonicPoly hn hN₀ hlam₀ hP v
  refine hlhs.trans ?_
  symm
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ j : {x // x ∈ s},
      p j.1 * ((radialPotential (n := n) (hN j.1 j.2) (hlamj j.1 j.2)).dnMap
          (isBounded_unitBallOpens n)
          (boundaryTraceL (unitBallOpens n) (mvPolyToUnitBallW1pₗ n P))
          (boundaryTraceL (unitBallOpens n) v)) =
        (p j.1 * radialDNEigenvalue n lam ℓ (N j.1)) * spherePairingLinear n ℓ P v := fun j ↦ by
    have hj := dnMap_radialPotential_harmonicPoly hn (hN j.1 j.2) (hlamj j.1 j.2) hP v
    exact (congrArg (p j.1 * ·) hj).trans (mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul,
    Finset.sum_attach s fun j ↦ p j * radialDNEigenvalue n lam ℓ (N j),
    ← radialDNEigenvalue_barycentric s ℓ hp_sum hsq]

/-! ### 3. Explicit 3D Radial Counterexamples -/

/-- Explicit 3D radial potential $q_1 = Q_1$ ($\lambda = 16$, $N = 1$). -/
def radialSchrodPot1 : SmoothNonnegPotential (unitBallOpens 3) :=
  radialPotential (n := 3) (lam := 16) (N := 1) (by omega) (by norm_num)

/-- Explicit 3D radial potential $q = Q_5$ ($\lambda = 16$, $N = 5$). -/
def radialSchrodPotMid : SmoothNonnegPotential (unitBallOpens 3) :=
  radialPotential (n := 3) (lam := 16) (N := 5) (by omega) (by norm_num)

/-- Explicit 3D radial potential $q_2 = Q_7$ ($\lambda = 16$, $N = 7$). -/
def radialSchrodPot2 : SmoothNonnegPotential (unitBallOpens 3) :=
  radialPotential (n := 3) (lam := 16) (N := 7) (by omega) (by norm_num)

/-- Closed rational formula $q_1(x) = \frac{56/9}{(1 - \frac{7}{9}\|x\|^2)^2}$. -/
theorem radialSchrodPot1_apply
    (x : closure (unitBallOpens 3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    radialSchrodPot1 x = (56 / 9 : ℝ) / (1 - (7 / 9 : ℝ) * ‖x.1‖ ^ 2) ^ 2 := by
  dsimp [radialSchrodPot1]
  rw [radialPotential_apply, radialPotentialFun_apply, radialCoeffD_def]
  norm_num

/-- Closed rational formula
$q(x) = \frac{600}{13} \frac{(\|x\|^2)^4}{(1 - \frac{3}{13}(\|x\|^2)^5)^2}$. -/
theorem radialSchrodPotMid_apply
    (x : closure (unitBallOpens 3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    radialSchrodPotMid x =
      (600 / 13 : ℝ) * (‖x.1‖ ^ 2) ^ 4 / (1 - (3 / 13 : ℝ) * (‖x.1‖ ^ 2) ^ 5) ^ 2 := by
  dsimp [radialSchrodPotMid]
  rw [radialPotential_apply, radialPotentialFun_apply, radialCoeffD_def]
  norm_num

/-- Closed rational formula
$q_2(x) = \frac{392}{15} \frac{(\|x\|^2)^6}{(1 - \frac{1}{15}(\|x\|^2)^7)^2}$. -/
theorem radialSchrodPot2_apply
    (x : closure (unitBallOpens 3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    radialSchrodPot2 x =
      (392 / 15 : ℝ) * (‖x.1‖ ^ 2) ^ 6 / (1 - (1 / 15 : ℝ) * (‖x.1‖ ^ 2) ^ 7) ^ 2 := by
  dsimp [radialSchrodPot2]
  rw [radialPotential_apply, radialPotentialFun_apply, radialCoeffD_def]
  norm_num

/-- The three potentials $q_1, q, q_2$ are pairwise distinct on $\overline{B}(0, 1)$. -/
theorem radialSchrodPot_pairwise_ne :
    radialSchrodPot1 ≠ radialSchrodPotMid ∧
      radialSchrodPot1 ≠ radialSchrodPot2 ∧
      radialSchrodPotMid ≠ radialSchrodPot2 := by
  let x₀ : clBall 3 :=
    ⟨0, mem_closure_unitBallOpens_of_mem_closedBall (mem_closedBall_self zero_le_one)⟩
  let v₁ : Euc 3 := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hv₁_norm : ‖v₁‖ = 1 / 2 := by
    simp [v₁, norm_smul, PiLp.norm_single]
  let x₁ : clBall 3 := ⟨v₁, mem_closure_unitBallOpens_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (by linarith))⟩
  have h10 : radialSchrodPot1 x₀ = 56 / 9 := by
    rw [radialSchrodPot1_apply]; simp [x₀]
  have hm0 : radialSchrodPotMid x₀ = 0 := by
    rw [radialSchrodPotMid_apply]; simp [x₀]
  have h20 : radialSchrodPot2 x₀ = 0 := by
    rw [radialSchrodPot2_apply]; simp [x₀]
  have h1m : radialSchrodPot1 ≠ radialSchrodPotMid := fun h ↦ by
    have := congrArg (fun q ↦ q x₀) h
    linarith
  have h12 : radialSchrodPot1 ≠ radialSchrodPot2 := fun h ↦ by
    have := congrArg (fun q ↦ q x₀) h
    linarith
  have hm2 : radialSchrodPotMid ≠ radialSchrodPot2 := fun h ↦ by
    have hev := congrArg (fun q ↦ q x₁) h
    rw [radialSchrodPotMid_apply, radialSchrodPot2_apply] at hev
    change (600 / 13 : ℝ) * (‖v₁‖ ^ 2) ^ 4 / (1 - (3 / 13 : ℝ) * (‖v₁‖ ^ 2) ^ 5) ^ 2 =
      (392 / 15 : ℝ) * (‖v₁‖ ^ 2) ^ 6 / (1 - (1 / 15 : ℝ) * (‖v₁‖ ^ 2) ^ 7) ^ 2 at hev
    rw [hv₁_norm] at hev
    norm_num at hev
  exact ⟨h1m, h12, hm2⟩

/-- Equal-midpoint DN identity:
$\Lambda_{q} = \frac{1}{2} \Lambda_{q_1} + \frac{1}{2} \Lambda_{q_2}$ on $B(0, 1) \subset
\mathbb{R}^3$. -/
theorem radialSchrodPot_half_dnMap :
    radialSchrodPotMid.dnMap (isBounded_unitBallOpens 3) =
      (1 / 2 : ℝ) • radialSchrodPot1.dnMap (isBounded_unitBallOpens 3) +
        (1 / 2 : ℝ) • radialSchrodPot2.dnMap (isBounded_unitBallOpens 3) := by
  have h1 : radialSchrodPot1 =
      radialPotential (n := 3) (lam := 16) (N := 1) (by omega) (by norm_num) := rfl
  have hm : radialSchrodPotMid =
      radialPotential (n := 3) (lam := 16) (N := 5) (by omega) (by norm_num) := rfl
  have h2 : radialSchrodPot2 =
      radialPotential (n := 3) (lam := 16) (N := 7) (by omega) (by norm_num) := rfl
  have haff := radialPotential_dnMap_affine_two (n := 3) (by omega) (lam := 16) (t := (1 / 2 : ℝ))
    (N₀ := 1) (N₁ := 7) (N := 5) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at haff
  simpa only [← h1, ← hm, ← h2] using haff

/-! ### 4. Two-Valued Random Counterexample -/

/-- Symmetric Bernoulli probability measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool`. -/
def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]

/-- Integration against `fairBoolMeasure` on `Bool`. -/
@[simp, grind =]
theorem integral_fairBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairBoolMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have hi : ∀ (b : Bool), Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
    Integrable.of_finite
  rw [fairBoolMeasure, integral_add_measure (hi true) (hi false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

/-- Two-valued random radial potential $Q(\mathrm{true}) = q_1$, $Q(\mathrm{false}) = q_2$. -/
def twoValuedRadialPotential : Bool → SmoothNonnegPotential (unitBallOpens 3) :=
  fun b ↦ cond b radialSchrodPot1 radialSchrodPot2

/-- `twoValuedRadialPotential` is uniformly $C^N(\overline{B(0, 1)})$-bounded. -/
theorem isUniformlyCNBoundedPotential_twoValuedRadialPotential :
    IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) fairBoolMeasure
      twoValuedRadialPotential := by
  refine ⟨measurable_of_countable twoValuedRadialPotential, fun N ↦ ?_⟩
  refine ⟨max (radialSchrodPot1.toSmooth.cNorm (isBounded_unitBallOpens 3) N)
      (radialSchrodPot2.toSmooth.cNorm (isBounded_unitBallOpens 3) N),
    Eventually.of_forall fun b ↦ ?_⟩
  cases b <;> simp [twoValuedRadialPotential]

/-- Weak operator integrability of $\omega \mapsto \Lambda_{Q(\omega)}$ under `fairBoolMeasure`. -/
theorem hasWeakOpExpectation_twoValuedRadialPotential :
    HasWeakOpExpectation fairBoolMeasure
      (fun b ↦ (twoValuedRadialPotential b).dnMap (isBounded_unitBallOpens 3)) :=
  HasWeakOpExpectation.of_integrable_norm
    (fun _ _ ↦ (measurable_of_countable _).aestronglyMeasurable) Integrable.of_finite

/-- The weak operator expectation of `twoValuedRadialPotential` equals
`radialSchrodPotMid.dnMap`. -/
theorem weakOpExpectation_twoValuedRadialPotential :
    weakOpExpectation hasWeakOpExpectation_twoValuedRadialPotential =
      radialSchrodPotMid.dnMap (isBounded_unitBallOpens 3) := by
  ext f g
  have hwe := weakOpExpectation_apply hasWeakOpExpectation_twoValuedRadialPotential f g
  have hint := integral_fairBoolMeasure (fun b ↦ (twoValuedRadialPotential b).dnMap
    (isBounded_unitBallOpens 3) f g)
  have hhalf := congrArg (fun T : BoundaryTraceSpace (unitBallOpens 3) →L[ℝ]
    StrongDual ℝ (BoundaryTraceSpace (unitBallOpens 3)) ↦ T f g) radialSchrodPot_half_dnMap
  simp only [twoValuedRadialPotential, Bool.cond_true, Bool.cond_false, smul_eq_mul] at hint
  simp only [add_apply, smul_apply, smul_eq_mul] at hhalf
  exact hwe.trans (hint.trans hhalf.symm)

/-- The deterministic potential $q_* = q$ differs from the mean $\mathbb{E} Q = \frac{1}{2}(q_1 +
q_2)$. -/
theorem radialSchrodPotMid_ne_mean_twoValuedRadialPotential :
    radialSchrodPotMid ≠ meanSmoothNonnegPotential (isBounded_unitBallOpens 3)
      isUniformlyCNBoundedPotential_twoValuedRadialPotential := by
  intro heq
  let x₀ : clBall 3 :=
    ⟨0, mem_closure_unitBallOpens_of_mem_closedBall (mem_closedBall_self zero_le_one)⟩
  have hval := congrArg (fun q : SmoothNonnegPotential (unitBallOpens 3) ↦ q x₀) heq
  rw [meanSmoothNonnegPotential_apply, integral_fairBoolMeasure] at hval
  have hm0 : radialSchrodPotMid x₀ = 0 := by rw [radialSchrodPotMid_apply]; simp [x₀]
  have h10 : radialSchrodPot1 x₀ = 56 / 9 := by rw [radialSchrodPot1_apply]; simp [x₀]
  have h20 : radialSchrodPot2 x₀ = 0 := by rw [radialSchrodPot2_apply]; simp [x₀]
  simp only [twoValuedRadialPotential, Bool.cond_true, Bool.cond_false, smul_eq_mul] at hval
  linarith

/-- **Non-uniqueness of the mean potential from $\mathbb{E}[\Lambda_Q]$**: there exists a
two-valued random potential
$Q$ and a deterministic potential $q_*$ with $\mathbb{E}[\Lambda_Q] = \Lambda_{q_*}$ and
$q_* \ne \mathbb{E} Q$. -/
theorem exists_twoValued_random_potential_mean_dn_eq_deterministic :
    ∃ (𝒳 : Type) (_ : MeasurableSpace 𝒳) (μ : Measure 𝒳) (_ : IsProbabilityMeasure μ)
      (Q : 𝒳 → SmoothNonnegPotential (unitBallOpens 3))
      (qStar : SmoothNonnegPotential (unitBallOpens 3))
      (hQ : IsUniformlyCNBoundedPotential (isBounded_unitBallOpens 3) μ Q)
      (hExp : HasWeakOpExpectation μ
        (fun ω ↦ (Q ω).dnMap (isBounded_unitBallOpens 3))),
      (∃ q₁ q₂, q₁ ≠ q₂ ∧ Set.range Q = {q₁, q₂}) ∧
        weakOpExpectation hExp = qStar.dnMap (isBounded_unitBallOpens 3) ∧
        qStar ≠ meanSmoothNonnegPotential (isBounded_unitBallOpens 3) hQ :=
  ⟨Bool, inferInstance, fairBoolMeasure, inferInstance, twoValuedRadialPotential,
    radialSchrodPotMid, isUniformlyCNBoundedPotential_twoValuedRadialPotential,
    hasWeakOpExpectation_twoValuedRadialPotential,
    ⟨radialSchrodPot1, radialSchrodPot2, radialSchrodPot_pairwise_ne.2.1, by
      rw [Bool.range_eq, Set.pair_comm]; rfl⟩,
    weakOpExpectation_twoValuedRadialPotential,
    radialSchrodPotMid_ne_mean_twoValuedRadialPotential⟩

end Papers.arxiv_2605_20004
end
