module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Hardy Criticality in
   Axisymmetric Swirl", arXiv:2605.01875, https://arxiv.org/abs/2605.01875. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_01875.Defs
public import Papers.arxiv_2605_01875.HardyInequality
public import Papers.arxiv_2605_01875.VorticitySpectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2605_01875.CirculationConjugation
import Papers.arxiv_2605_01875.SwirlSpectrum
import Papers.arxiv_2605_01875.WeightedCalculus

/-!
# Intended-Domain Non-Vacuity Witnesses for Axisymmetric Swirl and Vorticity Identities

Concrete, non-degenerate axisymmetric fluid constructions verifying that the hypotheses of the
weighted swirl-rate, circulation, circulation-endpoint, vorticity-ratio, and radial-strain
form-bound absorption theorems are jointly satisfied on the meridional half-plane
$(0, \infty) \times \mathbb{R}$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_01875.heatSwirlRate`,
  `Papers.arxiv_2605_01875.heatSwirlRate_pos`,
  `Papers.arxiv_2605_01875.heatSwirlRate_satisfiesSwirlEqAt`,
  `Papers.arxiv_2605_01875.heatSwirlRate_satisfiesCirculationEqAt`,
  `Papers.arxiv_2605_01875.heatSwirlRate_axis_boundary_limits`,
  `Papers.arxiv_2605_01875.heatSwirlRate_subquadratic_swirl_energy_identity`:
  global-in-time five-dimensional viscous heat-kernel swirl rate with non-compact Gaussian decay,
  strict positivity on the symmetry axis, circulation-weight axis boundary compatibility even for
  $\beta = \alpha - 2p \le 1$, and exact sub-quadratic ($p = 3/2$) swirl energy identity.
* `Papers.arxiv_2605_01875.witnessUR`,
  `Papers.arxiv_2605_01875.witnessUZ`,
  `Papers.arxiv_2605_01875.witnessUR_isSmoothCompactMeridional`,
  `Papers.arxiv_2605_01875.witnessUZ_isSmoothCompactMeridional`,
  `Papers.arxiv_2605_01875.witnessVelocity_isAxisymmetricDivergenceFreeAt`,
  `Papers.arxiv_2605_01875.witnessVelocity_radialStrain_nondegenerate`:
  smooth compactly supported divergence-free meridional velocity field with active nonzero radial
  strain $U = u^r / r \not\equiv 0$.
* `Papers.arxiv_2605_01875.witnessF`,
  `Papers.arxiv_2605_01875.witnessG`,
  `Papers.arxiv_2605_01875.witness_joint_swirl_energy_identity`,
  `Papers.arxiv_2605_01875.witness_joint_circulation_and_endpoint`,
  `Papers.arxiv_2605_01875.witness_joint_vorticity_energy_identity`,
  `Papers.arxiv_2605_01875.witness_joint_formbound_absorption`:
  joint intended-domain inhabitation of the swirl, circulation, circulation-endpoint,
  vorticity-ratio, and simultaneous swirl/vorticity form-bound absorption theorems.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  intended-domain joint satisfiability witnesses for the axisymmetric Navier--Stokes equations,
  the five-dimensional Bessel diffusion $\Delta_5$, the convex-renormalization regime
  $1 < p < 2$, the circulation conjugation $\Gamma = r^2 F$, and the radial-strain form-bound
  absorption inequalities.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2605_01875

/-! ### Construction 1: Exact 5D Viscous Swirl Heat-Kernel Solution -/

/-- Global-in-time five-dimensional viscous heat-kernel swirl rate
$F_\nu(t, r, z) = t^{-5/2} \exp(-(r^2 + z^2) / (4 \nu t))$. -/
def heatSwirlRate (ν : ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  t ^ (-(5 / 2 : ℝ)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / (4 * ν * t))

@[simp, grind =]
lemma heatSwirlRate_apply (ν : ℝ) (t : ℝ) (q : ℝ × ℝ) :
    heatSwirlRate ν t q =
      t ^ (-(5 / 2 : ℝ)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / (4 * ν * t)) := by
  rfl

/-- Strict positivity of the five-dimensional heat-kernel swirl rate for $t > 0$, including on
the symmetry axis $r = 0$. -/
theorem heatSwirlRate_pos {ν t : ℝ} (ht : 0 < t) (q : ℝ × ℝ) :
    0 < heatSwirlRate ν t q := by
  rw [heatSwirlRate_apply]
  exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

private lemma contDiff_heatSwirlRate (ν t : ℝ) : ContDiff ℝ ∞ (heatSwirlRate ν t) := by
  rw [funext (heatSwirlRate_apply ν t)]
  exact contDiff_const.mul ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg).div_const _).exp

private lemma hasDerivAt_heatSwirlRate_t {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (q : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ heatSwirlRate ν τ q)
      ((-(5 / (2 * t)) + (q.1 ^ 2 + q.2 ^ 2) / (4 * ν * t ^ 2)) * heatSwirlRate ν t q) t := by
  have hν0 : ν ≠ 0 := hν.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(5 / 2 : ℝ)))
      (-(5 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ) - 1)) t := Real.hasDerivAt_rpow_const (Or.inl ht0)
  have harg : HasDerivAt (fun τ : ℝ ↦ -(q.1 ^ 2 + q.2 ^ 2) / (4 * ν * τ))
      ((q.1 ^ 2 + q.2 ^ 2) / (4 * ν * t ^ 2)) t := by
    rw [show (fun τ : ℝ ↦ -(q.1 ^ 2 + q.2 ^ 2) / (4 * ν * τ)) =
        fun τ : ℝ ↦ (-(q.1 ^ 2 + q.2 ^ 2) / (4 * ν)) * τ⁻¹ by ext τ; ring]
    convert (hasDerivAt_inv ht0).const_mul (-(q.1 ^ 2 + q.2 ^ 2) / (4 * ν)) using 1
    field_simp [hν0, ht0]
  rw [show (fun τ ↦ heatSwirlRate ν τ q) =
      fun τ ↦ τ ^ (-(5 / 2 : ℝ)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / (4 * ν * τ)) from
    funext fun τ ↦ heatSwirlRate_apply ν τ q]
  convert hpow.fun_mul harg.exp using 1
  rw [heatSwirlRate_apply, Real.rpow_sub ht, Real.rpow_one]
  field_simp [hν0, ht0]

private lemma partialRho_heatSwirlRate {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (q : ℝ × ℝ) :
    partialRho (heatSwirlRate ν t) q = -(q.1 / (2 * ν * t)) * heatSwirlRate ν t q := by
  have hν0 : ν ≠ 0 := hν.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have harg : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 + q.2 ^ 2) / (4 * ν * t))
      (-(q.1 / (2 * ν * t))) q.1 := by
    convert (((hasDerivAt_pow 2 q.1).add_const (q.2 ^ 2)).fun_neg.div_const (4 * ν * t)) using 1
    field_simp [hν0, ht0]; ring
  rw [partialRho_def, show (fun r : ℝ ↦ heatSwirlRate ν t (r, q.2)) =
      fun r : ℝ ↦ t ^ (-(5 / 2 : ℝ)) * Real.exp (-(r ^ 2 + q.2 ^ 2) / (4 * ν * t)) from
    funext fun r ↦ heatSwirlRate_apply ν t (r, q.2)]
  exact (show HasDerivAt _ _ q.1 by
    convert harg.exp.const_mul (t ^ (-(5 / 2 : ℝ))) using 1; rw [heatSwirlRate_apply]; ring).deriv

private lemma partialZ_heatSwirlRate {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (q : ℝ × ℝ) :
    partialZ (heatSwirlRate ν t) q = -(q.2 / (2 * ν * t)) * heatSwirlRate ν t q := by
  have hν0 : ν ≠ 0 := hν.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have harg : HasDerivAt (fun z : ℝ ↦ -(q.1 ^ 2 + z ^ 2) / (4 * ν * t))
      (-(q.2 / (2 * ν * t))) q.2 := by
    convert (((hasDerivAt_pow 2 q.2).const_add (q.1 ^ 2)).fun_neg.div_const (4 * ν * t)) using 1
    field_simp [hν0, ht0]; ring
  rw [partialZ_def, show (fun z : ℝ ↦ heatSwirlRate ν t (q.1, z)) =
      fun z : ℝ ↦ t ^ (-(5 / 2 : ℝ)) * Real.exp (-(q.1 ^ 2 + z ^ 2) / (4 * ν * t)) from
    funext fun z ↦ heatSwirlRate_apply ν t (q.1, z)]
  exact (show HasDerivAt _ _ q.2 by
    convert harg.exp.const_mul (t ^ (-(5 / 2 : ℝ))) using 1; rw [heatSwirlRate_apply]; ring).deriv

private lemma partialRho_partialRho_heatSwirlRate {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (q : ℝ × ℝ) :
    partialRho (partialRho (heatSwirlRate ν t)) q =
      (q.1 ^ 2 / (4 * ν ^ 2 * t ^ 2) - 1 / (2 * ν * t)) * heatSwirlRate ν t q := by
  have hν0 : ν ≠ 0 := hν.ne'
  have ht0 : t ≠ 0 := ht.ne'
  rw [partialRho_def, funext (partialRho_heatSwirlRate hν ht)]
  have h1 := ((hasDerivAt_id' q.1).div_const (2 * ν * t)).fun_neg
  have h2 := hasDerivAt_partialRho_slice ((contDiff_heatSwirlRate ν t).differentiable (by simp) q)
  rw [partialRho_heatSwirlRate hν ht] at h2
  exact (show HasDerivAt _ _ q.1 by
    convert h1.fun_mul h2 using 1; field_simp [hν0, ht0]; ring).deriv

private lemma partialZ_partialZ_heatSwirlRate {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (q : ℝ × ℝ) :
    partialZ (partialZ (heatSwirlRate ν t)) q =
      (q.2 ^ 2 / (4 * ν ^ 2 * t ^ 2) - 1 / (2 * ν * t)) * heatSwirlRate ν t q := by
  have hν0 : ν ≠ 0 := hν.ne'
  have ht0 : t ≠ 0 := ht.ne'
  rw [partialZ_def, funext (partialZ_heatSwirlRate hν ht)]
  have h1 := ((hasDerivAt_id' q.2).div_const (2 * ν * t)).fun_neg
  have h2 := hasDerivAt_partialZ_slice ((contDiff_heatSwirlRate ν t).differentiable (by simp) q)
  rw [partialZ_heatSwirlRate hν ht] at h2
  exact (show HasDerivAt _ _ q.2 by
    convert h1.fun_mul h2 using 1; field_simp [hν0, ht0]; ring).deriv

/-- The five-dimensional viscous heat kernel `heatSwirlRate ν` is an exact global-in-time solution
of the swirl-rate PDE with zero meridional velocity on $(0, \infty) \times \mathbb{R}$. -/
theorem heatSwirlRate_satisfiesSwirlEqAt {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {q : ℝ × ℝ} (hq : q ∈ meridionalHalfPlane) :
    SatisfiesSwirlEqAt ν (fun _ ↦ 0) (fun _ ↦ 0) (heatSwirlRate ν) t q := by
  have hν0 : ν ≠ 0 := hν.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hr0 : q.1 ≠ 0 := ((mem_meridionalHalfPlane_iff q).mp hq).ne'
  rw [satisfiesSwirlEqAt_iff, besselLaplacian5_apply, radialStrain_apply,
    (hasDerivAt_heatSwirlRate_t hν ht q).deriv, partialRho_heatSwirlRate hν ht q,
    partialRho_partialRho_heatSwirlRate hν ht q, partialZ_partialZ_heatSwirlRate hν ht q]
  field_simp [hν0, ht0, hr0]; ring

/-- The circulation $\Gamma = r^2 F_\nu$ associated with the five-dimensional heat kernel is an
exact global-in-time solution of the circulation PDE with zero meridional velocity on
$(0, \infty) \times \mathbb{R}$. -/
theorem heatSwirlRate_satisfiesCirculationEqAt {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {q : ℝ × ℝ} (hq : q ∈ meridionalHalfPlane) :
    SatisfiesCirculationEqAt ν (fun _ ↦ 0) (fun _ ↦ 0)
      (fun s ↦ swirlCirculation (heatSwirlRate ν s)) t q :=
  (satisfiesCirculationEqAt_iff_satisfiesSwirlEqAt hq
    (hasDerivAt_heatSwirlRate_t hν ht q).differentiableAt
    ((contDiff_heatSwirlRate ν t).contDiffAt.of_le (by simp))).mpr
    (heatSwirlRate_satisfiesSwirlEqAt hν ht hq)

private lemma tendsto_rpow_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) (s : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ s * Real.exp (-b * r ^ 2)) atTop (𝓝 0) :=
  (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb s).trans_tendsto
    (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id))

private lemma integrableOn_gaussian_prod {b s : ℝ} (hb : 0 < b) (hs : -1 < s) (k : ℕ) :
    IntegrableOn (fun q : ℝ × ℝ ↦ q.1 ^ s * |q.2| ^ k * Real.exp (-b * (q.1 ^ 2 + q.2 ^ 2)))
      meridionalHalfPlane := by
  rw [integrableOn_meridionalHalfPlane_iff_prod]
  have hr := integrableOn_rpow_mul_exp_neg_mul_sq hb hs
  have hz : Integrable (fun z : ℝ ↦ |z| ^ k * Real.exp (-b * z ^ 2)) volume := by
    refine ((integrable_rpow_mul_exp_neg_mul_sq hb
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < k)).norm).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
  refine (hr.mul_prod hz).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hexp : Real.exp (-b * (q.1 ^ 2 + q.2 ^ 2)) =
      Real.exp (-b * q.1 ^ 2) * Real.exp (-b * q.2 ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma integrableOn_of_gaussian_poly_bound {f : ℝ × ℝ → ℝ} {b s c0 c1 c2 c3 : ℝ}
    (hb : 0 < b) (hs : -1 < s) (hf_cont : ContinuousOn f meridionalHalfPlane)
    (hbound : ∀ q ∈ meridionalHalfPlane,
      |f q| ≤ (c0 + c1 * q.1 ^ 2 + c2 * |q.2| + c3 * q.2 ^ 2) *
        q.1 ^ s * Real.exp (-b * (q.1 ^ 2 + q.2 ^ 2))) :
    IntegrableOn f meridionalHalfPlane := by
  refine (((((integrableOn_gaussian_prod hb hs 0).const_mul c0).add
    ((integrableOn_gaussian_prod hb (by linarith : -1 < s + 2) 0).const_mul c1)).add
    ((integrableOn_gaussian_prod hb hs 1).const_mul c2)).add
    ((integrableOn_gaussian_prod hb hs 2).const_mul c3)).mono'
    (hf_cont.aestronglyMeasurable measurableSet_meridionalHalfPlane)
    (ae_restrict_of_forall_mem measurableSet_meridionalHalfPlane fun q hq ↦ ?_)
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  have hrs2 : q.1 ^ (s + 2) = q.1 ^ 2 * q.1 ^ s := by
    rw [Real.rpow_add hr, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  rw [Real.norm_eq_abs]
  refine (hbound q hq).trans_eq ?_
  simp only [Pi.add_apply, pow_zero, pow_one, mul_one, sq_abs, hrs2]; ring

/-- Axis and far-field boundary vanishing of the weighted swirl-rate and circulation densities for
`heatSwirlRate`, holding for all $\alpha > 1$, $p > 1$, and $\beta = \alpha - 2p$ (including the
singular-weight range $\beta \le 1$) because $\Gamma = r^2 F = O(r^2)$ cancels the axis weight
singularity. -/
theorem heatSwirlRate_axis_boundary_limits {ν t α p β : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hα : 1 < α) (hp : 1 < p) (hβ : β = α - 2 * p) (z : ℝ) :
    Tendsto (fun r ↦ |heatSwirlRate ν t (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ |heatSwirlRate ν t (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0) ∧
    Tendsto (fun r ↦ |swirlCirculation (heatSwirlRate ν t) (r, z)| ^ p * r ^ (β - 1))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ |swirlCirculation (heatSwirlRate ν t) (r, z)| ^ p * r ^ (β - 1))
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < α - 1 := by linarith
  have hF0 : Tendsto (fun r ↦ |heatSwirlRate ν t (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ |heatSwirlRate ν t (r, z)| ^ p) (𝓝[>] 0)
        (𝓝 (|heatSwirlRate ν t (0, z)| ^ p)) :=
      (((((contDiff_heatSwirlRate ν t).continuous.comp
        (continuous_id.prodMk (continuous_const (y := z)))).abs.rpow_const
        fun _ ↦ Or.inr hp_pos.le).continuousAt (x := (0 : ℝ))).tendsto).mono_left
          nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ ↦ r ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα_pos.ne'] using
        ((continuousAt_id (x := (0 : ℝ))).rpow_const
          (Or.inr hα_pos.le)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [mul_zero] using h1.mul h2
  have hFtop : Tendsto (fun r ↦ |heatSwirlRate ν t (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0) := by
    set b : ℝ := p / (4 * ν * t)
    set c : ℝ := (t ^ (-(5 / 2 : ℝ))) ^ p * Real.exp (-b * z ^ 2)
    have htend : Tendsto (fun r : ℝ ↦ c * (r ^ (α - 1) * Real.exp (-b * r ^ 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_sq_atTop (by positivity : 0 < b) (α - 1)).const_mul c
    refine htend.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r _ ↦ ?_)
    dsimp only
    rw [heatSwirlRate_apply, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)),
      Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (Real.exp_pos _).le, ← Real.exp_mul]
    have hexp : Real.exp (-(r ^ 2 + z ^ 2) / (4 * ν * t) * p) =
        Real.exp (-b * z ^ 2) * Real.exp (-b * r ^ 2) := by
      rw [← Real.exp_add]; congr 1; simp only [b]; ring
    rw [hexp]; simp only [c]; ring
  have hconj : ∀ r : ℝ, 0 < r →
      |swirlCirculation (heatSwirlRate ν t) (r, z)| ^ p * r ^ (β - 1) =
        |heatSwirlRate ν t (r, z)| ^ p * r ^ (α - 1) := fun r hr ↦ by
    rw [swirlCirculation_apply, abs_mul, abs_of_pos (sq_pos_of_pos hr),
      Real.mul_rpow (sq_nonneg r) (abs_nonneg _), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    have hmul : r ^ ((2 : ℕ) * p) * |heatSwirlRate ν t (r, z)| ^ p * r ^ (β - 1) =
        |heatSwirlRate ν t (r, z)| ^ p * (r ^ (2 * p) * r ^ (β - 1)) := by push_cast; ring
    rw [hmul, ← Real.rpow_add hr, hβ]; congr 2; ring
  exact ⟨hF0, hFtop,
    hF0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hconj r hr).symm),
    hFtop.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ (hconj r hr).symm)⟩

/-- Exact sub-quadratic ($p = 3/2 \in (1, 2)$) weighted swirl-rate energy identity instantiated on
the non-compact five-dimensional heat-kernel solution `heatSwirlRate 1` at $\nu = 1$, $t_0 = 1$,
$\alpha = 3$, with strictly positive swirl energy. -/
theorem heatSwirlRate_subquadratic_swirl_energy_identity :
    0 < swirlEnergy 3 (3 / 2) (heatSwirlRate 1 1) ∧
    (2 / 3 : ℝ) * deriv (fun t ↦ swirlEnergy 3 (3 / 2) (heatSwirlRate 1 t)) 1 +
        (8 / 9 : ℝ) *
          ∫ q, gradSq2D (halfPower (3 / 2) (heatSwirlRate 1 1)) q ∂(meridionalMeasure 3) = 0 := by
  have hF1 : ∀ q : ℝ × ℝ, heatSwirlRate 1 1 q = Real.exp (-(1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) :=
    fun q ↦ by rw [heatSwirlRate_apply, Real.one_rpow, one_mul]; congr 1; ring
  have hFp : ∀ q : ℝ × ℝ,
      |heatSwirlRate 1 1 q| ^ (3 / 2 : ℝ) = Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) :=
    fun q ↦ by rw [hF1 q, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring
  have hFhalf : ∀ q : ℝ × ℝ,
      |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) * |heatSwirlRate 1 1 q| =
        Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := fun q ↦ by
    rw [hF1 q, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hH : halfPower (3 / 2) (heatSwirlRate 1 1) =
      fun q : ℝ × ℝ ↦ Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
    ext q; rw [halfPower_apply, hF1 q, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring
  have hHr : ∀ q : ℝ × ℝ, partialRho (halfPower (3 / 2) (heatSwirlRate 1 1)) q =
      -(3 / 8 : ℝ) * q.1 * Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := fun q ↦ by
    rw [partialRho_def, hH]
    have h1 : HasDerivAt (fun r : ℝ ↦ -(3 / 16 : ℝ) * (r ^ 2 + q.2 ^ 2))
        (-(3 / 8 : ℝ) * q.1) q.1 := by
      convert ((hasDerivAt_pow 2 q.1).add_const (q.2 ^ 2)).const_mul (-(3 / 16 : ℝ)) using 1; ring
    convert h1.exp.deriv using 1; ring
  have hHz : ∀ q : ℝ × ℝ, partialZ (halfPower (3 / 2) (heatSwirlRate 1 1)) q =
      -(3 / 8 : ℝ) * q.2 * Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := fun q ↦ by
    rw [partialZ_def, hH]
    have h1 : HasDerivAt (fun z : ℝ ↦ -(3 / 16 : ℝ) * (q.1 ^ 2 + z ^ 2))
        (-(3 / 8 : ℝ) * q.2) q.2 := by
      convert ((hasDerivAt_pow 2 q.2).const_add (q.1 ^ 2)).const_mul (-(3 / 16 : ℝ)) using 1; ring
    convert h1.exp.deriv using 1; ring
  have hcd_F1 := contDiff_heatSwirlRate 1 1
  have hcont_pow : ∀ γ : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ γ) meridionalHalfPlane := fun γ ↦
    continuousOn_fst.rpow_const fun q hq ↦ Or.inl ((mem_meridionalHalfPlane_iff q).mp hq).ne'
  have hcont_Fp : Continuous (fun q : ℝ × ℝ ↦ |heatSwirlRate 1 1 q| ^ (3 / 2 : ℝ)) :=
    hcd_F1.continuous.abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hcont_half : Continuous (fun q : ℝ × ℝ ↦ |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1)) :=
    hcd_F1.continuous.abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have htri : ∀ x : ℝ, |x ^ 2 / (4 * 1 ^ 2 * 1 ^ 2) - 1 / (2 * 1 * 1)| ≤
      1 / 2 + 1 / 4 * x ^ 2 := fun x ↦ by
    have h := abs_sub (x ^ 2 / 4) (1 / 2 : ℝ)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    rw [show x ^ 2 / (4 * 1 ^ 2 * 1 ^ 2) - 1 / (2 * 1 * 1) = x ^ 2 / 4 - 1 / 2 by ring]; linarith
  have hF_int_on : IntegrableOn (fun q ↦ |heatSwirlRate 1 1 q| ^ (3 / 2 : ℝ) * q.1 ^ (3 : ℝ))
      meridionalHalfPlane :=
    integrableOn_of_gaussian_poly_bound (b := 3 / 8) (s := 3) (c0 := 1) (c1 := 0) (c2 := 0)
      (c3 := 0) (by norm_num) (by norm_num) (hcont_Fp.continuousOn.mul (hcont_pow 3))
      fun q hq ↦ by
        have hr := ((mem_meridionalHalfPlane_iff q).mp hq).le
        rw [abs_of_nonneg (by positivity), hFp q]; linarith
  have henergy_pos : 0 < swirlEnergy 3 (3 / 2) (heatSwirlRate 1 1) := by
    rw [swirlEnergy_def, integral_meridionalMeasure_eq, setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : meridionalHalfPlane ⊆
          Function.support (fun q : ℝ × ℝ ↦ |heatSwirlRate 1 1 q| ^ (3 / 2 : ℝ) * q.1 ^ (3 : ℝ)) :=
        fun q hq ↦ (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr
          (heatSwirlRate_pos (ν := 1) zero_lt_one q).ne') _) (Real.rpow_pos_of_pos
          ((mem_meridionalHalfPlane_iff q).mp hq) _)).ne'
      rw [inter_eq_self_of_subset_right hsupp]
      exact isOpen_meridionalHalfPlane.measure_pos volume ⟨(1, 0), by
        rw [mem_meridionalHalfPlane_iff]; norm_num⟩
    · exact ae_restrict_of_forall_mem measurableSet_meridionalHalfPlane fun q hq ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le _)
    · exact hF_int_on
  set C : ℝ := (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (-(5 / 2 : ℝ))) ^ (3 / 2 : ℝ)
  let bound : ℝ × ℝ → ℝ :=
    fun q ↦ C * (5 + q.1 ^ 2 + q.2 ^ 2) * Real.exp (-(1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))
  have hbound_int : Integrable bound (meridionalMeasure 3) := by
    rw [integrable_meridionalMeasure_iff]
    have hbc : Continuous bound :=
      (continuous_const.mul ((continuous_const.add (continuous_fst.pow 2)).add
        (continuous_snd.pow 2))).mul
        (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))))
    refine integrableOn_of_gaussian_poly_bound (b := 1 / 4) (s := 3) (c0 := 5 * C) (c1 := C)
      (c2 := 0) (c3 := C) (by norm_num) (by norm_num) (hbc.continuousOn.mul (hcont_pow 3))
      fun q hq ↦ ?_
    have hr := ((mem_meridionalHalfPlane_iff q).mp hq).le
    have hC_nn : 0 ≤ C := by positivity
    have hb_nn : 0 ≤ bound q := by dsimp only [bound]; positivity
    rw [abs_of_nonneg (mul_nonneg hb_nn (Real.rpow_nonneg hr _))]; dsimp only [bound]; linarith
  have hbound : ∀ᵐ q ∂(meridionalMeasure 3), ∀ t ∈ Metric.ball (1 : ℝ) (1 / 2),
      ‖(3 / 2 : ℝ) * |heatSwirlRate 1 t q| ^ ((3 / 2 : ℝ) - 2) * heatSwirlRate 1 t q *
        deriv (fun s ↦ heatSwirlRate 1 s q) t‖ ≤ bound q :=
    Filter.Eventually.of_forall fun q t ht_ball ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht_ball
      have ht_lo : (1 / 2 : ℝ) < t := by linarith
      have ht_pos : 0 < t := by linarith
      have hF_pos := heatSwirlRate_pos (ν := 1) ht_pos q
      rw [(hasDerivAt_heatSwirlRate_t zero_lt_one ht_pos q).deriv, Real.norm_eq_abs]
      have hpow : heatSwirlRate 1 t q ^ ((3 / 2 : ℝ) - 2) * heatSwirlRate 1 t q *
          heatSwirlRate 1 t q = heatSwirlRate 1 t q ^ (3 / 2 : ℝ) := by
        calc heatSwirlRate 1 t q ^ ((3 / 2 : ℝ) - 2) * heatSwirlRate 1 t q * heatSwirlRate 1 t q
            = heatSwirlRate 1 t q ^ ((3 / 2 : ℝ) - 2) * heatSwirlRate 1 t q ^ (1 : ℝ) *
                heatSwirlRate 1 t q ^ (1 : ℝ) := by simp
          _ = heatSwirlRate 1 t q ^ (((3 / 2 : ℝ) - 2) + 1 + 1) := by
                rw [← Real.rpow_add hF_pos, ← Real.rpow_add hF_pos]
          _ = _ := by congr 1; ring
      have hrew : (3 / 2 : ℝ) * |heatSwirlRate 1 t q| ^ ((3 / 2 : ℝ) - 2) * heatSwirlRate 1 t q *
          ((-(5 / (2 * t)) + (q.1 ^ 2 + q.2 ^ 2) / (4 * 1 * t ^ 2)) * heatSwirlRate 1 t q) =
          (3 / 2 : ℝ) * (-(5 / (2 * t)) + (q.1 ^ 2 + q.2 ^ 2) / (4 * t ^ 2)) *
            heatSwirlRate 1 t q ^ (3 / 2 : ℝ) := by rw [abs_of_pos hF_pos, ← hpow]; ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_pos (Real.rpow_pos_of_pos hF_pos _)]
      have hcoeff : |-(5 / (2 * t)) + (q.1 ^ 2 + q.2 ^ 2) / (4 * t ^ 2)| ≤
          5 + q.1 ^ 2 + q.2 ^ 2 := by
        have h1 : |-(5 / (2 * t))| ≤ 5 := by
          rw [abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; linarith
        have h2 : |(q.1 ^ 2 + q.2 ^ 2) / (4 * t ^ 2)| ≤ q.1 ^ 2 + q.2 ^ 2 := by
          rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
          have ht2 : 1 ≤ 4 * t ^ 2 := by nlinarith
          nlinarith [sq_nonneg q.1, sq_nonneg q.2]
        linarith [abs_add_le (-(5 / (2 * t))) ((q.1 ^ 2 + q.2 ^ 2) / (4 * t ^ 2))]
      have hF_le : heatSwirlRate 1 t q ^ (3 / 2 : ℝ) ≤
          ((1 / 2 : ℝ) ^ (-(5 / 2 : ℝ))) ^ (3 / 2 : ℝ) *
            Real.exp (-(1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
        rw [heatSwirlRate_apply,
          Real.mul_rpow (Real.rpow_pos_of_pos ht_pos _).le (Real.exp_pos _).le, ← Real.exp_mul]
        refine mul_le_mul
          (Real.rpow_le_rpow (Real.rpow_pos_of_pos ht_pos _).le
            (Real.rpow_le_rpow_of_nonpos (by norm_num) ht_lo.le (by norm_num)) (by norm_num))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
        have hdiv : (q.1 ^ 2 + q.2 ^ 2) / 6 ≤ (q.1 ^ 2 + q.2 ^ 2) / (4 * 1 * t) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        rw [neg_div]; linarith
      simpa only [bound, C, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left (mul_le_mul hcoeff hF_le (Real.rpow_pos_of_pos hF_pos _).le
          (by positivity : 0 ≤ 5 + q.1 ^ 2 + q.2 ^ 2)) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hr_lim : ∀ (l : Filter ℝ), (∀ z : ℝ, Tendsto (fun r ↦
      |heatSwirlRate 1 1 (r, z)| ^ (3 / 2 : ℝ) * r ^ ((5 : ℝ) - 1)) l (𝓝 0)) →
      (∀ᶠ r in l, 0 < r) →
      ∀ᵐ z : ℝ, Tendsto (fun r ↦ |heatSwirlRate 1 1 (r, z)| ^ ((3 / 2 : ℝ) - 1) *
        |partialRho (heatSwirlRate 1 1) (r, z)| * r ^ (3 : ℝ)) l (𝓝 0) := fun l hlim hpos ↦
    Filter.Eventually.of_forall fun z ↦ by
      have hsc : Tendsto (fun r ↦ (1 / 2 : ℝ) * (|heatSwirlRate 1 1 (r, z)| ^ (3 / 2 : ℝ) *
          r ^ ((5 : ℝ) - 1))) l (𝓝 0) := by simpa [mul_zero] using (hlim z).const_mul (1 / 2 : ℝ)
      refine hsc.congr' (hpos.mono fun r hr ↦ ?_)
      dsimp only
      rw [partialRho_heatSwirlRate zero_lt_one zero_lt_one (r, z), abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < r / (2 * 1 * 1)), hFp (r, z)]
      have hr4 : r * r ^ (3 : ℝ) = r ^ ((5 : ℝ) - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr]; congr 1; ring
      rw [← hFhalf (r, z), ← hr4]; ring
  have hlim5 := fun z ↦ heatSwirlRate_axis_boundary_limits (ν := 1) (t := 1) (α := 5)
    (p := 3 / 2) (β := 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) z
  have hlim3 := fun z ↦ heatSwirlRate_axis_boundary_limits (ν := 1) (t := 1) (α := 3)
    (p := 3 / 2) (β := 0) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) z
  have hdiff_rr : IntegrableOn (fun q ↦ |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
      |partialRho (partialRho (heatSwirlRate 1 1)) q| * q.1 ^ (3 : ℝ)) meridionalHalfPlane :=
    integrableOn_of_gaussian_poly_bound (b := 3 / 8) (s := 3) (c0 := 1 / 2) (c1 := 1 / 4)
      (c2 := 0) (c3 := 0) (by norm_num) (by norm_num)
      (by
        rw [funext (partialRho_partialRho_heatSwirlRate zero_lt_one zero_lt_one)]
        exact (hcont_half.mul ((((continuous_fst.pow 2).div_const _).sub continuous_const).mul
          hcd_F1.continuous).abs).continuousOn.mul (hcont_pow 3))
      fun q hq ↦ by
        have hr := ((mem_meridionalHalfPlane_iff q).mp hq).le
        rw [abs_of_nonneg (by positivity),
          partialRho_partialRho_heatSwirlRate zero_lt_one zero_lt_one q, abs_mul,
          show |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
            (|q.1 ^ 2 / (4 * 1 ^ 2 * 1 ^ 2) - 1 / (2 * 1 * 1)| * |heatSwirlRate 1 1 q|) *
            q.1 ^ (3 : ℝ) = |q.1 ^ 2 / (4 * 1 ^ 2 * 1 ^ 2) - 1 / (2 * 1 * 1)| * q.1 ^ (3 : ℝ) *
              Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) by rw [← hFhalf q]; ring,
          zero_mul, zero_mul, add_zero, add_zero]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (htri q.1) (Real.rpow_nonneg hr _)) (Real.exp_pos _).le
  have hdiff_r : IntegrableOn (fun q ↦ |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
      |partialRho (heatSwirlRate 1 1) q| * q.1 ^ ((3 : ℝ) - 1)) meridionalHalfPlane :=
    integrableOn_of_gaussian_poly_bound (b := 3 / 8) (s := 3) (c0 := 1 / 2) (c1 := 0)
      (c2 := 0) (c3 := 0) (by norm_num) (by norm_num)
      (by
        rw [funext (partialRho_heatSwirlRate zero_lt_one zero_lt_one)]
        exact (hcont_half.mul (((continuous_fst.div_const _).neg).mul
          hcd_F1.continuous).abs).continuousOn.mul (hcont_pow ((3 : ℝ) - 1)))
      fun q hq ↦ by
        have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
        rw [abs_of_nonneg (by positivity), partialRho_heatSwirlRate zero_lt_one zero_lt_one q,
          abs_mul, abs_neg, abs_of_pos (by positivity : 0 < q.1 / (2 * 1 * 1))]
        have hr3 : q.1 * q.1 ^ ((3 : ℝ) - 1) = q.1 ^ (3 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one q.1]
          rw [← Real.rpow_add hr]; congr 1; ring
        rw [show |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
            (q.1 / (2 * 1 * 1) * |heatSwirlRate 1 1 q|) * q.1 ^ ((3 : ℝ) - 1) =
            (1 / 2 : ℝ) * q.1 ^ (3 : ℝ) * Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) by
          rw [← hFhalf q, ← hr3]; ring]
        linarith
  have hdiff_zz : IntegrableOn (fun q ↦ |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
      |partialZ (partialZ (heatSwirlRate 1 1)) q| * q.1 ^ (3 : ℝ)) meridionalHalfPlane :=
    integrableOn_of_gaussian_poly_bound (b := 3 / 8) (s := 3) (c0 := 1 / 2) (c1 := 0)
      (c2 := 0) (c3 := 1 / 4) (by norm_num) (by norm_num)
      (by
        rw [funext (partialZ_partialZ_heatSwirlRate zero_lt_one zero_lt_one)]
        exact (hcont_half.mul ((((continuous_snd.pow 2).div_const _).sub continuous_const).mul
          hcd_F1.continuous).abs).continuousOn.mul (hcont_pow 3))
      fun q hq ↦ by
        have hr := ((mem_meridionalHalfPlane_iff q).mp hq).le
        rw [abs_of_nonneg (by positivity),
          partialZ_partialZ_heatSwirlRate zero_lt_one zero_lt_one q, abs_mul,
          show |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
            (|q.2 ^ 2 / (4 * 1 ^ 2 * 1 ^ 2) - 1 / (2 * 1 * 1)| * |heatSwirlRate 1 1 q|) *
            q.1 ^ (3 : ℝ) = |q.2 ^ 2 / (4 * 1 ^ 2 * 1 ^ 2) - 1 / (2 * 1 * 1)| * q.1 ^ (3 : ℝ) *
              Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) by rw [← hFhalf q]; ring,
          zero_mul, zero_mul, add_zero, add_zero]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (htri q.2) (Real.rpow_nonneg hr _)) (Real.exp_pos _).le
  have hdiff_z : IntegrableOn (fun q ↦ |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
      |partialZ (heatSwirlRate 1 1) q| * q.1 ^ (3 : ℝ)) meridionalHalfPlane :=
    integrableOn_of_gaussian_poly_bound (b := 3 / 8) (s := 3) (c0 := 0) (c1 := 0)
      (c2 := 1 / 2) (c3 := 0) (by norm_num) (by norm_num)
      (by
        rw [funext (partialZ_heatSwirlRate zero_lt_one zero_lt_one)]
        exact (hcont_half.mul (((continuous_snd.div_const _).neg).mul
          hcd_F1.continuous).abs).continuousOn.mul (hcont_pow 3))
      fun q hq ↦ by
        have hr := ((mem_meridionalHalfPlane_iff q).mp hq).le
        rw [abs_of_nonneg (by positivity), partialZ_heatSwirlRate zero_lt_one zero_lt_one q,
          abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 * 1 * 1),
          show |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 1) *
            (|q.2| / (2 * 1 * 1) * |heatSwirlRate 1 1 q|) * q.1 ^ (3 : ℝ) =
            (1 / 2 : ℝ) * |q.2| * q.1 ^ (3 : ℝ) * Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))
            by rw [← hFhalf q]; ring]
        linarith
  have hdiff_g : IntegrableOn (fun q ↦ gradSq2D (halfPower (3 / 2) (heatSwirlRate 1 1)) q *
      q.1 ^ (3 : ℝ)) meridionalHalfPlane :=
    integrableOn_of_gaussian_poly_bound (b := 3 / 8) (s := 3) (c0 := 0) (c1 := 9 / 64)
      (c2 := 0) (c3 := 9 / 64) (by norm_num) (by norm_num)
      (by
        rw [show (fun q : ℝ × ℝ ↦ gradSq2D (halfPower (3 / 2) (heatSwirlRate 1 1)) q *
            q.1 ^ (3 : ℝ)) = fun q : ℝ × ℝ ↦
            ((-(3 / 8 : ℝ) * q.1 * Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))) ^ 2 +
              (-(3 / 8 : ℝ) * q.2 * Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))) ^ 2) *
              q.1 ^ (3 : ℝ) by ext q; rw [gradSq2D_apply, hHr q, hHz q]]
        exact (by fun_prop : Continuous _).continuousOn.mul (hcont_pow 3))
      fun q hq ↦ by
        have hr := ((mem_meridionalHalfPlane_iff q).mp hq).le
        have hexp : Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) ^ 2 =
            Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [abs_of_nonneg (mul_nonneg (gradSq2D_nonneg _ q) (Real.rpow_nonneg hr _)),
          gradSq2D_apply, hHr q, hHz q,
          show ((-(3 / 8 : ℝ) * q.1 * Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))) ^ 2 +
            (-(3 / 8 : ℝ) * q.2 * Real.exp (-(3 / 16 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))) ^ 2) *
            q.1 ^ (3 : ℝ) = (9 / 64 * q.1 ^ 2 + 9 / 64 * q.2 ^ 2) * q.1 ^ (3 : ℝ) *
              Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) by rw [← hexp]; ring]
        linarith
  have hdiff_m2 : IntegrableOn (fun q ↦ |heatSwirlRate 1 1 q| ^ (3 / 2 : ℝ) * q.1 ^ ((3 : ℝ) - 2))
      meridionalHalfPlane :=
    integrableOn_of_gaussian_poly_bound (b := 3 / 8) (s := 1) (c0 := 1) (c1 := 0) (c2 := 0)
      (c3 := 0) (by norm_num) (by norm_num) (hcont_Fp.continuousOn.mul (hcont_pow ((3 : ℝ) - 2)))
      fun q hq ↦ by
        have hr := ((mem_meridionalHalfPlane_iff q).mp hq).le
        rw [abs_of_nonneg (by positivity), hFp q, show (3 : ℝ) - 2 = 1 by norm_num]; linarith
  have hmeas' : AEStronglyMeasurable (fun q ↦ |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 2) *
      heatSwirlRate 1 1 q * deriv (fun s ↦ heatSwirlRate 1 s q) 1) (meridionalMeasure 3) := by
    have heq : (fun q : ℝ × ℝ ↦ |heatSwirlRate 1 1 q| ^ ((3 / 2 : ℝ) - 2) *
        heatSwirlRate 1 1 q * deriv (fun s ↦ heatSwirlRate 1 s q) 1) =
        fun q : ℝ × ℝ ↦ (-(5 / 2 : ℝ) + (q.1 ^ 2 + q.2 ^ 2) / 4) *
          Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
      ext q
      rw [(hasDerivAt_heatSwirlRate_t zero_lt_one zero_lt_one q).deriv,
        hF1 q, abs_of_pos (Real.exp_pos _)]
      have hexp : (Real.exp (-(1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2))) ^ ((3 / 2 : ℝ) - 2) *
          Real.exp (-(1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) *
          Real.exp (-(1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) =
          Real.exp (-(3 / 8 : ℝ) * (q.1 ^ 2 + q.2 ^ 2)) := by
        rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← hexp]; ring
    rw [heq]; exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hid := swirl_weighted_energy_identity (α := 3) (p := 3 / 2) (ν := 1) (t₀ := 1)
    (ε := 1 / 2) (uR := fun _ ↦ 0) (uZ := fun _ ↦ 0) (F := heatSwirlRate 1) (bound := bound)
    (by norm_num) (by norm_num) (differentiableOn_const _) (differentiableOn_const _)
    (hcd_F1.contDiffOn.of_le (by simp))
    (fun q _ ↦ by rw [isAxisymmetricDivergenceFreeAt_iff]; simp [partialRho_def, partialZ_def])
    (fun q hq ↦ heatSwirlRate_satisfiesSwirlEqAt zero_lt_one zero_lt_one hq)
    (Filter.Eventually.of_forall fun t ↦ ((contDiff_heatSwirlRate 1 t).continuous.abs.rpow_const
      (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).aestronglyMeasurable)
    ((integrable_meridionalMeasure_iff 3 _).mpr hF_int_on) hmeas' hbound_int hbound
    (Filter.Eventually.of_forall fun q t ht_ball ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht_ball
      exact (hasDerivAt_heatSwirlRate_t zero_lt_one (by linarith) q).differentiableAt.hasDerivAt)
    (by simp [partialRho_def]) (by simp) (by simp) (by simp) (by simp [partialZ_def]) (by simp)
    (Filter.Eventually.of_forall fun _ ↦ by simp) (Filter.Eventually.of_forall fun _ ↦ by simp)
    hdiff_rr hdiff_r hdiff_zz hdiff_z hdiff_g hdiff_m2
    (hr_lim (𝓝[>] 0) (fun z ↦ (hlim5 z).1) self_mem_nhdsWithin)
    (hr_lim atTop (fun z ↦ (hlim5 z).2.1) (eventually_gt_atTop (0 : ℝ)))
    (Filter.Eventually.of_forall fun z ↦ (hlim3 z).1)
    (Filter.Eventually.of_forall fun z ↦ (hlim3 z).2.1)
  have hzero_rhs : ∫ q, radialStrain (fun _ ↦ 0) q * |heatSwirlRate 1 1 q| ^ (3 / 2 : ℝ)
      ∂(meridionalMeasure 3) = 0 := by simp [radialStrain_apply]
  rw [hzero_rhs] at hid
  exact ⟨henergy_pos, by linarith [hid]⟩

/-! ### Construction 2: Compactly Supported Divergence-Free Active-Strain Axisymmetric Flow -/

private lemma sc_add {f g : ℝ × ℝ → ℝ}
    (hf : IsSmoothCompactMeridional f) (hg : IsSmoothCompactMeridional g) :
    IsSmoothCompactMeridional (fun q ↦ f q + g q) :=
  (isSmoothCompactMeridional_iff _).mpr ⟨hf.contDiff.add hg.contDiff,
    hf.hasCompactSupport.add hg.hasCompactSupport,
    Subset.trans (tsupport_add (f := f) (g := g))
      (union_subset hf.tsupport_subset hg.tsupport_subset)⟩

private lemma sc_sub {f g : ℝ × ℝ → ℝ}
    (hf : IsSmoothCompactMeridional f) (hg : IsSmoothCompactMeridional g) :
    IsSmoothCompactMeridional (fun q ↦ f q - g q) :=
  (isSmoothCompactMeridional_iff _).mpr ⟨hf.contDiff.sub hg.contDiff,
    hf.hasCompactSupport.sub hg.hasCompactSupport,
    Subset.trans (tsupport_sub (f := f) (g := g))
      (union_subset hf.tsupport_subset hg.tsupport_subset)⟩

private lemma sc_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : IsSmoothCompactMeridional f) :
    IsSmoothCompactMeridional (fun q ↦ c * f q) :=
  (isSmoothCompactMeridional_iff _).mpr ⟨contDiff_const.mul hf.contDiff,
    hf.hasCompactSupport.mul_left,
    Subset.trans (tsupport_mul_subset_right (f := fun _ ↦ c) (g := f)) hf.tsupport_subset⟩

private lemma sc_mul_cd {g f : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : IsSmoothCompactMeridional f) :
    IsSmoothCompactMeridional (fun q ↦ g q * f q) :=
  (isSmoothCompactMeridional_iff _).mpr ⟨hg.mul hf.contDiff, hf.hasCompactSupport.mul_left,
    Subset.trans (tsupport_mul_subset_right (f := g) (g := f)) hf.tsupport_subset⟩

private lemma sc_div_fst {f : ℝ × ℝ → ℝ} (hf : IsSmoothCompactMeridional f) :
    IsSmoothCompactMeridional (fun q ↦ f q / q.1) := by
  rw [isSmoothCompactMeridional_iff]
  refine ⟨contDiff_iff_contDiffAt.mpr fun q ↦ ?_, hf.hasCompactSupport.mul_right,
    Subset.trans (tsupport_mul_subset_left (f := f) (g := fun x ↦ x.1⁻¹)) hf.tsupport_subset⟩
  by_cases hq : q ∈ meridionalHalfPlane
  · exact hf.contDiff.contDiffAt.div contDiff_fst.contDiffAt
      ((mem_meridionalHalfPlane_iff q).mp hq).ne'
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hq (hf.tsupport_subset hmem)).mono
        fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_div])

private lemma sc_lap5 {f : ℝ × ℝ → ℝ} (hf : IsSmoothCompactMeridional f) :
    IsSmoothCompactMeridional (besselLaplacian5 f) := by
  rw [show besselLaplacian5 f = fun q ↦ (partialRho (partialRho f) q +
      3 * (partialRho f q / q.1)) + partialZ (partialZ f) q from by
    ext q; rw [besselLaplacian5_apply]; ring]
  exact sc_add (sc_add hf.partialRho_mem.partialRho_mem
    (sc_const_mul 3 (sc_div_fst hf.partialRho_mem))) hf.partialZ_mem.partialZ_mem

private lemma sc_gradSq {f : ℝ × ℝ → ℝ} (hf : IsSmoothCompactMeridional f) :
    IsSmoothCompactMeridional (gradSq2D f) := by
  rw [show gradSq2D f = fun q ↦ partialRho f q * partialRho f q + partialZ f q * partialZ f q from
    by ext q; rw [gradSq2D_apply, sq, sq]]
  exact sc_add (hf.partialRho_mem.mul hf.partialRho_mem) (hf.partialZ_mem.mul hf.partialZ_mem)

private lemma sc_circ {f : ℝ × ℝ → ℝ} (hf : IsSmoothCompactMeridional f) :
    IsSmoothCompactMeridional (swirlCirculation f) := by
  rw [funext (swirlCirculation_apply f)]; exact sc_mul_cd (contDiff_fst.pow 2) hf

private lemma sc_strain {f : ℝ × ℝ → ℝ} (hf : IsSmoothCompactMeridional f) :
    IsSmoothCompactMeridional (radialStrain f) := by
  rw [funext (radialStrain_apply f)]; exact sc_div_fst hf

private lemma sc_lim {h : ℝ × ℝ → ℝ} (hh : IsSmoothCompactMeridional h) (f : ℝ → ℝ → ℝ)
    (hf0 : ∀ z r, h (r, z) = 0 → f z r = 0) :
    (∀ᵐ z : ℝ, Tendsto (f z) (𝓝[>] 0) (𝓝 0)) ∧ (∀ᵐ z : ℝ, Tendsto (f z) atTop (𝓝 0)) := by
  have hev : ∀ z, (∀ᶠ r in 𝓝[>] (0 : ℝ), h (r, z) = 0) ∧ (∀ᶠ r in atTop, h (r, z) = 0) :=
    fun z ↦ by
      obtain ⟨_, hcs, hts⟩ := hh.slice_r z
      have h0 : (0 : ℝ) ∉ tsupport (fun r ↦ h (r, z)) := fun hm ↦ absurd (hts hm) (lt_irrefl 0)
      rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hcs
      exact ⟨(notMem_tsupport_iff_eventuallyEq.mp h0).filter_mono nhdsWithin_le_nhds,
        hcs.filter_mono atTop_le_cocompact⟩
  exact ⟨Filter.Eventually.of_forall fun z ↦
      tendsto_const_nhds.congr' ((hev z).1.mono fun r hr ↦ (hf0 z r hr).symm),
    Filter.Eventually.of_forall fun z ↦
      tendsto_const_nhds.congr' ((hev z).2.mono fun r hr ↦ (hf0 z r hr).symm)⟩

private lemma continuous_signed_rpow {p : ℝ} (hp : 2 ≤ p) :
    Continuous (fun x : ℝ ↦ |x| ^ (p - 2) * x) := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [show (fun x : ℝ ↦ |x| ^ ((2 : ℝ) - 2) * x) = id from by ext x; simp]; exact continuous_id
  · exact (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id

private lemma sc_int_zero {h F : ℝ × ℝ → ℝ} (hh : IsSmoothCompactMeridional h)
    (hF_cont : Continuous F) (hF0 : ∀ q, h q = 0 → F q = 0) (γ : ℝ) :
    IntegrableOn (fun q ↦ F q * q.1 ^ γ) meridionalHalfPlane := by
  have hts : tsupport F ⊆ tsupport h :=
    closure_mono fun q hq ↦ by rw [Function.mem_support] at hq ⊢; exact fun h0 ↦ hq (hF0 q h0)
  exact integrableOn_mul_rpow_of_tsupport_subset hF_cont
    (hh.hasCompactSupport.of_isClosed_subset isClosed_closure hts)
    (Subset.trans hts hh.tsupport_subset) γ

private lemma sc_int_rpow {p : ℝ} (hp : 1 < p) {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (γ : ℝ) :
    IntegrableOn (fun q ↦ |h q| ^ p * q.1 ^ γ) meridionalHalfPlane :=
  sc_int_zero hh (hh.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith))
    (fun q h0 ↦ by rw [h0, abs_zero, Real.zero_rpow (by linarith)]) γ

private lemma sc_int_mul_rpow {p : ℝ} (hp : 1 < p) {h g : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (hg : Continuous g) (γ : ℝ) :
    IntegrableOn (fun q ↦ g q * |h q| ^ p * q.1 ^ γ) meridionalHalfPlane :=
  sc_int_zero hh (F := fun q ↦ g q * |h q| ^ p)
    (hg.mul (hh.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)))
    (fun q h0 ↦ by rw [h0, abs_zero, Real.zero_rpow (by linarith), mul_zero]) γ

private lemma sc_int_signed {p : ℝ} (hp : 2 ≤ p) {h g1 g2 : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (hg1 : Continuous g1) (hg2 : Continuous g2) (γ : ℝ) :
    IntegrableOn (fun q ↦ g1 q * (|h q| ^ (p - 2) * h q * g2 q) * q.1 ^ γ) meridionalHalfPlane :=
  sc_int_zero hh (F := fun q ↦ g1 q * (|h q| ^ (p - 2) * h q * g2 q))
    (hg1.mul (((continuous_signed_rpow hp).comp hh.contDiff.continuous).mul hg2))
    (fun q h0 ↦ by rw [h0, mul_zero, zero_mul, mul_zero]) γ

private lemma sc_int_pred {p : ℝ} (hp : 1 < p) {h g : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (hg : Continuous g) (γ : ℝ) :
    IntegrableOn (fun q ↦ |h q| ^ (p - 1) * |g q| * q.1 ^ γ) meridionalHalfPlane :=
  sc_int_zero hh (F := fun q ↦ |h q| ^ (p - 1) * |g q|)
    ((hh.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hg.abs)
    (fun q h0 ↦ by rw [h0, abs_zero, Real.zero_rpow (by linarith), zero_mul]) γ

private lemma sc_int_gradSq_halfPower {p : ℝ} (hp : 2 ≤ p) {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (γ : ℝ) :
    IntegrableOn (fun q ↦ gradSq2D (halfPower p h) q * q.1 ^ γ) meridionalHalfPlane := by
  have hp1 : 1 < p := by linarith
  have hae := gradSq2D_halfPower_ae_eq hp1 (hh.contDiff.contDiffOn.of_le (by simp))
  have hgrad := sc_gradSq hh
  have hcpow : Continuous (fun q ↦ |h q| ^ (p - 2)) := by
    rcases eq_or_lt_of_le hp with rfl | hgt
    · rw [show (fun q ↦ |h q| ^ ((2 : ℝ) - 2)) = fun _ ↦ (1 : ℝ) from by ext q; simp]
      exact continuous_const
    · exact hh.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hrhs := sc_int_zero hgrad (F := fun q ↦ (p ^ 2 / 4) * |h q| ^ (p - 2) * gradSq2D h q)
    ((continuous_const.mul hcpow).mul hgrad.contDiff.continuous)
    (fun q h0 ↦ by rw [h0, mul_zero]) γ
  refine hrhs.congr (hae.mono fun q hq ↦ ?_)
  dsimp only
  have hp_ne : p ≠ 0 := by linarith
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hsol : gradSq2D (halfPower p h) q = (p ^ 2 / 4) * |h q| ^ (p - 2) * gradSq2D h q := by
    have h1 := congrArg (fun x ↦ (p ^ 2 / (4 * (p - 1))) * x) hq
    have hlhs : p ^ 2 / (4 * (p - 1)) * (4 * (p - 1) / p ^ 2 * gradSq2D (halfPower p h) q) =
        gradSq2D (halfPower p h) q := by field_simp [hp_ne, hp1_ne]
    have hrhs' : p ^ 2 / (4 * (p - 1)) * ((p - 1) * |h q| ^ (p - 2) * gradSq2D h q) =
        p ^ 2 / 4 * |h q| ^ (p - 2) * gradSq2D h q := by field_simp [hp1_ne]
    linarith
  rw [hsol]

/-- Smooth compactly supported radial velocity component $u^r(r, z) = -r\,\chi(r)\,\eta'(z)$
derived from the axisymmetric stream function $\psi(r, z) = r^2 \chi(r) \eta(z)$ with
$\chi = h_4$ (at $\alpha = 3$) and axial plateau $\eta$. -/
def witnessUR (q : ℝ × ℝ) : ℝ :=
  -q.1 * (radialHardyExtremizer 3 4 q.1 * deriv axialPlateau q.2)

@[simp, grind =]
lemma witnessUR_apply (q : ℝ × ℝ) :
    witnessUR q = -q.1 * (radialHardyExtremizer 3 4 q.1 * deriv axialPlateau q.2) := by
  rfl

/-- Smooth compactly supported axial velocity component
$u^z(r, z) = (2\,\chi(r) + r\,\chi'(r))\,\eta(z)$ paired with `witnessUR`. -/
def witnessUZ (q : ℝ × ℝ) : ℝ :=
  (2 * radialHardyExtremizer 3 4 q.1 + q.1 * deriv (radialHardyExtremizer 3 4) q.1) *
    axialPlateau q.2

@[simp, grind =]
lemma witnessUZ_apply (q : ℝ × ℝ) :
    witnessUZ q =
      (2 * radialHardyExtremizer 3 4 q.1 + q.1 * deriv (radialHardyExtremizer 3 4) q.1) *
        axialPlateau q.2 := by
  rfl

/-- `witnessUR` lies in $C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem witnessUR_isSmoothCompactMeridional : IsSmoothCompactMeridional witnessUR := by
  have heq : witnessUR = fun q ↦ -q.1 * partialZ (hardyNearExtremizer 3 4 1) q := by
    ext q; rw [witnessUR_apply, partialZ_hardyNearExtremizer]
    rw [show (fun y : ℝ ↦ axialPlateau (y / 1)) = axialPlateau from by ext y; simp]
  rw [heq]
  exact sc_mul_cd contDiff_fst.neg
    (isSmoothCompactMeridional_hardyNearExtremizer le_rfl zero_lt_one).partialZ_mem

/-- `witnessUZ` lies in $C_c^\infty((0, \infty) \times \mathbb{R})$. -/
theorem witnessUZ_isSmoothCompactMeridional : IsSmoothCompactMeridional witnessUZ := by
  have heq : witnessUZ = fun q ↦
      2 * hardyNearExtremizer 3 4 1 q + q.1 * partialRho (hardyNearExtremizer 3 4 1) q := by
    ext q; rw [witnessUZ_apply, hardyNearExtremizer_def, partialRho_hardyNearExtremizer]; simp; ring
  rw [heq]
  have hH := isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one
  exact sc_add (sc_const_mul 2 hH) (sc_mul_cd contDiff_fst hH.partialRho_mem)

/-- The meridional velocity field `(witnessUR, witnessUZ)` is axisymmetrically divergence-free at
every point of $(0, \infty) \times \mathbb{R}$. -/
theorem witnessVelocity_isAxisymmetricDivergenceFreeAt {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane) :
    IsAxisymmetricDivergenceFreeAt witnessUR witnessUZ q := by
  have hr : q.1 ≠ 0 := ((mem_meridionalHalfPlane_iff q).mp hq).ne'
  have hχ := (contDiff_radialHardyExtremizer 3 4).differentiable (by simp) q.1
  have hη := contDiff_axialPlateau.differentiable (by simp) q.2
  have hpr : partialRho witnessUR q =
      -(radialHardyExtremizer 3 4 q.1 + q.1 * deriv (radialHardyExtremizer 3 4) q.1) *
        deriv axialPlateau q.2 := by
    rw [partialRho_def, show (fun r : ℝ ↦ witnessUR (r, q.2)) =
        fun r : ℝ ↦ (-r * radialHardyExtremizer 3 4 r) * deriv axialPlateau q.2 from by
      ext r; rw [witnessUR_apply]; ring]
    have h1 : HasDerivAt (fun r : ℝ ↦ -r * radialHardyExtremizer 3 4 r)
        (-(radialHardyExtremizer 3 4 q.1 + q.1 * deriv (radialHardyExtremizer 3 4) q.1)) q.1 := by
      convert (hasDerivAt_neg q.1).fun_mul hχ.hasDerivAt using 1; ring
    exact (h1.mul_const (deriv axialPlateau q.2)).deriv
  have hpz : partialZ witnessUZ q =
      (2 * radialHardyExtremizer 3 4 q.1 + q.1 * deriv (radialHardyExtremizer 3 4) q.1) *
        deriv axialPlateau q.2 := by
    rw [partialZ_def, show (fun z : ℝ ↦ witnessUZ (q.1, z)) = fun z : ℝ ↦
        (2 * radialHardyExtremizer 3 4 q.1 + q.1 * deriv (radialHardyExtremizer 3 4) q.1) *
          axialPlateau z from funext fun z ↦ witnessUZ_apply (q.1, z)]
    exact (hη.hasDerivAt.const_mul _).deriv
  rw [isAxisymmetricDivergenceFreeAt_iff, hpr, hpz, witnessUR_apply]
  field_simp [hr]; ring

/-- The velocity field `witnessUR` has strictly non-degenerate radial strain
$U = u^r / r \not\equiv 0$ inside $(0, \infty) \times \mathbb{R}$. -/
theorem witnessVelocity_radialStrain_nondegenerate :
    ∃ q ∈ meridionalHalfPlane, radialStrain witnessUR q ≠ 0 := by
  have hex_z : ∃ z : ℝ, deriv axialPlateau z ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∫ z : ℝ, deriv axialPlateau z ^ 2 = 0 := by simp [hall]
    linarith [axialPlateau_deriv_sq_integral_pos]
  obtain ⟨z, hz⟩ := hex_z
  refine ⟨(2, z), by rw [mem_meridionalHalfPlane_iff]; norm_num, ?_⟩
  rw [radialStrain_apply, witnessUR_apply]
  have hχ2 : radialHardyExtremizer 3 4 2 = (2 : ℝ) ^ (-(((3 : ℝ) - 1) / 2)) :=
    radialHardyExtremizer_eq_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [show -(2 : ℝ) * (radialHardyExtremizer 3 4 2 * deriv axialPlateau z) / 2 =
      -(radialHardyExtremizer 3 4 2 * deriv axialPlateau z) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero (by rw [hχ2]; exact (Real.rpow_pos_of_pos (by norm_num) _).ne')
    hz)

/-- Smooth compactly supported swirl-rate evolution solving the swirl-rate PDE at $t_0 = 0$ with
initial profile $F_0 = H_{4, 1}$ and active meridional velocity $\varepsilon(u^r, u^z)$. -/
def witnessF (ν ε : ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  hardyNearExtremizer 3 4 1 q +
    t * (ν * besselLaplacian5 (hardyNearExtremizer 3 4 1) q -
      (ε * witnessUR q) * partialRho (hardyNearExtremizer 3 4 1) q -
      (ε * witnessUZ q) * partialZ (hardyNearExtremizer 3 4 1) q -
      2 * radialStrain (fun x ↦ ε * witnessUR x) q * hardyNearExtremizer 3 4 1 q)

@[simp, grind =]
lemma witnessF_apply (ν ε : ℝ) (t : ℝ) (q : ℝ × ℝ) :
    witnessF ν ε t q =
      hardyNearExtremizer 3 4 1 q +
        t * (ν * besselLaplacian5 (hardyNearExtremizer 3 4 1) q -
          (ε * witnessUR q) * partialRho (hardyNearExtremizer 3 4 1) q -
          (ε * witnessUZ q) * partialZ (hardyNearExtremizer 3 4 1) q -
          2 * radialStrain (fun x ↦ ε * witnessUR x) q * hardyNearExtremizer 3 4 1 q) := by
  rfl

/-- Smooth compactly supported vorticity-ratio evolution solving the vorticity-ratio PDE at
$t_0 = 0$ with initial profile $G_0 = H_{4, 1}$, active velocity $\varepsilon(u^r, u^z)$, and
swirl forcing $\partial_z(F^2)$. -/
def witnessG (ν ε : ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  hardyNearExtremizer 3 4 1 q +
    t * (ν * besselLaplacian5 (hardyNearExtremizer 3 4 1) q -
      (ε * witnessUR q) * partialRho (hardyNearExtremizer 3 4 1) q -
      (ε * witnessUZ q) * partialZ (hardyNearExtremizer 3 4 1) q +
      partialZ (fun x ↦ hardyNearExtremizer 3 4 1 x ^ 2) q)

@[simp, grind =]
lemma witnessG_apply (ν ε : ℝ) (t : ℝ) (q : ℝ × ℝ) :
    witnessG ν ε t q =
      hardyNearExtremizer 3 4 1 q +
        t * (ν * besselLaplacian5 (hardyNearExtremizer 3 4 1) q -
          (ε * witnessUR q) * partialRho (hardyNearExtremizer 3 4 1) q -
          (ε * witnessUZ q) * partialZ (hardyNearExtremizer 3 4 1) q +
          partialZ (fun x ↦ hardyNearExtremizer 3 4 1 x ^ 2) q) := by
  rfl

private def witnessFRhs (ν ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  ν * besselLaplacian5 (hardyNearExtremizer 3 4 1) q -
    (ε * witnessUR q) * partialRho (hardyNearExtremizer 3 4 1) q -
    (ε * witnessUZ q) * partialZ (hardyNearExtremizer 3 4 1) q -
    2 * radialStrain (fun x ↦ ε * witnessUR x) q * hardyNearExtremizer 3 4 1 q

private def witnessGRhs (ν ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  ν * besselLaplacian5 (hardyNearExtremizer 3 4 1) q -
    (ε * witnessUR q) * partialRho (hardyNearExtremizer 3 4 1) q -
    (ε * witnessUZ q) * partialZ (hardyNearExtremizer 3 4 1) q +
    partialZ (fun x ↦ hardyNearExtremizer 3 4 1 x ^ 2) q

private lemma witnessF_eq_affine (ν ε t : ℝ) (q : ℝ × ℝ) :
    witnessF ν ε t q = hardyNearExtremizer 3 4 1 q + t * witnessFRhs ν ε q := rfl

private lemma witnessG_eq_affine (ν ε t : ℝ) (q : ℝ × ℝ) :
    witnessG ν ε t q = hardyNearExtremizer 3 4 1 q + t * witnessGRhs ν ε q := rfl

private lemma witnessF_zero (ν ε : ℝ) : witnessF ν ε 0 = hardyNearExtremizer 3 4 1 := by
  ext q; rw [witnessF_eq_affine, zero_mul, add_zero]

private lemma witnessG_zero (ν ε : ℝ) : witnessG ν ε 0 = hardyNearExtremizer 3 4 1 := by
  ext q; rw [witnessG_eq_affine, zero_mul, add_zero]

private lemma sc_witnessF0 (ν ε : ℝ) : IsSmoothCompactMeridional (witnessF ν ε 0) := by
  rw [witnessF_zero]; exact isSmoothCompactMeridional_hardyNearExtremizer le_rfl zero_lt_one

private lemma sc_witnessG0 (ν ε : ℝ) : IsSmoothCompactMeridional (witnessG ν ε 0) := by
  rw [witnessG_zero]; exact isSmoothCompactMeridional_hardyNearExtremizer le_rfl zero_lt_one

private lemma sc_witnessFRhs (ν ε : ℝ) : IsSmoothCompactMeridional (witnessFRhs ν ε) := by
  have hF0 := isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one
  have huR := sc_const_mul ε witnessUR_isSmoothCompactMeridional
  have huZ := sc_const_mul ε witnessUZ_isSmoothCompactMeridional
  exact sc_sub (sc_sub (sc_sub (sc_const_mul ν (sc_lap5 hF0)) (huR.mul hF0.partialRho_mem))
    (huZ.mul hF0.partialZ_mem)) ((sc_const_mul 2 (sc_strain huR)).mul hF0)

private lemma sc_witnessGRhs (ν ε : ℝ) : IsSmoothCompactMeridional (witnessGRhs ν ε) := by
  have hF0 := isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one
  have huR := sc_const_mul ε witnessUR_isSmoothCompactMeridional
  have huZ := sc_const_mul ε witnessUZ_isSmoothCompactMeridional
  have hF0sq : IsSmoothCompactMeridional (fun x ↦ hardyNearExtremizer 3 4 1 x ^ 2) := by
    simpa [sq] using hF0.mul hF0
  exact sc_add (sc_sub (sc_sub (sc_const_mul ν (sc_lap5 hF0)) (huR.mul hF0.partialRho_mem))
    (huZ.mul hF0.partialZ_mem)) hF0sq.partialZ_mem

private lemma hasDerivAt_witnessF (ν ε t : ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ witnessF ν ε τ q) (witnessFRhs ν ε q) t := by
  rw [show (fun τ ↦ witnessF ν ε τ q) = fun τ ↦ hardyNearExtremizer 3 4 1 q +
      τ * witnessFRhs ν ε q from funext fun τ ↦ witnessF_eq_affine ν ε τ q]
  simpa using ((hasDerivAt_id t).mul_const (witnessFRhs ν ε q)).const_add
    (hardyNearExtremizer 3 4 1 q)

private lemma hasDerivAt_witnessG (ν ε t : ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ witnessG ν ε τ q) (witnessGRhs ν ε q) t := by
  rw [show (fun τ ↦ witnessG ν ε τ q) = fun τ ↦ hardyNearExtremizer 3 4 1 q +
      τ * witnessGRhs ν ε q from funext fun τ ↦ witnessG_eq_affine ν ε τ q]
  simpa using ((hasDerivAt_id t).mul_const (witnessGRhs ν ε q)).const_add
    (hardyNearExtremizer 3 4 1 q)

private lemma witnessG_meas (ν ε α t : ℝ) :
    AEStronglyMeasurable (witnessG ν ε t) (meridionalMeasure α) := by
  rw [funext (witnessG_eq_affine ν ε t)]
  exact ((isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one).contDiff.continuous.add
    (continuous_const.mul (sc_witnessGRhs ν ε).contDiff.continuous)).aestronglyMeasurable

private lemma witnessVelocity_scaled_divFree (ε : ℝ) {q : ℝ × ℝ} (hq : q ∈ meridionalHalfPlane) :
    IsAxisymmetricDivergenceFreeAt (fun x ↦ ε * witnessUR x) (fun x ↦ ε * witnessUZ x) q := by
  have hdiv := witnessVelocity_isAxisymmetricDivergenceFreeAt hq
  rw [isAxisymmetricDivergenceFreeAt_iff] at hdiv ⊢
  have hpr : partialRho (fun x ↦ ε * witnessUR x) q = ε * partialRho witnessUR q := by
    rw [partialRho_def]
    exact ((hasDerivAt_partialRho_slice
      (witnessUR_isSmoothCompactMeridional.contDiff.differentiable (by simp) q)).const_mul ε).deriv
  have hpz : partialZ (fun x ↦ ε * witnessUZ x) q = ε * partialZ witnessUZ q := by
    rw [partialZ_def]
    exact ((hasDerivAt_partialZ_slice
      (witnessUZ_isSmoothCompactMeridional.contDiff.differentiable (by simp) q)).const_mul ε).deriv
  rw [hpr, hpz, show ε * partialRho witnessUR q + ε * witnessUR q / q.1 + ε * partialZ witnessUZ q =
    ε * (partialRho witnessUR q + witnessUR q / q.1 + partialZ witnessUZ q) by ring, hdiv,
    mul_zero]

private lemma witnessF_swirlEnergy_pos (α : ℝ) {p : ℝ} (hp : 0 < p) :
    0 < swirlEnergy α p (hardyNearExtremizer 3 4 1) := by
  have hF0 := isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one
  have hcont_f : Continuous (fun q : ℝ × ℝ ↦ |hardyNearExtremizer 3 4 1 q| ^ p) :=
    hF0.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le
  rw [swirlEnergy_def, integral_meridionalMeasure_eq, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hpos20 : 0 < |hardyNearExtremizer 3 4 1 (2, 0)| ^ p * (2 : ℝ) ^ α := by
      have hval : hardyNearExtremizer 3 4 1 (2, 0) = (2 : ℝ) ^ (-(((3 : ℝ) - 1) / 2)) := by
        rw [hardyNearExtremizer_def, radialHardyExtremizer_eq_rpow (by norm_num) (by norm_num)
          (by norm_num), zero_div, axialPlateau_eq_one (by norm_num), mul_one]
      rw [hval, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      exact mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) _)
        (Real.rpow_pos_of_pos (by norm_num) _)
    have hcont_on : ContinuousOn (fun q : ℝ × ℝ ↦ |hardyNearExtremizer 3 4 1 q| ^ p * q.1 ^ α)
        meridionalHalfPlane := hcont_f.continuousOn.mul
      (continuousOn_fst.rpow_const fun q hq ↦ Or.inl ((mem_meridionalHalfPlane_iff q).mp hq).ne')
    have hopen := hcont_on.isOpen_inter_preimage isOpen_meridionalHalfPlane (isOpen_Ioi (a := 0))
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨(2, 0),
      by rw [mem_meridionalHalfPlane_iff]; norm_num, hpos20⟩)
      (measure_mono fun q ⟨hq1, hq2⟩ ↦ ⟨ne_of_gt hq2, hq1⟩)
  · exact ae_restrict_of_forall_mem measurableSet_meridionalHalfPlane fun q hq ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le _)
  · exact sc_int_zero hF0 hcont_f (fun q h0 ↦ by rw [h0, abs_zero, Real.zero_rpow hp.ne']) α

private lemma affine_abs_le {a b t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) :
    |a + t * b| ≤ |a| + |b| := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  calc |a + t * b| ≤ |a| + |t * b| := abs_add_le _ _
    _ = |a| + |t| * |b| := by rw [abs_mul]
    _ ≤ |a| + 1 * |b| := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))
    _ = |a| + |b| := by ring

private lemma witnessF_bound_int (ν ε α : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun q ↦ p * (|hardyNearExtremizer 3 4 1 q| + |witnessFRhs ν ε q|) ^ (p - 1) *
      |witnessFRhs ν ε q|) (meridionalMeasure α) := by
  have hF0 := isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one
  have hR := sc_witnessFRhs ν ε
  rw [integrable_meridionalMeasure_iff]
  exact sc_int_zero hR (F := fun q ↦ p * (|hardyNearExtremizer 3 4 1 q| +
      |witnessFRhs ν ε q|) ^ (p - 1) * |witnessFRhs ν ε q|)
    ((continuous_const.mul ((hF0.contDiff.continuous.abs.add
      hR.contDiff.continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith))).mul
      hR.contDiff.continuous.abs)
    (fun q h0 ↦ by rw [h0, abs_zero, mul_zero]) α

private lemma witnessF_bound_le (ν ε : ℝ) {p : ℝ} (hp : 2 ≤ p) (q : ℝ × ℝ)
    {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) :
    ‖p * |witnessF ν ε t q| ^ (p - 2) * witnessF ν ε t q *
        deriv (fun s ↦ witnessF ν ε s q) t‖ ≤
      p * (|hardyNearExtremizer 3 4 1 q| + |witnessFRhs ν ε q|) ^ (p - 1) *
        |witnessFRhs ν ε q| := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [(hasDerivAt_witnessF ν ε t q).deriv, Real.norm_eq_abs]
  have hpow : |witnessF ν ε t q| ^ (p - 2) * |witnessF ν ε t q| = |witnessF ν ε t q| ^ (p - 1) := by
    by_cases h0 : witnessF ν ε t q = 0
    · rw [h0, abs_zero, mul_zero, Real.zero_rpow hp1.ne']
    · conv_lhs => arg 2; rw [← Real.rpow_one |witnessF ν ε t q|]
      rw [← Real.rpow_add (abs_pos.mpr h0)]; congr 1; ring
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc p, hpow]
  have hF_le : |witnessF ν ε t q| ≤ |hardyNearExtremizer 3 4 1 q| + |witnessFRhs ν ε q| := by
    rw [witnessF_eq_affine]; exact affine_abs_le ht
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hF_le hp1.le) hp0) (abs_nonneg _)

private lemma witnessG_bound_int (ν ε α : ℝ) :
    Integrable (fun q ↦ (|hardyNearExtremizer 3 4 1 q| + |witnessGRhs ν ε q|) *
      |witnessGRhs ν ε q|) (meridionalMeasure α) := by
  have hF0 := isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one
  have hRG := sc_witnessGRhs ν ε
  rw [integrable_meridionalMeasure_iff]
  exact sc_int_zero hRG (F := fun q ↦ (|hardyNearExtremizer 3 4 1 q| +
      |witnessGRhs ν ε q|) * |witnessGRhs ν ε q|)
    ((hF0.contDiff.continuous.abs.add hRG.contDiff.continuous.abs).mul hRG.contDiff.continuous.abs)
    (fun q h0 ↦ by rw [h0, abs_zero, mul_zero]) α

private lemma witnessG_bound_le (ν ε : ℝ) (q : ℝ × ℝ) {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) :
    |witnessG ν ε t q * deriv (fun τ ↦ witnessG ν ε τ q) t| ≤
      (|hardyNearExtremizer 3 4 1 q| + |witnessGRhs ν ε q|) * |witnessGRhs ν ε q| := by
  rw [(hasDerivAt_witnessG ν ε t q).deriv, abs_mul]
  exact mul_le_mul_of_nonneg_right (by rw [witnessG_eq_affine]; exact affine_abs_le ht)
    (abs_nonneg _)

private lemma witnessF_swirl_core {ν ε α p : ℝ} (hp : 2 ≤ p) :
    (∀ q ∈ meridionalHalfPlane,
      SatisfiesSwirlEqAt ν (fun x ↦ ε * witnessUR x) (fun x ↦ ε * witnessUZ x)
        (witnessF ν ε) 0 q) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun q ↦ |witnessF ν ε t q| ^ p) (meridionalMeasure α)) ∧
    AEStronglyMeasurable (fun q ↦ |witnessF ν ε 0 q| ^ (p - 2) * witnessF ν ε 0 q *
      deriv (fun s ↦ witnessF ν ε s q) 0) (meridionalMeasure α) := by
  have hF0 := isSmoothCompactMeridional_hardyNearExtremizer (α := 3) (R := 4) (L := 1)
    le_rfl zero_lt_one
  have hR := sc_witnessFRhs ν ε
  refine ⟨fun q _ ↦ by
      rw [satisfiesSwirlEqAt_iff, (hasDerivAt_witnessF ν ε 0 q).deriv, witnessF_zero, witnessFRhs]
      ring,
    Filter.Eventually.of_forall fun t ↦
      ((hF0.contDiff.continuous.add (continuous_const.mul hR.contDiff.continuous)).abs.rpow_const
        fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable,
    ?_⟩
  rw [show (fun q ↦ |witnessF ν ε 0 q| ^ (p - 2) * witnessF ν ε 0 q *
      deriv (fun s ↦ witnessF ν ε s q) 0) =
      fun q ↦ (|hardyNearExtremizer 3 4 1 q| ^ (p - 2) * hardyNearExtremizer 3 4 1 q) *
        witnessFRhs ν ε q from by ext q; rw [witnessF_zero, (hasDerivAt_witnessF ν ε 0 q).deriv]]
  exact (((continuous_signed_rpow hp).comp hF0.contDiff.continuous).mul
    hR.contDiff.continuous).aestronglyMeasurable

/-- Joint intended-domain inhabitation of `swirl_weighted_energy_identity` at $t_0 = 0$ on the
compactly supported active-strain witness `(ε * witnessUR, ε * witnessUZ, witnessF ν ε)` for all
$\nu, \varepsilon, \alpha \in \mathbb{R}$ and $p \ge 2$, with strictly positive swirl energy. -/
theorem witness_joint_swirl_energy_identity {ν ε α p : ℝ} (hp : 2 ≤ p) :
    0 < swirlEnergy α p (witnessF ν ε 0) ∧
    (1 / p) * deriv (fun t ↦ swirlEnergy α p (witnessF ν ε t)) 0 +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (witnessF ν ε 0)) q ∂(meridionalMeasure α) +
        ν * ((3 - α) * (α - 1) / p) *
          ∫ q, halfPower p (witnessF ν ε 0) q ^ 2 ∂(meridionalMeasure (α - 2)) =
      ((α - (2 * p + 1)) / p) *
        ∫ q, radialStrain (fun x ↦ ε * witnessUR x) q * |witnessF ν ε 0 q| ^ p
          ∂(meridionalMeasure α) := by
  have hp1 : 1 < p := by linarith
  have hF0 := sc_witnessF0 ν ε
  have huR := sc_const_mul ε witnessUR_isSmoothCompactMeridional
  have huZ := sc_const_mul ε witnessUZ_isSmoothCompactMeridional
  obtain ⟨hpde, hmeas, hmeas'⟩ := witnessF_swirl_core (ν := ν) (ε := ε) (α := α) hp
  have hlim_u := sc_lim hF0 (fun z r ↦ (ε * witnessUR (r, z)) * |witnessF ν ε 0 (r, z)| ^ p * r ^ α)
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow (by linarith), mul_zero, zero_mul])
  have hlim_r := sc_lim hF0 (fun z r ↦ |witnessF ν ε 0 (r, z)| ^ (p - 1) *
    |partialRho (witnessF ν ε 0) (r, z)| * r ^ α)
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow (by linarith), zero_mul, zero_mul])
  have hlim_f := sc_lim hF0 (fun z r ↦ |witnessF ν ε 0 (r, z)| ^ p * r ^ (α - 1))
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow (by linarith), zero_mul])
  refine ⟨by rw [witnessF_zero]; exact witnessF_swirlEnergy_pos α (by linarith), ?_⟩
  exact swirl_weighted_energy_identity (α := α) (p := p) (ν := ν) (t₀ := 0) (ε := 1)
    (uR := fun x ↦ ε * witnessUR x) (uZ := fun x ↦ ε * witnessUZ x) (F := witnessF ν ε)
    hp1 zero_lt_one (huR.contDiff.differentiable (by simp)).differentiableOn
    (huZ.contDiff.differentiable (by simp)).differentiableOn
    (hF0.contDiff.contDiffOn.of_le (by simp))
    (fun q hq ↦ witnessVelocity_scaled_divFree ε hq) hpde hmeas
    ((integrable_meridionalMeasure_iff α _).mpr (sc_int_rpow hp1 hF0 α))
    hmeas' (witnessF_bound_int ν ε α hp)
    (Filter.Eventually.of_forall fun q t ht ↦ witnessF_bound_le ν ε hp q ht)
    (Filter.Eventually.of_forall fun q t _ ↦
      (hasDerivAt_witnessF ν ε t q).differentiableAt.hasDerivAt)
    (sc_int_mul_rpow hp1 hF0 huR.partialRho_mem.contDiff.continuous α)
    (sc_int_signed hp hF0 huR.contDiff.continuous hF0.partialRho_mem.contDiff.continuous α)
    (sc_int_mul_rpow hp1 hF0 huR.contDiff.continuous (α - 1))
    (sc_int_mul_rpow hp1 hF0 huZ.contDiff.continuous α)
    (sc_int_mul_rpow hp1 hF0 huZ.partialZ_mem.contDiff.continuous α)
    (sc_int_signed hp hF0 huZ.contDiff.continuous hF0.partialZ_mem.contDiff.continuous α)
    hlim_u.1 hlim_u.2
    (sc_int_pred hp1 hF0 hF0.partialRho_mem.partialRho_mem.contDiff.continuous α)
    (sc_int_pred hp1 hF0 hF0.partialRho_mem.contDiff.continuous (α - 1))
    (sc_int_pred hp1 hF0 hF0.partialZ_mem.partialZ_mem.contDiff.continuous α)
    (sc_int_pred hp1 hF0 hF0.partialZ_mem.contDiff.continuous α)
    (sc_int_gradSq_halfPower hp hF0 α) (sc_int_rpow hp1 hF0 (α - 2))
    hlim_r.1 hlim_r.2 hlim_f.1 hlim_f.2

private lemma witness_circ_dom (ν ε β : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ s ∈ 𝓝 (0 : ℝ),
      (∀ q ∈ meridionalHalfPlane, ∀ t ∈ s,
        DifferentiableAt ℝ (fun τ ↦ swirlCirculation (witnessF ν ε τ) q) t) ∧
      ∃ bound : ℝ × ℝ → ℝ, IntegrableOn (fun q ↦ bound q * q.1 ^ β) meridionalHalfPlane ∧
        ∀ q ∈ meridionalHalfPlane, ∀ t ∈ s,
          |swirlCirculation (witnessF ν ε t) q| ^ (p - 1) *
            |deriv (fun τ ↦ swirlCirculation (witnessF ν ε τ) q) t| ≤ bound q := by
  have hΓ0 := sc_circ (sc_witnessF0 ν ε)
  have hΓR := sc_circ (sc_witnessFRhs ν ε)
  have hderiv : ∀ t q, HasDerivAt (fun τ ↦ swirlCirculation (witnessF ν ε τ) q)
      (swirlCirculation (witnessFRhs ν ε) q) t := fun t q ↦ by
    simpa [swirlCirculation_apply] using (hasDerivAt_witnessF ν ε t q).const_mul (q.1 ^ 2)
  refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
    fun q _ t _ ↦ (hderiv t q).differentiableAt,
    fun q ↦ (|swirlCirculation (witnessF ν ε 0) q| +
      |swirlCirculation (witnessFRhs ν ε) q|) ^ (p - 1) * |swirlCirculation (witnessFRhs ν ε) q|,
    sc_int_zero hΓR (F := fun q ↦ (|swirlCirculation (witnessF ν ε 0) q| +
        |swirlCirculation (witnessFRhs ν ε) q|) ^ (p - 1) * |swirlCirculation (witnessFRhs ν ε) q|)
      (((hΓ0.contDiff.continuous.abs.add hΓR.contDiff.continuous.abs).rpow_const
        fun _ ↦ Or.inr (by linarith)).mul hΓR.contDiff.continuous.abs)
      (fun q h0 ↦ by rw [h0, abs_zero, mul_zero]) β,
    fun q _ t ht ↦ ?_⟩
  dsimp only
  rw [(hderiv t q).deriv]
  have hΓ_le : |swirlCirculation (witnessF ν ε t) q| ≤
      |swirlCirculation (witnessF ν ε 0) q| + |swirlCirculation (witnessFRhs ν ε) q| := by
    rw [show swirlCirculation (witnessF ν ε t) q =
        swirlCirculation (witnessF ν ε 0) q + t * swirlCirculation (witnessFRhs ν ε) q by
      rw [swirlCirculation_apply, swirlCirculation_apply, swirlCirculation_apply,
        witnessF_zero, witnessF_eq_affine]; ring]
    exact affine_abs_le ht
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hΓ_le (by linarith)) (abs_nonneg _)

/-- Joint intended-domain inhabitation of `circulation_weighted_energy_identity` (at the conjugate
weight $\beta = \alpha - 2p$) and `circulation_endpoint_Lp_identity` (at the cancellation endpoint
$\beta = 1$) at $t_0 = 0$ on `fun t ↦ swirlCirculation (witnessF ν ε t)` for all
$\nu, \varepsilon, \alpha \in \mathbb{R}$ and $p \ge 2$. -/
theorem witness_joint_circulation_and_endpoint {ν ε α p : ℝ} (hp : 2 ≤ p) :
    ((1 / p) * deriv (fun t ↦ swirlEnergy (α - 2 * p) p (swirlCirculation (witnessF ν ε t))) 0 +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (swirlCirculation (witnessF ν ε 0))) q
            ∂(meridionalMeasure (α - 2 * p)) -
        ν * (((α - 2 * p) - 1) * ((α - 2 * p) + 1) / p) *
          ∫ q, halfPower p (swirlCirculation (witnessF ν ε 0)) q ^ 2
            ∂(meridionalMeasure (α - 2 * p - 2)) =
      (((α - 2 * p) - 1) / p) *
        ∫ q, radialStrain (fun x ↦ ε * witnessUR x) q *
            |swirlCirculation (witnessF ν ε 0) q| ^ p ∂(meridionalMeasure (α - 2 * p))) ∧
    ((1 / p) * deriv (fun t ↦ swirlEnergy 1 p (swirlCirculation (witnessF ν ε t))) 0 +
        ν * (4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p (swirlCirculation (witnessF ν ε 0))) q
            ∂(meridionalMeasure 1) = 0) := by
  have hp1 : 1 < p := by linarith
  have hF0 := sc_witnessF0 ν ε
  have hR := sc_witnessFRhs ν ε
  have hΓ0 := sc_circ hF0
  have huR := sc_const_mul ε witnessUR_isSmoothCompactMeridional
  have huZ := sc_const_mul ε witnessUZ_isSmoothCompactMeridional
  have hΓ_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (swirlCirculation (witnessF ν ε t))
      (volume.restrict meridionalHalfPlane) :=
    Filter.Eventually.of_forall fun t ↦ by
      rw [show swirlCirculation (witnessF ν ε t) =
          fun q ↦ q.1 ^ 2 * (witnessF ν ε 0 q + t * witnessFRhs ν ε q) from
        funext fun q ↦ by rw [swirlCirculation_apply, witnessF_zero, witnessF_eq_affine]]
      exact ((continuous_fst.pow 2).mul (hF0.contDiff.continuous.add
        (continuous_const.mul hR.contDiff.continuous))).aestronglyMeasurable
  have hpde : ∀ q ∈ meridionalHalfPlane, SatisfiesCirculationEqAt ν (fun x ↦ ε * witnessUR x)
      (fun x ↦ ε * witnessUZ x) (fun t ↦ swirlCirculation (witnessF ν ε t)) 0 q := fun q hq ↦
    (satisfiesCirculationEqAt_iff_satisfiesSwirlEqAt hq
      (hasDerivAt_witnessF ν ε 0 q).differentiableAt (hF0.contDiff.contDiffAt.of_le (by simp))).mpr
      ((witnessF_swirl_core (ν := ν) (ε := ε) (α := 0) hp).1 q hq)
  have hlim_tr : ∀ γ : ℝ, (∀ᵐ z : ℝ, Tendsto (fun r ↦ (ε * witnessUR (r, z)) *
      |swirlCirculation (witnessF ν ε 0) (r, z)| ^ p * r ^ γ) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ᵐ z : ℝ, Tendsto (fun r ↦ (ε * witnessUR (r, z)) *
        |swirlCirculation (witnessF ν ε 0) (r, z)| ^ p * r ^ γ) atTop (𝓝 0)) := fun γ ↦
    sc_lim hΓ0 _ fun _ _ hr ↦ by
      rw [hr, abs_zero, Real.zero_rpow (by linarith), mul_zero, zero_mul]
  have hlim_r : ∀ γ : ℝ, (∀ᵐ z : ℝ, Tendsto (fun r ↦
      |swirlCirculation (witnessF ν ε 0) (r, z)| ^ (p - 1) *
        |partialRho (swirlCirculation (witnessF ν ε 0)) (r, z)| * r ^ γ) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ᵐ z : ℝ, Tendsto (fun r ↦ |swirlCirculation (witnessF ν ε 0) (r, z)| ^ (p - 1) *
        |partialRho (swirlCirculation (witnessF ν ε 0)) (r, z)| * r ^ γ) atTop (𝓝 0)) := fun γ ↦
    sc_lim hΓ0 _ fun _ _ hr ↦ by
      rw [hr, abs_zero, Real.zero_rpow (by linarith), zero_mul, zero_mul]
  have hlim_g1 := sc_lim hΓ0 (fun z r ↦
    |swirlCirculation (witnessF ν ε 0) (r, z)| ^ p * r ^ (α - 2 * p - 1))
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow (by linarith), zero_mul])
  have hlim_g0 := sc_lim hΓ0 (fun z r ↦ |swirlCirculation (witnessF ν ε 0) (r, z)| ^ p)
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow (by linarith)])
  have hdR := (huR.contDiff.differentiable (by simp)).differentiableOn (s := meridionalHalfPlane)
  have hdZ := (huZ.contDiff.differentiable (by simp)).differentiableOn (s := meridionalHalfPlane)
  have hcdΓ : ContDiffOn ℝ 2 (swirlCirculation (witnessF ν ε 0)) meridionalHalfPlane :=
    hΓ0.contDiff.contDiffOn.of_le (by simp)
  have hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt
      (fun x ↦ ε * witnessUR x) (fun x ↦ ε * witnessUZ x) q := fun q hq ↦
    witnessVelocity_scaled_divFree ε hq
  refine ⟨circulation_weighted_energy_identity (β := α - 2 * p) hp1 hdR hdZ hcdΓ hdiv hpde
      hΓ_meas (sc_int_rpow hp1 hΓ0 _) (witness_circ_dom ν ε (α - 2 * p) hp)
      (sc_int_mul_rpow hp1 hΓ0 huR.partialRho_mem.contDiff.continuous _)
      (sc_int_signed hp hΓ0 huR.contDiff.continuous hΓ0.partialRho_mem.contDiff.continuous _)
      (sc_int_mul_rpow hp1 hΓ0 huR.contDiff.continuous _)
      (sc_int_mul_rpow hp1 hΓ0 huZ.contDiff.continuous _)
      (sc_int_mul_rpow hp1 hΓ0 huZ.partialZ_mem.contDiff.continuous _)
      (sc_int_signed hp hΓ0 huZ.contDiff.continuous hΓ0.partialZ_mem.contDiff.continuous _)
      (hlim_tr _).1 (hlim_tr _).2
      (sc_int_pred hp1 hΓ0 hΓ0.partialRho_mem.partialRho_mem.contDiff.continuous _)
      (sc_int_pred hp1 hΓ0 hΓ0.partialRho_mem.contDiff.continuous _)
      (sc_int_pred hp1 hΓ0 hΓ0.partialZ_mem.partialZ_mem.contDiff.continuous _)
      (sc_int_pred hp1 hΓ0 hΓ0.partialZ_mem.contDiff.continuous _)
      (sc_int_gradSq_halfPower hp hΓ0 _) (sc_int_rpow hp1 hΓ0 _)
      (hlim_r _).1 (hlim_r _).2 hlim_g1.1 hlim_g1.2,
    circulation_endpoint_Lp_identity hp1 hdR hdZ hcdΓ hdiv hpde
      hΓ_meas (sc_int_rpow hp1 hΓ0 _) (witness_circ_dom ν ε 1 hp)
      (sc_int_mul_rpow hp1 hΓ0 huR.partialRho_mem.contDiff.continuous _)
      (sc_int_signed hp hΓ0 huR.contDiff.continuous hΓ0.partialRho_mem.contDiff.continuous _)
      (sc_int_mul_rpow hp1 hΓ0 huR.contDiff.continuous _)
      (sc_int_mul_rpow hp1 hΓ0 huZ.contDiff.continuous _)
      (sc_int_mul_rpow hp1 hΓ0 huZ.partialZ_mem.contDiff.continuous _)
      (sc_int_signed hp hΓ0 huZ.contDiff.continuous hΓ0.partialZ_mem.contDiff.continuous _)
      (hlim_tr 1).1 (hlim_tr 1).2
      (sc_int_pred hp1 hΓ0 hΓ0.partialRho_mem.partialRho_mem.contDiff.continuous _)
      (sc_int_pred hp1 hΓ0 hΓ0.partialRho_mem.contDiff.continuous _)
      (sc_int_pred hp1 hΓ0 hΓ0.partialZ_mem.partialZ_mem.contDiff.continuous _)
      (sc_int_pred hp1 hΓ0 hΓ0.partialZ_mem.contDiff.continuous _)
      (sc_int_gradSq_halfPower hp hΓ0 _) (sc_int_rpow hp1 hΓ0 _)
      (hlim_r 1).1 (hlim_r 1).2 hlim_g0.1 hlim_g0.2⟩

/-- Joint intended-domain inhabitation of `vorticityRatio_weighted_energy_identity` at $t_0 = 0$
on `(witnessF ν ε, witnessG ν ε)` with active velocity `(ε * witnessUR, ε * witnessUZ)` for all
$\nu, \varepsilon, \alpha \in \mathbb{R}$. -/
theorem witness_joint_vorticity_energy_identity (ν ε α : ℝ) :
    (1 / 2 : ℝ) * deriv (fun t ↦ ∫ q, witnessG ν ε t q ^ 2 ∂(meridionalMeasure α)) 0 +
        ν * ∫ q, gradSq2D (witnessG ν ε 0) q ∂(meridionalMeasure α) +
        ν * ((3 - α) * (α - 1) / 2) * ∫ q, witnessG ν ε 0 q ^ 2 ∂(meridionalMeasure (α - 2)) =
      ((α - 1) / 2) *
          ∫ q, radialStrain (fun x ↦ ε * witnessUR x) q * witnessG ν ε 0 q ^ 2
            ∂(meridionalMeasure α) +
        2 * ∫ q, swirlCirculation (witnessF ν ε 0) q *
            axialCircDeriv (swirlCirculation (witnessF ν ε 0)) q * witnessG ν ε 0 q
          ∂(meridionalMeasure (α - 3)) := by
  have hF0 := sc_witnessF0 ν ε
  have hG0 := sc_witnessG0 ν ε
  have hRG := sc_witnessGRhs ν ε
  have huR := sc_const_mul ε witnessUR_isSmoothCompactMeridional
  have huZ := sc_const_mul ε witnessUZ_isSmoothCompactMeridional
  have hF0sq : IsSmoothCompactMeridional (fun x ↦ witnessF ν ε 0 x ^ 2) := by
    simpa [sq] using hF0.mul hF0
  have hG0sq : IsSmoothCompactMeridional (fun x ↦ witnessG ν ε 0 x ^ 2) := by
    simpa [sq] using hG0.mul hG0
  have hlim_tr := sc_lim hG0 (fun z r ↦ (ε * witnessUR (r, z)) * witnessG ν ε 0 (r, z) ^ 2 * r ^ α)
    (fun _ _ hr ↦ by rw [hr, zero_pow two_ne_zero, mul_zero, zero_mul])
  have hlim_r := sc_lim hG0 (fun z r ↦ witnessG ν ε 0 (r, z) *
    partialRho (witnessG ν ε 0) (r, z) * r ^ α) (fun _ _ hr ↦ by rw [hr, zero_mul, zero_mul])
  have hlim_G := sc_lim hG0 (fun z r ↦ witnessG ν ε 0 (r, z) ^ 2 * r ^ (α - 1))
    (fun _ _ hr ↦ by rw [hr, zero_pow two_ne_zero, zero_mul])
  exact vorticityRatio_weighted_energy_identity (ν := ν) (α := α) (t₀ := 0)
    (uR := fun x ↦ ε * witnessUR x) (uZ := fun x ↦ ε * witnessUZ x)
    (F := witnessF ν ε) (G := witnessG ν ε) (s := Metric.ball 0 1)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ witnessG_meas ν ε α t)
    ((integrable_meridionalMeasure_iff α _).mpr (hG0.integrableOn_sq_mul_rpow α))
    (by
      rw [show (fun q ↦ deriv (fun τ ↦ witnessG ν ε τ q) 0) = witnessGRhs ν ε from
        funext fun q ↦ (hasDerivAt_witnessG ν ε 0 q).deriv]
      exact hRG.contDiff.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q t _ ↦ (hasDerivAt_witnessG ν ε t q).differentiableAt)
    (witnessG_bound_int ν ε α)
    (Filter.Eventually.of_forall fun q t ht ↦ witnessG_bound_le ν ε q ht)
    (huR.contDiff.differentiable (by simp)).differentiableOn
    (huZ.contDiff.differentiable (by simp)).differentiableOn
    (hF0.contDiff.differentiable (by simp)).differentiableOn
    (hG0.contDiff.contDiffOn.of_le (by simp))
    (fun q hq ↦ witnessVelocity_scaled_divFree ε hq)
    (fun q _ ↦ by
      rw [satisfiesVorticityRatioEqAt_iff, (hasDerivAt_witnessG ν ε 0 q).deriv,
        witnessF_zero, witnessG_zero, witnessGRhs]; ring)
    ((huR.partialRho_mem.mul hG0sq).integrableOn_mul_rpow α)
    ((huR.mul (hG0.mul hG0.partialRho_mem)).integrableOn_mul_rpow α)
    ((huR.mul hG0sq).integrableOn_mul_rpow (α - 1))
    ((huZ.mul hG0sq).integrableOn_mul_rpow α)
    ((huZ.partialZ_mem.mul hG0sq).integrableOn_mul_rpow α)
    ((huZ.mul (hG0.mul hG0.partialZ_mem)).integrableOn_mul_rpow α)
    hlim_tr.1 hlim_tr.2
    ((hG0.mul hG0.partialRho_mem.partialRho_mem).integrableOn_mul_rpow α)
    ((hG0.mul hG0.partialRho_mem).integrableOn_mul_rpow (α - 1))
    ((hG0.mul hG0.partialZ_mem.partialZ_mem).integrableOn_mul_rpow α)
    ((hG0.mul hG0.partialZ_mem).integrableOn_mul_rpow α)
    ((sc_gradSq hG0).integrableOn_mul_rpow α) (hG0.integrableOn_sq_mul_rpow (α - 2))
    hlim_r.1 hlim_r.2 hlim_G.1 hlim_G.2
    ((hG0.mul hF0sq.partialZ_mem).integrableOn_mul_rpow α)

/-- Simultaneous intended-domain inhabitation of both `swirl_formbound_absorption` (at
$\alpha = 3$, $p = 2$) and `vorticity_formbound_absorption` (at $\alpha = 3$) with active
non-degenerate meridional strain $\varepsilon U \not\equiv 0$ ($\varepsilon > 0$) and form-bound
constant $\Lambda = \nu / 2 < \nu$. -/
theorem witness_joint_formbound_absorption {ν : ℝ} (hν : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧
      (∃ q ∈ meridionalHalfPlane, radialStrain (fun x ↦ ε * witnessUR x) q ≠ 0) ∧
      (0 < ν * coercivityGap 3 2 - ((2 * (2 : ℝ) + 1 - 3) / 2) * (ν / 2) ∧
        (1 / (2 : ℝ)) * deriv (fun t ↦ swirlEnergy 3 2 (witnessF ν ε t)) 0 +
            ν * (4 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 2) *
              ∫ q, partialZ (halfPower 2 (witnessF ν ε 0)) q ^ 2 ∂(meridionalMeasure 3) +
            (ν * coercivityGap 3 2 - ((2 * (2 : ℝ) + 1 - 3) / 2) * (ν / 2)) *
              ∫ q, partialRho (halfPower 2 (witnessF ν ε 0)) q ^ 2 ∂(meridionalMeasure 3) ≤ 0) ∧
      (0 < vorticityFormBoundThreshold ν 3 ∧
        0 < ν * ((5 - (3 : ℝ)) / ((3 : ℝ) - 1)) - (((3 : ℝ) - 1) / 2) * (ν / 2) ∧
        (1 / (2 : ℝ)) * deriv (fun t ↦ ∫ q, witnessG ν ε t q ^ 2 ∂(meridionalMeasure 3)) 0 +
            ν * ∫ q, partialZ (witnessG ν ε 0) q ^ 2 ∂(meridionalMeasure 3) +
            (ν * ((5 - (3 : ℝ)) / ((3 : ℝ) - 1)) - (((3 : ℝ) - 1) / 2) * (ν / 2)) *
              ∫ q, partialRho (witnessG ν ε 0) q ^ 2 ∂(meridionalMeasure 3) ≤
          2 * ∫ q, swirlCirculation (witnessF ν ε 0) q *
              axialCircDeriv (swirlCirculation (witnessF ν ε 0)) q * witnessG ν ε 0 q
            ∂(meridionalMeasure ((3 : ℝ) - 3))) := by
  have hF0_nonneg : ∀ q : ℝ × ℝ, 0 ≤ hardyNearExtremizer 3 4 1 q := fun q ↦ by
    rw [hardyNearExtremizer_def]
    exact mul_nonneg (radialHardyExtremizer_nonneg 3 4 q.1) (axialPlateau_nonneg (q.2 / 1))
  have hH2_eq : halfPower 2 (hardyNearExtremizer 3 4 1) = hardyNearExtremizer 3 4 1 := by
    ext q; rw [halfPower_apply, abs_of_nonneg (hF0_nonneg q)]; norm_num
  set D : ℝ := ∫ q, partialRho (hardyNearExtremizer 3 4 1) q ^ 2 ∂(meridionalMeasure 3)
  have hD_pos : 0 < D := by
    change 0 < ∫ q, partialRho (hardyNearExtremizer 3 4 1) q ^ 2 ∂(meridionalMeasure 3)
    rw [integral_partialRho_hardyNearExtremizer_sq 3 3 4 zero_lt_one, one_mul]
    obtain ⟨_, _, hgrad⟩ := radialHardyExtremizer_grad_bounds 3
    have hge := (hgrad 4 le_rfl).1
    rw [show (((3 : ℝ) - 1) / 2) ^ 2 = 1 by norm_num, one_mul] at hge
    exact mul_pos (lt_of_lt_of_le (Real.log_pos (by norm_num)) hge) axialPlateau_sq_integral_pos
  set A_neg : ℝ := ∫ q, negPart (radialStrain witnessUR) q * hardyNearExtremizer 3 4 1 q ^ 2
    ∂(meridionalMeasure 3)
  set A_pos : ℝ := ∫ q, posPart (radialStrain witnessUR) q * hardyNearExtremizer 3 4 1 q ^ 2
    ∂(meridionalMeasure 3)
  have hA_neg_nn : 0 ≤ A_neg :=
    integral_nonneg fun q ↦ mul_nonneg (negPart_nonneg _ q) (sq_nonneg _)
  have hA_pos_nn : 0 ≤ A_pos :=
    integral_nonneg fun q ↦ mul_nonneg (posPart_nonneg _ q) (sq_nonneg _)
  set ε : ℝ := ν * D / (2 * (A_neg + A_pos + 1))
  have hden_pos : 0 < A_neg + A_pos + 1 := by linarith
  have hε_pos : 0 < ε := by positivity
  have hstrain_ne : ∃ q ∈ meridionalHalfPlane, radialStrain (fun x ↦ ε * witnessUR x) q ≠ 0 := by
    obtain ⟨q, hq, hne⟩ := witnessVelocity_radialStrain_nondegenerate
    exact ⟨q, hq, by
      rw [radialStrain_apply, mul_div_assoc]
      exact mul_ne_zero hε_pos.ne' (by simpa [radialStrain_apply] using hne)⟩
  have hscale : ∀ A : ℝ, 0 ≤ A → A ≤ A_neg + A_pos + 1 → ε * A ≤ (ν / 2) * D := fun A _ hle ↦ by
    have hfrac : A / (A_neg + A_pos + 1) ≤ 1 := (div_le_one hden_pos).mpr hle
    calc ε * A = (ν / 2) * D * (A / (A_neg + A_pos + 1)) := by
          simp only [ε]; field_simp [hden_pos.ne']
      _ ≤ (ν / 2) * D * 1 := by gcongr
      _ = (ν / 2) * D := mul_one _
  have hfb_swirl :
      ∫ q, negPart (radialStrain (fun x ↦ ε * witnessUR x)) q *
          halfPower 2 (witnessF ν ε 0) q ^ 2 ∂(meridionalMeasure 3) ≤
        (ν / 2) * ∫ q, partialRho (halfPower 2 (witnessF ν ε 0)) q ^ 2 ∂(meridionalMeasure 3) := by
    rw [witnessF_zero, hH2_eq, show (fun q ↦ negPart (radialStrain (fun x ↦ ε * witnessUR x)) q *
          hardyNearExtremizer 3 4 1 q ^ 2) =
        fun q ↦ ε * (negPart (radialStrain witnessUR) q * hardyNearExtremizer 3 4 1 q ^ 2) by
      ext q
      have hmax : max (-(ε * witnessUR q / q.1)) 0 = ε * max (-(witnessUR q / q.1)) 0 := by
        rw [mul_max_of_nonneg _ _ hε_pos.le, mul_zero, mul_neg, mul_div_assoc]
      simp only [negPart_apply, radialStrain_apply, hmax]; ring, integral_const_mul]
    exact hscale A_neg hA_neg_nn (by linarith)
  have hfb_vort :
      ∫ q, posPart (radialStrain (fun x ↦ ε * witnessUR x)) q *
          witnessG ν ε 0 q ^ 2 ∂(meridionalMeasure 3) ≤
        (ν / 2) * ∫ q, partialRho (witnessG ν ε 0) q ^ 2 ∂(meridionalMeasure 3) := by
    rw [witnessG_zero, show (fun q ↦ posPart (radialStrain (fun x ↦ ε * witnessUR x)) q *
          hardyNearExtremizer 3 4 1 q ^ 2) =
        fun q ↦ ε * (posPart (radialStrain witnessUR) q * hardyNearExtremizer 3 4 1 q ^ 2) by
      ext q
      have hmax : max (ε * witnessUR q / q.1) 0 = ε * max (witnessUR q / q.1) 0 := by
        rw [mul_max_of_nonneg _ _ hε_pos.le, mul_zero, mul_div_assoc]
      simp only [posPart_apply, radialStrain_apply, hmax]; ring, integral_const_mul]
    exact hscale A_pos hA_pos_nn (by linarith)
  have hF0 := sc_witnessF0 ν ε
  have hG0 := sc_witnessG0 ν ε
  have huR := sc_const_mul ε witnessUR_isSmoothCompactMeridional
  have huZ := sc_const_mul ε witnessUZ_isSmoothCompactMeridional
  have hRG := sc_witnessGRhs ν ε
  have hF0sq : IsSmoothCompactMeridional (fun x ↦ witnessF ν ε 0 x ^ 2) := by
    simpa [sq] using hF0.mul hF0
  have hG0sq : IsSmoothCompactMeridional (fun x ↦ witnessG ν ε 0 x ^ 2) := by
    simpa [sq] using hG0.mul hG0
  obtain ⟨hpdeF, hmeasF, hmeasF'⟩ := witnessF_swirl_core (ν := ν) (ε := ε) (α := 3) (p := 2) le_rfl
  have hlim_uF := sc_lim hF0 (fun z r ↦ (ε * witnessUR (r, z)) *
    |witnessF ν ε 0 (r, z)| ^ (2 : ℝ) * r ^ (3 : ℝ))
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow two_ne_zero, mul_zero, zero_mul])
  have hlim_rF := sc_lim hF0 (fun z r ↦ |witnessF ν ε 0 (r, z)| ^ ((2 : ℝ) - 1) *
    |partialRho (witnessF ν ε 0) (r, z)| * r ^ (3 : ℝ))
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow (by norm_num), zero_mul, zero_mul])
  have hlim_fF := sc_lim hF0 (fun z r ↦ |witnessF ν ε 0 (r, z)| ^ (2 : ℝ) * r ^ ((3 : ℝ) - 1))
    (fun _ _ hr ↦ by rw [hr, abs_zero, Real.zero_rpow two_ne_zero, zero_mul])
  have hlim_uG := sc_lim hG0 (fun z r ↦ (ε * witnessUR (r, z)) *
    witnessG ν ε 0 (r, z) ^ 2 * r ^ (3 : ℝ))
    (fun _ _ hr ↦ by rw [hr, zero_pow two_ne_zero, mul_zero, zero_mul])
  have hlim_rG := sc_lim hG0 (fun z r ↦ witnessG ν ε 0 (r, z) *
    partialRho (witnessG ν ε 0) (r, z) * r ^ (3 : ℝ)) (fun _ _ hr ↦ by rw [hr, zero_mul, zero_mul])
  have hlim_gG := sc_lim hG0 (fun z r ↦ witnessG ν ε 0 (r, z) ^ 2 * r ^ ((3 : ℝ) - 1))
    (fun _ _ hr ↦ by rw [hr, zero_pow two_ne_zero, zero_mul])
  have hdR := (huR.contDiff.differentiable (by simp)).differentiableOn (s := meridionalHalfPlane)
  have hdZ := (huZ.contDiff.differentiable (by simp)).differentiableOn (s := meridionalHalfPlane)
  have hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt
      (fun x ↦ ε * witnessUR x) (fun x ↦ ε * witnessUZ x) q := fun q hq ↦
    witnessVelocity_scaled_divFree ε hq
  refine ⟨ε, hε_pos, hstrain_ne,
    swirl_formbound_absorption (α := 3) (p := 2) (ν := ν) (t₀ := 0) (ε := 1) (Λ := ν / 2)
      (uR := fun x ↦ ε * witnessUR x) (uZ := fun x ↦ ε * witnessUZ x) (F := witnessF ν ε)
      le_rfl (by norm_num) (by norm_num) hν zero_lt_one
      (by rw [swirl_formbound_threshold_at_three]; linarith)
      hdR hdZ (hF0.contDiff.contDiffOn.of_le (by simp)) hdiv hpdeF hmeasF
      ((integrable_meridionalMeasure_iff 3 _).mpr (sc_int_rpow (by norm_num) hF0 3))
      hmeasF' (witnessF_bound_int ν ε 3 le_rfl)
      (Filter.Eventually.of_forall fun q t ht ↦ witnessF_bound_le ν ε le_rfl q ht)
      (Filter.Eventually.of_forall fun q t _ ↦
        (hasDerivAt_witnessF ν ε t q).differentiableAt.hasDerivAt)
      (sc_int_mul_rpow (by norm_num) hF0 huR.partialRho_mem.contDiff.continuous 3)
      (sc_int_signed le_rfl hF0 huR.contDiff.continuous hF0.partialRho_mem.contDiff.continuous 3)
      (sc_int_mul_rpow (by norm_num) hF0 huR.contDiff.continuous _)
      (sc_int_mul_rpow (by norm_num) hF0 huZ.contDiff.continuous 3)
      (sc_int_mul_rpow (by norm_num) hF0 huZ.partialZ_mem.contDiff.continuous 3)
      (sc_int_signed le_rfl hF0 huZ.contDiff.continuous hF0.partialZ_mem.contDiff.continuous 3)
      hlim_uF.1 hlim_uF.2
      (sc_int_pred (by norm_num) hF0 hF0.partialRho_mem.partialRho_mem.contDiff.continuous 3)
      (sc_int_pred (by norm_num) hF0 hF0.partialRho_mem.contDiff.continuous _)
      (sc_int_pred (by norm_num) hF0 hF0.partialZ_mem.partialZ_mem.contDiff.continuous 3)
      (sc_int_pred (by norm_num) hF0 hF0.partialZ_mem.contDiff.continuous 3)
      (sc_int_gradSq_halfPower le_rfl hF0 3) (sc_int_rpow (by norm_num) hF0 _)
      hlim_rF.1 hlim_rF.2 hlim_fF.1 hlim_fF.2 hfb_swirl,
    vorticity_formbound_absorption (ν := ν) (α := 3) (Λ := ν / 2) (t₀ := 0)
      hν le_rfl (by norm_num) (by rw [vorticity_formbound_threshold_three]; linarith)
      (uR := fun x ↦ ε * witnessUR x) (uZ := fun x ↦ ε * witnessUZ x)
      (F := witnessF ν ε) (G := witnessG ν ε) (s := Metric.ball 0 1)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦ witnessG_meas ν ε 3 t)
      ((integrable_meridionalMeasure_iff 3 _).mpr (hG0.integrableOn_sq_mul_rpow 3))
      (by
        rw [show (fun q ↦ deriv (fun τ ↦ witnessG ν ε τ q) 0) = witnessGRhs ν ε from
          funext fun q ↦ (hasDerivAt_witnessG ν ε 0 q).deriv]
        exact hRG.contDiff.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q t _ ↦ (hasDerivAt_witnessG ν ε t q).differentiableAt)
      (witnessG_bound_int ν ε 3)
      (Filter.Eventually.of_forall fun q t ht ↦ witnessG_bound_le ν ε q ht)
      hdR hdZ (hF0.contDiff.differentiable (by simp)).differentiableOn
      (hG0.contDiff.contDiffOn.of_le (by simp)) hdiv
      (fun q _ ↦ by
        rw [satisfiesVorticityRatioEqAt_iff, (hasDerivAt_witnessG ν ε 0 q).deriv,
          witnessF_zero, witnessG_zero, witnessGRhs]; ring)
      ((huR.partialRho_mem.mul hG0sq).integrableOn_mul_rpow 3)
      ((huR.mul (hG0.mul hG0.partialRho_mem)).integrableOn_mul_rpow 3)
      ((huR.mul hG0sq).integrableOn_mul_rpow _)
      ((huZ.mul hG0sq).integrableOn_mul_rpow 3)
      ((huZ.partialZ_mem.mul hG0sq).integrableOn_mul_rpow 3)
      ((huZ.mul (hG0.mul hG0.partialZ_mem)).integrableOn_mul_rpow 3)
      hlim_uG.1 hlim_uG.2
      ((hG0.mul hG0.partialRho_mem.partialRho_mem).integrableOn_mul_rpow 3)
      ((hG0.mul hG0.partialRho_mem).integrableOn_mul_rpow _)
      ((hG0.mul hG0.partialZ_mem.partialZ_mem).integrableOn_mul_rpow 3)
      ((hG0.mul hG0.partialZ_mem).integrableOn_mul_rpow 3)
      ((sc_gradSq hG0).integrableOn_mul_rpow 3) (hG0.integrableOn_sq_mul_rpow _)
      hlim_rG.1 hlim_rG.2 hlim_gG.1 hlim_gG.2
      ((hG0.mul hF0sq.partialZ_mem).integrableOn_mul_rpow 3) hfb_vort⟩

end Papers.arxiv_2605_01875
