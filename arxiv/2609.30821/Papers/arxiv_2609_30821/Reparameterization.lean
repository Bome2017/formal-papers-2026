module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2609_30821.Compactification

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Time Reparameterization, Finite-Time Blow-Up, and Illustrative Examples

This module formalizes the rational and time-reparameterized polynomial dynamics on the Poincaré
hemisphere, hemisphere forward invariance, unique global forward existence, infinite reparameterized
blow-up time, compactified extreme-value equivalence, and the planar transient-peak and scalar
blow-up examples under standard Lean axioms:

1. **Redundant ball-constraint extension for compact semialgebraic sets**: any compact basic closed
   semialgebraic set `semialgebraicSet g` admits a nonnegative radius bound `K ≥ 0` such that
   appending `K - ∑ j, xⱼ²` preserves `semialgebraicSet`, satisfies `HasBallConstraint`, and
   enforces `poincareInitialLift (semialgebraicSet g) = homogenizedInitialSet g'`
   (`exists_ballConstraint_extension_of_isCompact`).
2. **Rational Poincaré hemisphere dynamics and trajectory equivalence**: the rational vector field
   `poincareRationalField` induced by `poincareLift` on `{y ∈ poincareHemisphere n | 0 < w}`,
   chain-rule lifting of finite-horizon trajectories
   (`poincareLift_trajectory_poincareRationalField`), and inverse projection back to `ℝⁿ`
   (`isFiniteTrajectory_of_poincareRationalField`).
3. **Time-reparameterized polynomial dynamics, invariance, global flow, and blow-up**: degree-`d`
   componentwise homogenization `homogenizedFieldComp`, radial polynomial `poincareRadialPoly`,
   the polynomial vector field `poincarePolyField` and `evalPoincarePolyField`, scaling relation
   with `poincareRationalField`, exact integrating-factor identities for `‖y‖² - 1` and `w`,
   forward invariance of `poincareHemisphere n` and of its open upper interior, exponential lower
   bound on `w`, Lipschitz continuity on `poincareHemisphere n`
   (`exists_lipschitzOnWith_poincarePolyField`), unique global forward trajectories on `[0, ∞)`
   (`existsUnique_globalTrajectory_poincarePolyField`), divergence of `poincareReparamTime` to `+∞`
   at finite-time blow-up (`tendsto_poincareReparamTime_atTop_of_blowup`), and equality between the
   compactified `‖z‖²` supremum and `boundedCostExtremeValue`.
4. **Illustrative dynamical examples**: the planar elliptic limit-cycle system
   `ellipticLimitCycleField` exhibiting a finite-time transient peak strictly above both the
   initial norm and the limit-cycle norm `2`, and the scalar quadratic blow-up system
   `scalarBlowupField` with unbounded original extreme value `⊤` and bounded-cost extreme value `1`.

## Main declarations

- `Papers.arxiv_2609_30821.exists_ballConstraint_extension_of_isCompact`
- `Papers.arxiv_2609_30821.poincareRationalField`,
  `Papers.arxiv_2609_30821.poincareLift_trajectory_poincareRationalField`,
  `Papers.arxiv_2609_30821.isFiniteTrajectory_of_poincareRationalField`
- `Papers.arxiv_2609_30821.homogenizedFieldComp`, `Papers.arxiv_2609_30821.poincareRadialPoly`,
  `Papers.arxiv_2609_30821.poincarePolyField`, `Papers.arxiv_2609_30821.evalPoincarePolyField`,
  `Papers.arxiv_2609_30821.evalPoincarePolyField_eq_smul_poincareRationalField`
- `Papers.arxiv_2609_30821.norm_sq_sub_one_eq_mul_exp_poincarePolyField`,
  `Papers.arxiv_2609_30821.poincareW_eq_mul_exp_poincarePolyField`,
  `Papers.arxiv_2609_30821.mem_poincareHemisphere_of_poincarePolyField`,
  `Papers.arxiv_2609_30821.exists_exp_lower_bound_poincareW`,
  `Papers.arxiv_2609_30821.exists_lipschitzOnWith_poincarePolyField`,
  `Papers.arxiv_2609_30821.existsUnique_globalTrajectory_poincarePolyField`
- `Papers.arxiv_2609_30821.poincareReparamTime`,
  `Papers.arxiv_2609_30821.tendsto_poincareReparamTime_atTop_of_blowup`,
  `Papers.arxiv_2609_30821.sSup_poincarePolyField_poincareInitialLift_eq_boundedCostExtremeValue`
- `Papers.arxiv_2609_30821.ellipticLimitCycleField`,
  `Papers.arxiv_2609_30821.ellipticLimitCycleCurve`,
  `Papers.arxiv_2609_30821.exists_transientPeak_ellipticLimitCycleField`,
  `Papers.arxiv_2609_30821.scalarBlowupField`,
  `Papers.arxiv_2609_30821.origExtremeValue_scalarBlowupField_eq_top`,
  `Papers.arxiv_2609_30821.boundedCostExtremeValue_scalarBlowupField_eq_one`

## Source correspondence

- `main_submitted.tex`, Section 2.1 (lines 193–252): Example 1
  (lines 199–231, planar elliptic limit cycle and transient peak) and Example 2 (lines 237–251,
  scalar finite-time blow-up).
- `main_submitted.tex`, Section 3.1 (lines 350–359, 411–414, 435):
  `\eqref{w_der}`, `\eqref{z_der}`, Remark 1, and trajectory
  equivalence on the interior of the Poincaré hemisphere.
- `main_submitted.tex`, Section 3.2 (lines 437–519) and Section 5.1
  (lines 1271–1275): `\eqref{z_der_poly}`, `\eqref{w_der_poly}`, Proposition 3 (lines 448–500),
  global Lipschitz/forward existence on `ℬ` (lines 501–504),
  `\eqref{eq:reparametrized_compact_system}`, and `\eqref{eq:peak_quantity_equivalence}`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Redundant Ball-Constraint Extension for Compact Semialgebraic Sets -/

/-- When a basic closed semialgebraic set `semialgebraicSet g` is compact, there exists `K ≥ 0`
such that appending the redundant ball polynomial `K - ∑ j, xⱼ²` preserves `semialgebraicSet`,
satisfies `HasBallConstraint`, and identifies `poincareInitialLift (semialgebraicSet g)` with the
homogenized initial set `homogenizedInitialSet g'`. -/
theorem exists_ballConstraint_extension_of_isCompact {n N : ℕ}
    {g : Fin N → MvPolynomial (Fin n) ℝ} (hcomp : IsCompact (semialgebraicSet g)) :
    ∃ K : ℝ, 0 ≤ K ∧
      let g' : Fin (N + 1) → MvPolynomial (Fin n) ℝ :=
        Fin.snoc g (MvPolynomial.C K - ∑ j : Fin n, MvPolynomial.X j ^ 2)
      semialgebraicSet g' = semialgebraicSet g ∧
        HasBallConstraint g' K ∧
        poincareInitialLift (semialgebraicSet g) = homogenizedInitialSet g' := by
  obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
  let R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  let K : ℝ := R₀ ^ 2
  let ballPoly : MvPolynomial (Fin n) ℝ := MvPolynomial.C K - ∑ j : Fin n, MvPolynomial.X j ^ 2
  let g' : Fin (N + 1) → MvPolynomial (Fin n) ℝ := Fin.snoc g ballPoly
  have hset : semialgebraicSet g' = semialgebraicSet g := by
    ext x; simp only [mem_semialgebraicSet_iff]; constructor
    · intro hx i; simpa [g', Fin.snoc_castSucc] using hx (Fin.castSucc i)
    · intro hx; refine Fin.lastCases ?_ fun i ↦ ?_
      · simp only [g', Fin.snoc_last, ballPoly, evalEuclid_sub, evalEuclid_C, evalEuclid_sum,
          evalEuclid_pow, evalEuclid_X]
        have hx_norm : ‖x‖ ≤ R₀ :=
          le_trans (hR x (mem_semialgebraicSet_iff.mpr hx)) (le_max_left R 0)
        have hsq : ‖x‖ ^ 2 ≤ K := sq_le_sq.mpr
          (by rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg hR₀_nonneg])
        rw [← EuclideanSpace.real_norm_sq_eq]; linarith
      · simpa [g', Fin.snoc_castSucc] using hx i
  have hball : HasBallConstraint g' K :=
    hasBallConstraint_iff.mpr ⟨Fin.last N, by simp [g', ballPoly]⟩
  refine ⟨K, sq_nonneg R₀, hset, hball, ?_⟩
  rw [← hset]; exact poincareInitialLift_eq_homogenizedInitialSet hball

/-! ### Part 2: Rational Poincaré Hemisphere Dynamics and Trajectory Equivalence -/

private theorem hasDerivWithinAt_coord {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v s t)
    (i : Fin n) : HasDerivWithinAt (fun r ↦ γ r i) (v i) s t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hγ

private theorem hasDerivAt_coord {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hγ : HasDerivAt γ v t) (i : Fin n) :
    HasDerivAt (fun r ↦ γ r i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

private theorem hasDerivWithinAt_euclid_of_coord {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hc : ∀ i : Fin n, HasDerivWithinAt (fun r ↦ γ r i) (v i) s t) :
    HasDerivWithinAt γ v s t :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mpr hc)

private theorem hasDerivAt_euclid_of_coord {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hc : ∀ i : Fin n, HasDerivAt (fun r ↦ γ r i) (v i) t) : HasDerivAt γ v t :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hc)

private theorem hasDerivWithinAt_poincareZ {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {y' : EuclideanSpace ℝ (Fin (n + 1))} {s : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun r ↦ poincareZ (y r)) (poincareZ y') s t := by
  refine hasDerivWithinAt_euclid_of_coord fun i ↦ ?_
  simp_rw [poincareZ_ofLp]
  exact hasDerivWithinAt_coord hy (Fin.castSucc i)

private theorem hasDerivWithinAt_poincareW {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {y' : EuclideanSpace ℝ (Fin (n + 1))} {s : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun r ↦ poincareW (y r)) (poincareW y') s t := by
  simp_rw [poincareW_def]
  exact hasDerivWithinAt_coord hy (Fin.last n)

private theorem hasDerivWithinAt_poincarePair {n : ℕ} {z : ℝ → EuclideanSpace ℝ (Fin n)}
    {z' : EuclideanSpace ℝ (Fin n)} {w : ℝ → ℝ} {w' : ℝ} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t) (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun r ↦ poincarePair (z r) (w r)) (poincarePair z' w') s t := by
  refine hasDerivWithinAt_euclid_of_coord (Fin.lastCases ?_ fun i ↦ ?_)
  · simpa using hw
  · simpa using hasDerivWithinAt_coord hz i

/-- Rational vector field `f_b(z, w)` induced on the open upper Poincaré hemisphere by lifting the
autonomous polynomial system `x' = f(x)` via `x = w⁻¹ • z`. -/
noncomputable def poincareRationalField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  poincarePair
    (poincareW y • evalPolyField f ((poincareW y)⁻¹ • poincareZ y) -
      (poincareW y *
        ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y)) •
        poincareZ y)
    (-poincareW y ^ 2 *
      ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y))

theorem poincareRationalField_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareRationalField f y =
      poincarePair
        (poincareW y • evalPolyField f ((poincareW y)⁻¹ • poincareZ y) -
          (poincareW y *
            ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y)) •
            poincareZ y)
        (-poincareW y ^ 2 *
          ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y)) := by
  rfl

@[simp] theorem poincareZ_poincareRationalField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareZ (poincareRationalField f y) =
      poincareW y • evalPolyField f ((poincareW y)⁻¹ • poincareZ y) -
        (poincareW y *
          ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y)) •
          poincareZ y := by simp [poincareRationalField]

theorem poincareZ_poincareRationalField_apply {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    poincareZ (poincareRationalField f y) i =
      poincareW y * evalEuclid (f i) ((poincareW y)⁻¹ • poincareZ y) -
        poincareZ y i * poincareW y *
          ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y) := by
  simp only [poincareZ_poincareRationalField, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    evalPolyField_apply]
  ring

@[simp] theorem poincareW_poincareRationalField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareW (poincareRationalField f y) =
      -poincareW y ^ 2 *
        ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y) := by
  simp [poincareRationalField]

/-- Chain-rule derivative of `poincareLift ∘ γ` along any curve `γ` solving `γ' = f(γ)` within
`s`. -/
theorem hasDerivWithinAt_poincareLift_comp {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (evalPolyField f (γ t)) s t) :
    HasDerivWithinAt (poincareLift ∘ γ) (poincareRationalField f (poincareLift (γ t))) s t := by
  let x := γ t
  let v := evalPolyField f x
  let q : ℝ → ℝ := fun r ↦ 1 + ‖γ r‖ ^ 2
  have hq_eq : q = fun r ↦ 1 + ∑ j : Fin n, (γ r j) ^ 2 := by
    ext r; simp [q, EuclideanSpace.real_norm_sq_eq]
  have hq_pos : 0 < q t := by dsimp [q]; positivity
  have hsqrt_ne : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hq_deriv : HasDerivWithinAt q (2 * ∑ j : Fin n, x j * v j) s t := by
    rw [hq_eq]
    have hsum : HasDerivWithinAt (fun r ↦ ∑ j : Fin n, (γ r j) ^ 2)
        (∑ j : Fin n, 2 * x j * v j) s t := by
      have h1 := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (hasDerivWithinAt_coord hγ j).pow 2
      exact h1.congr_deriv (Finset.sum_congr rfl fun j _ ↦ by dsimp [x, v]; ring)
    simpa [Finset.mul_sum, mul_assoc] using hsum.const_add (1 : ℝ)
  have hsqrt_deriv : HasDerivWithinAt (fun r ↦ Real.sqrt (q r))
      ((∑ j : Fin n, x j * v j) * (Real.sqrt (q t))⁻¹) s t :=
    ((Real.hasDerivAt_sqrt hq_pos.ne').comp_hasDerivWithinAt t hq_deriv).congr_deriv
      (by field_simp [hsqrt_ne])
  let w : ℝ → ℝ := fun r ↦ (Real.sqrt (q r))⁻¹
  let wt : ℝ := poincareW (poincareLift x)
  let zt : EuclideanSpace ℝ (Fin n) := poincareZ (poincareLift x)
  have hwt_eq : wt = (Real.sqrt (q t))⁻¹ := poincareW_poincareLift x
  have hzt_eq : zt = wt • x := by dsimp [zt]; rw [poincareZ_poincareLift, hwt_eq]
  have hinv_x : wt⁻¹ • zt = x := inv_poincareW_smul_poincareZ_poincareLift x
  let R : ℝ := ∑ j : Fin n, zt j * evalEuclid (f j) x
  have hR_eq : wt * ∑ j : Fin n, x j * v j = R := by
    dsimp [R, v]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzj : zt j = wt * x j := by simp [hzt_eq]
    rw [hzj, evalPolyField_apply]; ring
  have hw_deriv : HasDerivWithinAt w (-wt ^ 2 * R) s t := by
    refine (hsqrt_deriv.inv hsqrt_ne).congr_deriv ?_
    rw [← hwt_eq, ← hR_eq]
    have hsq : (Real.sqrt (q t)) ^ 2 = (wt ^ 2)⁻¹ := by rw [hwt_eq, inv_pow, inv_inv]
    rw [hsq, div_inv_eq_mul]; ring
  have hz_deriv : HasDerivWithinAt (fun r ↦ w r • γ r) (wt • v - (wt * R) • zt) s t := by
    refine (hw_deriv.smul hγ).congr_deriv ?_
    dsimp [w]
    rw [← hwt_eq, hzt_eq, smul_smul]
    ext i; simp only [x, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpair := hasDerivWithinAt_poincarePair hz_deriv hw_deriv
  have hfun_eq : (poincareLift ∘ γ) = fun r ↦ poincarePair (w r • γ r) (w r) := by
    ext r; rw [Function.comp_apply, poincareLift_def]
  rw [hfun_eq, poincareRationalField_def]
  simpa only [wt, zt, hinv_x, R, v, x] using hpair

/-- Forward trajectory lift to the open upper Poincaré hemisphere: if `γ` is a finite-horizon
trajectory of `x' = f(x)` on `[0, τ]` starting in `X₀`, then `y = poincareLift ∘ γ` starts in
`poincareInitialLift X₀`, stays in `{y ∈ poincareHemisphere n | 0 < poincareW y}`, is `C¹` on
`[0, τ]`, and solves `y' = poincareRationalField f y` on `[0, τ]`. -/
theorem poincareLift_trajectory_poincareRationalField {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsFiniteTrajectory f X₀ τ γ) :
    let y := poincareLift ∘ γ
    y 0 ∈ poincareInitialLift X₀ ∧
      (∀ t ∈ Set.Icc 0 τ, y t ∈ poincareHemisphere n ∧ 0 < poincareW (y t)) ∧
      ContDiffOn ℝ 1 y (Set.Icc 0 τ) ∧
      ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt y (poincareRationalField f (y t)) (Set.Icc 0 τ) t := by
  obtain ⟨_, hγ_c1, hγ0, hγ_deriv⟩ := isFiniteTrajectory_iff.mp hγ
  refine ⟨mem_poincareInitialLift_iff.mpr ⟨γ 0, hγ0, rfl⟩,
    fun t _ ↦ ⟨poincareLift_mem_poincareHemisphere (γ t), poincareW_poincareLift_pos (γ t)⟩,
    (contDiff_poincareLift.of_le (by simp)).comp_contDiffOn hγ_c1,
    fun t ht ↦ hasDerivWithinAt_poincareLift_comp f (hγ_deriv t ht)⟩

/-- Inverse trajectory projection from the open upper Poincaré hemisphere: if `y` is a `C¹` curve
on `[0, τ]` (`0 ≤ τ`) starting in `poincareInitialLift X₀`, staying in
`{y ∈ poincareHemisphere n | 0 < poincareW y}`, and solving `y' = poincareRationalField f y` on
`[0, τ]`, then `γ(t) = w(t)⁻¹ • z(t)` is a finite-horizon trajectory of `x' = f(x)` starting in
`X₀` whose Poincaré lift coincides with `y` on `[0, τ]`. -/
theorem isFiniteTrajectory_of_poincareRationalField {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hτ : 0 ≤ τ)
    (hy_c1 : ContDiffOn ℝ 1 y (Set.Icc 0 τ)) (hy0 : y 0 ∈ poincareInitialLift X₀)
    (hy_hem : ∀ t ∈ Set.Icc 0 τ, y t ∈ poincareHemisphere n ∧ 0 < poincareW (y t))
    (hy_deriv : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt y (poincareRationalField f (y t)) (Set.Icc 0 τ) t) :
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (poincareW (y t))⁻¹ • poincareZ (y t)
    IsFiniteTrajectory f X₀ τ γ ∧ EqOn (poincareLift ∘ γ) y (Set.Icc 0 τ) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (poincareW (y t))⁻¹ • poincareZ (y t)
  have heq : EqOn (poincareLift ∘ γ) y (Set.Icc 0 τ) := fun t ht ↦
    poincareLift_inv_poincareW_smul_poincareZ (hy_hem t ht).1 (hy_hem t ht).2
  have hγ_c1 : ContDiffOn ℝ 1 γ (Set.Icc 0 τ) :=
    (((contDiff_poincareW (m := 1)).comp_contDiffOn hy_c1).inv fun t ht ↦ (hy_hem t ht).2.ne').smul
      ((contDiff_poincareZ (m := 1)).comp_contDiffOn hy_c1)
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := mem_poincareInitialLift_iff.mp hy0
  have hγ0 : γ 0 ∈ X₀ := by
    have h0 : γ 0 = x₀ := by dsimp [γ]; rw [← hx₀_eq, inv_poincareW_smul_poincareZ_poincareLift]
    rwa [h0]
  refine ⟨isFiniteTrajectory_iff.mpr ⟨hτ, hγ_c1, hγ0, fun t ht ↦ ?_⟩, heq⟩
  have hw_ne : poincareW (y t) ≠ 0 := (hy_hem t ht).2.ne'
  let zt := poincareZ (y t)
  let wt := poincareW (y t)
  let R := ∑ j : Fin n, zt j * evalEuclid (f j) (γ t)
  have hz_d : HasDerivWithinAt (fun s ↦ poincareZ (y s))
      (wt • evalPolyField f (γ t) - (wt * R) • zt) (Set.Icc 0 τ) t := by
    simpa [zt, wt, γ, R] using hasDerivWithinAt_poincareZ (hy_deriv t ht)
  have hw_d : HasDerivWithinAt (fun s ↦ poincareW (y s)) (-wt ^ 2 * R) (Set.Icc 0 τ) t := by
    simpa [zt, wt, γ, R] using hasDerivWithinAt_poincareW (hy_deriv t ht)
  have hwinv_d : HasDerivWithinAt (fun s ↦ (poincareW (y s))⁻¹) R (Set.Icc 0 τ) t :=
    (hw_d.inv hw_ne).congr_deriv (by dsimp [wt]; field_simp [hw_ne])
  refine (hwinv_d.smul hz_d).congr_deriv ?_
  ext i
  simp only [zt, wt, γ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    evalPolyField_apply]
  field_simp [hw_ne]; ring

/-! ### Part 3: Time-Reparameterized Polynomial Dynamics, Invariance, and Blow-Up -/

/-- Degree-`d` homogenization `w^d fᵢ(z / w)` of the `i`-th component of `f`, where
`d = polyFieldDegree f`. -/
noncomputable def homogenizedFieldComp {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (i : Fin n) : MvPolynomial (Fin (n + 1)) ℝ :=
  homogenizeAt (polyFieldDegree f) (f i)

theorem homogenizedFieldComp_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    homogenizedFieldComp f i = homogenizeAt (polyFieldDegree f) (f i) := by rfl

theorem isHomogeneous_homogenizedFieldComp {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (i : Fin n) : (homogenizedFieldComp f i).IsHomogeneous (polyFieldDegree f) :=
  isHomogeneous_homogenizeAt (polyFieldDegree f) (f i)

theorem evalEuclid_homogenizedFieldComp_of_poincareW_ne_zero {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (i : Fin n) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : poincareW y ≠ 0) :
    evalEuclid (homogenizedFieldComp f i) y =
      poincareW y ^ polyFieldDegree f * evalEuclid (f i) ((poincareW y)⁻¹ • poincareZ y) := by
  conv_lhs => rw [← poincarePair_poincareZ_poincareW y]
  exact evalEuclid_homogenizeAt_poincarePair (totalDegree_le_polyFieldDegree f i) (poincareZ y) hw

/-- Radial homogeneous polynomial `Q(z, w) = ∑ j, zⱼ f̃ⱼ(z, w)` governing sphere invariance and the
evolution of `w` under time reparameterization. -/
noncomputable def poincareRadialPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ j : Fin n, MvPolynomial.X (Fin.castSucc j) * homogenizedFieldComp f j

theorem poincareRadialPoly_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    poincareRadialPoly f =
      ∑ j : Fin n, MvPolynomial.X (Fin.castSucc j) * homogenizedFieldComp f j := by rfl

theorem isHomogeneous_poincareRadialPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    (poincareRadialPoly f).IsHomogeneous (polyFieldDegree f + 1) := by
  rw [poincareRadialPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ (polyFieldDegree f + 1) fun j _ ↦ ?_
  simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X ℝ (Fin.castSucc j)).mul
    (isHomogeneous_homogenizedFieldComp f j)

@[simp] theorem evalEuclid_poincareRadialPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    evalEuclid (poincareRadialPoly f) y =
      ∑ j : Fin n, poincareZ y j * evalEuclid (homogenizedFieldComp f j) y := by
  simp [poincareRadialPoly, poincareZ_ofLp]

theorem evalEuclid_poincareRadialPoly_of_poincareW_ne_zero {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : poincareW y ≠ 0) :
    evalEuclid (poincareRadialPoly f) y =
      poincareW y ^ polyFieldDegree f *
        ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y) := by
  rw [evalEuclid_poincareRadialPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalEuclid_homogenizedFieldComp_of_poincareW_ne_zero f j hw]; ring

/-- Polynomial vector field tuple `f_p` on `ℝⁿ⁺¹` obtained from `f_b` via the time
reparameterization `dτ = w^{-(d-1)} dt`. -/
noncomputable def poincarePolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
  Fin.lastCases (-MvPolynomial.X (Fin.last n) * poincareRadialPoly f)
    (fun i ↦ homogenizedFieldComp f i - MvPolynomial.X (Fin.castSucc i) * poincareRadialPoly f)

theorem poincarePolyField_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    poincarePolyField f =
      Fin.lastCases (-MvPolynomial.X (Fin.last n) * poincareRadialPoly f)
        (fun i ↦
          homogenizedFieldComp f i - MvPolynomial.X (Fin.castSucc i) * poincareRadialPoly f) := by
  rfl

@[simp] theorem poincarePolyField_castSucc {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (i : Fin n) :
    poincarePolyField f (Fin.castSucc i) =
      homogenizedFieldComp f i - MvPolynomial.X (Fin.castSucc i) * poincareRadialPoly f := by
  simp [poincarePolyField_def]

@[simp] theorem poincarePolyField_last {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    poincarePolyField f (Fin.last n) =
      -MvPolynomial.X (Fin.last n) * poincareRadialPoly f := by
  simp [poincarePolyField_def]

/-- Evaluates the time-reparameterized polynomial vector field `poincarePolyField f` on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def evalPoincarePolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  evalPolyField (poincarePolyField f) y

theorem evalPoincarePolyField_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    evalPoincarePolyField f y = evalPolyField (poincarePolyField f) y := by rfl

@[simp] theorem poincareZ_evalPoincarePolyField_apply {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    poincareZ (evalPoincarePolyField f y) i =
      evalEuclid (homogenizedFieldComp f i) y -
        poincareZ y i * evalEuclid (poincareRadialPoly f) y := by
  rw [congrFun (poincareZ_ofLp _) i, evalPoincarePolyField_def, evalPolyField_apply,
    poincarePolyField_castSucc, evalEuclid_sub, evalEuclid_mul, evalEuclid_X,
    ← congrFun (poincareZ_ofLp y) i]

@[simp] theorem poincareW_evalPoincarePolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareW (evalPoincarePolyField f y) =
      -poincareW y * evalEuclid (poincareRadialPoly f) y := by
  rw [poincareW_def, evalPoincarePolyField_def, evalPolyField_apply, poincarePolyField_last,
    evalEuclid_mul, evalEuclid_neg, evalEuclid_X, ← poincareW_def]

theorem poincareZ_evalPoincarePolyField_apply_of_poincareW_ne_zero {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : poincareW y ≠ 0) (i : Fin n) :
    poincareZ (evalPoincarePolyField f y) i =
      poincareW y ^ polyFieldDegree f * evalEuclid (f i) ((poincareW y)⁻¹ • poincareZ y) -
        poincareZ y i * poincareW y ^ polyFieldDegree f *
          ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y) := by
  rw [poincareZ_evalPoincarePolyField_apply,
    evalEuclid_homogenizedFieldComp_of_poincareW_ne_zero f i hw,
    evalEuclid_poincareRadialPoly_of_poincareW_ne_zero f hw]
  ring

theorem poincareW_evalPoincarePolyField_of_poincareW_ne_zero {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : poincareW y ≠ 0) :
    poincareW (evalPoincarePolyField f y) =
      -poincareW y ^ (polyFieldDegree f + 1) *
        ∑ j : Fin n, poincareZ y j * evalEuclid (f j) ((poincareW y)⁻¹ • poincareZ y) := by
  rw [poincareW_evalPoincarePolyField, evalEuclid_poincareRadialPoly_of_poincareW_ne_zero f hw,
    pow_succ]
  ring

/-- Away from the equator `poincareW y = 0`, `evalPoincarePolyField f y` equals
`poincareW y ^ (polyFieldDegree f - 1)` times `poincareRationalField f y`. -/
theorem evalPoincarePolyField_eq_smul_poincareRationalField {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : poincareW y ≠ 0) :
    evalPoincarePolyField f y =
      (poincareW y ^ (polyFieldDegree f - 1)) • poincareRationalField f y := by
  have hd : polyFieldDegree f - 1 + 1 = polyFieldDegree f :=
    Nat.sub_add_cancel (one_le_polyFieldDegree f)
  rw [← poincarePair_poincareZ_poincareW (evalPoincarePolyField f y),
    ← poincarePair_poincareZ_poincareW (poincareRationalField f y), poincarePair_smul]
  congr 1
  · ext i
    rw [poincareZ_evalPoincarePolyField_apply_of_poincareW_ne_zero f hw i, PiLp.smul_apply,
      smul_eq_mul, poincareZ_poincareRationalField_apply]
    have hpow : poincareW y ^ (polyFieldDegree f - 1) * poincareW y =
        poincareW y ^ polyFieldDegree f := by rw [← pow_succ, hd]
    rw [← hpow]; ring
  · rw [poincareW_evalPoincarePolyField_of_poincareW_ne_zero f hw, poincareW_poincareRationalField]
    have hpow2 : poincareW y ^ (polyFieldDegree f - 1) * poincareW y ^ 2 =
        poincareW y ^ (polyFieldDegree f + 1) := by
      rw [← pow_add, show polyFieldDegree f - 1 + 2 = (polyFieldDegree f - 1 + 1) + 1 by omega, hd]
    rw [← hpow2]; ring

/-- Radial inner-product identity `inner ℝ y (f_p y) = -(‖y‖² - 1) Q(y)` on `ℝⁿ⁺¹`. -/
theorem inner_self_evalPoincarePolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ y (evalPoincarePolyField f y) =
      -(‖y‖ ^ 2 - 1) * evalEuclid (poincareRadialPoly f) y := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  have hlast : inner ℝ (y (Fin.last n)) (evalPoincarePolyField f y (Fin.last n)) =
      -poincareW y ^ 2 * evalEuclid (poincareRadialPoly f) y := by
    change evalPoincarePolyField f y (Fin.last n) * y (Fin.last n) = _
    rw [← poincareW_def (evalPoincarePolyField f y), ← poincareW_def y,
      poincareW_evalPoincarePolyField]
    ring
  have hsum : ∑ i : Fin n,
        inner ℝ (y (Fin.castSucc i)) (evalPoincarePolyField f y (Fin.castSucc i)) =
      evalEuclid (poincareRadialPoly f) y -
        ‖poincareZ y‖ ^ 2 * evalEuclid (poincareRadialPoly f) y := by
    have hterm : ∀ i : Fin n,
        inner ℝ (y (Fin.castSucc i)) (evalPoincarePolyField f y (Fin.castSucc i)) =
          poincareZ y i * evalEuclid (homogenizedFieldComp f i) y -
            (poincareZ y i) ^ 2 * evalEuclid (poincareRadialPoly f) y := fun i ↦ by
      change evalPoincarePolyField f y (Fin.castSucc i) * y (Fin.castSucc i) = _
      rw [← congrFun (poincareZ_ofLp (evalPoincarePolyField f y)) i,
        ← congrFun (poincareZ_ofLp y) i, poincareZ_evalPoincarePolyField_apply]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← evalEuclid_poincareRadialPoly,
      ← EuclideanSpace.real_norm_sq_eq]
  rw [hsum, hlast, ← norm_sq_poincareZ_add_poincareW_sq y]; ring

private theorem hasDerivWithinAt_integral_Icc {T : ℝ} (hT : 0 ≤ T) {q : ℝ → ℝ}
    (hq : ContinuousOn q (Set.Icc 0 T)) {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun v ↦ ∫ s in (0 : ℝ)..v, q s) (q u) (Set.Icc 0 T) u := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc 0 T := fun s ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩
  have hclamp_id : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs ↦ by
    dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hqc_cont : Continuous (fun s ↦ q (clamp s)) := hq.comp_continuous hclamp_cont hclamp_mem
  have hd : HasDerivWithinAt (fun v ↦ ∫ s in (0 : ℝ)..v, q (clamp s)) (q u) (Set.Icc 0 T) u := by
    have h1 :=
      (hqc_cont.integral_hasStrictDerivAt 0 u).hasDerivAt.hasDerivWithinAt (s := Set.Icc 0 T)
    rwa [hclamp_id u hu] at h1
  refine hd.congr (fun v hv ↦ intervalIntegral.integral_congr fun s hs ↦ ?_)
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  · rw [Set.uIcc_of_le hv.1] at hs; rw [hclamp_id s ⟨hs.1, hs.2.trans hv.2⟩]
  · rw [Set.uIcc_of_le hu.1] at hs; rw [hclamp_id s ⟨hs.1, hs.2.trans hu.2⟩]

private theorem eq_mul_exp_of_hasDerivWithinAt_neg_mul_Icc {T : ℝ} (hT : 0 ≤ T) {φ q : ℝ → ℝ}
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hφ : ∀ u ∈ Set.Icc 0 T, HasDerivWithinAt φ (-φ u * q u) (Set.Icc 0 T) u)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    φ u = φ 0 * Real.exp (-∫ s in (0 : ℝ)..u, q s) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0; simp
  · let I : ℝ → ℝ := fun v ↦ ∫ s in (0 : ℝ)..v, q s
    let Ψ : ℝ → ℝ := fun v ↦ φ v * Real.exp (I v)
    have hΨ_deriv : ∀ v ∈ Set.Icc 0 T, HasDerivWithinAt Ψ 0 (Set.Icc 0 T) v := fun v hv ↦
      ((hφ v hv).mul (hasDerivWithinAt_integral_Icc hT hq hv).exp).congr_deriv (by ring)
    have hconst := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := Ψ)
      (fun v hv ↦ (hΨ_deriv v hv).differentiableWithinAt)
      (fun v hv ↦ by
        have hf := (hΨ_deriv v hv).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT_pos v hv)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      hu ⟨le_rfl, hT⟩
    have hΨ0 : Ψ 0 = φ 0 := by simp [Ψ, I]
    rw [hΨ0] at hconst
    calc φ u = (φ u * Real.exp (I u)) * Real.exp (-I u) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = φ 0 * Real.exp (-I u) := by rw [← hconst]

/-- Exact evolution of `‖y u‖² - 1` along any curve `y` on `[0, T]` solving
`y' = evalPoincarePolyField f y`. -/
theorem norm_sq_sub_one_eq_mul_exp_poincarePolyField {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_deriv : ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt y (evalPoincarePolyField f (y u)) (Set.Icc 0 T) u)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    ‖y u‖ ^ 2 - 1 =
      (‖y 0‖ ^ 2 - 1) *
        Real.exp (-2 * ∫ s in (0 : ℝ)..u, evalEuclid (poincareRadialPoly f) (y s)) := by
  let Q : ℝ → ℝ := fun s ↦ evalEuclid (poincareRadialPoly f) (y s)
  have hQ_cont : ContinuousOn Q (Set.Icc 0 T) :=
    (continuous_evalEuclid (poincareRadialPoly f)).comp_continuousOn hy_cont
  have h2Q_cont : ContinuousOn (fun s ↦ 2 * Q s) (Set.Icc 0 T) := continuousOn_const.mul hQ_cont
  have hH_deriv : ∀ v ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ ‖y r‖ ^ 2 - 1) (-(‖y v‖ ^ 2 - 1) * (2 * Q v))
        (Set.Icc 0 T) v := fun v hv ↦ by
    have hsq : HasDerivWithinAt (fun r ↦ ‖y r‖ ^ 2)
        (inner ℝ (y v) (evalPoincarePolyField f (y v)) +
          inner ℝ (evalPoincarePolyField f (y v)) (y v))
        (Set.Icc 0 T) v := by
      simpa only [real_inner_self_eq_norm_sq] using
        HasDerivWithinAt.inner ℝ (hy_deriv v hv) (hy_deriv v hv)
    refine (hsq.sub_const 1).congr_deriv ?_
    rw [real_inner_comm (y v) (evalPoincarePolyField f (y v)),
      inner_self_evalPoincarePolyField f (y v)]
    dsimp [Q]; ring
  have heq := eq_mul_exp_of_hasDerivWithinAt_neg_mul_Icc hT h2Q_cont hH_deriv hu
  rw [intervalIntegral.integral_const_mul] at heq
  simpa [Q, neg_mul] using heq

/-- Exact integrating-factor formula for `poincareW (y u)` along any curve `y` on `[0, T]` solving
`y' = evalPoincarePolyField f y`. -/
theorem poincareW_eq_mul_exp_poincarePolyField {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_deriv : ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt y (evalPoincarePolyField f (y u)) (Set.Icc 0 T) u)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    poincareW (y u) =
      poincareW (y 0) *
        Real.exp (-∫ s in (0 : ℝ)..u, evalEuclid (poincareRadialPoly f) (y s)) := by
  let Q : ℝ → ℝ := fun s ↦ evalEuclid (poincareRadialPoly f) (y s)
  have hQ_cont : ContinuousOn Q (Set.Icc 0 T) :=
    (continuous_evalEuclid (poincareRadialPoly f)).comp_continuousOn hy_cont
  have hw_deriv : ∀ v ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ poincareW (y r)) (-poincareW (y v) * Q v) (Set.Icc 0 T) v :=
    fun v hv ↦ by
      simpa [Q, poincareW_evalPoincarePolyField] using hasDerivWithinAt_poincareW (hy_deriv v hv)
  exact eq_mul_exp_of_hasDerivWithinAt_neg_mul_Icc hT hQ_cont hw_deriv hu

/-- Forward invariance of `poincareHemisphere n` under `evalPoincarePolyField f`. -/
theorem mem_poincareHemisphere_of_poincarePolyField {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hy0 : y 0 ∈ poincareHemisphere n)
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_deriv : ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt y (evalPoincarePolyField f (y u)) (Set.Icc 0 T) u)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    y u ∈ poincareHemisphere n := by
  rw [mem_poincareHemisphere_iff] at hy0 ⊢
  have hsq := norm_sq_sub_one_eq_mul_exp_poincarePolyField f hT hy_cont hy_deriv hu
  have hw := poincareW_eq_mul_exp_poincarePolyField f hT hy_cont hy_deriv hu
  rw [hy0.1, sub_self, zero_mul] at hsq
  exact ⟨by linarith, hw ▸ mul_nonneg hy0.2 (Real.exp_pos _).le⟩

/-- Forward invariance of the open upper Poincaré hemisphere `{y ∈ poincareHemisphere n | 0 < w}`
under `evalPoincarePolyField f`. -/
theorem mem_openPoincareHemisphere_of_poincarePolyField {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hy0 : y 0 ∈ poincareHemisphere n)
    (hw0 : 0 < poincareW (y 0)) (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_deriv : ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt y (evalPoincarePolyField f (y u)) (Set.Icc 0 T) u)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    y u ∈ poincareHemisphere n ∧ 0 < poincareW (y u) := by
  refine ⟨mem_poincareHemisphere_of_poincarePolyField f hT hy0 hy_cont hy_deriv hu, ?_⟩
  rw [poincareW_eq_mul_exp_poincarePolyField f hT hy_cont hy_deriv hu]
  exact mul_pos hw0 (Real.exp_pos _)

/-- Uniform exponential lower bound on `poincareW` along all finite-horizon trajectories of
`poincarePolyField f` starting in `poincareHemisphere n`. -/
theorem exists_exp_lower_bound_poincareW {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    ∃ M > 0, ∀ T ≥ 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin (n + 1)),
      IsFiniteTrajectory (poincarePolyField f) (poincareHemisphere n) T y →
      ∀ u ∈ Set.Icc 0 T, poincareW (y 0) * Real.exp (-M * u) ≤ poincareW (y u) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_poincareHemisphere n).exists_bound_of_continuousOn
    (continuous_evalEuclid (poincareRadialPoly f)).continuousOn
  let M : ℝ := max M₀ 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun T hT y hy u hu ↦ ?_⟩
  obtain ⟨_, hy_c1, hy0, hy_deriv⟩ := isFiniteTrajectory_iff.mp hy
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := hy_c1.continuousOn
  rw [poincareW_eq_mul_exp_poincarePolyField f hT hy_cont hy_deriv hu]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mem_poincareHemisphere_iff.mp hy0).2
  have hQ_cont : ContinuousOn (fun s ↦ evalEuclid (poincareRadialPoly f) (y s)) (Set.Icc 0 u) :=
    ((continuous_evalEuclid (poincareRadialPoly f)).comp_continuousOn hy_cont).mono
      (Set.Icc_subset_Icc_right hu.2)
  have hmono := intervalIntegral.integral_mono_on hu.1
    (hQ_cont.intervalIntegrable_of_Icc hu.1) (intervalIntegrable_const (μ := MeasureTheory.volume))
    fun s hs ↦ by
      have hys := mem_poincareHemisphere_of_poincarePolyField f hT hy0 hy_cont hy_deriv
        ⟨hs.1, hs.2.trans hu.2⟩
      have hnorm := hM₀ (y s) hys; rw [Real.norm_eq_abs] at hnorm
      exact (le_abs_self _).trans (hnorm.trans (le_max_left M₀ 1))
  have hint : ∫ s in (0 : ℝ)..u, evalEuclid (poincareRadialPoly f) (y s) ≤ M * u := by
    simpa [mul_comm] using hmono
  linarith

/-- The polynomial vector field `evalPoincarePolyField f` is Lipschitz on `poincareHemisphere n`. -/
theorem exists_lipschitzOnWith_poincarePolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (evalPoincarePolyField f) (poincareHemisphere n) :=
  (((contDiff_evalPolyField (poincarePolyField f)).of_le
    (by simp)).locallyLipschitz).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_poincareHemisphere n)

private theorem exists_maximal_c1_polyFlow {m : ℕ} (g : Fin m → MvPolynomial (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin m)),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧ ContDiffOn ℝ 1 γ J ∧
      (∀ t ∈ J, HasDerivAt γ (evalPolyField g (γ t)) t) ∧
      (BddAbove J → 0 < sSup J ∧ Set.Ico 0 (sSup J) ⊆ J ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) ∧
      (¬ BddAbove J → Set.Ici (0 : ℝ) ⊆ J) := by
  have hv : ContDiffOn ℝ 1 (evalPolyField g) Set.univ :=
    (contDiff_evalPolyField g).contDiffOn.of_le (by simp)
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (Set.mem_univ x₀)
  have hdiff : DifferentiableOn ℝ γ J := fun t ht ↦
    (hγ_sol t ht).2.differentiableAt.differentiableWithinAt
  have hcont_deriv : ContDiffOn ℝ 0 (deriv γ) J := by
    rw [contDiffOn_zero]
    exact ((continuous_evalPolyField g).comp_continuousOn hdiff.continuousOn).congr
      fun t ht ↦ (hγ_sol t ht).2.deriv
  have hC1_J : ContDiffOn ℝ 1 γ J := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    exact ⟨hdiff, by simp, hcont_deriv⟩
  refine ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hC1_J, fun t ht ↦ (hγ_sol t ht).2,
    fun hbdd ↦ ?_, fun hunb t ht ↦ ?_⟩
  · have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hb_pos : 0 < sSup J :=
      lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    have hIco_sub : Set.Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    exact ⟨hb_pos, hIco_sub, fun K hK ↦ hescape hbdd K hK (Set.subset_univ _)⟩
  · obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩

/-- Every initial state `y₀ ∈ poincareHemisphere n` admits a unique global forward `C¹` trajectory
of `evalPoincarePolyField f` on `[0, ∞)`, which remains in `poincareHemisphere n` for all
`τ ≥ 0`. -/
theorem existsUnique_globalTrajectory_poincarePolyField {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {y₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hy₀ : y₀ ∈ poincareHemisphere n) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiffOn ℝ 1 y (Set.Ici 0) ∧
      y 0 = y₀ ∧
      (∀ τ ∈ Set.Ici (0 : ℝ),
        y τ ∈ poincareHemisphere n ∧
        HasDerivWithinAt y (evalPoincarePolyField f (y τ)) (Set.Ici 0) τ) ∧
      ∀ y' : ℝ → EuclideanSpace ℝ (Fin (n + 1)),
        (y' 0 = y₀ ∧
          ∀ τ ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y' (evalPoincarePolyField f (y' τ)) (Set.Ici 0) τ) →
        EqOn y' y (Set.Ici 0) := by
  obtain ⟨J, y, _, hJ_ord, h0J, hy0_eq, hC1_J, hy_sol, hbnd, hunb⟩ :=
    exists_maximal_c1_polyFlow (poincarePolyField f) y₀
  have htrap : ∀ t ∈ J, 0 ≤ t → y t ∈ poincareHemisphere n := fun t ht ht0 ↦ by
    have hsub : Set.Icc 0 t ⊆ J := hJ_ord.out h0J ht
    exact mem_poincareHemisphere_of_poincarePolyField f ht0 (hy0_eq ▸ hy₀)
      (hC1_J.mono hsub).continuousOn (fun s hs ↦ (hy_sol s (hsub hs)).hasDerivWithinAt)
      ⟨ht0, le_rfl⟩
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ J := hunb fun hbdd ↦ by
    obtain ⟨hb_pos, hIco_sub, hesc⟩ := hbnd hbdd
    obtain ⟨t, ht_Ioo, ht_notK⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
        (hesc _ (isCompact_poincareHemisphere n))).exists
    exact ht_notK (htrap t (hIco_sub ⟨ht_Ioo.1.le, ht_Ioo.2⟩) ht_Ioo.1.le)
  have hv : ContDiffOn ℝ 1 (evalPoincarePolyField f) Set.univ :=
    (contDiff_evalPolyField (poincarePolyField f)).contDiffOn.of_le (by simp)
  refine ⟨y, hC1_J.mono hIci_sub, hy0_eq,
    fun τ hτ ↦ ⟨htrap τ (hIci_sub hτ) hτ, (hy_sol τ (hIci_sub hτ)).hasDerivWithinAt⟩,
    fun y' ⟨hy'0, hy'd⟩ ↦ ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
      (fun τ hτ ↦ ⟨Set.mem_univ _, hy'd τ hτ⟩)
      (fun τ hτ ↦ ⟨Set.mem_univ _, (hy_sol τ (hIci_sub hτ)).hasDerivWithinAt⟩)
      (hy'0.trans hy0_eq.symm)⟩

/-- Reparameterized time `τ(t) = ∫₀ᵗ w(x(s))^{-(d-1)} ds` mapping the original time `t` along a
curve `x : ℝ → ℝⁿ` to the time variable of `poincarePolyField f`. -/
noncomputable def poincareReparamTime {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ((poincareW (poincareLift (x s))) ^ (polyFieldDegree f - 1))⁻¹

theorem poincareReparamTime_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    poincareReparamTime f x t =
      ∫ s in (0 : ℝ)..t, ((poincareW (poincareLift (x s))) ^ (polyFieldDegree f - 1))⁻¹ := by
  rfl

@[simp] theorem poincareReparamTime_zero {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : poincareReparamTime f x 0 = 0 := by
  simp [poincareReparamTime]

private theorem one_le_poincareReparamIntegrand {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ ((poincareW (poincareLift x)) ^ (polyFieldDegree f - 1))⁻¹ := by
  have hw_pos : 0 < poincareW (poincareLift x) := poincareW_poincareLift_pos x
  have hw_le_one : poincareW (poincareLift x) ≤ 1 := by
    rw [poincareW_poincareLift]
    refine inv_le_one_of_one_le₀ ?_
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
  exact (one_le_inv₀ (pow_pos hw_pos _)).mpr (pow_le_one₀ hw_pos.le hw_le_one)

private theorem continuousOn_poincareReparamIntegrand {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hx : ContinuousOn x s) :
    ContinuousOn
      (fun r ↦ ((poincareW (poincareLift (x r))) ^ (polyFieldDegree f - 1))⁻¹) s :=
  (((continuous_poincareW.comp continuous_poincareLift).comp_continuousOn hx).pow
    (polyFieldDegree f - 1)).inv₀ fun r _ ↦ pow_ne_zero _ (poincareW_poincareLift_pos (x r)).ne'

/-- For every continuous curve `x` on `[0, t]` (`t ≥ 0`), `t ≤ poincareReparamTime f x t`. -/
theorem self_le_poincareReparamTime {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (hx : ContinuousOn x (Set.Icc 0 t)) :
    t ≤ poincareReparamTime f x t := by
  have hint : IntervalIntegrable
      (fun r ↦ ((poincareW (poincareLift (x r))) ^ (polyFieldDegree f - 1))⁻¹)
      MeasureTheory.volume 0 t :=
    (continuousOn_poincareReparamIntegrand f hx).intervalIntegrable_of_Icc ht
  have hmono := intervalIntegral.integral_mono_on ht intervalIntegrable_const hint
    fun s _ ↦ one_le_poincareReparamIntegrand f (x s)
  simpa [poincareReparamTime] using hmono

/-- Monotonicity of `poincareReparamTime f x` on `[0, T]` when `x` is continuous on `[0, T]`. -/
theorem monotoneOn_poincareReparamTime_Icc {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hx : ContinuousOn x (Set.Icc 0 T)) :
    MonotoneOn (poincareReparamTime f x) (Set.Icc 0 T) := by
  intro a ha b hb hab
  have hint_0a : IntervalIntegrable
      (fun r ↦ ((poincareW (poincareLift (x r))) ^ (polyFieldDegree f - 1))⁻¹)
      MeasureTheory.volume 0 a :=
    ((continuousOn_poincareReparamIntegrand f hx).mono
      (Set.Icc_subset_Icc_right (hab.trans hb.2))).intervalIntegrable_of_Icc ha.1
  have hint_ab : IntervalIntegrable
      (fun r ↦ ((poincareW (poincareLift (x r))) ^ (polyFieldDegree f - 1))⁻¹)
      MeasureTheory.volume a b :=
    ((continuousOn_poincareReparamIntegrand f hx).mono
      (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
  rw [poincareReparamTime_def, poincareReparamTime_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab]
  have hnonneg : 0 ≤ ∫ s in a..b,
      ((poincareW (poincareLift (x s))) ^ (polyFieldDegree f - 1))⁻¹ :=
    intervalIntegral.integral_nonneg hab fun s _ ↦
      le_trans zero_le_one (one_le_poincareReparamIntegrand f (x s))
  linarith

private theorem eqOn_Icc_of_scaled_poincarePolyField {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) {wInv : ℝ → ℝ}
    (hw_cont : ContinuousOn wInv (Set.Icc 0 T)) (hw_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ wInv s)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hz0 : z₁ 0 = z₂ 0)
    (hz₁_hem : ∀ s ∈ Set.Icc 0 T, z₁ s ∈ poincareHemisphere n)
    (hz₂_hem : ∀ s ∈ Set.Icc 0 T, z₂ s ∈ poincareHemisphere n)
    (hz₁_d : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt z₁ (wInv s • evalPoincarePolyField f (z₁ s)) (Set.Icc 0 T) s)
    (hz₂_d : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt z₂ (wInv s • evalPoincarePolyField f (z₂ s)) (Set.Icc 0 T) s) :
    EqOn z₁ z₂ (Set.Icc 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | _
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; exact hz0
  · obtain ⟨L, hL⟩ := exists_lipschitzOnWith_poincarePolyField f
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    let C : ℝ := max C₀ 0
    let V : ℝ → ℝ := fun s ↦ ‖(z₁ - z₂) s‖ ^ 2
    let V' : ℝ → ℝ := fun s ↦ 2 * inner ℝ ((z₁ - z₂) s)
      (wInv s • (evalPoincarePolyField f (z₁ s) - evalPoincarePolyField f (z₂ s)))
    have hz₁_cont : ContinuousOn z₁ (Set.Icc 0 T) := fun s hs ↦ (hz₁_d s hs).continuousWithinAt
    have hz₂_cont : ContinuousOn z₂ (Set.Icc 0 T) := fun s hs ↦ (hz₂_d s hs).continuousWithinAt
    have hV_cont : ContinuousOn V (Set.Icc 0 T) := (hz₁_cont.sub hz₂_cont).norm.pow 2
    have hV_d : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦ by
      have hd_sub : HasDerivWithinAt (z₁ - z₂)
          (wInv s • (evalPoincarePolyField f (z₁ s) - evalPoincarePolyField f (z₂ s)))
          (Set.Icc 0 T) s :=
        ((hz₁_d s (Set.Ico_subset_Icc_self hs)).sub
          (hz₂_d s (Set.Ico_subset_Icc_self hs))).congr_deriv (smul_sub _ _ _).symm
      exact ODE.hasDerivWithinAt_norm_sq (hd_sub.mono_of_mem_nhdsWithin (mem_of_superset
        (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hs.2))
        fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.le⟩))
    have hV_le : ∀ s ∈ Set.Ico 0 T, V' s ≤ -(-(2 * C * (L : ℝ))) * V s := fun s hs ↦ by
      have hs_Icc := Set.Ico_subset_Icc_self hs
      have hw_le : wInv s ≤ C := by
        have hb := hC₀ s hs_Icc; rw [Real.norm_of_nonneg (hw_nn s hs_Icc)] at hb
        exact hb.trans (le_max_left C₀ 0)
      have hlip := hL.norm_sub_le (hz₁_hem s hs_Icc) (hz₂_hem s hs_Icc)
      have hinner : inner ℝ (z₁ s - z₂ s)
            (wInv s • (evalPoincarePolyField f (z₁ s) - evalPoincarePolyField f (z₂ s))) ≤
          C * (L : ℝ) * ‖z₁ s - z₂ s‖ ^ 2 := by
        calc inner ℝ (z₁ s - z₂ s)
              (wInv s • (evalPoincarePolyField f (z₁ s) - evalPoincarePolyField f (z₂ s)))
            ≤ ‖z₁ s - z₂ s‖ *
                ‖wInv s • (evalPoincarePolyField f (z₁ s) - evalPoincarePolyField f (z₂ s))‖ :=
              real_inner_le_norm _ _
          _ = ‖z₁ s - z₂ s‖ *
                (wInv s * ‖evalPoincarePolyField f (z₁ s) - evalPoincarePolyField f (z₂ s)‖) := by
              rw [norm_smul, Real.norm_of_nonneg (hw_nn s hs_Icc)]
          _ ≤ ‖z₁ s - z₂ s‖ * (C * ((L : ℝ) * ‖z₁ s - z₂ s‖)) := by gcongr
          _ = C * (L : ℝ) * ‖z₁ s - z₂ s‖ ^ 2 := by ring
      dsimp [V', V]; linarith
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le ht
    have hV0 : V 0 = 0 := by simp [V, hz0]
    rw [hV0, zero_mul] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbound (sq_nonneg _))))

/-- Exact trajectory reparameterization identity: along any trajectory `x` of `x' = f(x)` on
`[0, T]` (`T ≥ 0`), `poincareLift (x t) = y (poincareReparamTime f x t)` where `y` is any global
`[0, ∞)` solution of `evalPoincarePolyField f` starting at `poincareLift (x 0)`. -/
theorem poincareLift_eq_comp_poincareReparamTime {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (evalPolyField f (x t)) (Set.Icc 0 T) t)
    {y : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hy0 : y 0 = poincareLift (x 0))
    (hy_sol : ∀ τ ∈ Set.Ici (0 : ℝ),
      y τ ∈ poincareHemisphere n ∧
      HasDerivWithinAt y (evalPoincarePolyField f (y τ)) (Set.Ici 0) τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    poincareLift (x t) = y (poincareReparamTime f x t) := by
  let wInv : ℝ → ℝ := fun s ↦ ((poincareW (poincareLift (x s))) ^ (polyFieldDegree f - 1))⁻¹
  let τ : ℝ → ℝ := poincareReparamTime f x
  have hw_cont : ContinuousOn wInv (Set.Icc 0 T) :=
    continuousOn_poincareReparamIntegrand f hx_cont
  have hτ_maps : MapsTo τ (Set.Icc 0 T) (Set.Ici 0) := fun s hs ↦
    hs.1.trans (self_le_poincareReparamTime f hs.1 (hx_cont.mono (Set.Icc_subset_Icc_right hs.2)))
  refine eqOn_Icc_of_scaled_poincarePolyField f hT hw_cont
    (fun s _ ↦ le_trans zero_le_one (one_le_poincareReparamIntegrand f (x s)))
    (by simp [τ, hy0])
    (fun s _ ↦ poincareLift_mem_poincareHemisphere (x s))
    (fun s hs ↦ (hy_sol (τ s) (hτ_maps hs)).1)
    (fun s hs ↦ ?_)
    (fun s hs ↦ ?_) ht
  · have hd := hasDerivWithinAt_poincareLift_comp f (hx_deriv s hs)
    have hw_ne : poincareW (poincareLift (x s)) ≠ 0 := (poincareW_poincareLift_pos (x s)).ne'
    refine hd.congr_deriv ?_
    rw [evalPoincarePolyField_eq_smul_poincareRationalField f hw_ne, smul_smul]
    dsimp [wInv]; rw [inv_mul_cancel₀ (pow_ne_zero _ hw_ne), one_smul]
  · have hτ_d : HasDerivWithinAt τ (wInv s) (Set.Icc 0 T) s :=
      hasDerivWithinAt_integral_Icc hT hw_cont hs
    exact (hy_sol (τ s) (hτ_maps hs)).2.scomp s hτ_d hτ_maps

/-- Finite-time blow-up in the original polynomial system maps to infinite time `τ₀ = ∞` under
time reparameterization: if `x` is a `C¹` solution of `x' = f(x)` on `[0, t₀)` (`t₀ > 0`) with
`‖x(t)‖ → ∞` as `t → t₀⁻`, then `poincareReparamTime f x t → ∞` as `t → t₀⁻`. -/
theorem tendsto_poincareReparamTime_atTop_of_blowup {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx_c1 : ContDiffOn ℝ 1 x (Set.Ico 0 t₀))
    (hx_deriv : ∀ t ∈ Set.Ico 0 t₀, HasDerivWithinAt x (evalPolyField f (x t)) (Set.Ico 0 t₀) t)
    (hblowup : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] t₀) atTop) :
    Tendsto (poincareReparamTime f x) (𝓝[<] t₀) atTop := by
  obtain ⟨y, hy_c1, hy0, hy_sol, -⟩ :=
    existsUnique_globalTrajectory_poincarePolyField f (poincareLift_mem_poincareHemisphere (x 0))
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_exp_lower_bound_poincareW f
  have hx_cont : ContinuousOn x (Set.Ico 0 t₀) := hx_c1.continuousOn
  have hreparam_eq : ∀ t ∈ Set.Ico 0 t₀,
      poincareLift (x t) = y (poincareReparamTime f x t) := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 t₀ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact poincareLift_eq_comp_poincareReparamTime f ht.1 (hx_cont.mono hsub)
      (fun s hs ↦ (hx_deriv s (hsub hs)).mono hsub) hy0 hy_sol ⟨ht.1, le_rfl⟩
  have hmono : MonotoneOn (poincareReparamTime f x) (Set.Ico 0 t₀) := fun a ha b hb hab ↦
    monotoneOn_poincareReparamTime_Icc f
      (hx_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hb.2⟩) ⟨ha.1, hab⟩ ⟨hb.1, le_rfl⟩ hab
  rw [Filter.tendsto_atTop]
  intro B
  by_contra hnot_ev
  have hlt_all : ∀ t ∈ Set.Ico 0 t₀, poincareReparamTime f x t < max B 0 := fun t ht ↦ by
    by_contra hge; push Not at hge; apply hnot_ev
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    exact (le_max_left B 0).trans (hge.trans (hmono ht ⟨ht.1.trans hs.1.le, hs.2⟩ hs.1.le))
  let B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right B 0
  have hy_traj : IsFiniteTrajectory (poincarePolyField f) (poincareHemisphere n) B₀ y :=
    isFiniteTrajectory_iff.mpr ⟨hB₀_nonneg, hy_c1.mono Set.Icc_subset_Ici_self,
      hy0 ▸ poincareLift_mem_poincareHemisphere (x 0),
      fun u hu ↦ (hy_sol u hu.1).2.mono Set.Icc_subset_Ici_self⟩
  let c : ℝ := poincareW (poincareLift (x 0)) * Real.exp (-M * B₀)
  have hc_pos : 0 < c := mul_pos (poincareW_poincareLift_pos (x 0)) (Real.exp_pos _)
  have hw_lower : ∀ t ∈ Set.Ico 0 t₀, c ≤ poincareW (poincareLift (x t)) := fun t ht ↦ by
    let u := poincareReparamTime f x t
    have hu_nonneg : 0 ≤ u := ht.1.trans (self_le_poincareReparamTime f ht.1
      (hx_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩))
    have hw_u := hM_bound B₀ hB₀_nonneg y hy_traj u ⟨hu_nonneg, (hlt_all t ht).le⟩
    rw [hy0, ← hreparam_eq t ht] at hw_u
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [(hlt_all t ht).le]))
      (poincareW_poincareLift_pos (x 0)).le) hw_u
  obtain ⟨t, ht_norm, ht_Ioo⟩ :=
    ((hblowup.eventually_gt_atTop (c⁻¹)).and (Ioo_mem_nhdsLT ht₀)).exists
  have hw_t := hw_lower t ⟨ht_Ioo.1.le, ht_Ioo.2⟩
  have hw_lt : poincareW (poincareLift (x t)) < c := by
    rw [poincareW_poincareLift]
    have h1 : ‖x t‖ ≤ Real.sqrt (1 + ‖x t‖ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x t))]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (inv_lt_comm₀ hc_pos (Real.sqrt_pos.mpr (by positivity))).mp (lt_of_lt_of_le ht_norm h1)
  linarith

/-- Equivalence between the compactified extreme-value problem for `poincarePolyField f` starting
in `poincareInitialLift X₀` and `boundedCostExtremeValue f X₀`. -/
theorem sSup_poincarePolyField_poincareInitialLift_eq_boundedCostExtremeValue {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    sSup {r | ∃ τ y,
      IsFiniteTrajectory (poincarePolyField f) (poincareInitialLift X₀) τ y ∧
        r = ‖poincareZ (y τ)‖ ^ 2} =
      boundedCostExtremeValue f X₀ := by
  rw [boundedCostExtremeValue_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, y, hy, rfl⟩
    obtain ⟨hτ, hy_c1, hy0_mem, hy_deriv⟩ := isFiniteTrajectory_iff.mp hy
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := mem_poincareInitialLift_iff.mp hy0_mem
    obtain ⟨y_glob, -, hy_glob0, hy_glob_sol, -⟩ :=
      existsUnique_globalTrajectory_poincarePolyField f (poincareLift_mem_poincareHemisphere x₀)
    have hy_tau_eq : y τ = y_glob τ :=
      eqOn_Icc_of_scaled_poincarePolyField f hτ (wInv := fun _ ↦ 1) continuousOn_const
        (fun _ _ ↦ zero_le_one) (hx₀_eq.symm.trans hy_glob0.symm)
        (fun s hs ↦ mem_poincareHemisphere_of_poincarePolyField f hτ
          (hx₀_eq ▸ poincareLift_mem_poincareHemisphere x₀) hy_c1.continuousOn hy_deriv hs)
        (fun s hs ↦ (hy_glob_sol s hs.1).1)
        (fun s hs ↦ by rw [one_smul, evalPoincarePolyField_def]; exact hy_deriv s hs)
        (fun s hs ↦ by rw [one_smul]; exact (hy_glob_sol s hs.1).2.mono Set.Icc_subset_Ici_self)
        ⟨hτ, le_rfl⟩
    obtain ⟨J, γ, _, _, _, hγ0, hγ_c1_J, hγ_sol, hbnd, hunb⟩ := exists_maximal_c1_polyFlow f x₀
    have hexists_t₁ : ∃ t₁ ≥ 0, Set.Icc 0 t₁ ⊆ J ∧ poincareReparamTime f γ t₁ = τ := by
      by_cases hbdd : BddAbove J
      · obtain ⟨ht₀_pos, hIco_sub, hesc⟩ := hbnd hbdd
        have hblow : Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] (sSup J)) atTop := by
          rw [Filter.tendsto_atTop]; intro R
          filter_upwards [hesc (Metric.closedBall 0 (max R 0)) (isCompact_closedBall 0 _)]
            with t ht_not
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at ht_not
          exact (le_max_left R 0).trans ht_not.le
        have htau_top := tendsto_poincareReparamTime_atTop_of_blowup f ht₀_pos
          (hγ_c1_J.mono hIco_sub)
          (fun t ht ↦ (hγ_sol t (hIco_sub ht)).hasDerivWithinAt) hblow
        obtain ⟨t₂, ht₂_gt, ht₂_Ioo⟩ :=
          ((htau_top.eventually_gt_atTop τ).and (Ioo_mem_nhdsLT ht₀_pos)).exists
        have hIcc_sub : Set.Icc 0 t₂ ⊆ J := fun t ht ↦ hIco_sub ⟨ht.1, ht.2.trans_lt ht₂_Ioo.2⟩
        have hτ_cont : ContinuousOn (poincareReparamTime f γ) (Set.Icc 0 t₂) :=
          fun u hu ↦ (hasDerivWithinAt_integral_Icc ht₂_Ioo.1.le
            (continuousOn_poincareReparamIntegrand f (hγ_c1_J.mono hIcc_sub).continuousOn)
            hu).continuousWithinAt
        obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc ht₂_Ioo.1.le hτ_cont
          ⟨by simp [hτ], ht₂_gt.le⟩
        exact ⟨t₁, ht₁_mem.1, (Set.Icc_subset_Icc_right ht₁_mem.2).trans hIcc_sub, ht₁_eq⟩
      · have hIcc_sub : Set.Icc 0 τ ⊆ J := Set.Icc_subset_Ici_self.trans (hunb hbdd)
        have hτ_cont : ContinuousOn (poincareReparamTime f γ) (Set.Icc 0 τ) :=
          fun u hu ↦ (hasDerivWithinAt_integral_Icc hτ
            (continuousOn_poincareReparamIntegrand f (hγ_c1_J.mono hIcc_sub).continuousOn)
            hu).continuousWithinAt
        obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc hτ hτ_cont
          ⟨by simp [hτ], self_le_poincareReparamTime f hτ (hγ_c1_J.mono hIcc_sub).continuousOn⟩
        exact ⟨t₁, ht₁_mem.1, (Set.Icc_subset_Icc_right ht₁_mem.2).trans hIcc_sub, ht₁_eq⟩
    obtain ⟨t₁, ht₁_nonneg, ht₁_sub, ht₁_eq⟩ := hexists_t₁
    have hγ_traj : IsFiniteTrajectory f X₀ t₁ γ :=
      isFiniteTrajectory_iff.mpr ⟨ht₁_nonneg, hγ_c1_J.mono ht₁_sub, hγ0 ▸ hx₀,
        fun t ht ↦ (hγ_sol t (ht₁_sub ht)).hasDerivWithinAt⟩
    have hlift_eq : poincareLift (γ t₁) = y_glob τ := by
      rw [← ht₁_eq]
      exact poincareLift_eq_comp_poincareReparamTime f ht₁_nonneg
        (hγ_c1_J.mono ht₁_sub).continuousOn
        (fun t ht ↦ (hγ_sol t (ht₁_sub ht)).hasDerivWithinAt)
        (by rw [hy_glob0, hγ0]) hy_glob_sol ⟨ht₁_nonneg, le_rfl⟩
    exact ⟨t₁, γ, hγ_traj, by rw [hy_tau_eq, ← hlift_eq, norm_sq_poincareZ_poincareLift]⟩
  · rintro ⟨T, γ, hγ, rfl⟩
    obtain ⟨hT, hγ_c1, hγ0, hγ_deriv⟩ := isFiniteTrajectory_iff.mp hγ
    obtain ⟨y, hy_c1, hy0, hy_sol, -⟩ :=
      existsUnique_globalTrajectory_poincarePolyField f
        (poincareLift_mem_poincareHemisphere (γ 0))
    let τ := poincareReparamTime f γ T
    have hτ_nonneg : 0 ≤ τ := hT.trans (self_le_poincareReparamTime f hT hγ_c1.continuousOn)
    have hy_traj : IsFiniteTrajectory (poincarePolyField f) (poincareInitialLift X₀) τ y :=
      isFiniteTrajectory_iff.mpr ⟨hτ_nonneg, hy_c1.mono Set.Icc_subset_Ici_self,
        mem_poincareInitialLift_iff.mpr ⟨γ 0, hγ0, hy0.symm⟩,
        fun u hu ↦ (hy_sol u hu.1).2.mono Set.Icc_subset_Ici_self⟩
    have hlift_eq : poincareLift (γ T) = y τ :=
      poincareLift_eq_comp_poincareReparamTime f hT hγ_c1.continuousOn hγ_deriv hy0 hy_sol
        ⟨hT, le_rfl⟩
    exact ⟨τ, y, hy_traj, by rw [← hlift_eq, norm_sq_poincareZ_poincareLift]⟩

/-- Under `HasBallConstraint g K`, the supremum of `‖poincareZ (y τ)‖²` over all finite-horizon
trajectories of `poincarePolyField f` starting in `homogenizedInitialSet g` equals
`boundedCostExtremeValue f (semialgebraicSet g)`. -/
theorem sSup_poincarePolyField_homogenizedInitialSet_eq_boundedCostExtremeValue {n N : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {g : Fin N → MvPolynomial (Fin n) ℝ} {K : ℝ}
    (hball : HasBallConstraint g K) :
    sSup {r | ∃ τ y,
      IsFiniteTrajectory (poincarePolyField f) (homogenizedInitialSet g) τ y ∧
        r = ‖poincareZ (y τ)‖ ^ 2} =
      boundedCostExtremeValue f (semialgebraicSet g) := by
  rw [← poincareInitialLift_eq_homogenizedInitialSet hball]
  exact sSup_poincarePolyField_poincareInitialLift_eq_boundedCostExtremeValue f (semialgebraicSet g)

/-! ### Part 4: Illustrative Examples of Transient Peak and Finite-Time Blow-Up -/

/-- Planar cubic polynomial vector field with stable elliptic limit cycle `x₁² + x₂² / 4 = 1`:
`f₁(x) = x₂ / 2 - 2 κ x₁ (x₁² + x₂² / 4 - 1)` and
`f₂(x) = -2 x₁ - (κ / 2) x₂ (x₁² + x₂² / 4 - 1)`. -/
noncomputable def ellipticLimitCycleField (κ : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.C (1 / 2) * MvPolynomial.X 1 -
      MvPolynomial.C (2 * κ) * MvPolynomial.X 0 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (1 / 4) * MvPolynomial.X 1 ^ 2 - 1),
    MvPolynomial.C (-2) * MvPolynomial.X 0 -
      MvPolynomial.C (κ / 2) * MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (1 / 4) * MvPolynomial.X 1 ^ 2 - 1)]

theorem ellipticLimitCycleField_def (κ : ℝ) :
    ellipticLimitCycleField κ =
      ![MvPolynomial.C (1 / 2) * MvPolynomial.X 1 -
          MvPolynomial.C (2 * κ) * MvPolynomial.X 0 *
            (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (1 / 4) * MvPolynomial.X 1 ^ 2 - 1),
        MvPolynomial.C (-2) * MvPolynomial.X 0 -
          MvPolynomial.C (κ / 2) * MvPolynomial.X 1 *
            (MvPolynomial.X 0 ^ 2 + MvPolynomial.C (1 / 4) * MvPolynomial.X 1 ^ 2 - 1)] := by
  rfl

@[simp] theorem evalPolyField_ellipticLimitCycleField_zero (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField (ellipticLimitCycleField κ) x 0 =
      x 1 / 2 - 2 * κ * x 0 * (x 0 ^ 2 + x 1 ^ 2 / 4 - 1) := by
  simp only [evalPolyField_apply, ellipticLimitCycleField, Matrix.cons_val_zero, evalEuclid_sub,
    evalEuclid_mul, evalEuclid_add, evalEuclid_pow, evalEuclid_C, evalEuclid_X, evalEuclid_one]
  ring

@[simp] theorem evalPolyField_ellipticLimitCycleField_one (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField (ellipticLimitCycleField κ) x 1 =
      -2 * x 0 - (κ / 2) * x 1 * (x 0 ^ 2 + x 1 ^ 2 / 4 - 1) := by
  simp only [evalPolyField_apply, ellipticLimitCycleField, Matrix.cons_val_one,
    Matrix.cons_val_zero, evalEuclid_sub, evalEuclid_mul, evalEuclid_add, evalEuclid_pow,
    evalEuclid_C, evalEuclid_X, evalEuclid_one]
  ring

/-- Explicit periodic parameterization `t ↦ (cos t, -2 sin t)` of the invariant ellipse
`x₁² + x₂² / 4 = 1`. -/
noncomputable def ellipticLimitCycleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t, -2 * Real.sin t]

theorem ellipticLimitCycleCurve_def (t : ℝ) :
    ellipticLimitCycleCurve t = !₂[Real.cos t, -2 * Real.sin t] := by rfl

@[simp] theorem ellipticLimitCycleCurve_zero_coord (t : ℝ) :
    ellipticLimitCycleCurve t 0 = Real.cos t := by rfl

@[simp] theorem ellipticLimitCycleCurve_one_coord (t : ℝ) :
    ellipticLimitCycleCurve t 1 = -2 * Real.sin t := by rfl

/-- The curve `ellipticLimitCycleCurve` lies on the ellipse `{x | x₀² + x₁² / 4 = 1}` for all `t`,
solves `x' = evalPolyField (ellipticLimitCycleField κ) x` on `ℝ`, satisfies `‖x‖ ≤ 2` everywhere
on the ellipse, and attains Euclidean norm `2` at `t = π / 2`. -/
theorem ellipticLimitCycleCurve_properties (κ : ℝ) :
    (∀ t : ℝ, (ellipticLimitCycleCurve t 0) ^ 2 + (ellipticLimitCycleCurve t 1) ^ 2 / 4 = 1) ∧
    (∀ t : ℝ, HasDerivAt ellipticLimitCycleCurve
      (evalPolyField (ellipticLimitCycleField κ) (ellipticLimitCycleCurve t)) t) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 2 + x 1 ^ 2 / 4 = 1 → ‖x‖ ≤ 2) ∧
    ‖ellipticLimitCycleCurve (Real.pi / 2)‖ = 2 := by
  have hcs : ∀ t : ℝ, Real.cos t ^ 2 + (-2 * Real.sin t) ^ 2 / 4 = 1 := fun t ↦ by
    calc Real.cos t ^ 2 + (-2 * Real.sin t) ^ 2 / 4
        = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq t
  refine ⟨fun t ↦ hcs t, fun t ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · refine hasDerivAt_euclid_of_coord fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, ellipticLimitCycleCurve_zero_coord,
        evalPolyField_ellipticLimitCycleField_zero, ellipticLimitCycleCurve_one_coord]
      rw [hcs t]; exact (Real.hasDerivAt_cos t).congr_deriv (by ring)
    · simp only [Fin.mk_one, ellipticLimitCycleCurve_one_coord,
        evalPolyField_ellipticLimitCycleField_one, ellipticLimitCycleCurve_zero_coord]
      rw [hcs t]; exact ((Real.hasDerivAt_sin t).const_mul (-2)).congr_deriv (by ring)
  · have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [sq_nonneg (x 0)]
    exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
  · have hsq : ‖ellipticLimitCycleCurve (Real.pi / 2)‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem mul_sub_le_of_hasDerivAt_ge {g g' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Set.Icc a b, HasDerivAt g (g' s) s)
    (hge : ∀ s ∈ Set.Ioo a b, c ≤ g' s) :
    c * (b - a) ≤ g b - g a :=
  (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hg s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hg s (Set.Ioo_subset_Icc_self hs)).deriv]
      exact hge s hs)
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- Transient peak above both the initial norm `7 / 5` and the limit-cycle norm `2`: for
`κ = 1 / 10` and `x₀ = (-7 / 5, 0)`, there exists a finite-horizon trajectory `γ` on `[0, τ]`
(`τ > 0`) with `γ 0 = (-7 / 5, 0)` and `2 < ‖γ τ‖`. -/
theorem exists_transientPeak_ellipticLimitCycleField :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-7 / 5, 0]
    ‖x₀‖ = 7 / 5 ∧
      ∃ τ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        γ 0 = x₀ ∧
        IsFiniteTrajectory (ellipticLimitCycleField (1 / 10)) {x₀} τ γ ∧
        2 < ‖γ τ‖ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-7 / 5, 0]
  have hx₀_norm : ‖x₀‖ = 7 / 5 := by
    have hsq : ‖x₀‖ ^ 2 = (7 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₀]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg x₀) (by positivity)).mp hsq
  refine ⟨hx₀_norm, ?_⟩
  let v := evalPolyField (ellipticLimitCycleField (1 / 10))
  let E : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2 / 4
  let rate : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 / 5) * x 0 ^ 2 + (1 / 40) * x 1 ^ 2
  have hE_x₀ : E x₀ = 49 / 25 := by simp [E, x₀]; norm_num
  have hE_deriv : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) (t : ℝ),
      HasDerivWithinAt δ (v (δ t)) s t →
      HasDerivWithinAt (fun r ↦ E (δ r) - 1) (-(E (δ t) - 1) * rate (δ t)) s t := by
    intro δ s t hδ
    refine (((hasDerivWithinAt_coord hδ 0).pow 2).add
      (((hasDerivWithinAt_coord hδ 1).pow 2).div_const 4)).sub_const 1 |>.congr_deriv ?_
    dsimp [v, E, rate]
    rw [evalPolyField_ellipticLimitCycleField_zero, evalPolyField_ellipticLimitCycleField_one]; ring
  obtain ⟨J, γ, _, hJ_ord, h0J, hγ0, hγ_c1_J, hγ_sol, hbnd, hunb⟩ :=
    exists_maximal_c1_polyFlow (ellipticLimitCycleField (1 / 10)) x₀
  have hE_on_J : ∀ t ∈ J, 0 ≤ t → 1 < E (γ t) ∧ E (γ t) ≤ 49 / 25 := fun t ht ht0 ↦ by
    have hsub : Set.Icc 0 t ⊆ J := hJ_ord.out h0J ht
    have hc0 : ContinuousOn (fun s ↦ γ s 0) (Set.Icc 0 t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn (hγ_c1_J.mono hsub).continuousOn
    have hc1 : ContinuousOn (fun s ↦ γ s 1) (Set.Icc 0 t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn (hγ_c1_J.mono hsub).continuousOn
    have hrate_cont : ContinuousOn (fun s ↦ rate (γ s)) (Set.Icc 0 t) :=
      (continuousOn_const.mul (hc0.pow 2)).add (continuousOn_const.mul (hc1.pow 2))
    have hE_eq := eq_mul_exp_of_hasDerivWithinAt_neg_mul_Icc ht0 hrate_cont
      (fun u hu ↦ hE_deriv γ (Set.Icc 0 t) u (hγ_sol u (hsub hu)).hasDerivWithinAt) ⟨ht0, le_rfl⟩
    rw [hγ0, hE_x₀] at hE_eq
    have hpos : 0 < (49 / 25 - 1 : ℝ) * Real.exp (-∫ s in (0 : ℝ)..t, rate (γ s)) :=
      mul_pos (by norm_num) (Real.exp_pos _)
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, rate (γ s) :=
      intervalIntegral.integral_nonneg ht0 fun s _ ↦ by dsimp [rate]; positivity
    have hexp_le : Real.exp (-∫ s in (0 : ℝ)..t, rate (γ s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by linarith, by nlinarith⟩
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ J := hunb fun hbdd ↦ by
    obtain ⟨hb_pos, hIco_sub, hesc⟩ := hbnd hbdd
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
      (hesc (Metric.closedBall 0 (14 / 5)) (isCompact_closedBall 0 _))).exists
    apply ht_notK
    rw [Metric.mem_closedBall, dist_zero_right]
    have hEb := (hE_on_J t (hIco_sub ⟨ht_Ioo.1.le, ht_Ioo.2⟩) ht_Ioo.1.le).2
    have hsq : ‖γ t‖ ^ 2 ≤ (14 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [E] at hEb
      nlinarith [sq_nonneg (γ t 0)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hγ_c1 : ContDiffOn ℝ 1 γ (Set.Ici 0) := hγ_c1_J.mono hIci_sub
  have hγ_at : ∀ t ≥ 0, HasDerivAt γ (v (γ t)) t := fun t ht ↦ hγ_sol t (hIci_sub ht)
  have hE_bounds : ∀ t ≥ 0, 1 < E (γ t) ∧ E (γ t) ≤ 49 / 25 := fun t ht ↦
    hE_on_J t (hIci_sub ht) ht
  have hnot_all_neg : ¬ ∀ t ∈ Set.Icc (0 : ℝ) 6, γ t 0 < 0 := by
    intro hneg
    have hγ0_deriv : ∀ t ≥ 0, HasDerivAt (fun s ↦ γ s 0)
        (γ t 1 / 2 - (1 / 5) * γ t 0 * (E (γ t) - 1)) t := fun t ht ↦ by
      have hd := hasDerivAt_coord (hγ_at t ht) 0
      dsimp [v] at hd; rw [evalPolyField_ellipticLimitCycleField_zero] at hd
      exact hd.congr_deriv (by dsimp [E]; ring)
    have hγ1_deriv : ∀ t ≥ 0, HasDerivAt (fun s ↦ γ s 1)
        (-2 * γ t 0 - (1 / 20) * γ t 1 * (E (γ t) - 1)) t := fun t ht ↦ by
      have hd := hasDerivAt_coord (hγ_at t ht) 1
      dsimp [v] at hd; rw [evalPolyField_ellipticLimitCycleField_one] at hd
      exact hd.congr_deriv (by dsimp [E]; ring)
    have hγ1_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 6, 0 ≤ γ t 1 := by
      have hle_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 6, -γ t 1 ≤ 0 :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt
          (fun s hs ↦ ((hγ1_deriv s hs.1).neg).continuousAt.continuousWithinAt)
          (fun s hs ↦ ((hγ1_deriv s hs.1).neg).hasDerivWithinAt)
          (by simp [hγ0, x₀])
          fun s hs hgt ↦ by
            have hE1 : 0 < E (γ s) - 1 := sub_pos.mpr (hE_bounds s hs.1).1
            have h0neg : γ s 0 < 0 := hneg s (Set.Ico_subset_Icc_self hs)
            nlinarith
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hcont : ContinuousWithinAt (fun s ↦ γ s 1) (Set.Ico 0 6) 6 :=
          (hγ1_deriv 6 (by norm_num)).continuousAt.continuousWithinAt
        have hne : (𝓝[Set.Ico 0 6] (6 : ℝ)).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT (by norm_num : (0 : ℝ) < 6)]; infer_instance
        exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ by
          linarith [hle_Ico s hs])
      · linarith [hle_Ico t ⟨ht.1, hlt⟩]
    have hγ1_rate_when_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 6, γ t 1 ≤ 1 →
        19 / 20 ≤ -2 * γ t 0 - (1 / 20) * γ t 1 * (E (γ t) - 1) := fun t ht hle1 ↦ by
      have hnn : 0 ≤ γ t 1 := hγ1_nonneg t ht
      have hsq1 : (γ t 1) ^ 2 ≤ 1 := by nlinarith
      have hEb := hE_bounds t ht.1
      have hsq0 : 3 / 4 < (γ t 0) ^ 2 := by dsimp [E] at hEb; linarith
      have hlt_half : γ t 0 < -1 / 2 := by nlinarith [hneg t ht]
      nlinarith
    have hexists_t₁ : ∃ t₁ ∈ Set.Icc (0 : ℝ) 2, 1 ≤ γ t₁ 1 := by
      by_contra hnot; push Not at hnot
      have hgrow := mul_sub_le_of_hasDerivAt_ge (a := 0) (b := 2) (c := 19 / 20) (by norm_num)
        (fun s hs ↦ hγ1_deriv s hs.1) fun s hs ↦
          hγ1_rate_when_le_one s ⟨hs.1.le, by linarith [hs.2]⟩ (hnot s ⟨hs.1.le, hs.2.le⟩).le
      have hγ1_0 : γ 0 1 = 0 := by simp [hγ0, x₀]
      linarith [hnot 2 ⟨by norm_num, le_rfl⟩]
    obtain ⟨t₁, ht₁, hγ1_t₁⟩ := hexists_t₁
    have hγ1_ge_one_after : ∀ t ∈ Set.Icc (2 : ℝ) 6, 1 ≤ γ t 1 := by
      have hle_shift : ∀ u ∈ Set.Ico (0 : ℝ) (6 - t₁), 1 - γ (t₁ + u) 1 ≤ 0 :=
        ODE.le_of_hasDerivWithinAt_nonpos_of_gt
          (y := fun u ↦ 1 - γ (t₁ + u) 1)
          (y' := fun u ↦ -(-2 * γ (t₁ + u) 0 - (1 / 20) * γ (t₁ + u) 1 * (E (γ (t₁ + u)) - 1)))
          (fun u hu ↦ (((hγ1_deriv (t₁ + u) (by linarith [ht₁.1, hu.1])).comp u
            ((hasDerivAt_id u).const_add t₁)).const_sub 1).continuousAt.continuousWithinAt)
          (fun u hu ↦ by
            have hd := ((hγ1_deriv (t₁ + u) (by linarith [ht₁.1, hu.1])).comp u
              ((hasDerivAt_id u).const_add t₁)).const_sub 1
            exact (hd.congr_deriv (by ring)).hasDerivWithinAt)
          (by simp; linarith)
          fun u hu hgt ↦ by
            linarith [hγ1_rate_when_le_one (t₁ + u)
              ⟨by linarith [ht₁.1, hu.1], by linarith [hu.2]⟩ (by linarith)]
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hcont : ContinuousWithinAt (fun s ↦ γ s 1) (Set.Ico 2 6) 6 :=
          (hγ1_deriv 6 (by norm_num)).continuousAt.continuousWithinAt
        have hne : (𝓝[Set.Ico 2 6] (6 : ℝ)).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT (by norm_num : (2 : ℝ) < 6)]; infer_instance
        exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ by
          have h := hle_shift (s - t₁) ⟨by linarith [ht₁.2, hs.1], by linarith [hs.2]⟩
          rw [add_sub_cancel] at h; linarith)
      · have h := hle_shift (t - t₁) ⟨by linarith [ht₁.2, ht.1], by linarith [hlt]⟩
        rw [add_sub_cancel] at h; linarith
    have hγ0_at_2 : -7 / 5 ≤ γ 2 0 := by
      have h02 := mul_sub_le_of_hasDerivAt_ge (a := 0) (b := 2) (c := 0) (by norm_num)
        (fun s hs ↦ hγ0_deriv s hs.1) fun s hs ↦ by
          have hnn : 0 ≤ γ s 1 := hγ1_nonneg s ⟨hs.1.le, by linarith [hs.2]⟩
          have h0neg : γ s 0 < 0 := hneg s ⟨hs.1.le, by linarith [hs.2]⟩
          have hE1 : 0 < E (γ s) - 1 := sub_pos.mpr (hE_bounds s hs.1.le).1
          nlinarith
      have h00 : γ 0 0 = -7 / 5 := by simp [hγ0, x₀]
      linarith
    have h26 := mul_sub_le_of_hasDerivAt_ge (a := 2) (b := 6) (c := 1 / 2) (by norm_num)
      (fun s hs ↦ hγ0_deriv s (by linarith [hs.1])) fun s hs ↦ by
        have h1ge : 1 ≤ γ s 1 := hγ1_ge_one_after s (Set.Ioo_subset_Icc_self hs)
        have h0neg : γ s 0 < 0 := hneg s ⟨by linarith [hs.1], hs.2.le⟩
        have hE1 : 0 < E (γ s) - 1 := sub_pos.mpr (hE_bounds s (by linarith [hs.1])).1
        nlinarith
    linarith [hneg 6 ⟨by norm_num, le_rfl⟩]
  push Not at hnot_all_neg
  obtain ⟨t₂, ht₂_mem, ht₂_nonneg⟩ := hnot_all_neg
  have h0_cont : ContinuousOn (fun s ↦ γ s 0) (Set.Icc 0 t₂) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
      (hγ_c1.continuousOn.mono Set.Icc_subset_Ici_self)
  have hγ0_val : γ 0 0 = -7 / 5 := by simp [hγ0, x₀]
  obtain ⟨τ, hτ_mem, hτ_zero⟩ := intermediate_value_Icc ht₂_mem.1 h0_cont ⟨by linarith, ht₂_nonneg⟩
  dsimp only at hτ_zero
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 fun h ↦ by
    rw [← h, hγ0_val] at hτ_zero; norm_num at hτ_zero
  have htraj : IsFiniteTrajectory (ellipticLimitCycleField (1 / 10)) {x₀} τ γ :=
    isFiniteTrajectory_iff.mpr ⟨hτ_pos.le, hγ_c1.mono Set.Icc_subset_Ici_self,
      Set.mem_singleton_iff.mpr hγ0, fun s hs ↦ (hγ_at s hs.1).hasDerivWithinAt⟩
  have hnorm_gt : 2 < ‖γ τ‖ := by
    have hE_gt : 1 < E (γ τ) := (hE_bounds τ hτ_pos.le).1
    have hsq_gt : 2 ^ 2 < ‖γ τ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      dsimp [E] at hE_gt; rw [hτ_zero] at hE_gt ⊢; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_gt
  exact ⟨τ, hτ_pos, γ, hγ0, htraj, hnorm_gt⟩

/-- For `κ = 1 / 10` and `x₀ = (-7 / 5, 0)`, the infinite-horizon extreme value strictly exceeds
the limit-cycle norm `2`. -/
theorem two_lt_origExtremeValue_ellipticLimitCycleField :
    ENNReal.ofReal 2 <
      origExtremeValue (ellipticLimitCycleField (1 / 10))
        {(!₂[-7 / 5, 0] : EuclideanSpace ℝ (Fin 2))} := by
  obtain ⟨_, τ, _, γ, _, htraj, hgt⟩ := exists_transientPeak_ellipticLimitCycleField
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, norm_zero] at hgt; linarith)).mpr hgt)
    (le_origExtremeValue_of_isFiniteTrajectory htraj)

/-- Scalar quadratic polynomial vector field `f₀(x) = x₀²` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarBlowupField : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![MvPolynomial.X 0 ^ 2]

theorem scalarBlowupField_def : scalarBlowupField = ![MvPolynomial.X 0 ^ 2] := by rfl

@[simp] theorem scalarBlowupField_zero : scalarBlowupField 0 = MvPolynomial.X 0 ^ 2 := by rfl

@[simp] theorem evalPolyField_scalarBlowupField_zero (x : EuclideanSpace ℝ (Fin 1)) :
    evalPolyField scalarBlowupField x 0 = x 0 ^ 2 := by
  simp [evalPolyField_apply]

/-- Explicit finite-time blow-up trajectory `t ↦ !₂[(1 - t)⁻¹]` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarBlowupCurve (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  !₂[(1 - t)⁻¹]

theorem scalarBlowupCurve_def (t : ℝ) : scalarBlowupCurve t = !₂[(1 - t)⁻¹] := by rfl

@[simp] theorem scalarBlowupCurve_zero_coord (t : ℝ) :
    scalarBlowupCurve t 0 = (1 - t)⁻¹ := by rfl

/-- The curve `scalarBlowupCurve` (`t ↦ !₂[(1 - t)⁻¹]`) starts at `!₂[1]`, is `C¹` on `[0, 1)`,
solves `x' = evalPolyField scalarBlowupField x` on `[0, 1)`, and satisfies `‖x(t)‖ → ∞` and
`poincareReparamTime scalarBlowupField x t → ∞` as `t → 1⁻`. -/
theorem scalarBlowupCurve_properties :
    scalarBlowupCurve 0 = !₂[1] ∧
      ContDiffOn ℝ 1 scalarBlowupCurve (Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt scalarBlowupCurve
          (evalPolyField scalarBlowupField (scalarBlowupCurve t)) (Set.Ico 0 1) t) ∧
      Tendsto (fun t ↦ ‖scalarBlowupCurve t‖) (𝓝[<] 1) atTop ∧
      Tendsto (poincareReparamTime scalarBlowupField scalarBlowupCurve) (𝓝[<] 1) atTop := by
  have hx0 : scalarBlowupCurve 0 = !₂[1] := by
    ext i; rw [Subsingleton.elim i 0]; simp [scalarBlowupCurve]
  have hx_c1 : ContDiffOn ℝ 1 scalarBlowupCurve (Set.Ico 0 1) := by
    refine contDiffOn_piLp' 2 fun i ↦ ?_
    rw [Subsingleton.elim i 0]
    exact (contDiffOn_const.sub contDiffOn_id).inv fun t ht ↦ sub_ne_zero.mpr (ne_of_gt ht.2)
  have hx_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt scalarBlowupCurve
        (evalPolyField scalarBlowupField (scalarBlowupCurve t)) (Set.Ico 0 1) t := fun t ht ↦ by
    refine hasDerivWithinAt_euclid_of_coord fun i ↦ ?_
    rw [Subsingleton.elim i 0, evalPolyField_scalarBlowupField_zero]
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_sub 1).inv hne
    exact (hd.congr_deriv (by simp [div_eq_mul_inv, sq])).hasDerivWithinAt
  have hblow : Tendsto (fun t ↦ ‖scalarBlowupCurve t‖) (𝓝[<] 1) atTop := by
    have hinv : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hsub : Tendsto (fun s : ℝ ↦ (1 : ℝ) - s) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa only [sub_self] using hsub
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
        exact sub_pos.mpr ht
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    have hpos : 0 < (1 - t)⁻¹ := inv_pos.mpr (sub_pos.mpr ht)
    have hsq : ‖scalarBlowupCurve t‖ ^ 2 = ((1 - t)⁻¹) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
    exact (sq_eq_sq₀ hpos.le (norm_nonneg _)).mp hsq.symm
  exact ⟨hx0, hx_c1, hx_deriv, hblow,
    tendsto_poincareReparamTime_atTop_of_blowup scalarBlowupField (by norm_num) hx_c1 hx_deriv
      hblow⟩

/-- For `scalarBlowupField` starting at `{!₂[1]}`, the original infinite-horizon extreme value is
`⊤`. -/
theorem origExtremeValue_scalarBlowupField_eq_top :
    origExtremeValue scalarBlowupField {(!₂[1] : EuclideanSpace ℝ (Fin 1))} = ⊤ := by
  obtain ⟨hx0, hx_c1, hx_deriv, -, -⟩ := scalarBlowupCurve_properties
  rw [eq_top_iff]
  refine le_of_forall_lt fun q hq ↦ ?_
  let R : ℝ := max q.toReal 0 + 2
  have hR_pos : 2 ≤ R := by dsimp [R]; linarith [le_max_right q.toReal 0]
  let τ : ℝ := 1 - R⁻¹
  have hτ0 : 0 ≤ τ := by
    dsimp [τ]; linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ R)]
  have hτ1 : τ < 1 := by dsimp [τ]; linarith [inv_pos.mpr (by linarith : (0 : ℝ) < R)]
  have hsub : Set.Icc 0 τ ⊆ Set.Ico 0 1 := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ1⟩
  have htraj : IsFiniteTrajectory scalarBlowupField
      {(!₂[1] : EuclideanSpace ℝ (Fin 1))} τ scalarBlowupCurve :=
    isFiniteTrajectory_iff.mpr ⟨hτ0, hx_c1.mono hsub, Set.mem_singleton_iff.mpr hx0,
      fun s hs ↦ (hx_deriv s (hsub hs)).mono hsub⟩
  have hnorm_τ : ‖scalarBlowupCurve τ‖ = R := by
    have h1 : 1 - τ = R⁻¹ := by dsimp [τ]; ring
    have hsq : ‖scalarBlowupCurve τ‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, scalarBlowupCurve_zero_coord, h1,
        inv_inv]
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hsq
  have hq_lt_R : q.toReal < ‖scalarBlowupCurve τ‖ := by
    rw [hnorm_τ]; dsimp [R]; linarith [le_max_left q.toReal 0]
  rw [(ENNReal.ofReal_toReal hq.ne).symm]
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hq_lt_R)
    (le_origExtremeValue_of_isFiniteTrajectory htraj)

/-- For `scalarBlowupField` starting at `{!₂[1]}`, the bounded-cost infinite-horizon extreme value
equals `1`. -/
theorem boundedCostExtremeValue_scalarBlowupField_eq_one :
    boundedCostExtremeValue scalarBlowupField {(!₂[1] : EuclideanSpace ℝ (Fin 1))} = 1 :=
  (origExtremeValue_eq_top_iff
    (Set.singleton_nonempty (!₂[1] : EuclideanSpace ℝ (Fin 1)))).mp
    origExtremeValue_scalarBlowupField_eq_top

end Papers.arxiv_2609_30821
