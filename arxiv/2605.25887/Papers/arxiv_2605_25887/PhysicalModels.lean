module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Ávila, Manuel Castro, Victor
   Michel-Dansac, José M. Gallardo, "Well-Balanced Schemes for Hyperbolic Kinetic Relaxation",
   arXiv:2605.25887, https://arxiv.org/abs/2605.25887. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25887.KineticSplitting
public import Papers.arxiv_2605_25887.WellBalancedReconstruction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Physical Hyperbolic Balance Law Models

This module instantiates the one-dimensional hyperbolic balance law, subcharacteristic stability,
well-balanced reconstruction, and Crank-Nicolson relaxation-source frameworks on the three physical
PDE models from Section 4 of Ávila León, Castro Díaz, Gallardo, and Michel-Dansac
(`arXiv:2605.25887v2`): Burgers' equation with a quadratic source term, the shallow water equations
with bathymetry (lake-at-rest and subcritical/supercritical moving-water Bernoulli equilibria), and
the compressible Euler equations with a gravitational potential.

## Main declarations

- `Papers.«arxiv-2605.25887».burgersBalanceLaw`, `Papers.«arxiv-2605.25887».burgersStationary`,
  `Papers.«arxiv-2605.25887».satisfiesSubcharacteristic_burgers`,
  `Papers.«arxiv-2605.25887».isStationarySolution_burgersStationary`,
  `Papers.«arxiv-2605.25887».hasUniqueCellAvgRecovery_burgersStationaryFamily`,
  `Papers.«arxiv-2605.25887».eq_of_isCrankNicolsonSourceSol_burgers`.
- `Papers.«arxiv-2605.25887».sweBalanceLaw`,
  `Papers.«arxiv-2605.25887».satisfiesSubcharacteristic_swe`,
  `Papers.«arxiv-2605.25887».sweBernoulliHead`, `Papers.«arxiv-2605.25887».sweCriticalDepth`,
  `Papers.«arxiv-2605.25887».sweCriticalDepth_cube`,
  `Papers.«arxiv-2605.25887».strictMono_sweBernoulliHead_subcritical`,
  `Papers.«arxiv-2605.25887».strictAnti_sweBernoulliHead_supercritical`,
  `Papers.«arxiv-2605.25887».hasUniqueCellAvgRecovery_sweSubcritical`,
  `Papers.«arxiv-2605.25887».hasUniqueCellAvgRecovery_sweSupercritical`,
  `Papers.«arxiv-2605.25887».sweLakeAtRest`,
  `Papers.«arxiv-2605.25887».existsUnique_isCrankNicolsonSourceSol_swe`.
- `Papers.«arxiv-2605.25887».eulerPressure`, `Papers.«arxiv-2605.25887».eulerBalanceLaw`,
  `Papers.«arxiv-2605.25887».satisfiesSubcharacteristic_euler`,
  `Papers.«arxiv-2605.25887».eulerHydrostatic`,
  `Papers.«arxiv-2605.25887».isStationarySolution_eulerHydrostatic`,
  `Papers.«arxiv-2605.25887».hasUniqueCellAvgRecovery_eulerHydrostaticFamily`,
  `Papers.«arxiv-2605.25887».existsUnique_isCrankNicolsonSourceSol_euler`.

## Source correspondence

- `arXiv:2605.25887v2`, Section 2.1, eq. (2.7) and Section 4 (Burgers, SWE, Test 10, Euler).
-/

public section

namespace Papers.arxiv_2605_25887

/-! ### Private Coordinate and Quadrature Helpers -/

private noncomputable abbrev toE (m : ℕ) : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))
private noncomputable abbrev eProj {m : ℕ} (k : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ k : Fin 2, P k := fun k ↦ by
  fin_cases k <;> assumption
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k := fun k ↦ by fin_cases k <;> assumption

private lemma abs_sub_le_abs_add {v c : ℝ} (hc : 0 ≤ c) : |v - c| ≤ |v| + c :=
  (abs_sub v c).trans (by rw [abs_of_nonneg hc])
private lemma abs_add_le_abs_add {v c : ℝ} (hc : 0 ≤ c) : |v + c| ≤ |v| + c :=
  (abs_add_le v c).trans (by rw [abs_of_nonneg hc])

private lemma hasFDerivAt_toE {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Fin m → ℝ} {G' : Fin m → E →L[ℝ] ℝ} {u : E}
    (hG : ∀ k : Fin m, HasFDerivAt (fun w ↦ G w k) (G' k) u) :
    HasFDerivAt (fun w ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (G w))
      ((toE m).comp (ContinuousLinearMap.pi G')) u :=
  (toE m).hasFDerivAt.comp u (hasFDerivAt_pi.mpr hG)

private lemma hasDerivAt_toE {m : ℕ} {g : ℝ → Fin m → ℝ} {g' : Fin m → ℝ} {x : ℝ}
    (hg : ∀ k : Fin m, HasDerivAt (fun y ↦ g y k) (g' k) x) :
    HasDerivAt (fun y ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (g y))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm g') x := by
  convert (hasFDerivAt_toE (u := x) fun k ↦ (hg k).hasFDerivAt).hasDerivAt using 1; ext k; simp

private lemma differentiable_toE {m : ℕ} {g : ℝ → Fin m → ℝ}
    (hg : ∀ k : Fin m, Differentiable ℝ (fun y ↦ g y k)) :
    Differentiable ℝ (fun y ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (g y)) :=
  fun x ↦ (hasDerivAt_toE fun k ↦ (hg k x).hasDerivAt).differentiableAt

private lemma quadCellAvg_coord {M m : ℕ} (x₀ dx : ℝ) (quad : Quadrature.UnitRule M)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (i : ℤ) (k : Fin m) :
    quadCellAvg x₀ dx quad u i k =
      ∑ r : Fin M, quad.weights r * u (quadNode x₀ dx quad i r) k := by
  rw [quadCellAvg_apply]; simp

private lemma exists_pos_weight {M : ℕ} {quad : Quadrature.UnitRule M}
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1) :
    ∃ r : Fin M, 0 < quad.weights r := by
  by_contra! hall
  linarith [hsum, Finset.sum_eq_zero (s := Finset.univ) fun r _ ↦ le_antisymm (hall r) (hω r)]

private lemma eq_of_sum_weights_mul_exp_eq {M : ℕ} {quad : Quadrature.UnitRule M}
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1)
    (φ : Fin M → ℝ) {C₁ C₂ : ℝ}
    (h : (∑ r : Fin M, quad.weights r * (C₁ * Real.exp (φ r))) =
      ∑ r : Fin M, quad.weights r * (C₂ * Real.exp (φ r))) : C₁ = C₂ := by
  rcases exists_pos_weight hω hsum with ⟨r₀, hr₀⟩
  have hpos : 0 < ∑ r : Fin M, quad.weights r * Real.exp (φ r) :=
    Finset.sum_pos' (fun r _ ↦ mul_nonneg (hω r) (Real.exp_pos (φ r)).le)
      ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀ (Real.exp_pos (φ r₀))⟩
  simp_rw [mul_left_comm _ C₁, mul_left_comm _ C₂, ← Finset.mul_sum] at h
  exact mul_right_cancel₀ hpos.ne' h

private lemma sum_weights_add_const {M : ℕ} {quad : Quadrature.UnitRule M}
    (hsum : ∑ r : Fin M, quad.weights r = 1) (f : Fin M → ℝ) (K : ℝ) :
    (∑ r : Fin M, quad.weights r * (f r + K)) = (∑ r : Fin M, quad.weights r * f r) + K := by
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

private lemma hasFDerivAt_coord_sq {m : ℕ} (k : Fin m) (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ (w k) ^ 2) ((2 * u k) • eProj k) u := by
  convert (eProj k).hasFDerivAt.mul (eProj k).hasFDerivAt using 1
  · ext w; change (w k) ^ 2 = w k * w k; ring
  · ext v; change 2 * u k * v k = u k * v k + u k * v k; ring

private lemma hasFDerivAt_div_coord0 {m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {f' : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {u : EuclideanSpace ℝ (Fin m)} (hu0 : u 0 ≠ 0) (hf : HasFDerivAt f f' u) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ f w / w 0)
      ((u 0)⁻¹ • f' - (f u / (u 0) ^ 2) • eProj 0) u := by
  convert hf.mul ((hasDerivAt_inv hu0).comp_hasFDerivAt u (eProj 0).hasFDerivAt) using 1
  · ext w; exact div_eq_mul_inv (f w) (w 0)
  · ext v
    change (u 0)⁻¹ * f' v - f u / (u 0) ^ 2 * v 0 = f u * (-((u 0) ^ 2)⁻¹ * v 0) + (u 0)⁻¹ * f' v
    ring

/-! ### Burgers' Equation with Quadratic Source Term -/

private lemma hasFDerivAt_burgersFlux (u : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
      (fun _ ↦ (w 0) ^ 2 / 2))
      ((toE 1).comp (ContinuousLinearMap.pi fun _ ↦ (u 0) • eProj 0)) u := by
  refine hasFDerivAt_toE fun _ ↦ ?_
  convert (hasFDerivAt_coord_sq 0 u).const_smul (2 : ℝ)⁻¹ using 1
  · ext w; change (w 0) ^ 2 / 2 = 2⁻¹ * (w 0) ^ 2; ring
  · ext v; change u 0 * v 0 = 2⁻¹ * (2 * u 0 * v 0); ring

/-- Scalar Burgers' balance law `∂_t u + ∂_x (u^2 / 2) = α u^2` on `EuclideanSpace ℝ (Fin 1)` with
global state domain `Set.univ` and source intensity parameter `α ∈ ℝ`. -/
noncomputable def burgersBalanceLaw (α : ℝ) : BalanceLaw 1 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  convex_domain := convex_univ
  flux u := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (u 0) ^ 2 / 2)
  differentiableOn_flux u _ := (hasFDerivAt_burgersFlux u).differentiableAt.differentiableWithinAt
  hyperbolic u _ := ⟨(EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, fun _ ↦ u 0, fun k ↦ by
    rw [(hasFDerivAt_burgersFlux u).fderiv]; ext i; fin_cases k; fin_cases i; simp⟩
  source u _ := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ α * (u 0) ^ 2)

@[simp]
lemma burgersBalanceLaw_source_zero (α : ℝ) (u : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    (burgersBalanceLaw α).source u x 0 = α * (u 0) ^ 2 := by rfl

/-- Subcharacteristic stability condition `0 < λ` and `|u_0| ≤ λ` for `burgersBalanceLaw α`. -/
theorem satisfiesSubcharacteristic_burgers {u : EuclideanSpace ℝ (Fin 1)} {lam : ℝ}
    (hlam : 0 < lam) (hu : |u 0| ≤ lam) :
    SatisfiesSubcharacteristic (fun _ : Fin 1 ↦ u 0) lam :=
  satisfiesSubcharacteristic_iff.mpr ⟨hlam, fun _ ↦ hu⟩

/-- Exponential stationary profile `u^e(x) = C exp(α x)` for `burgersBalanceLaw α`. -/
noncomputable def burgersStationary (α C : ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ C * Real.exp (α * x))
lemma burgersStationary_def (α C x : ℝ) : burgersStationary α C x =
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ C * Real.exp (α * x)) := by rfl
@[simp] lemma burgersStationary_zero (α C x : ℝ) :
    burgersStationary α C x 0 = C * Real.exp (α * x) := by rfl

/-- Family `{x ↦ C exp(α x) | C ∈ ℝ}` of exponential stationary profiles for `burgersBalanceLaw`. -/
noncomputable def burgersStationaryFamily (α : ℝ) : Set (ℝ → EuclideanSpace ℝ (Fin 1)) :=
  Set.range (burgersStationary α)
lemma burgersStationaryFamily_def (α : ℝ) :
    burgersStationaryFamily α = Set.range (burgersStationary α) := by rfl

/-- Every exponential profile `burgersStationary α C` is a smooth stationary solution of
`burgersBalanceLaw α`. -/
theorem isStationarySolution_burgersStationary (α C : ℝ) :
    (burgersBalanceLaw α).IsStationarySolution (burgersStationary α C) := by
  rw [BalanceLaw.isStationarySolution_iff]
  refine ⟨fun _ ↦ Set.mem_univ _, differentiable_toE fun _ ↦
    (Real.differentiable_exp.comp (differentiable_id.const_mul α)).const_mul C,
    fun x ↦ hasDerivAt_toE fun _ ↦ ?_⟩
  have hexp : HasDerivAt (fun y : ℝ ↦ C * Real.exp (α * y)) (C * (Real.exp (α * x) * α)) x := by
    convert ((Real.hasDerivAt_exp (α * x)).comp x ((hasDerivAt_id x).const_mul α)).const_mul C
      using 1; · rfl
    ring
  change HasDerivAt (fun y : ℝ ↦ (C * Real.exp (α * y)) ^ 2 / 2) (α * (C * Real.exp (α * x)) ^ 2) x
  convert (hexp.mul hexp).div_const 2 using 1
  · ext y; change (C * Real.exp (α * y)) ^ 2 / 2 = C * Real.exp (α * y) * (C * Real.exp (α * y)) / 2
    ring
  · ring

/-- For any unit quadrature rule with nonnegative weights summing to `1`, `quadCellAvg` uniquely
identifies every profile in `burgersStationaryFamily α` from a single cell average. -/
theorem hasUniqueCellAvgRecovery_burgersStationaryFamily {M : ℕ} (x₀ dx α : ℝ)
    {quad : Quadrature.UnitRule M} (hω : ∀ r : Fin M, 0 ≤ quad.weights r)
    (hsum : ∑ r : Fin M, quad.weights r = 1) :
    HasUniqueCellAvgRecovery (burgersStationaryFamily α) (quadCellAvg x₀ dx quad) := by
  rw [hasUniqueCellAvgRecovery_def]; rintro i _ ⟨C₁, rfl⟩ _ ⟨C₂, rfl⟩ havg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) havg
  rw [quadCellAvg_coord, quadCellAvg_coord] at h0; simp only [burgersStationary_zero] at h0
  congr 1; exact eq_of_sum_weights_mul_exp_eq hω hsum (fun r ↦ α * quadNode x₀ dx quad i r) h0

/-- Exact well-balancedness of `wbReconstruct` on `burgersStationaryFamily α` for any zero-exact
`Q` and unit quadrature rule with nonnegative weights summing to `1`. -/
theorem isWellBalancedReconstruction_burgers {M : ℕ} (x₀ dx α C : ℝ)
    {quad : Quadrature.UnitRule M} (hω : ∀ r : Fin M, 0 ≤ quad.weights r)
    (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → EuclideanSpace ℝ (Fin 1)) → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hQ : IsZeroExactReconstruction Q) :
    IsWellBalancedReconstruction x₀ dx (quadCellAvg x₀ dx quad)
      (wbReconstruct (burgersStationaryFamily α) (quadCellAvg x₀ dx quad) Q)
      (burgersStationary α C) :=
  isWellBalancedReconstruction_wbReconstruct x₀ dx hQ
    (hasUniqueCellAvgRecovery_burgersStationaryFamily x₀ dx α hω hsum) ⟨C, rfl⟩

private lemma burgersSource_lipschitzOn_closedBall (α C x R : ℝ) :
    ∀ a ∈ Metric.closedBall (burgersStationary α C x) R,
      ∀ b ∈ Metric.closedBall (burgersStationary α C x) R,
        ‖(burgersBalanceLaw α).source a x - (burgersBalanceLaw α).source b x‖ ≤
          (2 * |α| * (|C * Real.exp (α * x)| + R)) * ‖a - b‖ := by
  have hnorm (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  intro a ha b hb; rw [Metric.mem_closedBall, dist_eq_norm, hnorm] at ha hb
  simp only [PiLp.sub_apply, burgersStationary_zero] at ha hb
  have hsum : |a 0 + b 0| ≤ 2 * (|C * Real.exp (α * x)| + R) := (abs_add_le (a 0) (b 0)).trans
    (by linarith [abs_sub_abs_le_abs_sub (a 0) (C * Real.exp (α * x)),
      abs_sub_abs_le_abs_sub (b 0) (C * Real.exp (α * x))])
  rw [hnorm, hnorm]; change |α * (a 0) ^ 2 - α * (b 0) ^ 2| ≤ _ * |a 0 - b 0|
  rw [show α * (a 0) ^ 2 - α * (b 0) ^ 2 = α * (a 0 + b 0) * (a 0 - b 0) by ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg α)]) (abs_nonneg (a 0 - b 0))

/-- Local uniqueness of Crank-Nicolson source solutions for `burgersBalanceLaw α` on
`Metric.closedBall (burgersStationary α C x) R` under `|dt| * (2 |α| (|C exp(α x)| + R)) < 2`. -/
theorem eq_of_isCrankNicolsonSourceSol_burgers {α C dt x R : ℝ}
    {uStar uEqCell v w : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ Metric.closedBall (burgersStationary α C x) R)
    (hw : w ∈ Metric.closedBall (burgersStationary α C x) R)
    (hstep : |dt| * (2 * |α| * (|C * Real.exp (α * x)| + R)) < 2)
    (hsolv : IsCrankNicolsonSourceSol (burgersBalanceLaw α).source dt x uStar uEqCell v)
    (hsolw : IsCrankNicolsonSourceSol (burgersBalanceLaw α).source dt x uStar uEqCell w) :
    v = w :=
  eq_of_isCrankNicolsonSourceSol_on hv hw (burgersSource_lipschitzOn_closedBall α C x R) hstep
    hsolv hsolw

/-- Equilibrium invariance of `crankNicolsonSourceStep` for `burgersBalanceLaw α` on
`Metric.closedBall (burgersStationary α C x) R` when `0 ≤ R` and step bound `hstep` holds. -/
theorem crankNicolsonSourceStep_burgers_equilibrium {α C dt x R : ℝ} (hR : 0 ≤ R)
    (hstep : |dt| * (2 * |α| * (|C * Real.exp (α * x)| + R)) < 2) :
    crankNicolsonSourceStep (burgersBalanceLaw α).source
      (Metric.closedBall (burgersStationary α C x) R) dt x
      (burgersStationary α C x) (burgersStationary α C x) = burgersStationary α C x :=
  crankNicolsonSourceStep_equilibrium_of_lipschitzOn (Metric.mem_closedBall_self hR)
    (burgersSource_lipschitzOn_closedBall α C x R) hstep

/-! ### One-Dimensional Shallow Water Equations with Bathymetry -/

private noncomputable def sweEigenbasis (v c : ℝ) (hc : c ≠ 0) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let p0 := (eProj (0 : Fin 2)).toLinearMap; let p1 := (eProj (1 : Fin 2)).toLinearMap
  let sym := (toE 2).toLinearMap
  let toVec := sym.comp (LinearMap.pi ![p0 + p1, (v - c) • p0 + (v + c) • p1])
  let invVec := sym.comp
    (LinearMap.pi ![(2 * c)⁻¹ • ((v + c) • p0 - p1), (2 * c)⁻¹ • (p1 - (v - c) • p0)])
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (LinearEquiv.ofLinearMap toVec invVec
    (by ext x k; fin_cases k <;> simp [toVec, invVec, sym, p0, p1] <;> field_simp <;> ring)
    (by ext a k; fin_cases k <;> simp [toVec, invVec, sym, p0, p1] <;> field_simp <;> ring))

private lemma hasFDerivAt_sweFlux (g : ℝ) {u : EuclideanSpace ℝ (Fin 2)} (hu : 0 < u 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![w 1, (w 1) ^ 2 / w 0 + (1 / 2) * g * (w 0) ^ 2])
      ((toE 2).comp (ContinuousLinearMap.pi ![eProj 1,
        ((u 0)⁻¹ • ((2 * u 1) • eProj 1) - ((u 1) ^ 2 / (u 0) ^ 2) • eProj 0) +
          ((1 / 2) * g) • ((2 * u 0) • eProj 0)])) u :=
  hasFDerivAt_toE (forall_fin2 (eProj 1).hasFDerivAt
    ((hasFDerivAt_div_coord0 hu.ne' (hasFDerivAt_coord_sq 1 u)).add
      ((hasFDerivAt_coord_sq 0 u).const_smul ((1 / 2) * g))))

/-- One-dimensional shallow water balance law with gravitational acceleration `g > 0` and
bathymetry `H : ℝ → ℝ`, on the open convex positive-depth domain `{u = (h, q) | 0 < h}`. -/
noncomputable def sweBalanceLaw (g : ℝ) (hg : 0 < g) (H : ℝ → ℝ) : BalanceLaw 2 where
  domain := {u : EuclideanSpace ℝ (Fin 2) | 0 < u 0}
  isOpen_domain := isOpen_lt continuous_const (eProj 0).continuous
  convex_domain u hu w hw a b ha hb hab := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hw ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · simp only [zero_add] at hab; subst hab; linarith
    · nlinarith [mul_nonneg hb hw.le]
  flux u := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u 1, (u 1) ^ 2 / u 0 + (1 / 2) * g * (u 0) ^ 2]
  differentiableOn_flux u hu := (hasFDerivAt_sweFlux g hu).differentiableAt.differentiableWithinAt
  hyperbolic u hu := by
    let v := u 1 / u 0; let c := Real.sqrt (g * u 0)
    have hgh : 0 < g * u 0 := mul_pos hg hu; have hc : 0 < c := Real.sqrt_pos.mpr hgh
    have hu0_ne : u 0 ≠ 0 := hu.ne'; have hq : u 1 = v * u 0 := (div_mul_cancel₀ (u 1) hu0_ne).symm
    have hc_sq : g = c ^ 2 / u 0 := eq_div_of_mul_eq hu0_ne (Real.sq_sqrt hgh.le).symm
    have hvec (s : ℝ) (hs : g = s ^ 2 / u 0) :
        ((toE 2).comp (ContinuousLinearMap.pi ![eProj 1,
          ((u 0)⁻¹ • ((2 * u 1) • eProj 1) - ((u 1) ^ 2 / (u 0) ^ 2) • eProj 0) +
            ((1 / 2) * g) • ((2 * u 0) • eProj 0)]))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, v + s]) =
          (v + s) • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, v + s] := by
      ext i; fin_cases i <;> simp [hq, hs]; field_simp; ring
    refine ⟨sweEigenbasis v c hc.ne', ![v - c, v + c], forall_fin2 ?_ ?_⟩
    · rw [(hasFDerivAt_sweFlux g hu).fderiv, show sweEigenbasis v c hc.ne' 0 =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, v + -c] by
          ext k; fin_cases k <;>
            simp [sweEigenbasis, EuclideanSpace.basisFun_apply, sub_eq_add_neg]]
      simpa [sub_eq_add_neg] using hvec (-c) (by rw [neg_sq, hc_sq])
    · rw [(hasFDerivAt_sweFlux g hu).fderiv, show sweEigenbasis v c hc.ne' 1 =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, v + c] by
          ext k; fin_cases k <;> simp [sweEigenbasis, EuclideanSpace.basisFun_apply]]
      exact hvec c hc_sq
  source u x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, g * u 0 * deriv H x]

/-- Subcharacteristic stability condition `|q / h| + √(g h) ≤ λ` for the shallow water
characteristic speeds `q / h ∓ √(g h)` when `0 < g` and `0 < h`. -/
theorem satisfiesSubcharacteristic_swe {g h q lam : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hlam : |q / h| + Real.sqrt (g * h) ≤ lam) :
    SatisfiesSubcharacteristic ![q / h - Real.sqrt (g * h), q / h + Real.sqrt (g * h)] lam := by
  have hc : 0 < Real.sqrt (g * h) := Real.sqrt_pos.mpr (mul_pos hg hh)
  exact satisfiesSubcharacteristic_iff.mpr ⟨by linarith [abs_nonneg (q / h)],
    forall_fin2 ((abs_sub_le_abs_add hc.le).trans hlam) ((abs_add_le_abs_add hc.le).trans hlam)⟩

/-- Specific Bernoulli head `q₀^2 / (2 g h^2) + h` of a constant-discharge shallow water state. -/
noncomputable def sweBernoulliHead (g q₀ h : ℝ) : ℝ := q₀ ^ 2 / (2 * g * h ^ 2) + h
lemma sweBernoulliHead_def (g q₀ h : ℝ) :
    sweBernoulliHead g q₀ h = q₀ ^ 2 / (2 * g * h ^ 2) + h := by rfl

/-- Critical sonic water depth `h_crit = (q₀^2 / g)^(1 / 3)` for shallow water flows. -/
noncomputable def sweCriticalDepth (g q₀ : ℝ) : ℝ := (q₀ ^ 2 / g) ^ (1 / 3 : ℝ)
lemma sweCriticalDepth_def (g q₀ : ℝ) :
    sweCriticalDepth g q₀ = (q₀ ^ 2 / g) ^ (1 / 3 : ℝ) := by rfl

/-- Cube identity `h_crit^3 = q₀^2 / g` for `0 < g`. -/
theorem sweCriticalDepth_cube {g q₀ : ℝ} (hg : 0 < g) :
    (sweCriticalDepth g q₀) ^ 3 = q₀ ^ 2 / g := by
  rw [sweCriticalDepth_def, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (sq_nonneg q₀) hg.le)]
  norm_num

/-- At `q₀ ≠ 0` and `0 < g`, `sweBernoulliHead` at `sweCriticalDepth g q₀` equals
`(3 / 2) h_crit`. -/
theorem sweBernoulliHead_sweCriticalDepth {g q₀ : ℝ} (hg : 0 < g) (hq₀ : q₀ ≠ 0) :
    sweBernoulliHead g q₀ (sweCriticalDepth g q₀) = (3 / 2) * sweCriticalDepth g q₀ := by
  have hc : 0 < sweCriticalDepth g q₀ := Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero hq₀) hg) _
  have hcube : q₀ ^ 2 = g * (sweCriticalDepth g q₀) ^ 3 := by
    rw [sweCriticalDepth_cube hg, mul_div_cancel₀ _ hg.ne']
  have := hg.ne'; have := hc.ne'; rw [sweBernoulliHead_def, hcube]; field_simp; ring

private lemma sweBernoulliHead_sub_eq {g h₁ h₂ : ℝ} (hg : g ≠ 0) (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (q₀ : ℝ) : sweBernoulliHead g q₀ h₂ - sweBernoulliHead g q₀ h₁ =
      (h₂ - h₁) * (2 * g * h₁ ^ 2 * h₂ ^ 2 - q₀ ^ 2 * (h₁ + h₂)) / (2 * g * h₁ ^ 2 * h₂ ^ 2) := by
  rw [sweBernoulliHead_def, sweBernoulliHead_def]; field_simp; ring

/-- Strict monotonicity of `sweBernoulliHead g q₀` on the subcritical regime `q₀^2 ≤ g h^3` for
`0 < g` and positive depths `0 < h₁ < h₂`. -/
theorem strictMono_sweBernoulliHead_subcritical {g q₀ h₁ h₂ : ℝ} (hg : 0 < g) (hh₁ : 0 < h₁)
    (hlt : h₁ < h₂) (hsub : q₀ ^ 2 ≤ g * h₁ ^ 3) :
    sweBernoulliHead g q₀ h₁ < sweBernoulliHead g q₀ h₂ := by
  have hh₂ : 0 < h₂ := hh₁.trans hlt
  have hnum : 0 < 2 * g * h₁ ^ 2 * h₂ ^ 2 - q₀ ^ 2 * (h₁ + h₂) := by
    have hgap : 0 < g * h₁ ^ 2 * (h₂ - h₁) * (2 * h₂ + h₁) :=
      mul_pos (mul_pos (mul_pos hg (sq_pos_of_pos hh₁)) (sub_pos.mpr hlt)) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hsub (show 0 ≤ h₁ + h₂ by linarith),
      show 2 * g * h₁ ^ 2 * h₂ ^ 2 - g * h₁ ^ 3 * (h₁ + h₂) =
        g * h₁ ^ 2 * (h₂ - h₁) * (2 * h₂ + h₁) by ring]
  linarith [show 0 < sweBernoulliHead g q₀ h₂ - sweBernoulliHead g q₀ h₁ from
    sweBernoulliHead_sub_eq hg.ne' hh₁.ne' hh₂.ne' q₀ ▸
      div_pos (mul_pos (sub_pos.mpr hlt) hnum) (by positivity)]

/-- Strict anti-monotonicity of `sweBernoulliHead g q₀` on the supercritical regime `g h^3 ≤ q₀^2`
for `0 < g` and positive depths `0 < h₁ < h₂`. -/
theorem strictAnti_sweBernoulliHead_supercritical {g q₀ h₁ h₂ : ℝ} (hg : 0 < g) (hh₁ : 0 < h₁)
    (hlt : h₁ < h₂) (hsup : g * h₂ ^ 3 ≤ q₀ ^ 2) :
    sweBernoulliHead g q₀ h₂ < sweBernoulliHead g q₀ h₁ := by
  have hh₂ : 0 < h₂ := hh₁.trans hlt
  have hnum : 2 * g * h₁ ^ 2 * h₂ ^ 2 - q₀ ^ 2 * (h₁ + h₂) < 0 := by
    have hgap : 0 < g * h₂ ^ 2 * (h₂ - h₁) * (h₂ + 2 * h₁) :=
      mul_pos (mul_pos (mul_pos hg (sq_pos_of_pos hh₂)) (sub_pos.mpr hlt)) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hsup (show 0 ≤ h₁ + h₂ by linarith),
      show g * h₂ ^ 3 * (h₁ + h₂) - 2 * g * h₁ ^ 2 * h₂ ^ 2 =
        g * h₂ ^ 2 * (h₂ - h₁) * (h₂ + 2 * h₁) by ring]
  linarith [show sweBernoulliHead g q₀ h₂ - sweBernoulliHead g q₀ h₁ < 0 from
    sweBernoulliHead_sub_eq hg.ne' hh₁.ne' hh₂.ne' q₀ ▸
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hnum) (by positivity)]

/-- Equivalence between the shallow water Bernoulli invariant `q₀^2 / (2 g h^2) + h - H(x) = E₀`
and the cubic depth polynomial `h^3 + (-H(x) - E₀) h^2 + q₀^2 / (2 g) = 0` for `g > 0`, `h > 0`. -/
theorem swe_bernoulli_iff_cubic {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (H : ℝ → ℝ) (q₀ E₀ x : ℝ) :
    q₀ ^ 2 / (2 * g * h ^ 2) + h - H x = E₀ ↔
      h ^ 3 + (-H x - E₀) * h ^ 2 + q₀ ^ 2 / (2 * g) = 0 := by
  have := hg.ne'; have := hh.ne'; field_simp; constructor <;> intro _ <;> linarith

/-- Constant-discharge shallow water state profile `x ↦ (hEq x, q₀)`. -/
noncomputable def sweSteadyState (hEq : ℝ → ℝ) (q₀ : ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![hEq x, q₀]
lemma sweSteadyState_def (hEq : ℝ → ℝ) (q₀ x : ℝ) :
    sweSteadyState hEq q₀ x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![hEq x, q₀] := by rfl
@[simp] lemma sweSteadyState_zero (hEq : ℝ → ℝ) (q₀ x : ℝ) :
    sweSteadyState hEq q₀ x 0 = hEq x := by rfl

/-- Any differentiable positive depth profile `hEq` satisfying the Bernoulli invariant over
differentiable bathymetry `H` yields a stationary solution `(hEq x, q₀)` of `sweBalanceLaw`. -/
theorem isStationarySolution_swe_of_bernoulli {g : ℝ} (hg : 0 < g) {H hEq : ℝ → ℝ}
    (hH : Differentiable ℝ H) (hhDiff : Differentiable ℝ hEq) (hhPos : ∀ x : ℝ, 0 < hEq x)
    {q₀ E₀ : ℝ} (hBern : ∀ x : ℝ, q₀ ^ 2 / (2 * g * (hEq x) ^ 2) + hEq x - H x = E₀) :
    (sweBalanceLaw g hg H).IsStationarySolution (sweSteadyState hEq q₀) := by
  rw [BalanceLaw.isStationarySolution_iff]
  refine ⟨fun x ↦ hhPos x, differentiable_toE (forall_fin2 hhDiff (differentiable_const q₀)),
    fun x ↦ hasDerivAt_toE (forall_fin2 (hasDerivAt_const x q₀) ?_)⟩
  have hhx := (hhDiff x).hasDerivAt; have hHx := (hH x).hasDerivAt
  have hh0 := (hhPos x).ne'; have hg0 := hg.ne'
  have hsq : HasDerivAt (fun y : ℝ ↦ (hEq y) ^ 2) (2 * hEq x * deriv hEq x) x := by
    convert hhx.mul hhx using 1; · (ext y; change (hEq y) ^ 2 = hEq y * hEq y; ring)
    ring
  have hBernL : HasDerivAt (fun y : ℝ ↦ q₀ ^ 2 / (2 * g * (hEq y) ^ 2) + hEq y - H y)
      ((q₀ ^ 2 / (2 * g)) * (-(2 * hEq x * deriv hEq x) / ((hEq x) ^ 2) ^ 2) +
        deriv hEq x - deriv H x) x := by
    convert (((hsq.inv (pow_ne_zero 2 hh0)).const_mul (q₀ ^ 2 / (2 * g))).add hhx).sub hHx using 1
    ext y; change q₀ ^ 2 / (2 * g * (hEq y) ^ 2) + hEq y - H y =
      (q₀ ^ 2 / (2 * g)) * ((hEq y) ^ 2)⁻¹ + hEq y - H y; ring
  have hBernDeriv := hBernL.unique (by simpa [funext hBern] using hasDerivAt_const x E₀)
  change HasDerivAt (fun y : ℝ ↦ q₀ ^ 2 / hEq y + 1 / 2 * g * (hEq y) ^ 2)
    (g * hEq x * deriv H x) x
  convert ((hhx.inv hh0).const_mul (q₀ ^ 2)).add (hsq.const_mul ((1 / 2) * g)) using 1
  · ext y; change q₀ ^ 2 / hEq y + 1 / 2 * g * (hEq y) ^ 2 =
      q₀ ^ 2 * (hEq y)⁻¹ + (1 / 2 * g) * (hEq y) ^ 2; rw [div_eq_mul_inv]
  · field_simp at hBernDeriv ⊢; nlinarith [hhPos x]

private lemma hasUniqueCellAvgRecovery_of_strictMono_head {M : ℕ} (x₀ dx q₀ : ℝ)
    (D : ℝ → Prop) {Φ : ℝ → ℝ} (hΦ : ∀ ⦃a b : ℝ⦄, D a → D b → a < b → Φ a < Φ b) (H : ℝ → ℝ)
    {F : Set (ℝ → EuclideanSpace ℝ (Fin 2))} (hF : ∀ u ∈ F, ∀ x : ℝ, u x 1 = q₀ ∧ D (u x 0))
    (hinv : ∀ u ∈ F, ∃ E₀ : ℝ, ∀ x : ℝ, Φ (u x 0) - H x = E₀) {quad : Quadrature.UnitRule M}
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1) :
    HasUniqueCellAvgRecovery F (quadCellAvg x₀ dx quad) := by
  rw [hasUniqueCellAvgRecovery_def]; intro i u₁ hu₁ u₂ hu₂ havg
  rcases exists_pos_weight hω hsum with ⟨r₀, hr₀⟩
  rcases hinv u₁ hu₁ with ⟨E₁, hE₁⟩; rcases hinv u₂ hu₂ with ⟨E₂, hE₂⟩
  have hsum_lt {v₁ v₂} (hv₁ : v₁ ∈ F) (hv₂ : v₂ ∈ F) {c₁ c₂ : ℝ}
      (hc₁ : ∀ x, Φ (v₁ x 0) - H x = c₁) (hc₂ : ∀ x, Φ (v₂ x 0) - H x = c₂) (hc : c₁ < c₂) :
      (∑ r : Fin M, quad.weights r * v₁ (quadNode x₀ dx quad i r) 0) <
        ∑ r : Fin M, quad.weights r * v₂ (quadNode x₀ dx quad i r) 0 := by
    have hpt (x : ℝ) : v₁ x 0 < v₂ x 0 := lt_of_not_ge fun hle ↦ (by linarith [hc₁ x, hc₂ x] :
      Φ (v₁ x 0) < Φ (v₂ x 0)).not_ge (hle.eq_or_lt.elim (· ▸ le_rfl) fun hba ↦
        (hΦ (hF v₂ hv₂ x).2 (hF v₁ hv₁ x).2 hba).le)
    exact Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hpt _).le (hω r))
      ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left (hpt _) hr₀⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) havg
  rw [quadCellAvg_coord, quadCellAvg_coord] at h0
  have hE : E₁ = E₂ := le_antisymm (not_lt.mp fun hlt ↦ (hsum_lt hu₂ hu₁ hE₂ hE₁ hlt).ne' h0)
    (not_lt.mp fun hlt ↦ (hsum_lt hu₁ hu₂ hE₁ hE₂ hlt).ne h0)
  ext x k; revert k; refine forall_fin2 ?_ (by rw [(hF u₁ hu₁ x).1, (hF u₂ hu₂ x).1])
  have hΦeq : Φ (u₁ x 0) = Φ (u₂ x 0) := by linarith [hE₁ x, hE₂ x, hE]
  exact le_antisymm (not_lt.mp fun h ↦ (hΦ (hF u₂ hu₂ x).2 (hF u₁ hu₁ x).2 h).ne' hΦeq)
    (not_lt.mp fun h ↦ (hΦ (hF u₁ hu₁ x).2 (hF u₂ hu₂ x).2 h).ne hΦeq)

/-- Unique cell-average recovery on any family `F` of subcritical constant-discharge `q₀` shallow
water Bernoulli profiles for any unit quadrature rule with nonnegative weights summing to `1`. -/
theorem hasUniqueCellAvgRecovery_sweSubcritical {M : ℕ} (x₀ dx : ℝ) {g q₀ : ℝ} (hg : 0 < g)
    {H : ℝ → ℝ} {F : Set (ℝ → EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ u ∈ F, ∀ x : ℝ, u x 1 = q₀ ∧ 0 < u x 0 ∧ q₀ ^ 2 ≤ g * (u x 0) ^ 3)
    (hbern : ∀ u ∈ F, ∃ E₀ : ℝ, ∀ x : ℝ, sweBernoulliHead g q₀ (u x 0) - H x = E₀)
    {quad : Quadrature.UnitRule M} (hω : ∀ r : Fin M, 0 ≤ quad.weights r)
    (hsum : ∑ r : Fin M, quad.weights r = 1) :
    HasUniqueCellAvgRecovery F (quadCellAvg x₀ dx quad) :=
  hasUniqueCellAvgRecovery_of_strictMono_head x₀ dx q₀ (fun h ↦ 0 < h ∧ q₀ ^ 2 ≤ g * h ^ 3)
    (fun _ _ ha _ hab ↦ strictMono_sweBernoulliHead_subcritical hg ha.1 hab ha.2) H hsub hbern
    hω hsum

/-- Unique cell-average recovery on any family `F` of supercritical constant-discharge `q₀` shallow
water Bernoulli profiles for any unit quadrature rule with nonnegative weights summing to `1`. -/
theorem hasUniqueCellAvgRecovery_sweSupercritical {M : ℕ} (x₀ dx : ℝ) {g q₀ : ℝ} (hg : 0 < g)
    {H : ℝ → ℝ} {F : Set (ℝ → EuclideanSpace ℝ (Fin 2))}
    (hsup : ∀ u ∈ F, ∀ x : ℝ, u x 1 = q₀ ∧ 0 < u x 0 ∧ g * (u x 0) ^ 3 ≤ q₀ ^ 2)
    (hbern : ∀ u ∈ F, ∃ E₀ : ℝ, ∀ x : ℝ, sweBernoulliHead g q₀ (u x 0) - H x = E₀)
    {quad : Quadrature.UnitRule M} (hω : ∀ r : Fin M, 0 ≤ quad.weights r)
    (hsum : ∑ r : Fin M, quad.weights r = 1) :
    HasUniqueCellAvgRecovery F (quadCellAvg x₀ dx quad) :=
  hasUniqueCellAvgRecovery_of_strictMono_head x₀ dx q₀ (fun h ↦ 0 < h ∧ g * h ^ 3 ≤ q₀ ^ 2)
    (fun _ _ ha hb hab ↦ neg_lt_neg (strictAnti_sweBernoulliHead_supercritical hg ha.1 hab hb.2))
    (fun x ↦ -H x) hsup
    (fun u hu ↦ let ⟨E₀, hE₀⟩ := hbern u hu; ⟨-E₀, fun x ↦ by linarith [hE₀ x]⟩) hω hsum

/-- Free-surface elevation `η = h - H(x)` of a shallow water state `u = (h, q)`. -/
def sweFreeSurfaceElevation (H : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ := u 0 - H x
lemma sweFreeSurfaceElevation_def (H : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    sweFreeSurfaceElevation H u x = u 0 - H x := by rfl

/-- Lake-at-rest equilibrium profile `x ↦ (H(x) + E₀, 0)` with free-surface elevation `E₀`. -/
noncomputable def sweLakeAtRest (H : ℝ → ℝ) (E₀ : ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sweSteadyState (fun y ↦ H y + E₀) 0 x
lemma sweLakeAtRest_def (H : ℝ → ℝ) (E₀ x : ℝ) :
    sweLakeAtRest H E₀ x = sweSteadyState (fun y ↦ H y + E₀) 0 x := by rfl

/-- One-parameter family `{x ↦ (H(x) + E₀, 0) | E₀ ∈ ℝ}` of lake-at-rest shallow water profiles. -/
noncomputable def sweLakeAtRestFamily (H : ℝ → ℝ) : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
  Set.range (sweLakeAtRest H)
lemma sweLakeAtRestFamily_def (H : ℝ → ℝ) :
    sweLakeAtRestFamily H = Set.range (sweLakeAtRest H) := by rfl

/-- Every lake-at-rest profile `sweLakeAtRest H E₀` has constant free-surface elevation `E₀`. -/
@[simp] theorem sweFreeSurfaceElevation_sweLakeAtRest (H : ℝ → ℝ) (E₀ x : ℝ) :
    sweFreeSurfaceElevation H (sweLakeAtRest H E₀ x) x = E₀ := by
  rw [sweFreeSurfaceElevation_def, sweLakeAtRest_def, sweSteadyState_zero]; ring

/-- Every positive-depth lake-at-rest profile over differentiable bathymetry `H` is a stationary
solution of `sweBalanceLaw g hg H`. -/
theorem isStationarySolution_sweLakeAtRest {g : ℝ} (hg : 0 < g) {H : ℝ → ℝ}
    (hH : Differentiable ℝ H) {E₀ : ℝ} (hpos : ∀ x : ℝ, 0 < H x + E₀) :
    (sweBalanceLaw g hg H).IsStationarySolution (sweLakeAtRest H E₀) :=
  isStationarySolution_swe_of_bernoulli hg hH (hH.add_const E₀) hpos (E₀ := E₀) fun _ ↦ by ring

/-- For any unit quadrature rule `quad` whose weights sum to `1`, `quadCellAvg` uniquely identifies
every lake-at-rest profile in `sweLakeAtRestFamily H` from a single cell average. -/
theorem hasUniqueCellAvgRecovery_sweLakeAtRestFamily {M : ℕ} (x₀ dx : ℝ) (H : ℝ → ℝ)
    {quad : Quadrature.UnitRule M} (hsum : ∑ r : Fin M, quad.weights r = 1) :
    HasUniqueCellAvgRecovery (sweLakeAtRestFamily H) (quadCellAvg x₀ dx quad) := by
  rw [hasUniqueCellAvgRecovery_def]; rintro i _ ⟨E₁, rfl⟩ _ ⟨E₂, rfl⟩ havg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) havg
  rw [quadCellAvg_coord, quadCellAvg_coord] at h0
  simp only [sweLakeAtRest_def, sweSteadyState_zero] at h0
  rw [sum_weights_add_const hsum (fun r ↦ H (quadNode x₀ dx quad i r)) E₁,
    sum_weights_add_const hsum (fun r ↦ H (quadNode x₀ dx quad i r)) E₂] at h0
  congr 1; linarith

/-- Exact well-balancedness of `wbReconstruct` on `sweLakeAtRestFamily H` for any unit quadrature
rule `quad` whose weights sum to `1` and zero-exact standard reconstruction `Q`. -/
theorem isWellBalancedReconstruction_sweLakeAtRest {M : ℕ} (x₀ dx E₀ : ℝ) (H : ℝ → ℝ)
    {quad : Quadrature.UnitRule M} (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hQ : IsZeroExactReconstruction Q) :
    IsWellBalancedReconstruction x₀ dx (quadCellAvg x₀ dx quad)
      (wbReconstruct (sweLakeAtRestFamily H) (quadCellAvg x₀ dx quad) Q)
      (sweLakeAtRest H E₀) :=
  isWellBalancedReconstruction_wbReconstruct x₀ dx hQ
    (hasUniqueCellAvgRecovery_sweLakeAtRestFamily x₀ dx H hsum) ⟨E₀, rfl⟩

/-- Global unconditional existence and uniqueness of the Crank-Nicolson source update on
`EuclideanSpace ℝ (Fin 2)` for `sweBalanceLaw g hg H` and every `dt ∈ ℝ`. -/
theorem existsUnique_isCrankNicolsonSourceSol_swe (g : ℝ) (hg : 0 < g) (H : ℝ → ℝ) (dt x : ℝ)
    (uStar uEqCell : EuclideanSpace ℝ (Fin 2)) :
    ∃! w : EuclideanSpace ℝ (Fin 2),
      IsCrankNicolsonSourceSol (sweBalanceLaw g hg H).source dt x uStar uEqCell w := by
  let wSol : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![uStar 0, uStar 1 + dt * g * (uStar 0 - uEqCell 0) * deriv H x]
  refine ⟨wSol, ?_, fun w hw ↦ ?_⟩
  · dsimp only; rw [isCrankNicolsonSourceSol_iff, crankNicolsonSourceMap_apply]
    ext k; fin_cases k <;> simp [wSol, sweBalanceLaw]; ring
  · dsimp only at hw; rw [isCrankNicolsonSourceSol_iff, crankNicolsonSourceMap_apply] at hw
    have hw0 : w 0 = uStar 0 := by
      simpa [sweBalanceLaw] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw
    change w 1 = uStar 1 + (dt / 2) * (g * uStar 0 * deriv H x + g * w 0 * deriv H x -
      2 * (g * uEqCell 0 * deriv H x)) at h1; rw [hw0] at h1
    ext k; revert k; exact forall_fin2 hw0 (by simp [wSol]; linarith)

/-- Unconditional global equilibrium invariance of `crankNicolsonSourceStep` on `Set.univ` for
`sweBalanceLaw g hg H` at every `dt ∈ ℝ`. -/
theorem crankNicolsonSourceStep_swe_equilibrium (g : ℝ) (hg : 0 < g) (H : ℝ → ℝ) (dt x : ℝ)
    (uEqCell : EuclideanSpace ℝ (Fin 2)) :
    crankNicolsonSourceStep (sweBalanceLaw g hg H).source Set.univ dt x uEqCell uEqCell =
      uEqCell :=
  crankNicolsonSourceStep_equilibrium _ _ dt x uEqCell fun _ _ hsolw ↦
    (existsUnique_isCrankNicolsonSourceSol_swe g hg H dt x uEqCell uEqCell).unique hsolw
      (isCrankNicolsonSourceSol_equilibrium _ dt x uEqCell)

/-! ### Compressible Euler Equations with Gravitational Potential -/

/-- Ideal-gas equation of state `p(u) = (γ - 1) (E - q^2 / (2 ρ))` for `u = (ρ, q, E)`. -/
noncomputable def eulerPressure (γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0))
lemma eulerPressure_def (γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    eulerPressure γ u = (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) := by rfl

private lemma eulerPressure_pos_iff {γ : ℝ} (hγ : 1 < γ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu0 : 0 < u 0) : 0 < eulerPressure γ u ↔ (u 1) ^ 2 < 2 * u 0 * u 2 := by
  rw [eulerPressure_def, mul_pos_iff_of_pos_left (sub_pos.mpr hγ), sub_pos,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro _ <;> linarith

private noncomputable def eulerEigenbasis (v c hTot : ℝ) (hc : c ≠ 0)
    (hΔ : 2 * hTot - v ^ 2 ≠ 0) : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have hΔ' : hTot * 2 - v ^ 2 ≠ 0 := fun h0 ↦ hΔ (by linarith)
  let p0 := (eProj (0 : Fin 3)).toLinearMap; let p1 := (eProj (1 : Fin 3)).toLinearMap
  let p2 := (eProj (2 : Fin 3)).toLinearMap; let sym := (toE 3).toLinearMap
  let S := (2 * hTot - v ^ 2)⁻¹ • ((2 : ℝ) • p2 - (2 * v) • p1 + (v ^ 2) • p0)
  let D := c⁻¹ • (p1 - v • p0)
  let toVec := sym.comp (LinearMap.pi ![p0 + p1 + p2, (v - c) • p0 + v • p1 + (v + c) • p2,
    (hTot - v * c) • p0 + (v ^ 2 / 2) • p1 + (hTot + v * c) • p2])
  let invVec := sym.comp (LinearMap.pi ![(2 : ℝ)⁻¹ • (S - D), p0 - S, (2 : ℝ)⁻¹ • (S + D)])
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (LinearEquiv.ofLinearMap toVec invVec
    (by ext x k; fin_cases k <;> simp [toVec, invVec, sym, S, D, p0, p1, p2] <;> field_simp <;>
        ring)
    (by ext a k; fin_cases k <;> simp [toVec, invVec, sym, S, D, p0, p1, p2] <;> field_simp <;>
        ring))

private noncomputable def eulerFluxDerivCoords (γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  let p' := (γ - 1) • (eProj 2 - (2 : ℝ)⁻¹ • ((u 0)⁻¹ • ((2 * u 1) • eProj 1) -
    ((u 1) ^ 2 / (u 0) ^ 2) • eProj 0))
  let v' := (u 0)⁻¹ • eProj 1 - (u 1 / (u 0) ^ 2) • eProj 0
  ![eProj 1, ((u 0)⁻¹ • ((2 * u 1) • eProj 1) - ((u 1) ^ 2 / (u 0) ^ 2) • eProj 0) + p',
    (u 1 / u 0) • (eProj 2 + p') + (u 2 + eulerPressure γ u) • v']

private lemma hasFDerivAt_eulerFlux (γ : ℝ) {u : EuclideanSpace ℝ (Fin 3)} (hu0 : u 0 ≠ 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![w 1, (w 1) ^ 2 / w 0 + eulerPressure γ w, (w 1 / w 0) * (w 2 + eulerPressure γ w)])
      ((toE 3).comp (ContinuousLinearMap.pi (eulerFluxDerivCoords γ u))) u := by
  have hp : HasFDerivAt (eulerPressure γ) ((γ - 1) • (eProj 2 -
      (2 : ℝ)⁻¹ • ((u 0)⁻¹ • ((2 * u 1) • eProj 1) - ((u 1) ^ 2 / (u 0) ^ 2) • eProj 0))) u := by
    rw [show eulerPressure γ = fun w : EuclideanSpace ℝ (Fin 3) ↦
      (γ - 1) * (w 2 - (2 : ℝ)⁻¹ * ((w 1) ^ 2 / w 0)) by ext w; rw [eulerPressure_def]; ring]
    exact ((eProj 2).hasFDerivAt.sub ((hasFDerivAt_div_coord0 hu0
      (hasFDerivAt_coord_sq 1 u)).const_smul (2 : ℝ)⁻¹)).const_smul (γ - 1)
  exact hasFDerivAt_toE (forall_fin3 (eProj 1).hasFDerivAt
    ((hasFDerivAt_div_coord0 hu0 (hasFDerivAt_coord_sq 1 u)).add hp)
    ((hasFDerivAt_div_coord0 hu0 (eProj 1).hasFDerivAt).mul ((eProj 2).hasFDerivAt.add hp)))

/-- One-dimensional compressible ideal-gas Euler balance law with adiabatic index `γ > 1` and
gravitational potential `H : ℝ → ℝ` on `{u = (ρ, q, E) | 0 < ρ ∧ 0 < eulerPressure γ u}`. -/
noncomputable def eulerBalanceLaw (γ : ℝ) (hγ : 1 < γ) (H : ℝ → ℝ) : BalanceLaw 3 where
  domain := {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0 ∧ 0 < eulerPressure γ u}
  isOpen_domain := by
    rw [show {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0 ∧ 0 < eulerPressure γ u} =
        {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0 ∧ (u 1) ^ 2 < 2 * u 0 * u 2} by
      ext u; exact and_congr_right fun hu0 ↦ eulerPressure_pos_iff hγ hu0]
    exact (isOpen_lt continuous_const (eProj 0).continuous).inter (isOpen_lt
      ((eProj 1).continuous.pow 2)
      ((continuous_const.mul (eProj 0).continuous).mul (eProj 2).continuous))
  convex_domain u hu w hw a b ha hb hab := by
    rcases hu, hw with ⟨⟨hu0, hup⟩, ⟨hw0, hwp⟩⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using ⟨hw0, hwp⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simpa using ⟨hu0, hup⟩
    have hz0 : 0 < (a • u + b • w) 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
    refine ⟨hz0, (eulerPressure_pos_iff hγ hz0).mpr ?_⟩
    rw [eulerPressure_pos_iff hγ hu0] at hup; rw [eulerPressure_pos_iff hγ hw0] at hwp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hu2 : (u 1) ^ 2 / u 0 < 2 * u 2 := (div_lt_iff₀ hu0).mpr (by linarith)
    have hw2 : (w 1) ^ 2 / w 0 < 2 * w 2 := (div_lt_iff₀ hw0).mpr (by linarith)
    have hdiff : (a * u 0 + b * w 0) * (a * ((u 1) ^ 2 / u 0) + b * ((w 1) ^ 2 / w 0)) -
        (a * u 1 + b * w 1) ^ 2 = a * b * (u 0 * w 1 - w 0 * u 1) ^ 2 / (u 0 * w 0) := by
      have := hu0.ne'; have := hw0.ne'; field_simp; ring
    nlinarith [show a * ((u 1) ^ 2 / u 0) + b * ((w 1) ^ 2 / w 0) < 2 * (a * u 2 + b * w 2) by
      nlinarith, show 0 ≤ a * b * (u 0 * w 1 - w 0 * u 1) ^ 2 / (u 0 * w 0) by positivity,
      show 0 < a * u 0 + b * w 0 by positivity]
  flux u := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![u 1, (u 1) ^ 2 / u 0 + eulerPressure γ u, (u 1 / u 0) * (u 2 + eulerPressure γ u)]
  differentiableOn_flux u hu :=
    (hasFDerivAt_eulerFlux γ hu.1.ne').differentiableAt.differentiableWithinAt
  hyperbolic u hu := by
    rcases hu with ⟨hu0, hup⟩
    let v := u 1 / u 0; let c := Real.sqrt (γ * eulerPressure γ u / u 0)
    let hTot := (u 2 + eulerPressure γ u) / u 0; have hγ0 : 0 < γ := by linarith
    have hγ_ne : γ ≠ 0 := hγ0.ne'; have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
    have hu0_ne : u 0 ≠ 0 := hu0.ne'; have hcp : 0 < γ * eulerPressure γ u / u 0 := by positivity
    have hc : 0 < c := Real.sqrt_pos.mpr hcp
    have hq : u 1 = v * u 0 := (div_mul_cancel₀ (u 1) hu0_ne).symm
    have hE : u 2 = eulerPressure γ u / (γ - 1) + v ^ 2 * u 0 / 2 := by
      have hp_def := eulerPressure_def γ u; rw [hq] at hp_def; field_simp at hp_def ⊢; linarith
    have hhTot_eq : hTot = γ * eulerPressure γ u / ((γ - 1) * u 0) + v ^ 2 / 2 := by
      dsimp [hTot]; rw [hE]; field_simp; ring
    have hΔ2_pos : 0 < 2 * hTot - v ^ 2 := by
      rw [show 2 * hTot - v ^ 2 = 2 * (γ * eulerPressure γ u / ((γ - 1) * u 0)) by
        rw [hhTot_eq]; ring]
      exact mul_pos two_pos (div_pos (mul_pos hγ0 hup) (mul_pos (sub_pos.mpr hγ) hu0))
    have hacoustic (s : ℝ) (hs : eulerPressure γ u = s ^ 2 * u 0 / γ) :
        ((toE 3).comp (ContinuousLinearMap.pi (eulerFluxDerivCoords γ u)))
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, v + s, hTot + v * s]) =
          (v + s) • (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, v + s, hTot + v * s] := by
      ext i; fin_cases i <;> simp [eulerFluxDerivCoords, hq, hE, hhTot_eq, hs] <;> field_simp <;>
        ring
    have hp_eq : eulerPressure γ u = c ^ 2 * u 0 / γ := by rw [Real.sq_sqrt hcp.le]; field_simp
    refine ⟨eulerEigenbasis v c hTot hc.ne' hΔ2_pos.ne', ![v - c, v, v + c], forall_fin3 ?_ ?_ ?_⟩
    · rw [(hasFDerivAt_eulerFlux γ hu0_ne).fderiv, show eulerEigenbasis v c hTot hc.ne'
          hΔ2_pos.ne' 0 = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, v + -c, hTot + v * -c] by
        ext k; fin_cases k <;>
          simp [eulerEigenbasis, EuclideanSpace.basisFun_apply, sub_eq_add_neg]]
      simpa [sub_eq_add_neg, mul_neg] using hacoustic (-c) (by rw [neg_sq, hp_eq])
    · rw [(hasFDerivAt_eulerFlux γ hu0_ne).fderiv, show eulerEigenbasis v c hTot hc.ne'
          hΔ2_pos.ne' 1 = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, v, v ^ 2 / 2] by
        ext k; fin_cases k <;> simp [eulerEigenbasis, EuclideanSpace.basisFun_apply]]
      ext i; fin_cases i <;> simp [eulerFluxDerivCoords, hq] <;> field_simp <;> ring
    · rw [(hasFDerivAt_eulerFlux γ hu0_ne).fderiv, show eulerEigenbasis v c hTot hc.ne'
          hΔ2_pos.ne' 2 = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, v + c, hTot + v * c] by
        ext k; fin_cases k <;> simp [eulerEigenbasis, EuclideanSpace.basisFun_apply]]
      exact hacoustic c hp_eq
  source u x := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, -u 0 * deriv H x, -u 1 * deriv H x]

/-- Subcharacteristic stability condition `|q / ρ| + √(γ p(u) / ρ) ≤ λ` for the compressible Euler
characteristic speeds at any admissible state `u ∈ (eulerBalanceLaw γ hγ H).domain`. -/
theorem satisfiesSubcharacteristic_euler {γ : ℝ} (hγ : 1 < γ) {H : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ (eulerBalanceLaw γ hγ H).domain) {lam : ℝ}
    (hlam : |u 1 / u 0| + Real.sqrt (γ * eulerPressure γ u / u 0) ≤ lam) :
    SatisfiesSubcharacteristic
      ![u 1 / u 0 - Real.sqrt (γ * eulerPressure γ u / u 0), u 1 / u 0,
        u 1 / u 0 + Real.sqrt (γ * eulerPressure γ u / u 0)] lam := by
  rcases hu with ⟨hu0, hup⟩
  have hc : 0 < Real.sqrt (γ * eulerPressure γ u / u 0) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hup) hu0)
  exact satisfiesSubcharacteristic_iff.mpr ⟨by linarith [abs_nonneg (u 1 / u 0)], forall_fin3
    ((abs_sub_le_abs_add hc.le).trans hlam) (by dsimp; linarith)
    ((abs_add_le_abs_add hc.le).trans hlam)⟩

/-- Two-parameter hydrostatic equilibrium profile for the compressible Euler equations with
`ρ^e(x) = C₁ exp(-H(x))`, `q^e(x) = 0`, `p^e(x) = ρ^e(x) + C₂`, and `E^e(x) = p^e(x) / (γ - 1)`. -/
noncomputable def eulerHydrostatic (γ : ℝ) (H : ℝ → ℝ) (C₁ C₂ : ℝ) (x : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![C₁ * Real.exp (-H x), 0, (C₁ * Real.exp (-H x) + C₂) / (γ - 1)]
lemma eulerHydrostatic_def (γ : ℝ) (H : ℝ → ℝ) (C₁ C₂ x : ℝ) :
    eulerHydrostatic γ H C₁ C₂ x = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![C₁ * Real.exp (-H x), 0, (C₁ * Real.exp (-H x) + C₂) / (γ - 1)] := by rfl
@[simp] lemma eulerHydrostatic_zero (γ : ℝ) (H : ℝ → ℝ) (C₁ C₂ x : ℝ) :
    eulerHydrostatic γ H C₁ C₂ x 0 = C₁ * Real.exp (-H x) := by rfl
@[simp] lemma eulerHydrostatic_one (γ : ℝ) (H : ℝ → ℝ) (C₁ C₂ x : ℝ) :
    eulerHydrostatic γ H C₁ C₂ x 1 = 0 := by rfl
@[simp] lemma eulerHydrostatic_two (γ : ℝ) (H : ℝ → ℝ) (C₁ C₂ x : ℝ) :
    eulerHydrostatic γ H C₁ C₂ x 2 = (C₁ * Real.exp (-H x) + C₂) / (γ - 1) := by rfl

/-- Pressure of `eulerHydrostatic γ H C₁ C₂ x` equals `C₁ exp(-H(x)) + C₂` for `γ ≠ 1`. -/
theorem eulerPressure_eulerHydrostatic {γ : ℝ} (hγ : γ ≠ 1) (H : ℝ → ℝ) (C₁ C₂ x : ℝ) :
    eulerPressure γ (eulerHydrostatic γ H C₁ C₂ x) = C₁ * Real.exp (-H x) + C₂ := by
  have := sub_ne_zero.mpr hγ; rw [eulerPressure_def]
  change (γ - 1) * ((C₁ * Real.exp (-H x) + C₂) / (γ - 1) -
    0 ^ 2 / (2 * (C₁ * Real.exp (-H x)))) = C₁ * Real.exp (-H x) + C₂; field_simp; ring

/-- Two-parameter candidate family `{eulerHydrostatic γ H C₁ C₂ | C₁, C₂ ∈ ℝ}` of hydrostatic
profiles for the compressible Euler equations. -/
noncomputable def eulerHydrostaticFamily (γ : ℝ) (H : ℝ → ℝ) :
    Set (ℝ → EuclideanSpace ℝ (Fin 3)) :=
  {u | ∃ C₁ C₂ : ℝ, eulerHydrostatic γ H C₁ C₂ = u}
lemma eulerHydrostaticFamily_def (γ : ℝ) (H : ℝ → ℝ) :
    eulerHydrostaticFamily γ H = {u | ∃ C₁ C₂ : ℝ, eulerHydrostatic γ H C₁ C₂ = u} := by rfl

/-- Whenever `H` is differentiable, `0 < C₁`, and `0 < C₁ exp(-H(x)) + C₂` for all `x ∈ ℝ`,
`eulerHydrostatic γ H C₁ C₂` is a stationary solution of `eulerBalanceLaw γ hγ H`. -/
theorem isStationarySolution_eulerHydrostatic {γ : ℝ} (hγ : 1 < γ) {H : ℝ → ℝ}
    (hH : Differentiable ℝ H) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hp : ∀ x : ℝ, 0 < C₁ * Real.exp (-H x) + C₂) :
    (eulerBalanceLaw γ hγ H).IsStationarySolution (eulerHydrostatic γ H C₁ C₂) := by
  rw [BalanceLaw.isStationarySolution_iff]
  have hρ : Differentiable ℝ (fun y : ℝ ↦ C₁ * Real.exp (-H y)) :=
    (Real.differentiable_exp.comp hH.neg).const_mul C₁
  refine ⟨fun x ↦ ⟨mul_pos hC₁ (Real.exp_pos (-H x)), ?_⟩, differentiable_toE
      (forall_fin3 hρ (differentiable_const 0) ((hρ.add_const C₂).div_const (γ - 1))),
    fun x ↦ hasDerivAt_toE (forall_fin3 (hasDerivAt_const x (0 : ℝ)) ?_ ?_)⟩
  · rw [eulerPressure_eulerHydrostatic hγ.ne']; exact hp x
  · convert (((Real.hasDerivAt_exp (-H x)).comp x (hH x).hasDerivAt.neg).const_mul C₁).add_const C₂
      using 1
    · ext y
      change (eulerHydrostatic γ H C₁ C₂ y 1) ^ 2 / eulerHydrostatic γ H C₁ C₂ y 0 +
        eulerPressure γ (eulerHydrostatic γ H C₁ C₂ y) = C₁ * Real.exp (-H y) + C₂
      rw [eulerPressure_eulerHydrostatic hγ.ne', eulerHydrostatic_one]
      simp
    · change -(eulerHydrostatic γ H C₁ C₂ x 0) * deriv H x = _
      rw [eulerHydrostatic_zero]
      ring
  · convert hasDerivAt_const x (0 : ℝ) using 1
    · ext y
      change (eulerHydrostatic γ H C₁ C₂ y 1 / eulerHydrostatic γ H C₁ C₂ y 0) *
        (eulerHydrostatic γ H C₁ C₂ y 2 + eulerPressure γ (eulerHydrostatic γ H C₁ C₂ y)) = 0
      rw [eulerHydrostatic_one]
      simp
    · change -(eulerHydrostatic γ H C₁ C₂ x 1) * deriv H x = 0
      rw [eulerHydrostatic_one]
      simp

/-- For `1 < γ` and any unit quadrature rule with nonnegative weights summing to `1`, `quadCellAvg`
uniquely identifies both parameters `(C₁, C₂)` in `eulerHydrostaticFamily γ H` in one cell. -/
theorem hasUniqueCellAvgRecovery_eulerHydrostaticFamily {M : ℕ} (x₀ dx : ℝ)
    {γ : ℝ} (hγ : 1 < γ) (H : ℝ → ℝ) {quad : Quadrature.UnitRule M}
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1) :
    HasUniqueCellAvgRecovery (eulerHydrostaticFamily γ H) (quadCellAvg x₀ dx quad) := by
  rw [hasUniqueCellAvgRecovery_def]; rintro i _ ⟨C₁, C₂, rfl⟩ _ ⟨D₁, D₂, rfl⟩ havg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) havg
  rw [quadCellAvg_coord, quadCellAvg_coord] at h0
  have hC₁ : C₁ = D₁ :=
    eq_of_sum_weights_mul_exp_eq hω hsum (fun r ↦ -H (quadNode x₀ dx quad i r)) h0
  subst hC₁
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) havg
  rw [quadCellAvg_coord, quadCellAvg_coord] at h2
  simp only [eulerHydrostatic_two, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul,
    mul_eq_mul_right_iff, inv_eq_zero, (sub_pos.mpr hγ).ne', or_false] at h2
  rw [sum_weights_add_const hsum (fun r ↦ C₁ * Real.exp (-H (quadNode x₀ dx quad i r))) C₂,
    sum_weights_add_const hsum (fun r ↦ C₁ * Real.exp (-H (quadNode x₀ dx quad i r))) D₂] at h2
  congr 1; linarith

/-- Exact well-balancedness of `wbReconstruct` on `eulerHydrostaticFamily γ H` for any unit
quadrature rule `quad` with nonnegative weights summing to `1` and zero-exact `Q`. -/
theorem isWellBalancedReconstruction_eulerHydrostatic {M : ℕ} (x₀ dx : ℝ) {γ : ℝ} (hγ : 1 < γ)
    (H : ℝ → ℝ) (C₁ C₂ : ℝ) {quad : Quadrature.UnitRule M} (hω : ∀ r : Fin M, 0 ≤ quad.weights r)
    (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → EuclideanSpace ℝ (Fin 3)) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hQ : IsZeroExactReconstruction Q) :
    IsWellBalancedReconstruction x₀ dx (quadCellAvg x₀ dx quad)
      (wbReconstruct (eulerHydrostaticFamily γ H) (quadCellAvg x₀ dx quad) Q)
      (eulerHydrostatic γ H C₁ C₂) :=
  isWellBalancedReconstruction_wbReconstruct x₀ dx hQ
    (hasUniqueCellAvgRecovery_eulerHydrostaticFamily x₀ dx hγ H hω hsum) ⟨C₁, C₂, rfl⟩

/-- Global unconditional existence and uniqueness of the Crank-Nicolson source update on
`EuclideanSpace ℝ (Fin 3)` for `eulerBalanceLaw γ hγ H` and every `dt ∈ ℝ`. -/
theorem existsUnique_isCrankNicolsonSourceSol_euler (γ : ℝ) (hγ : 1 < γ) (H : ℝ → ℝ) (dt x : ℝ)
    (uStar uEqCell : EuclideanSpace ℝ (Fin 3)) :
    ∃! w : EuclideanSpace ℝ (Fin 3),
      IsCrankNicolsonSourceSol (eulerBalanceLaw γ hγ H).source dt x uStar uEqCell w := by
  let w₁ : ℝ := uStar 1 - dt * (uStar 0 - uEqCell 0) * deriv H x
  let w₂ : ℝ := uStar 2 - (dt / 2) * (uStar 1 + w₁ - 2 * uEqCell 1) * deriv H x
  let wSol : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![uStar 0, w₁, w₂]
  refine ⟨wSol, ?_, fun w hw ↦ ?_⟩
  · dsimp only; rw [isCrankNicolsonSourceSol_iff, crankNicolsonSourceMap_apply]
    ext k; fin_cases k <;> simp [wSol, w₁, w₂, eulerBalanceLaw] <;> ring
  · dsimp only at hw; rw [isCrankNicolsonSourceSol_iff, crankNicolsonSourceMap_apply] at hw
    have hw0 : w 0 = uStar 0 := by
      simpa [eulerBalanceLaw] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw
    have hw1 : w 1 = w₁ := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw
      change w 1 = uStar 1 + (dt / 2) * (-uStar 0 * deriv H x + -w 0 * deriv H x -
        2 * (-uEqCell 0 * deriv H x)) at h1; rw [hw0] at h1; dsimp only [w₁]; linarith
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw
    change w 2 = uStar 2 + (dt / 2) * (-uStar 1 * deriv H x + -w 1 * deriv H x -
      2 * (-uEqCell 1 * deriv H x)) at h2; rw [hw1] at h2
    ext k; revert k; exact forall_fin3 hw0 (by simp [wSol, hw1]) (by simp [wSol, w₂]; linarith)

/-- Unconditional global equilibrium invariance of `crankNicolsonSourceStep` on `Set.univ` for
`eulerBalanceLaw γ hγ H` at every `dt ∈ ℝ`. -/
theorem crankNicolsonSourceStep_euler_equilibrium (γ : ℝ) (hγ : 1 < γ) (H : ℝ → ℝ) (dt x : ℝ)
    (uEqCell : EuclideanSpace ℝ (Fin 3)) :
    crankNicolsonSourceStep (eulerBalanceLaw γ hγ H).source Set.univ dt x uEqCell uEqCell =
      uEqCell :=
  crankNicolsonSourceStep_equilibrium _ _ dt x uEqCell fun _ _ hsolw ↦
    (existsUnique_isCrankNicolsonSourceSol_euler γ hγ H dt x uEqCell uEqCell).unique hsolw
      (isCrankNicolsonSourceSol_equilibrium _ dt x uEqCell)

end Papers.arxiv_2605_25887
