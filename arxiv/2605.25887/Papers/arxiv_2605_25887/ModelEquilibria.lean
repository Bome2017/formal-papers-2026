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

public import Papers.arxiv_2605_25887.ExplicitFiniteVolume
public import Papers.arxiv_2605_25887.ImplicitFiniteVolume
public import Papers.arxiv_2605_25887.PhysicalModels
public import Papers.arxiv_2605_25887.SemiLagrangian
import Mathlib.Topology.Order.IntermediateValue

/-!
# End-to-End Physical Equilibrium Instantiations and Sensitivity Counterexamples

This module establishes concrete, joint-hypothesis instantiations of the first-order explicit,
Strang, Suzuki high-order, backward-Euler implicit, Strang implicit, midpoint semi-Lagrangian, and
multi-node quadrature semi-Lagrangian well-balanced kinetic relaxation schemes on Burgers' equation,
the shallow water equations (lake-at-rest and subcritical/supercritical/transcritical Bernoulli
equilibria), and the compressible Euler equations with gravitational potential from Sections 3 and 4
of Ávila León, Castro Díaz, Gallardo, and Michel-Dansac (`arXiv:2605.25887v2`). It also formalizes
a sensitivity counterexample showing why Algorithm 1 requires quadrature weights `ω_m` rather than
nodes `α_m`.

## Main declarations

- `Papers.«arxiv-2605.25887».sweBernoulliCubic`,
  `Papers.«arxiv-2605.25887».existsUnique_sweBernoulliCubic_subcritical`,
  `Papers.«arxiv-2605.25887».existsUnique_sweBernoulliCubic_supercritical`,
  `Papers.«arxiv-2605.25887».test10Bathymetry`,
  `Papers.«arxiv-2605.25887».test10_existsUnique_subcritical_and_supercritical`: existence and
  uniqueness of subcritical and supercritical roots of the shallow water Bernoulli cubic and
  sonic transition geometry for Test 10.
- `Papers.«arxiv-2605.25887».AllSchemesWellBalanced`,
  `Papers.«arxiv-2605.25887».burgers_test4_allSchemes_wellBalanced`: joint 7-scheme equilibrium
  predicate and concrete Test 4 Burgers instantiation verifying subcharacteristic stability,
  Lipschitz Crank-Nicolson bounds, and exact well-balancedness across explicit FV, implicit FV,
  midpoint SL, and multi-node quadrature SL.
- `Papers.«arxiv-2605.25887».sweLakeAtRest_allSchemes_wellBalanced`,
  `Papers.«arxiv-2605.25887».sweBernoulliSubcritical_allSchemes_wellBalanced`,
  `Papers.«arxiv-2605.25887».sweBernoulliSupercritical_allSchemes_wellBalanced`: unconditional
  end-to-end well-balancedness of all seven schemes on shallow water equilibria.
- `Papers.«arxiv-2605.25887».eulerHydrostatic_allSchemes_wellBalanced`,
  `Papers.«arxiv-2605.25887».euler_test15_test16_admissible`,
  `Papers.«arxiv-2605.25887».euler_test15_test16_wellBalanced`: unconditional end-to-end
  well-balancedness of all seven schemes on compressible Euler hydrostatic equilibria and Test 15/16
  profiles.
- `Papers.«arxiv-2605.25887».paperBuggyQuadCellAvg`,
  `Papers.«arxiv-2605.25887».alg1_nodeWeight_erratum_counterexample`: compiling Burgers midpoint
  sensitivity counterexample illustrating why Algorithm 1 must contract quadrature weights `ω_m`
  rather than nodes `α_m`.

## Source correspondence

- `arXiv:2605.25887v2`, Section 2.2 Algorithm 1, Section 3 Theorems 3.1–3.3, Section 4 (Burgers,
  SWE, Euler), and Tests 4, 8, 9, 10, 15, and 16.
-/

public section

namespace Papers.arxiv_2605_25887

open Quadrature

local notation "State" m => EuclideanSpace ℝ (Fin m)

/-! ### Shallow Water Bernoulli Cubic Root Existence and Test 10 Transcritical Geometry -/

/-- Bernoulli cubic polynomial `h^3 + (-H(x) - E₀) h^2 + q₀^2 / (2 g)` for constant-discharge
shallow water steady states. -/
noncomputable def sweBernoulliCubic (g q₀ : ℝ) (H : ℝ → ℝ) (E₀ x h : ℝ) : ℝ :=
  h ^ 3 + (-H x - E₀) * h ^ 2 + q₀ ^ 2 / (2 * g)

lemma sweBernoulliCubic_def (g q₀ : ℝ) (H : ℝ → ℝ) (E₀ x h : ℝ) :
    sweBernoulliCubic g q₀ H E₀ x h = h ^ 3 + (-H x - E₀) * h ^ 2 + q₀ ^ 2 / (2 * g) := by rfl

private lemma continuous_sweBernoulliCubic (g q₀ : ℝ) (H : ℝ → ℝ) (E₀ x : ℝ) :
    Continuous (sweBernoulliCubic g q₀ H E₀ x) := by
  rw [show sweBernoulliCubic g q₀ H E₀ x =
      fun h ↦ h ^ 3 + (-H x - E₀) * h ^ 2 + q₀ ^ 2 / (2 * g) from
    funext (sweBernoulliCubic_def g q₀ H E₀ x)]
  exact ((continuous_id.pow 3).add (continuous_const.mul (continuous_id.pow 2))).add
    continuous_const

/-- Evaluation of `sweBernoulliCubic` at the critical sonic depth `h_crit = (q₀^2 / g)^(1/3)`. -/
theorem sweBernoulliCubic_critical_eq {g q₀ : ℝ} (hg : 0 < g) (H : ℝ → ℝ) (E₀ x : ℝ) :
    sweBernoulliCubic g q₀ H E₀ x (sweCriticalDepth g q₀) =
      (sweCriticalDepth g q₀) ^ 2 * ((3 / 2 : ℝ) * sweCriticalDepth g q₀ - (H x + E₀)) := by
  have hc : (sweCriticalDepth g q₀) ^ 3 = q₀ ^ 2 / g := sweCriticalDepth_cube hg
  rw [sweBernoulliCubic_def]
  linear_combination -(1 / 2 : ℝ) * hc

/-- At exact critical head `H(x) + E₀ = (3 / 2) h_crit`, `h_crit` solves `sweBernoulliCubic = 0`. -/
theorem sweBernoulliCubic_critical_eq_zero {g q₀ : ℝ} (hg : 0 < g) {H : ℝ → ℝ} {E₀ x : ℝ}
    (hhead : H x + E₀ = (3 / 2 : ℝ) * sweCriticalDepth g q₀) :
    sweBernoulliCubic g q₀ H E₀ x (sweCriticalDepth g q₀) = 0 := by
  rw [sweBernoulliCubic_critical_eq hg H E₀ x, hhead, sub_self, mul_zero]

/-- Whenever `0 < g`, `q₀ ≠ 0`, and `(3 / 2) h_crit < H(x) + E₀`, the Bernoulli cubic admits a
unique subcritical root `h > h_crit`. -/
theorem existsUnique_sweBernoulliCubic_subcritical {g q₀ : ℝ} (hg : 0 < g) (hq₀ : q₀ ≠ 0)
    (H : ℝ → ℝ) {E₀ x : ℝ} (hhead : (3 / 2 : ℝ) * sweCriticalDepth g q₀ < H x + E₀) :
    ∃! h : ℝ, sweCriticalDepth g q₀ < h ∧ sweBernoulliCubic g q₀ H E₀ x h = 0 := by
  set hc : ℝ := sweCriticalDepth g q₀
  have hcp : 0 < hc := by
    dsimp [hc]; rw [sweCriticalDepth_def]
    exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero hq₀) hg) _
  let b : ℝ := H x + E₀ + 1
  have hcb : hc ≤ b := by dsimp [b]; linarith
  have hf_hc : sweBernoulliCubic g q₀ H E₀ x hc < 0 := by
    rw [sweBernoulliCubic_critical_eq hg H E₀ x]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hcp) (sub_neg.mpr hhead)
  have hf_b : 0 < sweBernoulliCubic g q₀ H E₀ x b := by
    rw [sweBernoulliCubic_def]
    have hb_eq : b ^ 3 + (-H x - E₀) * b ^ 2 = b ^ 2 := by dsimp [b]; ring
    have hq_pos : 0 < q₀ ^ 2 / (2 * g) := div_pos (sq_pos_of_ne_zero hq₀) (by linarith)
    linarith [hb_eq, sq_nonneg b]
  obtain ⟨h, hhIcc, hhZero⟩ := intermediate_value_Icc hcb
    (continuous_sweBernoulliCubic g q₀ H E₀ x).continuousOn
    ⟨hf_hc.le, hf_b.le⟩
  have hhGt : hc < h := lt_of_le_of_ne hhIcc.1 fun heq ↦ by
    rw [← heq] at hhZero; exact hf_hc.ne hhZero
  refine ⟨h, ⟨hhGt, hhZero⟩, fun h' ⟨hh'Gt, hh'Zero⟩ ↦ ?_⟩
  have hcube : q₀ ^ 2 = g * hc ^ 3 := by
    dsimp [hc]; rw [sweCriticalDepth_cube hg, mul_div_cancel₀ _ hg.ne']
  have hhPos : 0 < h := hcp.trans hhGt
  have hh'Pos : 0 < h' := hcp.trans hh'Gt
  have hHead1 : sweBernoulliHead g q₀ h = H x + E₀ := by
    rw [sweBernoulliHead_def]
    have := (swe_bernoulli_iff_cubic hg hhPos H q₀ E₀ x).mpr hhZero
    linarith
  have hHead2 : sweBernoulliHead g q₀ h' = H x + E₀ := by
    rw [sweBernoulliHead_def]
    have := (swe_bernoulli_iff_cubic hg hh'Pos H q₀ E₀ x).mpr hh'Zero
    linarith
  have hsub1 : q₀ ^ 2 ≤ g * h ^ 3 := by
    rw [hcube]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcp.le hhGt.le 3) hg.le
  have hsub2 : q₀ ^ 2 ≤ g * h' ^ 3 := by
    rw [hcube]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcp.le hh'Gt.le 3) hg.le
  rcases lt_trichotomy h' h with hlt | heq | hgt
  · exact False.elim ((strictMono_sweBernoulliHead_subcritical hg hh'Pos hlt hsub2).ne
      (hHead2.trans hHead1.symm))
  · exact heq
  · exact False.elim ((strictMono_sweBernoulliHead_subcritical hg hhPos hgt hsub1).ne
      (hHead1.trans hHead2.symm))

/-- Whenever `0 < g`, `q₀ ≠ 0`, and `(3 / 2) h_crit < H(x) + E₀`, the Bernoulli cubic admits a
unique supercritical root `0 < h < h_crit`. -/
theorem existsUnique_sweBernoulliCubic_supercritical {g q₀ : ℝ} (hg : 0 < g) (hq₀ : q₀ ≠ 0)
    (H : ℝ → ℝ) {E₀ x : ℝ} (hhead : (3 / 2 : ℝ) * sweCriticalDepth g q₀ < H x + E₀) :
    ∃! h : ℝ, 0 < h ∧ h < sweCriticalDepth g q₀ ∧ sweBernoulliCubic g q₀ H E₀ x h = 0 := by
  set hc : ℝ := sweCriticalDepth g q₀
  have hcp : 0 < hc := by
    dsimp [hc]; rw [sweCriticalDepth_def]
    exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero hq₀) hg) _
  have hf_zero : 0 < sweBernoulliCubic g q₀ H E₀ x 0 := by
    rw [sweBernoulliCubic_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add]
    exact div_pos (sq_pos_of_ne_zero hq₀) (by linarith)
  have hf_hc : sweBernoulliCubic g q₀ H E₀ x hc < 0 := by
    rw [sweBernoulliCubic_critical_eq hg H E₀ x]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hcp) (sub_neg.mpr hhead)
  obtain ⟨h, hhIcc, hhZero⟩ := intermediate_value_Icc' hcp.le
    (continuous_sweBernoulliCubic g q₀ H E₀ x).continuousOn
    ⟨hf_hc.le, hf_zero.le⟩
  have hhPos : 0 < h := lt_of_le_of_ne hhIcc.1 fun heq ↦ by
    rw [← heq] at hhZero; exact hf_zero.ne' hhZero
  have hhLt : h < hc := lt_of_le_of_ne hhIcc.2 fun heq ↦ by
    rw [heq] at hhZero; exact hf_hc.ne hhZero
  refine ⟨h, ⟨hhPos, hhLt, hhZero⟩, fun h' ⟨hh'Pos, hh'Lt, hh'Zero⟩ ↦ ?_⟩
  have hcube : q₀ ^ 2 = g * hc ^ 3 := by
    dsimp [hc]; rw [sweCriticalDepth_cube hg, mul_div_cancel₀ _ hg.ne']
  have hHead1 : sweBernoulliHead g q₀ h = H x + E₀ := by
    rw [sweBernoulliHead_def]
    have := (swe_bernoulli_iff_cubic hg hhPos H q₀ E₀ x).mpr hhZero
    linarith
  have hHead2 : sweBernoulliHead g q₀ h' = H x + E₀ := by
    rw [sweBernoulliHead_def]
    have := (swe_bernoulli_iff_cubic hg hh'Pos H q₀ E₀ x).mpr hh'Zero
    linarith
  have hsup1 : g * h ^ 3 ≤ q₀ ^ 2 := by
    rw [hcube]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhPos.le hhLt.le 3) hg.le
  have hsup2 : g * h' ^ 3 ≤ q₀ ^ 2 := by
    rw [hcube]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh'Pos.le hh'Lt.le 3) hg.le
  rcases lt_trichotomy h' h with hlt | heq | hgt
  · exact False.elim ((strictAnti_sweBernoulliHead_supercritical hg hh'Pos hlt hsup1).ne
      (hHead1.trans hHead2.symm))
  · exact heq
  · exact False.elim ((strictAnti_sweBernoulliHead_supercritical hg hhPos hgt hsup2).ne
      (hHead2.trans hHead1.symm))

/-- Smooth bathymetry `H(x) = 1 - (1 / 2) exp(-2 x^2)` from Tests 9 and 10 of the paper. -/
noncomputable def test10Bathymetry (x : ℝ) : ℝ := 1 - (1 / 2 : ℝ) * Real.exp (-2 * x ^ 2)

/-- Transcritical specific energy `E_e = -H(0) + (3 / 2) h_crit` at the sonic crest `x_c = 0`. -/
noncomputable def test10EnergyHead (g q₀ : ℝ) : ℝ :=
  -test10Bathymetry 0 + (3 / 2 : ℝ) * sweCriticalDepth g q₀

/-- At `x = 0`, `test10Bathymetry 0 + test10EnergyHead g q₀ = (3 / 2) h_crit`, whereas for every
`x ≠ 0`, `(3 / 2) h_crit < test10Bathymetry x + test10EnergyHead g q₀`. -/
theorem test10Bathymetry_head_excess (g q₀ : ℝ) :
    test10Bathymetry 0 + test10EnergyHead g q₀ = (3 / 2 : ℝ) * sweCriticalDepth g q₀ ∧
      ∀ x : ℝ, x ≠ 0 →
        (3 / 2 : ℝ) * sweCriticalDepth g q₀ < test10Bathymetry x + test10EnergyHead g q₀ := by
  refine ⟨by simp [test10EnergyHead], fun x hx ↦ ?_⟩
  have hneg : -2 * x ^ 2 < 0 := by nlinarith [sq_pos_of_ne_zero hx]
  have hexp : Real.exp (-2 * x ^ 2) < 1 := Real.exp_lt_one_iff.mpr hneg
  dsimp only [test10Bathymetry, test10EnergyHead]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  linarith

/-- For the Test 10 transcritical configuration (`0 < g`, `q₀ ≠ 0`, `x ≠ 0`), both the subcritical
upstream branch and supercritical downstream branch of `sweBernoulliCubic` exist uniquely, while
`sweCriticalDepth g q₀` is an exact root at the sonic point `x = 0`. -/
theorem test10_existsUnique_subcritical_and_supercritical {g q₀ : ℝ} (hg : 0 < g) (hq₀ : q₀ ≠ 0) :
    sweBernoulliCubic g q₀ test10Bathymetry (test10EnergyHead g q₀) 0
        (sweCriticalDepth g q₀) = 0 ∧
      ∀ x : ℝ, x ≠ 0 →
        (∃! h : ℝ, sweCriticalDepth g q₀ < h ∧
          sweBernoulliCubic g q₀ test10Bathymetry (test10EnergyHead g q₀) x h = 0) ∧
        (∃! h : ℝ, 0 < h ∧ h < sweCriticalDepth g q₀ ∧
          sweBernoulliCubic g q₀ test10Bathymetry (test10EnergyHead g q₀) x h = 0) :=
  ⟨sweBernoulliCubic_critical_eq_zero hg (test10Bathymetry_head_excess g q₀).1,
   fun x hx ↦
    ⟨existsUnique_sweBernoulliCubic_subcritical hg hq₀ test10Bathymetry
        ((test10Bathymetry_head_excess g q₀).2 x hx),
     existsUnique_sweBernoulliCubic_supercritical hg hq₀ test10Bathymetry
        ((test10Bathymetry_head_excess g q₀).2 x hx)⟩⟩

/-! ### End-to-End Model Instantiations of Theorems 3.1, 3.2, and 3.3 -/

/-- Joint exact well-balancedness of all seven kinetic relaxation schemes (`explicitFVScheme`,
`strangExplicitFVScheme`, `highOrderExplicitFVScheme` with `suzukiGamma`, `implicitFVScheme`,
`implicitStrangScheme`, midpoint `semiLagrangianScheme`, and `M`-node `quadSemiLagrangianScheme`)
for a stationary profile `uEq` in `family`. -/
def AllSchemesWellBalanced {M m : ℕ} (B : BalanceLaw m) (x₀ dx : ℝ) (Nx : ℤ)
    (lam omega : ℝ) (omegaOf : ℝ → ℝ) (quad : UnitRule M)
    (Q : ℤ → (ℤ → State m) → ℝ → State m) (dt : ℝ)
    (family : Set (ℝ → State m)) (uEq : ℝ → State m) : Prop :=
  let avg := quadCellAvg x₀ dx quad
  let avgMid := quadCellAvg x₀ dx (gaussLegendreUnitRule 0)
  let P := wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q
  let uLoc := localStationary {v ∈ family | B.IsStationarySolution v} avg
  let D : ℤ → Set (State m) := fun _ ↦ Set.univ
  (explicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omega dt (avg uEq) = avg uEq) ∧
  (strangExplicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omegaOf dt (avg uEq) =
    avg uEq) ∧
  (highOrderExplicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omegaOf suzukiGamma dt
    (avg uEq) = avg uEq) ∧
  (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
    implicitFVScheme B x₀ dx Nx lam omega D avg uLoc Q Q dt (avg uEq) i = avg uEq i) ∧
  (∀ i : ℤ,
    implicitStrangScheme B x₀ dx Nx lam omegaOf D avg uLoc Q Q dt (avg uEq) i = avg uEq i) ∧
  (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
    semiLagrangianScheme B x₀ dx lam omega D avgMid
      (wbReconstruct {v ∈ family | B.IsStationarySolution v} avgMid Q)
      (localStationary {v ∈ family | B.IsStationarySolution v} avgMid) dt (avgMid uEq) i =
      avgMid uEq i) ∧
  (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
    quadSemiLagrangianScheme B x₀ dx quad lam omega D P uLoc dt (avg uEq) i = avg uEq i)

lemma allSchemesWellBalanced_def {M m : ℕ} (B : BalanceLaw m) (x₀ dx : ℝ) (Nx : ℤ)
    (lam omega : ℝ) (omegaOf : ℝ → ℝ) (quad : UnitRule M)
    (Q : ℤ → (ℤ → State m) → ℝ → State m) (dt : ℝ)
    (family : Set (ℝ → State m)) (uEq : ℝ → State m) :
    AllSchemesWellBalanced B x₀ dx Nx lam omega omegaOf quad Q dt family uEq =
      let avg := quadCellAvg x₀ dx quad
      let avgMid := quadCellAvg x₀ dx (gaussLegendreUnitRule 0)
      let P := wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q
      let uLoc := localStationary {v ∈ family | B.IsStationarySolution v} avg
      let D : ℤ → Set (State m) := fun _ ↦ Set.univ
      ((explicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omega dt (avg uEq) = avg uEq) ∧
      (strangExplicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omegaOf dt (avg uEq) =
        avg uEq) ∧
      (highOrderExplicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omegaOf suzukiGamma dt
        (avg uEq) = avg uEq) ∧
      (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
        implicitFVScheme B x₀ dx Nx lam omega D avg uLoc Q Q dt (avg uEq) i = avg uEq i) ∧
      (∀ i : ℤ,
        implicitStrangScheme B x₀ dx Nx lam omegaOf D avg uLoc Q Q dt (avg uEq) i = avg uEq i) ∧
      (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
        semiLagrangianScheme B x₀ dx lam omega D avgMid
          (wbReconstruct {v ∈ family | B.IsStationarySolution v} avgMid Q)
          (localStationary {v ∈ family | B.IsStationarySolution v} avgMid) dt (avgMid uEq) i =
          avgMid uEq i) ∧
      (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
        quadSemiLagrangianScheme B x₀ dx quad lam omega D P uLoc dt (avg uEq) i =
          avg uEq i)) := by rfl

@[simp]
lemma allSchemesWellBalanced_iff {M m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ} {Nx : ℤ}
    {lam omega : ℝ} {omegaOf : ℝ → ℝ} {quad : UnitRule M}
    {Q : ℤ → (ℤ → State m) → ℝ → State m} {dt : ℝ}
    {family : Set (ℝ → State m)} {uEq : ℝ → State m} :
    AllSchemesWellBalanced B x₀ dx Nx lam omega omegaOf quad Q dt family uEq ↔
      let avg := quadCellAvg x₀ dx quad
      let avgMid := quadCellAvg x₀ dx (gaussLegendreUnitRule 0)
      let P := wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q
      let uLoc := localStationary {v ∈ family | B.IsStationarySolution v} avg
      let D : ℤ → Set (State m) := fun _ ↦ Set.univ
      (explicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omega dt (avg uEq) = avg uEq) ∧
      (strangExplicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omegaOf dt (avg uEq) =
        avg uEq) ∧
      (highOrderExplicitFVScheme x₀ dx B.flux B.source D avg P uLoc lam omegaOf suzukiGamma dt
        (avg uEq) = avg uEq) ∧
      (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
        implicitFVScheme B x₀ dx Nx lam omega D avg uLoc Q Q dt (avg uEq) i = avg uEq i) ∧
      (∀ i : ℤ,
        implicitStrangScheme B x₀ dx Nx lam omegaOf D avg uLoc Q Q dt (avg uEq) i = avg uEq i) ∧
      (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
        semiLagrangianScheme B x₀ dx lam omega D avgMid
          (wbReconstruct {v ∈ family | B.IsStationarySolution v} avgMid Q)
          (localStationary {v ∈ family | B.IsStationarySolution v} avgMid) dt (avgMid uEq) i =
          avgMid uEq i) ∧
      (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
        quadSemiLagrangianScheme B x₀ dx quad lam omega D P uLoc dt (avg uEq) i =
          avg uEq i) := by rfl

private lemma burgersSource_lipschitzOn_closedBall_of_le (α : ℝ) {uCenter : State 1}
    (hu : |uCenter 0| ≤ 2 / 5) (x : ℝ) :
    ∀ a ∈ Metric.closedBall uCenter (1 / 10),
      ∀ b ∈ Metric.closedBall uCenter (1 / 10),
        ‖(burgersBalanceLaw α).source a x - (burgersBalanceLaw α).source b x‖ ≤
          |α| * ‖a - b‖ := by
  have hnorm (v : State 1) : ‖v‖ = |v 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  intro a ha b hb
  rw [Metric.mem_closedBall, dist_eq_norm, hnorm] at ha hb
  simp only [PiLp.sub_apply] at ha hb
  have hsum : |a 0 + b 0| ≤ 1 := (abs_add_le (a 0) (b 0)).trans (by
    linarith [abs_sub_abs_le_abs_sub (a 0) (uCenter 0),
      abs_sub_abs_le_abs_sub (b 0) (uCenter 0)])
  rw [hnorm, hnorm]
  simp only [PiLp.sub_apply, burgersBalanceLaw_source_zero]
  rw [show α * (a 0) ^ 2 - α * (b 0) ^ 2 = α * (a 0 + b 0) * (a 0 - b 0) by ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg α)]) (abs_nonneg (a 0 - b 0))

/-- Concrete Test 4 instantiation on `burgersBalanceLaw 1` (`u^e(x) = (1 / 10) exp(x)`,
`[a, b] = [-1 / 2, 1 / 2]`, `N_x = 200`, `Δx = 1 / 200`, `λ = 1`, `Δt = 1 / 10`): verifies domain
admissibility, subcharacteristic stability on `[-1 / 2, 1 / 2]`, and exact well-balancedness across
explicit FV, implicit FV, midpoint semi-Lagrangian, and multi-node quadrature semi-Lagrangian for
any zero-exact reconstruction `Q` and unit-interval quadrature rule `quad`. -/
theorem burgers_test4_allSchemes_wellBalanced (omega : ℝ)
    (M : ℕ) (quad : UnitRule M) (hquad : quad.IsInUnitInterval)
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → State 1) → ℝ → State 1} (hQ : IsZeroExactReconstruction Q) :
    let α : ℝ := 1
    let C : ℝ := 1 / 10
    let x₀ : ℝ := -1 / 2
    let dx : ℝ := 1 / 200
    let Nx : ℤ := 200
    let lam : ℝ := 1
    let dt : ℝ := 1 / 10
    let B := burgersBalanceLaw α
    let uEq := burgersStationary α C
    let family := burgersStationaryFamily α
    let avgMid := quadCellAvg x₀ dx (gaussLegendreUnitRule 0)
    let avgQ := quadCellAvg x₀ dx quad
    let P := wbReconstruct {v ∈ family | B.IsStationarySolution v} avgMid Q
    let uLoc := localStationary {v ∈ family | B.IsStationarySolution v} avgMid
    let DMid : ℤ → Set (State 1) := fun i ↦ Metric.closedBall (avgMid uEq i) (1 / 10)
    let DQ : ℤ → Set (State 1) := fun i ↦ Metric.closedBall (avgQ uEq i) (1 / 10)
    (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      SatisfiesSubcharacteristic (fun _ : Fin 1 ↦ uEq x 0) lam) ∧
    (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      explicitFVScheme x₀ dx B.flux B.source DMid avgMid P uLoc lam omega dt (avgMid uEq) i =
        avgMid uEq i) ∧
    (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      implicitFVScheme B x₀ dx Nx lam omega DMid avgMid uLoc Q Q dt (avgMid uEq) i =
        avgMid uEq i) ∧
    (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      semiLagrangianScheme B x₀ dx lam omega DMid avgMid P uLoc dt (avgMid uEq) i =
        avgMid uEq i) ∧
    (∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      quadSemiLagrangianScheme B x₀ dx quad lam omega DQ
        (wbReconstruct {v ∈ family | B.IsStationarySolution v} avgQ Q)
        (localStationary {v ∈ family | B.IsStationarySolution v} avgQ) dt (avgQ uEq) i =
        avgQ uEq i) := by
  dsimp only
  set α : ℝ := 1; set C : ℝ := 1 / 10; set x₀ : ℝ := -1 / 2; set dx : ℝ := 1 / 200
  set Nx : ℤ := 200; set lam : ℝ := 1; set dt : ℝ := 1 / 10
  set B := burgersBalanceLaw α; set uEq := burgersStationary α C
  set family := burgersStationaryFamily α
  set avgMid : (ℝ → State 1) → ℤ → State 1 := quadCellAvg x₀ dx (gaussLegendreUnitRule 0)
  set avgQ : (ℝ → State 1) → ℤ → State 1 := quadCellAvg x₀ dx quad
  set P := wbReconstruct {v ∈ family | B.IsStationarySolution v} avgMid Q
  set uLoc := localStationary {v ∈ family | B.IsStationarySolution v} avgMid
  set DMid : ℤ → Set (State 1) := fun i ↦ Metric.closedBall (avgMid uEq i) (1 / 10)
  set DQ : ℤ → Set (State 1) := fun i ↦ Metric.closedBall (avgQ uEq i) (1 / 10)
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hlt := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    rw [Real.exp_neg] at hlt
    have h2 : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by linarith
    have h3 : (1 / 2 : ℝ) * Real.exp (1 / 2) < (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
      mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h3
    linarith
  have hexp_one : Real.exp (1 : ℝ) < 4 := by
    have hmul : Real.exp (1 : ℝ) = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [hmul]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hdx : 0 < dx := by norm_num [dx]
  have hstat : B.IsStationarySolution uEq := isStationarySolution_burgersStationary α C
  have hmem : uEq ∈ family := by
    change uEq ∈ burgersStationaryFamily α
    rw [burgersStationaryFamily_def]; exact ⟨C, rfl⟩
  have hrecMid : HasUniqueCellAvgRecovery family avgMid :=
    hasUniqueCellAvgRecovery_burgersStationaryFamily x₀ dx α
      (fun r ↦ by rw [Fin.eq_zero r, gaussLegendreUnitRule_zero_weights_zero]; norm_num)
      (by rw [Fin.sum_univ_one, gaussLegendreUnitRule_zero_weights_zero])
  have hrecQ : HasUniqueCellAvgRecovery family avgQ :=
    hasUniqueCellAvgRecovery_burgersStationaryFamily x₀ dx α hω hsum
  have hcellRange : ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      closedCell x₀ dx i ⊆ Set.Icc (-1 / 2 : ℝ) 1 := fun i hi x hx ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    have hloR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlo
    have hhiR : (i : ℝ) ≤ 200 := by exact_mod_cast hhi
    rw [closedCell_def, Set.mem_Icc, cellLeft_eq, cellRight_eq] at hx
    dsimp only [x₀, dx] at hx
    exact ⟨by linarith, by linarith⟩
  have huEq_bound : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) 1, 0 ≤ uEq y 0 ∧ uEq y 0 ≤ 2 / 5 :=
    fun y hy ↦ by
      simp only [uEq, burgersStationary_zero, α, C]
      have hpos : 0 ≤ (1 / 10 : ℝ) * Real.exp (1 * y) := by positivity
      have hle : Real.exp (1 * y) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hy.2])
      exact ⟨hpos, by linarith⟩
  have havgMid_bound : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, |avgMid uEq i 0| ≤ 2 / 5 := fun i hi ↦ by
    have hm : cellMid x₀ dx i ∈ closedCell x₀ dx i := by
      rw [closedCell_def]
      exact Set.Ioo_subset_Icc_self
        (openCell_def x₀ dx i ▸ cellMid_mem_openCell x₀ hdx i)
    have hbd := huEq_bound _ (hcellRange i hi hm)
    dsimp only [avgMid]
    rw [quadCellAvg_gaussLegendreUnitRule_zero, abs_of_nonneg hbd.1]
    exact hbd.2
  have havgQ_bound : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, |avgQ uEq i 0| ≤ 2 / 5 := fun i hi ↦ by
    have hcoord : avgQ uEq i 0 =
        ∑ r : Fin M, quad.weights r * uEq (quadNode x₀ dx quad i r) 0 := by
      dsimp only [avgQ]
      rw [quadCellAvg_apply]; simp
    have hpt : ∀ r : Fin M, 0 ≤ uEq (quadNode x₀ dx quad i r) 0 ∧
        uEq (quadNode x₀ dx quad i r) 0 ≤ 2 / 5 := fun r ↦
      huEq_bound _ (hcellRange i hi (quadNode_mem_closedCell x₀ hdx.le hquad i r))
    have hnonneg : 0 ≤ avgQ uEq i 0 := by
      rw [hcoord]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hω r) (hpt r).1
    have hle : avgQ uEq i 0 ≤ 2 / 5 := by
      rw [hcoord]
      calc
        ∑ r : Fin M, quad.weights r * uEq (quadNode x₀ dx quad i r) 0
            ≤ ∑ r : Fin M, quad.weights r * (2 / 5 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hpt r).2 (hω r)
        _ = (∑ r : Fin M, quad.weights r) * (2 / 5 : ℝ) := by rw [Finset.sum_mul]
        _ = 2 / 5 := by rw [hsum, one_mul]
    rwa [abs_of_nonneg hnonneg]
  have hsub : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      SatisfiesSubcharacteristic (fun _ : Fin 1 ↦ uEq x 0) lam := fun x hx ↦ by
    refine satisfiesSubcharacteristic_burgers (by norm_num [lam]) ?_
    simp only [uEq, burgersStationary_zero, α, C]
    have hle : Real.exp (1 * x) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by linarith [hx.2])
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
    linarith
  have hstep : |dt| * |α| < 2 := by norm_num [dt, α]
  have huniqMid : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ DMid i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avgMid uEq i) (avgMid uEq i) w →
        w = avgMid uEq i := fun i hi w hw hsol ↦
    eq_of_isCrankNicolsonSourceSol_on hw (Metric.mem_closedBall_self (by norm_num))
      (burgersSource_lipschitzOn_closedBall_of_le α (havgMid_bound i hi) (cellMid x₀ dx i))
      hstep hsol (isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avgMid uEq i))
  have huniqQ : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ DQ i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avgQ uEq i) (avgQ uEq i) w →
        w = avgQ uEq i := fun i hi w hw hsol ↦
    eq_of_isCrankNicolsonSourceSol_on hw (Metric.mem_closedBall_self (by norm_num))
      (burgersSource_lipschitzOn_closedBall_of_le α (havgQ_bound i hi) (cellMid x₀ dx i))
      hstep hsol (isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avgQ uEq i))
  have hrecMid' : HasUniqueCellAvgRecovery {v ∈ family | B.IsStationarySolution v} avgMid :=
    (hasUniqueCellAvgRecovery_def _ _).mpr fun k _ hu₁ _ hu₂ h ↦
      (hasUniqueCellAvgRecovery_def _ _).mp hrecMid k _ hu₁.1 _ hu₂.1 h
  have hwb : IsClosedCellWellBalanced x₀ dx avgMid P uEq :=
    (isGlobalWellBalanced_wbReconstruct hQ hrecMid' ⟨hmem, hstat⟩).isClosedCellWellBalanced x₀ dx
  have huLocEq : ∀ i : ℤ, uLoc (avgMid uEq) i = uEq :=
    localStationary_eq_of_mem hrecMid' ⟨hmem, hstat⟩
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · exact explicitFVScheme_wellBalanced_Icc hdx.le hwb huLocEq huniqMid
  · exact implicitFVScheme_wellBalanced hdx Nx (by norm_num [lam]) (by norm_num [dt]) DMid
      hstat hmem hrecMid hQ hQ huniqMid
  · exact semiLagrangianScheme_midpoint_wellBalanced hdx Nx lam omega dt DMid hstat hmem hrecMid hQ
      (fun i hi w hw hsol ↦ by
        have hMid : avgMid uEq i = uEq (cellMid x₀ dx i) := by
          dsimp only [avgMid]; exact quadCellAvg_gaussLegendreUnitRule_zero x₀ dx uEq i
        rw [← hMid] at hsol ⊢
        exact huniqMid i hi w hw hsol)
  · exact quadSemiLagrangianScheme_wellBalanced hdx Nx quad lam omega dt DQ
      hstat hmem hrecQ hQ huniqQ

private theorem allSchemesWellBalanced_of_existsUnique {M m : ℕ} (B : BalanceLaw m)
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (omega : ℝ) (omegaOf : ℝ → ℝ) (quad : UnitRule M)
    {Q : ℤ → (ℤ → State m) → ℝ → State m} (hQ : IsZeroExactReconstruction Q)
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (hstat : B.IsStationarySolution uEq) (hmem : uEq ∈ family)
    (hrecQuad : HasUniqueCellAvgRecovery family (quadCellAvg x₀ dx quad))
    (hrecMid : HasUniqueCellAvgRecovery family (quadCellAvg x₀ dx (gaussLegendreUnitRule 0)))
    (hcn : ∀ τ x : ℝ, ∀ uStar uEqCell : State m,
      ∃! w : State m, IsCrankNicolsonSourceSol B.source τ x uStar uEqCell w) :
    AllSchemesWellBalanced B x₀ dx Nx lam omega omegaOf quad Q dt family uEq := by
  rw [allSchemesWellBalanced_iff]
  dsimp only
  set avg : (ℝ → State m) → ℤ → State m := quadCellAvg x₀ dx quad
  set P := wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q
  set uLoc := localStationary {v ∈ family | B.IsStationarySolution v} avg
  set D : ℤ → Set (State m) := fun _ ↦ Set.univ
  have hrec' : HasUniqueCellAvgRecovery {v ∈ family | B.IsStationarySolution v} avg :=
    (hasUniqueCellAvgRecovery_def _ _).mpr fun k _ hu₁ _ hu₂ h ↦
      (hasUniqueCellAvgRecovery_def _ _).mp hrecQuad k _ hu₁.1 _ hu₂.1 h
  have hwb : IsClosedCellWellBalanced x₀ dx avg P uEq :=
    (isGlobalWellBalanced_wbReconstruct hQ hrec' ⟨hmem, hstat⟩).isClosedCellWellBalanced x₀ dx
  have huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq :=
    localStationary_eq_of_mem hrec' ⟨hmem, hstat⟩
  have huniqAll : ∀ τ : ℝ, ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source τ (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i := fun τ i w _ hsol ↦
    (hcn τ (cellMid x₀ dx i) (avg uEq i) (avg uEq i)).unique
      hsol (isCrankNicolsonSourceSol_equilibrium B.source τ (cellMid x₀ dx i) (avg uEq i))
  have huniqMid : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i)
        (uEq (cellMid x₀ dx i)) (uEq (cellMid x₀ dx i)) w → w = uEq (cellMid x₀ dx i) :=
    fun i _ w _ hsol ↦
      (hcn dt (cellMid x₀ dx i) (uEq (cellMid x₀ dx i)) (uEq (cellMid x₀ dx i))).unique
        hsol (isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i)
          (uEq (cellMid x₀ dx i)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact explicitFVScheme_wbReconstruct_wellBalanced B hQ hrec' ⟨hmem, hstat⟩ hdx.le (huniqAll dt)
  · exact strangExplicitFVScheme_wellBalanced hdx.le hwb huLoc (huniqAll dt)
  · exact highOrderExplicitFVScheme_wellBalanced hdx.le hwb huLoc suzukiGamma
      fun k i ↦ huniqAll (suzukiGamma k * dt / 2) i
  · exact implicitFVScheme_wellBalanced hdx Nx hlam hdt D hstat hmem hrecQuad hQ hQ
      fun i _ ↦ huniqAll dt i
  · exact implicitStrangScheme_wellBalanced hdx Nx hlam hdt omegaOf D hstat hmem hrecQuad hQ hQ
      (huniqAll dt)
  · exact semiLagrangianScheme_midpoint_wellBalanced hdx Nx lam omega dt D hstat hmem hrecMid hQ
      huniqMid
  · exact quadSemiLagrangianScheme_wellBalanced hdx Nx quad lam omega dt D hstat hmem hrecQuad hQ
      fun i _ ↦ huniqAll dt i

/-- Unconditional end-to-end exact well-balancedness of all seven kinetic relaxation schemes on
shallow water lake-at-rest equilibria `sweLakeAtRest H E₀`. -/
theorem sweLakeAtRest_allSchemes_wellBalanced {M : ℕ} (g : ℝ) (hg : 0 < g) {H : ℝ → ℝ}
    (hH : Differentiable ℝ H) {E₀ : ℝ} (hpos : ∀ x : ℝ, 0 < H x + E₀)
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (omega : ℝ) (omegaOf : ℝ → ℝ) (quad : UnitRule M) (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → State 2) → ℝ → State 2} (hQ : IsZeroExactReconstruction Q) :
    AllSchemesWellBalanced (sweBalanceLaw g hg H) x₀ dx Nx lam omega omegaOf quad Q dt
      (sweLakeAtRestFamily H) (sweLakeAtRest H E₀) :=
  allSchemesWellBalanced_of_existsUnique (sweBalanceLaw g hg H) hdx Nx hlam hdt omega omegaOf
    quad hQ
    (isStationarySolution_sweLakeAtRest hg hH hpos) ((sweLakeAtRestFamily_def H).symm ▸ ⟨E₀, rfl⟩)
    (hasUniqueCellAvgRecovery_sweLakeAtRestFamily x₀ dx H hsum)
    (hasUniqueCellAvgRecovery_sweLakeAtRestFamily x₀ dx H
      (by rw [Fin.sum_univ_one, gaussLegendreUnitRule_zero_weights_zero]))
    (existsUnique_isCrankNicolsonSourceSol_swe g hg H)

/-- Unconditional end-to-end exact well-balancedness of all seven kinetic relaxation schemes on any
subcritical moving-water shallow water Bernoulli family `F`. -/
theorem sweBernoulliSubcritical_allSchemes_wellBalanced {M : ℕ} (g q₀ : ℝ) (hg : 0 < g)
    {H : ℝ → ℝ} (hH : Differentiable ℝ H) {F : Set (ℝ → State 2)}
    (hsub : ∀ u ∈ F, ∀ x : ℝ, u x 1 = q₀ ∧ 0 < u x 0 ∧ q₀ ^ 2 ≤ g * (u x 0) ^ 3)
    (hbern : ∀ u ∈ F, ∃ E₀ : ℝ, ∀ x : ℝ, sweBernoulliHead g q₀ (u x 0) - H x = E₀)
    {hEq : ℝ → ℝ} (hhDiff : Differentiable ℝ hEq) (hhMem : sweSteadyState hEq q₀ ∈ F)
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (omega : ℝ) (omegaOf : ℝ → ℝ) (quad : UnitRule M)
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → State 2) → ℝ → State 2} (hQ : IsZeroExactReconstruction Q) :
    AllSchemesWellBalanced (sweBalanceLaw g hg H) x₀ dx Nx lam omega omegaOf quad Q dt F
      (sweSteadyState hEq q₀) := by
  obtain ⟨E₀, hE₀⟩ := hbern _ hhMem
  have hstat : (sweBalanceLaw g hg H).IsStationarySolution (sweSteadyState hEq q₀) :=
    isStationarySolution_swe_of_bernoulli hg hH hhDiff
      (fun x ↦ by simpa only [sweSteadyState_zero] using (hsub _ hhMem x).2.1) (E₀ := E₀)
      fun x ↦ by simpa only [sweBernoulliHead_def, sweSteadyState_zero] using hE₀ x
  exact allSchemesWellBalanced_of_existsUnique (sweBalanceLaw g hg H) hdx Nx hlam hdt omega omegaOf
    quad hQ hstat hhMem (hasUniqueCellAvgRecovery_sweSubcritical x₀ dx hg hsub hbern hω hsum)
    (hasUniqueCellAvgRecovery_sweSubcritical x₀ dx hg hsub hbern
      (fun r ↦ by rw [Fin.eq_zero r, gaussLegendreUnitRule_zero_weights_zero]; norm_num)
      (by rw [Fin.sum_univ_one, gaussLegendreUnitRule_zero_weights_zero]))
    (existsUnique_isCrankNicolsonSourceSol_swe g hg H)

/-- Unconditional end-to-end exact well-balancedness of all seven kinetic relaxation schemes on any
supercritical moving-water shallow water Bernoulli family `F`. -/
theorem sweBernoulliSupercritical_allSchemes_wellBalanced {M : ℕ} (g q₀ : ℝ) (hg : 0 < g)
    {H : ℝ → ℝ} (hH : Differentiable ℝ H) {F : Set (ℝ → State 2)}
    (hsup : ∀ u ∈ F, ∀ x : ℝ, u x 1 = q₀ ∧ 0 < u x 0 ∧ g * (u x 0) ^ 3 ≤ q₀ ^ 2)
    (hbern : ∀ u ∈ F, ∃ E₀ : ℝ, ∀ x : ℝ, sweBernoulliHead g q₀ (u x 0) - H x = E₀)
    {hEq : ℝ → ℝ} (hhDiff : Differentiable ℝ hEq) (hhMem : sweSteadyState hEq q₀ ∈ F)
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (omega : ℝ) (omegaOf : ℝ → ℝ) (quad : UnitRule M)
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → State 2) → ℝ → State 2} (hQ : IsZeroExactReconstruction Q) :
    AllSchemesWellBalanced (sweBalanceLaw g hg H) x₀ dx Nx lam omega omegaOf quad Q dt F
      (sweSteadyState hEq q₀) := by
  obtain ⟨E₀, hE₀⟩ := hbern _ hhMem
  have hstat : (sweBalanceLaw g hg H).IsStationarySolution (sweSteadyState hEq q₀) :=
    isStationarySolution_swe_of_bernoulli hg hH hhDiff
      (fun x ↦ by simpa only [sweSteadyState_zero] using (hsup _ hhMem x).2.1) (E₀ := E₀)
      fun x ↦ by simpa only [sweBernoulliHead_def, sweSteadyState_zero] using hE₀ x
  exact allSchemesWellBalanced_of_existsUnique (sweBalanceLaw g hg H) hdx Nx hlam hdt omega omegaOf
    quad hQ hstat hhMem (hasUniqueCellAvgRecovery_sweSupercritical x₀ dx hg hsup hbern hω hsum)
    (hasUniqueCellAvgRecovery_sweSupercritical x₀ dx hg hsup hbern
      (fun r ↦ by rw [Fin.eq_zero r, gaussLegendreUnitRule_zero_weights_zero]; norm_num)
      (by rw [Fin.sum_univ_one, gaussLegendreUnitRule_zero_weights_zero]))
    (existsUnique_isCrankNicolsonSourceSol_swe g hg H)

/-- Unconditional end-to-end exact well-balancedness of all seven kinetic relaxation schemes on
compressible Euler hydrostatic equilibria `eulerHydrostatic γ H C₁ C₂`. -/
theorem eulerHydrostatic_allSchemes_wellBalanced {M : ℕ} {γ : ℝ} (hγ : 1 < γ) {H : ℝ → ℝ}
    (hH : Differentiable ℝ H) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hp : ∀ x : ℝ, 0 < C₁ * Real.exp (-H x) + C₂)
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (omega : ℝ) (omegaOf : ℝ → ℝ) (quad : UnitRule M)
    (hω : ∀ r : Fin M, 0 ≤ quad.weights r) (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → State 3) → ℝ → State 3} (hQ : IsZeroExactReconstruction Q) :
    AllSchemesWellBalanced (eulerBalanceLaw γ hγ H) x₀ dx Nx lam omega omegaOf quad Q dt
      (eulerHydrostaticFamily γ H) (eulerHydrostatic γ H C₁ C₂) :=
  allSchemesWellBalanced_of_existsUnique (eulerBalanceLaw γ hγ H) hdx Nx hlam hdt omega omegaOf quad
    hQ (isStationarySolution_eulerHydrostatic hγ hH hC₁ hp)
    ((eulerHydrostaticFamily_def γ H).symm ▸ ⟨C₁, C₂, rfl⟩)
    (hasUniqueCellAvgRecovery_eulerHydrostaticFamily x₀ dx hγ H hω hsum)
    (hasUniqueCellAvgRecovery_eulerHydrostaticFamily x₀ dx hγ H
      (fun r ↦ by rw [Fin.eq_zero r, gaussLegendreUnitRule_zero_weights_zero]; norm_num)
      (by rw [Fin.sum_univ_one, gaussLegendreUnitRule_zero_weights_zero]))
    (existsUnique_isCrankNicolsonSourceSol_euler γ hγ H)

/-- Concrete Test 15 and Test 16 Euler hydrostatic instantiations (`γ = 7 / 5`, `H(x) = x`,
`(C₁, C₂) ∈ {(1, 1), (1, 0), (1 / 8, 0)}`), proving stationary admissibility and subcharacteristic
satisfaction on `ℝ`. -/
theorem euler_test15_test16_admissible :
    let γ : ℝ := 7 / 5
    let H : ℝ → ℝ := fun x ↦ x
    (eulerBalanceLaw γ (by norm_num) H).IsStationarySolution (eulerHydrostatic γ H 1 1) ∧
    (eulerBalanceLaw γ (by norm_num) H).IsStationarySolution (eulerHydrostatic γ H 1 0) ∧
    (eulerBalanceLaw γ (by norm_num) H).IsStationarySolution (eulerHydrostatic γ H (1 / 8) 0) ∧
    (∀ x : ℝ, SatisfiesSubcharacteristic
      ![eulerHydrostatic γ H 1 0 x 1 / eulerHydrostatic γ H 1 0 x 0 -
          Real.sqrt (γ * eulerPressure γ (eulerHydrostatic γ H 1 0 x) /
            eulerHydrostatic γ H 1 0 x 0),
        eulerHydrostatic γ H 1 0 x 1 / eulerHydrostatic γ H 1 0 x 0,
        eulerHydrostatic γ H 1 0 x 1 / eulerHydrostatic γ H 1 0 x 0 +
          Real.sqrt (γ * eulerPressure γ (eulerHydrostatic γ H 1 0 x) /
            eulerHydrostatic γ H 1 0 x 0)]
      (Real.sqrt γ)) := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have h11 := isStationarySolution_eulerHydrostatic hγ differentiable_id (C₁ := 1) (C₂ := 1)
    one_pos fun x ↦ by dsimp; positivity
  have h10 := isStationarySolution_eulerHydrostatic hγ differentiable_id (C₁ := 1) (C₂ := 0)
    one_pos fun x ↦ by dsimp; positivity
  have h80 := isStationarySolution_eulerHydrostatic hγ differentiable_id (C₁ := 1 / 8) (C₂ := 0)
    (by norm_num) fun x ↦ by dsimp; positivity
  refine ⟨h11, h10, h80, fun x ↦ ?_⟩
  refine satisfiesSubcharacteristic_euler hγ (h10.mem_domain x) ?_
  rw [eulerPressure_eulerHydrostatic hγ.ne', eulerHydrostatic_zero, eulerHydrostatic_one]
  simp

/-- End-to-end exact well-balancedness of all seven kinetic relaxation schemes on the concrete
Test 15 (`(C₁, C₂) = (1, 1)` on `[-1, 1]`, `N_x = 50`) and Test 16
(`(C₁, C₂) ∈ {(1, 0), (1 / 8, 0)}` on `[0, 1]`, `N_x = 500`) Euler hydrostatic profiles. -/
theorem euler_test15_test16_wellBalanced {M : ℕ} {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ)
    {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (omega : ℝ) (omegaOf : ℝ → ℝ)
    (quad : UnitRule M) (hω : ∀ r : Fin M, 0 ≤ quad.weights r)
    (hsum : ∑ r : Fin M, quad.weights r = 1)
    {Q : ℤ → (ℤ → State 3) → ℝ → State 3} (hQ : IsZeroExactReconstruction Q) (C₁ C₂ : ℝ)
    (hmem : (C₁, C₂) = (1, 1) ∨ (C₁, C₂) = (1, 0) ∨ (C₁, C₂) = (1 / 8, 0)) :
    let γ : ℝ := 7 / 5
    let H : ℝ → ℝ := fun x ↦ x
    AllSchemesWellBalanced (eulerBalanceLaw γ (by norm_num) H) x₀ dx Nx lam omega omegaOf quad Q
      dt (eulerHydrostaticFamily γ H) (eulerHydrostatic γ H C₁ C₂) := by
  rcases hmem with h | h | h <;> obtain ⟨rfl, rfl⟩ := h
  · exact eulerHydrostatic_allSchemes_wellBalanced (by norm_num) differentiable_id one_pos
      (fun x ↦ by dsimp; positivity) hdx Nx hlam hdt omega omegaOf quad hω hsum hQ
  · exact eulerHydrostatic_allSchemes_wellBalanced (by norm_num) differentiable_id one_pos
      (fun x ↦ by dsimp; positivity) hdx Nx hlam hdt omega omegaOf quad hω hsum hQ
  · exact eulerHydrostatic_allSchemes_wellBalanced (by norm_num) differentiable_id (by norm_num)
      (fun x ↦ by dsimp; positivity) hdx Nx hlam hdt omega omegaOf quad hω hsum hQ

/-! ### Sensitivity Counterexample: Quadrature Nodes vs. Weights in Algorithm 1 -/

/-- Cell-averaging formula contracting quadrature nodes `α_r = quad.nodes r` instead of quadrature
weights `ω_r` (used to demonstrate why Algorithm 1 in `arXiv:2605.25887v2` requires `ω_m`). -/
noncomputable def paperBuggyQuadCellAvg {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) (quad : UnitRule M) (u : ℝ → E) (i : ℤ) : E :=
  ∑ r : Fin M, quad.nodes r • u (quadNode x₀ dx quad i r)

lemma paperBuggyQuadCellAvg_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) (quad : UnitRule M) (u : ℝ → E) (i : ℤ) :
    paperBuggyQuadCellAvg x₀ dx quad u i =
      ∑ r : Fin M, quad.nodes r • u (quadNode x₀ dx quad i r) := by rfl

/-- Sensitivity counterexample on `burgersBalanceLaw 1` with 1-point Gauss-Legendre midpoint
quadrature (`α_0 = 1 / 2`, `ω_0 = 1`) and `uEq(x) = exp(x)`:
1. Replacing `ω_0` by `α_0` in the local stationary equation of Algorithm 1 selects `x ↦ 2 exp(x)`
   instead of `uEq`, breaking `IsWellBalancedReconstruction` on cell `0` at `x = 0` for every
   zero-exact `Q`.
2. Even with `u_i^e = uEq`, the fluctuation formula leaves `(1 / 2) • uEq(x_j) ≠ 0`. -/
theorem alg1_nodeWeight_erratum_counterexample
    (Q : ℤ → (ℤ → State 1) → ℝ → State 1) (hQ : IsZeroExactReconstruction Q) :
    let quad := gaussLegendreUnitRule 0
    let avg := quadCellAvg (0 : ℝ) 1 quad
    let avgBuggy := paperBuggyQuadCellAvg (0 : ℝ) 1 quad
    let uEq := burgersStationary 1 1
    let family := burgersStationaryFamily 1
    (localStationary family avgBuggy (avg uEq) 0 = burgersStationary 1 2) ∧
    (0 ∈ openCell (0 : ℝ) 1 0 ∧
      wbReconstruct family avgBuggy Q 0 (avg uEq) 0 ≠ uEq 0) ∧
    (¬ IsWellBalancedReconstruction (0 : ℝ) 1 avg (wbReconstruct family avgBuggy Q) uEq) ∧
    (∀ j : ℤ, avg uEq j - avgBuggy uEq j = (1 / 2 : ℝ) • uEq (cellMid 0 1 j) ∧
      avg uEq j - avgBuggy uEq j ≠ 0) := by
  dsimp only
  let quad := gaussLegendreUnitRule 0
  let avg : (ℝ → State 1) → ℤ → State 1 := quadCellAvg (0 : ℝ) 1 quad
  let avgBuggy : (ℝ → State 1) → ℤ → State 1 := paperBuggyQuadCellAvg (0 : ℝ) 1 quad
  let uEq := burgersStationary 1 1
  let uWrong := burgersStationary 1 2
  let family := burgersStationaryFamily 1
  have hbug_eval : ∀ (v : ℝ → State 1) (j : ℤ),
      avgBuggy v j = (1 / 2 : ℝ) • v (cellMid 0 1 j) := fun v j ↦ by
    dsimp only [avgBuggy, quad]
    rw [paperBuggyQuadCellAvg_def, Fin.sum_univ_one, quadNode_gaussLegendreUnitRule_zero,
      gaussLegendreUnitRule_nodes, gaussLegendreUnitNodes_zero_zero]
  have hrecBug : HasUniqueCellAvgRecovery family avgBuggy := by
    rw [hasUniqueCellAvgRecovery_def]
    rintro i u₁ hu₁ u₂ hu₂ havg
    dsimp only [family] at hu₁ hu₂
    rw [burgersStationaryFamily_def] at hu₁ hu₂
    rcases hu₁ with ⟨C₁, rfl⟩; rcases hu₂ with ⟨C₂, rfl⟩
    have h0 := congrArg (fun v : State 1 ↦ v 0) havg
    rw [hbug_eval, hbug_eval] at h0
    simp only [PiLp.smul_apply, smul_eq_mul, burgersStationary_zero] at h0
    have hC : C₁ = C₂ := by
      have hexp : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (1 * cellMid 0 1 i) := by positivity
      exact mul_right_cancel₀ hexp.ne' (by linarith)
    subst hC; rfl
  have hmatch : avgBuggy uWrong = avg uEq := by
    ext j k; rw [Fin.eq_zero k]
    rw [hbug_eval]
    dsimp only [avg, quad]
    rw [quadCellAvg_gaussLegendreUnitRule_zero]
    simp only [PiLp.smul_apply, smul_eq_mul, uWrong, uEq, burgersStationary_zero]
    ring
  have hsel : localStationary family avgBuggy (avg uEq) 0 = uWrong := by
    rw [← hmatch]
    have hmemW : uWrong ∈ family := by
      dsimp only [family, uWrong]
      rw [burgersStationaryFamily_def]
      exact ⟨2, rfl⟩
    exact localStationary_eq_of_mem hrecBug hmemW 0
  have hx0 : (0 : ℝ) ∈ openCell (0 : ℝ) 1 0 := by
    rw [openCell_def, Set.mem_Ioo, cellLeft_eq, cellRight_eq]; norm_num
  have hfluc0 : wbFluctuation family avgBuggy (avg uEq) 0 = 0 := by
    ext j
    rw [wbFluctuation_def, hsel, hmatch, sub_self, Pi.zero_apply]
  have hP0 : wbReconstruct family avgBuggy Q 0 (avg uEq) 0 = uWrong 0 := by
    rw [wbReconstruct_def, hsel, hfluc0, (isZeroExactReconstruction_iff.mp hQ) 0 0, add_zero]
  have hne : uWrong 0 ≠ uEq 0 := fun heq ↦ by
    have h0 := congrArg (fun v : State 1 ↦ v 0) heq
    simp only [uWrong, uEq, burgersStationary_zero, mul_zero, Real.exp_zero] at h0
    norm_num at h0
  refine ⟨hsel, ⟨hx0, fun heq ↦ hne (hP0 ▸ heq)⟩, ?_, fun j ↦ ?_⟩
  · intro hwb
    exact hne (hP0.symm.trans (isWellBalancedReconstruction_iff.mp hwb 0 0 hx0))
  · have hdiff : avg uEq j - avgBuggy uEq j = (1 / 2 : ℝ) • uEq (cellMid 0 1 j) := by
      rw [hbug_eval]
      dsimp only [avg, quad]
      rw [quadCellAvg_gaussLegendreUnitRule_zero]
      module
    refine ⟨hdiff, fun hz ↦ ?_⟩
    have h0 := congrArg (fun v : State 1 ↦ v 0) (hdiff.symm.trans hz)
    simp only [PiLp.smul_apply, smul_eq_mul, uEq, burgersStationary_zero, PiLp.zero_apply] at h0
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (1 * Real.exp (1 * cellMid 0 1 j)) := by positivity
    exact hpos.ne' h0

end Papers.arxiv_2605_25887
