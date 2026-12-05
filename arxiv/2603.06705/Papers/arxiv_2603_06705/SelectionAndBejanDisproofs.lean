module

/-
Source paper attribution (adapted work):
- Title: Constructal Evolution as a Nonsmooth Dynamical System:
  Stability and Selection of Flow Architectures
- Author: Pascal Stiefenhofer (Newcastle University, United Kingdom)
- Copyright: Copyright (c) 2026 Pascal Stiefenhofer
- Source: https://arxiv.org/abs/2603.06705 (arXiv:2603.06705v1)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
- Modifications: Adapted into a Lean 4 formalization and disproof suite;
  no endorsement by the original author is implied.
-/

public import Papers.arxiv_2603_06705.DissipationAndContractionDisproofs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disproof of Theorem 2.18 and Analysis of Section 3 Bejan Constructal Hierarchy

This module completes the formalization and disproof suite for `arXiv:2603.06705v1`
(`paper_00-5.tex`):

1. **Refutation of Theorem 2.18 (`thm:constructal_selection`, `paper_00-5.tex:1390-1477`)**:
   On $K = [-1, 1] \subset \mathbb{R}^1$, the piecewise-$C^1$ regime vector field
   `bistableRegimeField` ($f_-(x) = -x_0 - 1$ for $x_0 < 0$, $f_+(x) = -x_0 + 1$ for $x_0 \ge 0$)
   with closed Lebesgue-null switching set `bistableSwitchingSet` ($\{x_0 = 0\}$) has Filippov
   regularization `bistableFilippovField` (`filippovRegularization_bistableRegimeField`) and
   Clarke generalized Jacobian `{-I_1}` everywhere (`clarkeLimitJacobian_bistableRegimeField`).
   Together with the smooth resistance $\mathcal{R}(x) = \frac{1}{4}(1 - x_0^2)^2$, it
   satisfies `IsFiniteArchitecture`, `Convex`, `IsFilippovRegularOn`, `IsViableOn`, strong
   forward invariance (`IsForwardInvariant`), global forward completeness (`IsForwardCompleteOn`),
   `HasConstructalDissipation`, `IsMetricRegular`, and uniform Clarke-limit and metric
   contraction $\mu(A) = -1 \le -1$ ($\nu = 1 > 0$) across $K$, yet possesses three distinct
   equilibria $-e_0, 0, +e_0 \in K$, refuting both uniqueness and global exponential convergence
   (`not_constructal_architecture_selection`).
2. **Section 3 Bejan Constructal Hierarchy (`paper_00-5.tex:1992-2348`)**:
   * Sound elemental aspect-ratio optimization (`isMinOn_bejanNormalizedCost`, Eq. (36)).
   * Formal disproof of the Section 3.1 prefactor identification (`eq:alpha_beta_choice`,
     `not_bejan_prefactor_aspect_ratio_identification`).
   * Formal disproof of the Section 3.2 coupled branching-number optimality claim (`eq:R_total`,
     `not_bejan_total_resistance_minimized_at_opt`).
   * Formal disproof of the Section 3.4 sign-descent regime contraction claim (`eq:sign_descent`,
     `signDescent_regime_jacobian_matrixMeasure_zero`).

## Main declarations

* `Papers.arxiv_2603_06705.bistableFilippovField`
* `Papers.arxiv_2603_06705.bistableRegimeField`
* `Papers.arxiv_2603_06705.bistableSwitchingSet`
* `Papers.arxiv_2603_06705.filippovRegularization_bistableRegimeField`
* `Papers.arxiv_2603_06705.clarkeLimitJacobian_bistableRegimeField`
* `Papers.arxiv_2603_06705.quarticResistance`
* `Papers.arxiv_2603_06705.joint_assumptions_bistableFilippov`
* `Papers.arxiv_2603_06705.not_constructal_architecture_selection`
* `Papers.arxiv_2603_06705.isMinOn_bejanNormalizedCost`
* `Papers.arxiv_2603_06705.not_bejan_prefactor_aspect_ratio_identification`
* `Papers.arxiv_2603_06705.not_bejan_total_resistance_minimized_at_opt`
* `Papers.arxiv_2603_06705.signDescent_regime_jacobian_matrixMeasure_zero`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_06705

open scoped InnerProductSpace Matrix Pointwise Topology NNReal
open Filter MeasureTheory Metric Set

/-! ### 1. Disproof of Theorem 2.18 (`thm:constructal_selection`, `paper_00-5.tex:1390`) -/

/-- Autonomous Filippov regularization on $K = [-1, 1] \subset \mathbb{R}^1$ of the piecewise
linear vector field $f(x) = -x_0 - 1$ ($x_0 < 0$), $f(x) = -x_0 + 1$ ($x_0 > 0$), with convexified
switching set $F(0) = [-1, 1]$ at $x_0 = 0$. -/
def bistableFilippovField (x : ArchSpace 1) : Set (ArchSpace 1) :=
  if x 0 < 0 then {WithLp.toLp 2 ![-x 0 - 1]}
  else if 0 < x 0 then {WithLp.toLp 2 ![-x 0 + 1]}
  else {v : ArchSpace 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Smooth nonnegative resistance functional $\mathcal{R}(x) = \frac{1}{4}(1 - x_0^2)^2$ on
$K = [-1, 1]$. -/
def quarticResistance (x : ArchSpace 1) : ℝ :=
  (1 / 4 : ℝ) * (1 - (x 0) ^ 2) ^ 2

/-- Smooth nonnegative Constructal dissipation residual $\Psi(x) = x_0^2 (1 - x_0^2)^2$. -/
def quarticDissipationPsi (x : ArchSpace 1) : ℝ :=
  (x 0) ^ 2 * (1 - (x 0) ^ 2) ^ 2

/-- Underlying piecewise-$C^1$ regime vector field $f(x) = -x_0 - 1$ ($x_0 < 0$) and
$f(x) = -x_0 + 1$ ($x_0 \ge 0$) whose Filippov regularization across $\{x_0 = 0\}$ is
`bistableFilippovField` (`paper_00-5.tex:1008-1028`). -/
def bistableRegimeField (x : ArchSpace 1) : ArchSpace 1 :=
  if x 0 < 0 then WithLp.toLp 2 ![-x 0 - 1]
  else WithLp.toLp 2 ![-x 0 + 1]

/-- Switching surface $\Sigma = \{x \in \mathbb{R}^1 : x_0 = 0\}$ separating the two smooth
regimes of `bistableRegimeField`. -/
def bistableSwitchingSet : Set (ArchSpace 1) :=
  {x : ArchSpace 1 | x 0 = 0}

private lemma bistableSwitchingSet_eq_singleton :
    bistableSwitchingSet = {(0 : ArchSpace 1)} := by
  ext x
  simp [bistableSwitchingSet, PiLp.ext_iff, Fin.forall_fin_one]

/-- The switching surface `bistableSwitchingSet` is closed. -/
theorem isClosed_bistableSwitchingSet : IsClosed bistableSwitchingSet := by
  rw [bistableSwitchingSet_eq_singleton]
  exact isClosed_singleton

/-- The switching surface `bistableSwitchingSet` has Lebesgue measure zero. -/
theorem volume_bistableSwitchingSet : volume bistableSwitchingSet = 0 := by
  rw [bistableSwitchingSet_eq_singleton]
  exact measure_singleton 0

private lemma bistableRegimeField_eq_neg_sub {y : ArchSpace 1} (hy : y 0 < 0) :
    bistableRegimeField y = -y - unitBasisVec1 := by
  ext i
  fin_cases i
  simp [bistableRegimeField, hy, unitBasisVec1_def]

private lemma bistableRegimeField_eq_neg_add {y : ArchSpace 1} (hy : 0 ≤ y 0) :
    bistableRegimeField y = -y + unitBasisVec1 := by
  have hnlt : ¬ y 0 < 0 := not_lt.mpr hy
  ext i
  fin_cases i
  simp [bistableRegimeField, hnlt, unitBasisVec1_def]

private lemma isOpen_coord0_lt : IsOpen {y : ArchSpace 1 | y 0 < 0} :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const

private lemma isOpen_coord0_gt : IsOpen {y : ArchSpace 1 | 0 < y 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

/-- `bistableRegimeField` is $C^1$ on the complement of `bistableSwitchingSet`. -/
theorem contDiffOn_bistableRegimeField :
    ContDiffOn ℝ 1 bistableRegimeField bistableSwitchingSetᶜ := by
  intro x hx
  have hne : x 0 ≠ 0 := hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : bistableRegimeField =ᶠ[𝓝 x] fun y ↦ -y - unitBasisVec1 :=
      Filter.Eventually.mono (isOpen_coord0_lt.mem_nhds hlt) fun _ hy ↦
        bistableRegimeField_eq_neg_sub hy
    exact ((contDiffAt_id.neg.sub contDiffAt_const).congr_of_eventuallyEq heq).contDiffWithinAt
  · have heq : bistableRegimeField =ᶠ[𝓝 x] fun y ↦ -y + unitBasisVec1 :=
      Filter.Eventually.mono (isOpen_coord0_gt.mem_nhds hgt) fun _ hy ↦
        bistableRegimeField_eq_neg_add hy.le
    exact ((contDiffAt_id.neg.add contDiffAt_const).congr_of_eventuallyEq heq).contDiffWithinAt

/-- Away from `bistableSwitchingSet`, the Fréchet derivative of `bistableRegimeField` is
`-I_1`. -/
theorem fderiv_bistableRegimeField_of_notMem {x : ArchSpace 1}
    (hx : x ∉ bistableSwitchingSet) :
    fderiv ℝ bistableRegimeField x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hclm : -(ContinuousLinearMap.id ℝ (ArchSpace 1)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext v i
    fin_cases i
    simp
  have hne : x 0 ≠ 0 := hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : bistableRegimeField =ᶠ[𝓝 x] fun y ↦ -y - unitBasisVec1 :=
      Filter.Eventually.mono (isOpen_coord0_lt.mem_nhds hlt) fun _ hy ↦
        bistableRegimeField_eq_neg_sub hy
    have hfd : HasFDerivAt (fun y : ArchSpace 1 ↦ -y - unitBasisVec1)
        (-(ContinuousLinearMap.id ℝ (ArchSpace 1))) x := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) x).neg.sub (hasFDerivAt_const unitBasisVec1 x)
      rw [sub_zero] at h
      exact h
    rw [heq.fderiv_eq, hfd.fderiv, hclm]
  · have heq : bistableRegimeField =ᶠ[𝓝 x] fun y ↦ -y + unitBasisVec1 :=
      Filter.Eventually.mono (isOpen_coord0_gt.mem_nhds hgt) fun _ hy ↦
        bistableRegimeField_eq_neg_add hy.le
    have hfd : HasFDerivAt (fun y : ArchSpace 1 ↦ -y + unitBasisVec1)
        (-(ContinuousLinearMap.id ℝ (ArchSpace 1))) x := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) x).neg.add (hasFDerivAt_const unitBasisVec1 x)
      rw [add_zero] at h
      exact h
    rw [heq.fderiv_eq, hfd.fderiv, hclm]

/-- The Filippov regularization of `bistableRegimeField` across `bistableSwitchingSet` coincides
pointwise with `bistableFilippovField`. -/
theorem filippovRegularization_bistableRegimeField (x : ArchSpace 1) :
    filippovRegularization bistableRegimeField bistableSwitchingSet x =
      bistableFilippovField x := by
  rw [filippovRegularization_def]
  by_cases hlt : x 0 < 0
  · have hS : {w : ArchSpace 1 | ∃ u : ℕ → ArchSpace 1,
        Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ bistableSwitchingSet) ∧
        Tendsto (fun k ↦ bistableRegimeField (u k)) atTop (𝓝 w)} =
        {WithLp.toLp 2 ![-x 0 - 1]} := by
      ext w
      constructor
      · rintro ⟨u, hu_tend, _, hfu⟩
        have hev : (fun k ↦ -u k - unitBasisVec1) =ᶠ[atTop]
            fun k ↦ bistableRegimeField (u k) :=
          (hu_tend.eventually (isOpen_coord0_lt.mem_nhds hlt)).mono fun _ hy ↦
            (bistableRegimeField_eq_neg_sub hy).symm
        have hlim : Tendsto (fun k ↦ bistableRegimeField (u k)) atTop
            (𝓝 (-x - unitBasisVec1)) :=
          (hu_tend.neg.sub tendsto_const_nhds).congr' hev
        have hw : w = -x - unitBasisVec1 := tendsto_nhds_unique hfu hlim
        rw [Set.mem_singleton_iff, hw, ← bistableRegimeField_eq_neg_sub hlt]
        simp [bistableRegimeField, hlt]
      · intro hw
        rw [Set.mem_singleton_iff] at hw
        refine ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ ne_of_lt hlt, ?_⟩
        have hfx : bistableRegimeField x = w := by simp [bistableRegimeField, hlt, hw]
        simp [hfx]
    rw [hS, convexHull_singleton]
    simp [bistableFilippovField, hlt]
  · by_cases hgt : 0 < x 0
    · have hS : {w : ArchSpace 1 | ∃ u : ℕ → ArchSpace 1,
          Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ bistableSwitchingSet) ∧
          Tendsto (fun k ↦ bistableRegimeField (u k)) atTop (𝓝 w)} =
          {WithLp.toLp 2 ![-x 0 + 1]} := by
        ext w
        constructor
        · rintro ⟨u, hu_tend, _, hfu⟩
          have hev : (fun k ↦ -u k + unitBasisVec1) =ᶠ[atTop]
              fun k ↦ bistableRegimeField (u k) :=
            (hu_tend.eventually (isOpen_coord0_gt.mem_nhds hgt)).mono fun _ hy ↦
              (bistableRegimeField_eq_neg_add hy.le).symm
          have hlim : Tendsto (fun k ↦ bistableRegimeField (u k)) atTop
              (𝓝 (-x + unitBasisVec1)) :=
            (hu_tend.neg.add tendsto_const_nhds).congr' hev
          have hw : w = -x + unitBasisVec1 := tendsto_nhds_unique hfu hlim
          rw [Set.mem_singleton_iff, hw, ← bistableRegimeField_eq_neg_add hgt.le]
          simp [bistableRegimeField, hlt]
        · intro hw
          rw [Set.mem_singleton_iff] at hw
          refine ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ ne_of_gt hgt, ?_⟩
          have hfx : bistableRegimeField x = w := by simp [bistableRegimeField, hlt, hw]
          simp [hfx]
      rw [hS, convexHull_singleton]
      simp [bistableFilippovField, hlt, hgt]
    · have hx0 : x = 0 := by
        ext i
        fin_cases i
        simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]
        linarith
      subst hx0
      have hF0 : bistableFilippovField 0 = symmUnitInterval := by
        ext v
        simp [bistableFilippovField, symmUnitInterval_def]
      rw [hF0]
      set L : Set (ArchSpace 1) := {w : ArchSpace 1 | ∃ u : ℕ → ArchSpace 1,
        Tendsto u atTop (𝓝 (0 : ArchSpace 1)) ∧ (∀ k, u k ∉ bistableSwitchingSet) ∧
        Tendsto (fun k ↦ bistableRegimeField (u k)) atTop (𝓝 w)}
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ symmUnitInterval_nonempty_isClosed_convex.2.2
        rintro w ⟨u, hu_tend, _, hfu⟩
        let p0 : ArchSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
        have hu0 : Tendsto (fun k ↦ (u k) 0) atTop (𝓝 (0 : ℝ)) := by
          have hp0 : p0 0 = 0 := map_zero p0
          exact hp0 ▸ (p0.continuous.tendsto 0).comp hu_tend
        have hfw0 : Tendsto (fun k ↦ (bistableRegimeField (u k)) 0) atTop (𝓝 (w 0)) :=
          (p0.continuous.tendsto w).comp hfu
        have hlo : ∀ k, -(u k) 0 - 1 ≤ (bistableRegimeField (u k)) 0 := fun k ↦ by
          dsimp [bistableRegimeField]
          split_ifs <;> simp
          linarith
        have hhi : ∀ k, (bistableRegimeField (u k)) 0 ≤ -(u k) 0 + 1 := fun k ↦ by
          dsimp [bistableRegimeField]
          split_ifs <;> simp
          linarith
        have hw_lo : -1 ≤ w 0 := by
          have h1 : Tendsto (fun k ↦ -(u k) 0 - 1) atTop (𝓝 (-1 : ℝ)) := by
            simpa using hu0.neg.sub (tendsto_const_nhds (x := (1 : ℝ)))
          exact le_of_tendsto_of_tendsto h1 hfw0 (Filter.Eventually.of_forall hlo)
        have hw_hi : w 0 ≤ 1 := by
          have h1 : Tendsto (fun k ↦ -(u k) 0 + 1) atTop (𝓝 (1 : ℝ)) := by
            simpa using hu0.neg.add (tendsto_const_nhds (x := (1 : ℝ)))
          exact le_of_tendsto_of_tendsto hfw0 h1 (Filter.Eventually.of_forall hhi)
        exact ⟨hw_lo, hw_hi⟩
      · have h_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hneg_mem : -unitBasisVec1 ∈ L := by
          let u : ℕ → ArchSpace 1 := fun k ↦ (-(1 / ((k : ℝ) + 1))) • unitBasisVec1
          have hu_tend : Tendsto u atTop (𝓝 (0 : ArchSpace 1)) := by
            simpa [u] using h_inv.neg.smul (tendsto_const_nhds (x := unitBasisVec1))
          have hu_lt : ∀ k, (u k) 0 < 0 := fun k ↦ by
            simp only [u, PiLp.smul_apply, smul_eq_mul, unitBasisVec1_def, mul_one]
            have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            linarith [div_pos zero_lt_one hpos]
          refine ⟨u, hu_tend, fun k ↦ ne_of_lt (hu_lt k), ?_⟩
          have hfeq : (fun k ↦ bistableRegimeField (u k)) = fun k ↦ -u k - unitBasisVec1 := by
            ext k i
            exact congrArg (fun z : ArchSpace 1 ↦ z i) (bistableRegimeField_eq_neg_sub (hu_lt k))
          rw [hfeq]
          simpa using hu_tend.neg.sub (tendsto_const_nhds (x := unitBasisVec1))
        have hpos_mem : unitBasisVec1 ∈ L := by
          let u : ℕ → ArchSpace 1 := fun k ↦ (1 / ((k : ℝ) + 1)) • unitBasisVec1
          have hu_tend : Tendsto u atTop (𝓝 (0 : ArchSpace 1)) := by
            simpa [u] using h_inv.smul (tendsto_const_nhds (x := unitBasisVec1))
          have hu_gt : ∀ k, 0 < (u k) 0 := fun k ↦ by
            simp only [u, PiLp.smul_apply, smul_eq_mul, unitBasisVec1_def, mul_one]
            positivity
          refine ⟨u, hu_tend, fun k ↦ ne_of_gt (hu_gt k), ?_⟩
          have hfeq : (fun k ↦ bistableRegimeField (u k)) = fun k ↦ -u k + unitBasisVec1 := by
            ext k i
            exact congrArg (fun z : ArchSpace 1 ↦ z i)
              (bistableRegimeField_eq_neg_add (hu_gt k).le)
          rw [hfeq]
          simpa using hu_tend.neg.add (tendsto_const_nhds (x := unitBasisVec1))
        intro v hv
        have ha : 0 ≤ (1 - v 0) / 2 := by linarith [hv.2]
        have hb : 0 ≤ (1 + v 0) / 2 := by linarith [hv.1]
        have hab : (1 - v 0) / 2 + (1 + v 0) / 2 = 1 := by ring
        have hcomb : ((1 - v 0) / 2) • (-unitBasisVec1) +
            ((1 + v 0) / 2) • unitBasisVec1 = v := by
          ext i
          fin_cases i
          simp [unitBasisVec1_def]
          ring
        rw [← hcomb]
        exact (convex_convexHull ℝ L) (subset_convexHull ℝ L hneg_mem)
          (subset_convexHull ℝ L hpos_mem) ha hb hab

/-- The Clarke generalized Jacobian of `bistableRegimeField` across `bistableSwitchingSet` is the
singleton `{-I_1}` at every point of $\mathbb{R}^1$. -/
theorem clarkeLimitJacobian_bistableRegimeField (x : ArchSpace 1) :
    clarkeLimitJacobian bistableRegimeField bistableSwitchingSet x =
      {-(1 : Matrix (Fin 1) (Fin 1) ℝ)} := by
  rw [clarkeLimitJacobian_def]
  have hS : {A : Matrix (Fin 1) (Fin 1) ℝ | ∃ u : ℕ → ArchSpace 1,
      Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∉ bistableSwitchingSet) ∧
      Tendsto (fun k ↦ fderiv ℝ bistableRegimeField (u k)) atTop
        (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) A))} =
      {-(1 : Matrix (Fin 1) (Fin 1) ℝ)} := by
    ext A
    constructor
    · rintro ⟨u, _, hu_ns, hfd⟩
      have hconst : (fun k ↦ fderiv ℝ bistableRegimeField (u k)) =
          fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
        funext k
        exact fderiv_bistableRegimeField_of_notMem (hu_ns k)
      rw [hconst] at hfd
      have hclm_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) A =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
        tendsto_nhds_unique hfd tendsto_const_nhds
      rw [Set.mem_singleton_iff]
      ext i j
      fin_cases i
      fin_cases j
      have happ := congrArg (fun T : ArchSpace 1 →L[ℝ] ArchSpace 1 ↦ (T unitBasisVec1) 0) hclm_eq
      simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, unitBasisVec1_def] using happ
    · intro hA
      rw [Set.mem_singleton_iff] at hA
      subst hA
      by_cases hx : 0 ≤ x 0
      · let u : ℕ → ArchSpace 1 := fun k ↦ x + (1 / ((k : ℝ) + 1)) • unitBasisVec1
        have h_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hu_tend : Tendsto u atTop (𝓝 x) := by
          simpa [u] using tendsto_const_nhds.add
            (h_inv.smul (tendsto_const_nhds (x := unitBasisVec1)))
        have hu_ns : ∀ k, u k ∉ bistableSwitchingSet := fun k ↦ by
          have hpos : 0 < (u k) 0 := by
            simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitBasisVec1_def, mul_one]
            have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith
          exact ne_of_gt hpos
        refine ⟨u, hu_tend, hu_ns, ?_⟩
        have hconst : (fun k ↦ fderiv ℝ bistableRegimeField (u k)) =
            fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
          funext k
          exact fderiv_bistableRegimeField_of_notMem (hu_ns k)
        rw [hconst]
        exact tendsto_const_nhds
      · have hlt : x 0 < 0 := lt_of_not_ge hx
        have hu_ns : ∀ _ : ℕ, x ∉ bistableSwitchingSet := fun _ ↦ ne_of_lt hlt
        refine ⟨fun _ ↦ x, tendsto_const_nhds, hu_ns, ?_⟩
        have hconst : (fun _ : ℕ ↦ fderiv ℝ bistableRegimeField x) =
            fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
          funext k
          exact fderiv_bistableRegimeField_of_notMem (hu_ns k)
        rw [hconst]
        exact tendsto_const_nhds
  rw [hS, convexHull_singleton]

private lemma continuous_quarticDissipationPsi : Continuous quarticDissipationPsi := by
  let p0 : ArchSpace 1 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp0 : Continuous p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  change Continuous (fun x : ArchSpace 1 ↦ (p0 x) ^ 2 * (1 - (p0 x) ^ 2) ^ 2)
  exact (hp0.pow 2).mul ((continuous_const.sub (hp0.pow 2)).pow 2)

private lemma hasStrictFDerivAt_quarticResistance (x : ArchSpace 1) :
    HasStrictFDerivAt quarticResistance
      (innerSL ℝ (WithLp.toLp 2 ![-x 0 * (1 - (x 0) ^ 2)])) x := by
  let p0 : ArchSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp0 : HasStrictFDerivAt (fun y : ArchSpace 1 ↦ y 0) p0 x := p0.hasStrictFDerivAt
  have h1 : HasStrictFDerivAt (fun y : ArchSpace 1 ↦ 1 - (y 0) ^ 2)
      (-(2 : ℝ) • ((x 0) • p0)) x := by
    have hpow := hp0.pow 2
    have hsub := (hasStrictFDerivAt_const (1 : ℝ) x).sub hpow
    have hfun1 : (fun y : ArchSpace 1 ↦ 1 - (y 0) ^ 2) =
        ((fun _ : ArchSpace 1 ↦ (1 : ℝ)) - (fun y : ArchSpace 1 ↦ (y 0) ^ 2)) := rfl
    rw [hfun1]
    refine hsub.congr_fderiv ?_
    ext v
    simp [p0]
    ring
  have h2 := (h1.pow 2).const_mul (1 / 4 : ℝ)
  have hfun2 : quarticResistance =
      fun y : ArchSpace 1 ↦ (1 / 4 : ℝ) * (1 - (y 0) ^ 2) ^ 2 := rfl
  rw [hfun2]
  refine h2.congr_fderiv ?_
  ext v
  rw [innerSL_apply_apply, PiLp.inner_apply]
  simp [p0, PiLp.proj_apply]
  ring

/-- Joint verification of **all** hypotheses of Theorem 2.18 (`thm:constructal_selection`,
`paper_00-5.tex:1401-1430`) on `symmUnitInterval = [-1, 1]`: compactness, convexity, closed
Lebesgue-null switching surface `bistableSwitchingSet`, piecewise-$C^1$ regime vector field
`bistableRegimeField`, Filippov regularization identity, `IsFilippovRegularOn`, `IsViableOn`,
strong forward invariance (`IsForwardInvariant`), global forward completeness
(`IsForwardCompleteOn`), `HasConstructalDissipation`, `IsMetricRegular`, nonemptiness of
`clarkeLimitJacobian`, and uniform Clarke-limit and metric contraction $\mu(A) = -1 \le -1$
($\nu = 1 > 0$) across all $A \in \mathcal{A}(x)$. -/
theorem joint_assumptions_bistableFilippov :
    IsFiniteArchitecture symmUnitInterval ∧
    Convex ℝ symmUnitInterval ∧
    IsClosed bistableSwitchingSet ∧
    volume bistableSwitchingSet = 0 ∧
    ContDiffOn ℝ 1 bistableRegimeField bistableSwitchingSetᶜ ∧
    (∀ x ∈ symmUnitInterval,
      bistableFilippovField x =
        filippovRegularization bistableRegimeField bistableSwitchingSet x) ∧
    IsFilippovRegularOn symmUnitInterval bistableFilippovField ∧
    IsViableOn symmUnitInterval bistableFilippovField ∧
    IsForwardInvariant symmUnitInterval bistableFilippovField ∧
    IsForwardCompleteOn symmUnitInterval bistableFilippovField ∧
    HasConstructalDissipation symmUnitInterval bistableFilippovField
      quarticResistance (1 / 2) quarticDissipationPsi ∧
    IsMetricRegular symmUnitInterval bistableFilippovField (fun _ ↦ 1) 1 1 ∧
    (∀ x ∈ symmUnitInterval,
      (clarkeLimitJacobian bistableRegimeField bistableSwitchingSet x).Nonempty) ∧
    (∀ x ∈ symmUnitInterval,
      ∀ A ∈ clarkeLimitJacobian bistableRegimeField bistableSwitchingSet x,
        euclideanMatrixMeasure A ≤ -1 ∧
        ∀ d : ArchSpace 1,
          ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (1 * A + Aᵀ * 1) d⟫_ℝ ≤
            -2 * 1 * ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) 1 d⟫_ℝ) := by
  obtain ⟨hne, hclosed, hconv⟩ := symmUnitInterval_nonempty_isClosed_convex
  have hK_fin : IsFiniteArchitecture symmUnitInterval := by
    refine ⟨hne, IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) hclosed fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    exact abs_le.mpr hx
  have hF0_eq : bistableFilippovField 0 = symmUnitInterval := by
    ext v
    simp [bistableFilippovField, symmUnitInterval_def]
  have hF_reg : IsFilippovRegularOn symmUnitInterval bistableFilippovField := by
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ U hU hsub ↦ ?_,
      fun _ _ ↦ ⟨1, zero_lt_one, 2, by norm_num, fun y hy _ v hv ↦ ?_⟩⟩
    · dsimp [bistableFilippovField]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨0, by simp⟩
    · dsimp [bistableFilippovField]
      split_ifs
      · exact isCompact_singleton
      · exact isCompact_singleton
      · exact hK_fin.2
    · dsimp [bistableFilippovField]
      split_ifs
      · exact convex_singleton _
      · exact convex_singleton _
      · exact hconv
    · by_cases hlt : x 0 < 0
      · have hxU : WithLp.toLp 2 ![-x 0 - 1] ∈ U := hsub (by simp [bistableFilippovField, hlt])
        have hmap : Continuous (fun y : ArchSpace 1 ↦ WithLp.toLp 2 ![-y 0 - 1]) := by
          apply (PiLp.continuous_toLp 2 _).comp
          refine continuous_pi fun i ↦ ?_
          fin_cases i
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).neg.sub continuous_const
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
          (hmap.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
        refine ⟨min δ₁ (-x 0), lt_min hδ₁_pos (by linarith), fun y _ hy v hv ↦ ?_⟩
        have hy_lt : y 0 < 0 := by
          have hd : |y 0 - x 0| = dist y x := by
            rw [dist_eq_norm, EuclideanSpace.norm_eq]
            simp [Real.sqrt_sq_eq_abs]
          have hlt2 : dist y x < -x 0 := hy.trans_le (min_le_right _ _)
          linarith [(abs_le.mp hd.le).2]
        simp only [bistableFilippovField, hy_lt, ↓reduceIte, Set.mem_singleton_iff] at hv
        rw [hv]
        exact hδ₁ (hy.trans_le (min_le_left _ _))
      · by_cases hgt : 0 < x 0
        · have hx0_nlt : ¬ x 0 < 0 := not_lt.mpr hgt.le
          have hxU : WithLp.toLp 2 ![-x 0 + 1] ∈ U :=
            hsub (by simp [bistableFilippovField, hx0_nlt, hgt])
          have hmap : Continuous (fun y : ArchSpace 1 ↦ WithLp.toLp 2 ![-y 0 + 1]) := by
            apply (PiLp.continuous_toLp 2 _).comp
            refine continuous_pi fun i ↦ ?_
            fin_cases i
            exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).neg.add continuous_const
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
            (hmap.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
          refine ⟨min δ₁ (x 0), lt_min hδ₁_pos hgt, fun y _ hy v hv ↦ ?_⟩
          have hy_gt : 0 < y 0 := by
            have hd : |y 0 - x 0| = dist y x := by
              rw [dist_eq_norm, EuclideanSpace.norm_eq]
              simp [Real.sqrt_sq_eq_abs]
            have hlt2 : dist y x < x 0 := hy.trans_le (min_le_right _ _)
            linarith [(abs_le.mp hd.le).1]
          have hy_nlt : ¬ y 0 < 0 := not_lt.mpr hy_gt.le
          simp only [bistableFilippovField, hy_nlt, hy_gt, ↓reduceIte, Set.mem_singleton_iff] at hv
          rw [hv]
          exact hδ₁ (hy.trans_le (min_le_left _ _))
        · have hx0 : x = 0 := by
            ext i
            fin_cases i
            simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]
            linarith
          subst hx0
          rw [hF0_eq] at hsub
          refine ⟨1, zero_lt_one, fun y hyK _ v hv ↦ hsub ?_⟩
          dsimp [bistableFilippovField] at hv
          split_ifs at hv with hy_lt hy_gt
          · rw [hv]
            exact ⟨by simp; linarith [hy_lt], by simp; linarith [hyK.1]⟩
          · rw [hv]
            exact ⟨by simp; linarith [hyK.2], by simp; linarith [hy_gt]⟩
          · exact hv
    · dsimp [bistableFilippovField] at hv
      split_ifs at hv with hy_lt hy_gt
      · rw [hv, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs]
        exact abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      · rw [hv, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs]
        exact abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      · rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        exact (abs_le.mpr hv).trans (by norm_num)
  have hviab : IsViableOn symmUnitInterval bistableFilippovField := by
    intro x hx
    by_cases hlt : x 0 < 0
    · refine ⟨WithLp.toLp 2 ![-x 0 - 1], by simp [bistableFilippovField, hlt], ?_⟩
      apply Optimization.radialCone_subset_bouligandTangentCone hconv hx
      rw [Optimization.mem_radialCone_iff]
      refine ⟨hx, 1, zero_le_one, WithLp.toLp 2 ![-1], by simp [symmUnitInterval_def], ?_⟩
      ext i
      fin_cases i
      simp
      ring
    · by_cases hgt : 0 < x 0
      · have hnlt : ¬ x 0 < 0 := not_lt.mpr hgt.le
        refine ⟨WithLp.toLp 2 ![-x 0 + 1], by simp [bistableFilippovField, hnlt, hgt], ?_⟩
        apply Optimization.radialCone_subset_bouligandTangentCone hconv hx
        rw [Optimization.mem_radialCone_iff]
        refine ⟨hx, 1, zero_le_one, WithLp.toLp 2 ![1], by simp [symmUnitInterval_def], ?_⟩
        ext i
        fin_cases i
        simp
        ring
      · refine ⟨0, ?_, Optimization.zero_mem_bouligandTangentCone hx⟩
        simp [bistableFilippovField, hlt, hgt]
  have hinv : IsForwardInvariant symmUnitInterval bistableFilippovField := by
    intro x hx hx0 t ht
    by_cases ht0 : t = 0
    · subst ht0; exact hx0
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    obtain ⟨hcont_Ici, hsol_all⟩ := isFilippovSolution_iff.mp hx
    obtain ⟨v, hv_int, hrep, hv_mem⟩ := isFilippovSolutionOn_iff.mp (hsol_all t ht_pos)
    have hcont_Icc : ContinuousOn (fun s ↦ (x s) 0) (Set.Icc 0 t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
        (hcont_Ici.mono fun s hs ↦ hs.1)
    refine ⟨?_, ?_⟩
    · by_contra! h_below
      let S_lo : Set ℝ := {s ∈ Set.Icc 0 t | -1 ≤ (x s) 0}
      have hS_ne : S_lo.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hx0.1⟩
      have hS_closed : IsClosed S_lo := by
        have heq : S_lo = Set.Icc 0 t ∩ (fun s ↦ (x s) 0) ⁻¹' Set.Ici (-1) := rfl
        rw [heq]
        exact hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_bdd : BddAbove S_lo := ⟨t, fun s hs ↦ hs.1.2⟩
      let s₀ := sSup S_lo
      have hs₀_mem : s₀ ∈ S_lo := hS_closed.csSup_mem hS_ne hS_bdd
      have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
        rw [heq] at hs₀_mem
        linarith [hs₀_mem.2]
      have h_all_lt : ∀ s ∈ Set.Ioc s₀ t, (x s) 0 < -1 := fun s hs ↦ by
        by_contra! hge
        have hs_mem : s ∈ S_lo := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩
        exact absurd (le_csSup hS_bdd hs_mem) (not_le.mpr hs.1)
      have hxs₀_eq : (x s₀) 0 = -1 := by
        by_contra hne
        have hgt : -1 < (x s₀) 0 := lt_of_le_of_ne hs₀_mem.2 (Ne.symm hne)
        have hcont_at := hcont_Icc s₀ hs₀_mem.1
        rw [Metric.continuousWithinAt_iff] at hcont_at
        obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at ((x s₀) 0 - (-1)) (by linarith)
        let s₁ := min t (s₀ + δ / 2)
        have hs₁_Ioc : s₁ ∈ Set.Ioc s₀ t :=
          ⟨lt_min hs₀_lt (by linarith), min_le_left _ _⟩
        have hs₁_Icc : s₁ ∈ Set.Icc 0 t := ⟨hs₀_mem.1.1.trans hs₁_Ioc.1.le, hs₁_Ioc.2⟩
        have hd : dist s₁ s₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_Ioc.1)]
          have hle : s₁ ≤ s₀ + δ / 2 := min_le_right _ _
          linarith
        have hclose := hδ hs₁_Icc hd
        rw [Real.dist_eq] at hclose
        have hlt_m1 := h_all_lt s₁ hs₁_Ioc
        linarith [(abs_lt.mp hclose).1]
      let p0 : ArchSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have hv0_0t : IntervalIntegrable (fun s ↦ (v s) 0) volume 0 t :=
        ⟨p0.integrable_comp hv_int.1, p0.integrable_comp hv_int.2⟩
      have hsub_int : Set.Icc s₀ t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left hs₀_mem.1.1
      have hsub_0s : Set.uIcc 0 s₀ ⊆ Set.uIcc 0 t := by
        rw [uIcc_of_le hs₀_mem.1.1, uIcc_of_le ht]
        exact Set.Icc_subset_Icc_right hs₀_lt.le
      have hv0_0s : IntervalIntegrable (fun s ↦ (v s) 0) volume 0 s₀ := hv0_0t.mono_set hsub_0s
      have hv0_int : IntervalIntegrable (fun s ↦ (v s) 0) volume s₀ t := by
        refine hv0_0t.mono_set ?_
        rw [uIcc_of_le hs₀_lt.le, uIcc_of_le ht]
        exact hsub_int
      have hdiff_coord : (x t) 0 - (x s₀) 0 = ∫ s in s₀..t, (v s) 0 := by
        have hv_0s : IntervalIntegrable v volume 0 s₀ := hv_int.mono_set hsub_0s
        have hr_t : (x t) 0 = (x 0) 0 + ∫ s in (0 : ℝ)..t, (v s) 0 := by
          have h := congrArg p0 (hrep t ⟨ht, le_rfl⟩)
          rwa [map_add, ← p0.intervalIntegral_comp_comm hv_int] at h
        have hr_s : (x s₀) 0 = (x 0) 0 + ∫ s in (0 : ℝ)..s₀, (v s) 0 := by
          have h := congrArg p0 (hrep s₀ hs₀_mem.1)
          rwa [map_add, ← p0.intervalIntegral_comp_comm hv_0s] at h
        have hadj := intervalIntegral.integral_add_adjacent_intervals hv0_0s hv0_int
        linarith
      have hv_nonneg_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc s₀ t)), 0 ≤ (v s) 0 := by
        have hv_sub : ∀ᵐ s ∂(volume.restrict (Set.Ioc s₀ t)), v s ∈ bistableFilippovField (x s) :=
          ae_restrict_of_ae_restrict_of_subset
            (Set.Ioc_subset_Icc_self.trans hsub_int) hv_mem
        have hs_mem : ∀ᵐ s ∂(volume.restrict (Set.Ioc s₀ t)), s ∈ Set.Ioc s₀ t :=
          ae_restrict_mem measurableSet_Ioc
        filter_upwards [hv_sub, hs_mem] with s hvs hs_ioc
        have hx_lt_m1 : (x s) 0 < -1 := h_all_lt s hs_ioc
        have hx_neg : (x s) 0 < 0 := by linarith
        simp only [bistableFilippovField, hx_neg, ↓reduceIte, Set.mem_singleton_iff] at hvs
        rw [hvs]
        simp only [Matrix.cons_val_zero]
        linarith
      have hint_nn : 0 ≤ ∫ s in s₀..t, (v s) 0 := by
        rw [intervalIntegral.integral_of_le hs₀_lt.le]
        exact MeasureTheory.integral_nonneg_of_ae hv_nonneg_ae
      linarith
    · by_contra! h_above
      let S_hi : Set ℝ := {s ∈ Set.Icc 0 t | (x s) 0 ≤ 1}
      have hS_ne : S_hi.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hx0.2⟩
      have hS_closed : IsClosed S_hi := by
        have heq : S_hi = Set.Icc 0 t ∩ (fun s ↦ (x s) 0) ⁻¹' Set.Iic 1 := rfl
        rw [heq]
        exact hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_bdd : BddAbove S_hi := ⟨t, fun s hs ↦ hs.1.2⟩
      let s₀ := sSup S_hi
      have hs₀_mem : s₀ ∈ S_hi := hS_closed.csSup_mem hS_ne hS_bdd
      have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
        rw [heq] at hs₀_mem
        linarith [hs₀_mem.2]
      have h_all_gt : ∀ s ∈ Set.Ioc s₀ t, 1 < (x s) 0 := fun s hs ↦ by
        by_contra! hle
        have hs_mem : s ∈ S_hi := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
        exact absurd (le_csSup hS_bdd hs_mem) (not_le.mpr hs.1)
      have hxs₀_eq : (x s₀) 0 = 1 := by
        by_contra hne
        have hlt : (x s₀) 0 < 1 := lt_of_le_of_ne hs₀_mem.2 hne
        have hcont_at := hcont_Icc s₀ hs₀_mem.1
        rw [Metric.continuousWithinAt_iff] at hcont_at
        obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (1 - (x s₀) 0) (by linarith)
        let s₁ := min t (s₀ + δ / 2)
        have hs₁_Ioc : s₁ ∈ Set.Ioc s₀ t :=
          ⟨lt_min hs₀_lt (by linarith), min_le_left _ _⟩
        have hs₁_Icc : s₁ ∈ Set.Icc 0 t := ⟨hs₀_mem.1.1.trans hs₁_Ioc.1.le, hs₁_Ioc.2⟩
        have hd : dist s₁ s₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_Ioc.1)]
          have hle : s₁ ≤ s₀ + δ / 2 := min_le_right _ _
          linarith
        have hclose := hδ hs₁_Icc hd
        rw [Real.dist_eq] at hclose
        have hgt_1 := h_all_gt s₁ hs₁_Ioc
        linarith [(abs_lt.mp hclose).2]
      let p0 : ArchSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have hv0_0t : IntervalIntegrable (fun s ↦ (v s) 0) volume 0 t :=
        ⟨p0.integrable_comp hv_int.1, p0.integrable_comp hv_int.2⟩
      have hsub_int : Set.Icc s₀ t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left hs₀_mem.1.1
      have hsub_0s : Set.uIcc 0 s₀ ⊆ Set.uIcc 0 t := by
        rw [uIcc_of_le hs₀_mem.1.1, uIcc_of_le ht]
        exact Set.Icc_subset_Icc_right hs₀_lt.le
      have hv0_0s : IntervalIntegrable (fun s ↦ (v s) 0) volume 0 s₀ := hv0_0t.mono_set hsub_0s
      have hv0_int : IntervalIntegrable (fun s ↦ (v s) 0) volume s₀ t := by
        refine hv0_0t.mono_set ?_
        rw [uIcc_of_le hs₀_lt.le, uIcc_of_le ht]
        exact hsub_int
      have hdiff_coord : (x t) 0 - (x s₀) 0 = ∫ s in s₀..t, (v s) 0 := by
        have hv_0s : IntervalIntegrable v volume 0 s₀ := hv_int.mono_set hsub_0s
        have hr_t : (x t) 0 = (x 0) 0 + ∫ s in (0 : ℝ)..t, (v s) 0 := by
          have h := congrArg p0 (hrep t ⟨ht, le_rfl⟩)
          rwa [map_add, ← p0.intervalIntegral_comp_comm hv_int] at h
        have hr_s : (x s₀) 0 = (x 0) 0 + ∫ s in (0 : ℝ)..s₀, (v s) 0 := by
          have h := congrArg p0 (hrep s₀ hs₀_mem.1)
          rwa [map_add, ← p0.intervalIntegral_comp_comm hv_0s] at h
        have hadj := intervalIntegral.integral_add_adjacent_intervals hv0_0s hv0_int
        linarith
      have hv_nonpos_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc s₀ t)), (v s) 0 ≤ 0 := by
        have hv_sub : ∀ᵐ s ∂(volume.restrict (Set.Ioc s₀ t)), v s ∈ bistableFilippovField (x s) :=
          ae_restrict_of_ae_restrict_of_subset
            (Set.Ioc_subset_Icc_self.trans hsub_int) hv_mem
        have hs_mem : ∀ᵐ s ∂(volume.restrict (Set.Ioc s₀ t)), s ∈ Set.Ioc s₀ t :=
          ae_restrict_mem measurableSet_Ioc
        filter_upwards [hv_sub, hs_mem] with s hvs hs_ioc
        have hx_gt_1 : 1 < (x s) 0 := h_all_gt s hs_ioc
        have hx_pos : 0 < (x s) 0 := by linarith
        have hx_nlt : ¬ (x s) 0 < 0 := not_lt.mpr hx_pos.le
        simp only [bistableFilippovField, hx_nlt, hx_pos, ↓reduceIte, Set.mem_singleton_iff] at hvs
        rw [hvs]
        simp only [Matrix.cons_val_zero]
        linarith
      have hint_np : ∫ s in s₀..t, (v s) 0 ≤ 0 := by
        rw [intervalIntegral.integral_of_le hs₀_lt.le]
        exact MeasureTheory.integral_nonpos_of_ae hv_nonpos_ae
      linarith
  have hcomp : IsForwardCompleteOn symmUnitInterval bistableFilippovField := by
    intro x₀ hx₀
    by_cases hlt : x₀ 0 < 0
    · let γ : ℝ → ArchSpace 1 := fun t ↦ (-1 + (x₀ 0 + 1) * Real.exp (-t)) • unitBasisVec1
      have hsol : IsFilippovSolution bistableFilippovField γ := by
        rw [isFilippovSolution_iff]
        refine ⟨((continuous_const.add (continuous_const.mul
          (Real.continuous_exp.comp continuous_neg))).smul continuous_const).continuousOn,
          fun T _ ↦ ?_⟩
        rw [isFilippovSolutionOn_iff]
        let v : ℝ → ArchSpace 1 := fun s ↦ (-(x₀ 0 + 1) * Real.exp (-s)) • unitBasisVec1
        have hv_cont : Continuous v :=
          (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).smul continuous_const
        refine ⟨v, hv_cont.intervalIntegrable 0 T, fun t _ ↦ ?_, ?_⟩
        · have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt
              (fun r ↦ -1 + (x₀ 0 + 1) * Real.exp (-r))
              (-(x₀ 0 + 1) * Real.exp (-s)) s := fun s _ ↦ by
            have h1 := ((hasDerivAt_id s).neg.exp).const_mul (x₀ 0 + 1)
            have h2 := (hasDerivAt_const s (-1 : ℝ)).add h1
            have hf_eq : (fun r : ℝ ↦ -1 + (x₀ 0 + 1) * Real.exp (-r)) =
                ((fun _ : ℝ ↦ (-1 : ℝ)) + fun r : ℝ ↦ (x₀ 0 + 1) * Real.exp (-id r)) := rfl
            rw [hf_eq]
            refine h2.congr_deriv ?_
            dsimp
            ring
          have hsc_cont : Continuous (fun s ↦ -(x₀ 0 + 1) * Real.exp (-s)) :=
            continuous_const.mul (Real.continuous_exp.comp continuous_neg)
          have hint_sc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hsc_cont.intervalIntegrable 0 t)
          ext i
          fin_cases i
          have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
            (show ∫ s in (0 : ℝ)..t, v s =
              (∫ s in (0 : ℝ)..t, -(x₀ 0 + 1) * Real.exp (-s)) • unitBasisVec1 by
                simp [v, intervalIntegral.integral_smul_const])
          have hproj_eq : (∫ s in (0 : ℝ)..t, v s) 0 =
              ∫ s in (0 : ℝ)..t, -(x₀ 0 + 1) * Real.exp (-s) := by
            simpa [PiLp.proj_apply, unitBasisVec1_def] using hproj
          simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply]
          rw [hproj_eq, hint_sc]
          simp only [γ, PiLp.smul_apply, smul_eq_mul, unitBasisVec1_def, neg_zero, Real.exp_zero]
          ring
        · refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
          have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
          have hγ_neg : (γ s) 0 < 0 := by
            have hγs : (γ s) 0 = -1 + (x₀ 0 + 1) * Real.exp (-s) := by
              simp [γ, unitBasisVec1_def]
            rw [hγs]
            have hprod : (x₀ 0 + 1) * Real.exp (-s) ≤ x₀ 0 + 1 :=
              mul_le_of_le_one_right (by linarith [hx₀.1]) hexp_le
            linarith
          simp only [bistableFilippovField, hγ_neg, ↓reduceIte, Set.mem_singleton_iff]
          ext i
          fin_cases i
          simp [v, γ, unitBasisVec1_def]
          ring
      have hγ0 : γ 0 = x₀ := by ext i; fin_cases i; simp [γ, unitBasisVec1_def]
      exact ⟨γ, hγ0, hsol, fun t ht ↦ hinv γ hsol (hγ0.symm ▸ hx₀) t ht⟩
    · by_cases hgt : 0 < x₀ 0
      · let γ : ℝ → ArchSpace 1 := fun t ↦ (1 + (x₀ 0 - 1) * Real.exp (-t)) • unitBasisVec1
        have hsol : IsFilippovSolution bistableFilippovField γ := by
          rw [isFilippovSolution_iff]
          refine ⟨((continuous_const.add (continuous_const.mul
            (Real.continuous_exp.comp continuous_neg))).smul continuous_const).continuousOn,
            fun T _ ↦ ?_⟩
          rw [isFilippovSolutionOn_iff]
          let v : ℝ → ArchSpace 1 := fun s ↦ (-(x₀ 0 - 1) * Real.exp (-s)) • unitBasisVec1
          have hv_cont : Continuous v :=
            (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).smul continuous_const
          refine ⟨v, hv_cont.intervalIntegrable 0 T, fun t _ ↦ ?_, ?_⟩
          · have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt
                (fun r ↦ 1 + (x₀ 0 - 1) * Real.exp (-r))
                (-(x₀ 0 - 1) * Real.exp (-s)) s := fun s _ ↦ by
              have h1 := ((hasDerivAt_id s).neg.exp).const_mul (x₀ 0 - 1)
              have h2 := (hasDerivAt_const s (1 : ℝ)).add h1
              have hf_eq : (fun r : ℝ ↦ 1 + (x₀ 0 - 1) * Real.exp (-r)) =
                  ((fun _ : ℝ ↦ (1 : ℝ)) + fun r : ℝ ↦ (x₀ 0 - 1) * Real.exp (-id r)) := rfl
              rw [hf_eq]
              refine h2.congr_deriv ?_
              dsimp
              ring
            have hsc_cont : Continuous (fun s ↦ -(x₀ 0 - 1) * Real.exp (-s)) :=
              continuous_const.mul (Real.continuous_exp.comp continuous_neg)
            have hint_sc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              (hsc_cont.intervalIntegrable 0 t)
            ext i
            fin_cases i
            have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
              (show ∫ s in (0 : ℝ)..t, v s =
                (∫ s in (0 : ℝ)..t, -(x₀ 0 - 1) * Real.exp (-s)) • unitBasisVec1 by
                  simp [v, intervalIntegral.integral_smul_const])
            have hproj_eq : (∫ s in (0 : ℝ)..t, v s) 0 =
                ∫ s in (0 : ℝ)..t, -(x₀ 0 - 1) * Real.exp (-s) := by
              simpa [PiLp.proj_apply, unitBasisVec1_def] using hproj
            simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply]
            rw [hproj_eq, hint_sc]
            simp only [γ, PiLp.smul_apply, smul_eq_mul, unitBasisVec1_def, neg_zero, Real.exp_zero]
            ring
          · refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
            have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
            have hγ_pos : 0 < (γ s) 0 := by
              have hγs : (γ s) 0 = 1 + (x₀ 0 - 1) * Real.exp (-s) := by
                simp [γ, unitBasisVec1_def]
              rw [hγs]
              have hprod : x₀ 0 - 1 ≤ (x₀ 0 - 1) * Real.exp (-s) := by
                nlinarith [hx₀.2, Real.exp_pos (-s)]
              linarith
            have hγ_nlt : ¬ (γ s) 0 < 0 := not_lt.mpr hγ_pos.le
            simp only [bistableFilippovField, hγ_nlt, hγ_pos, ↓reduceIte, Set.mem_singleton_iff]
            ext i
            fin_cases i
            simp [v, γ, unitBasisVec1_def]
            ring
        have hγ0 : γ 0 = x₀ := by ext i; fin_cases i; simp [γ, unitBasisVec1_def]
        exact ⟨γ, hγ0, hsol, fun t ht ↦ hinv γ hsol (hγ0.symm ▸ hx₀) t ht⟩
      · have hx₀_zero : x₀ = 0 := by
          ext i
          fin_cases i
          simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]
          linarith
        subst hx₀_zero
        refine ⟨fun _ ↦ 0, rfl, isFilippovSolution_const_of_zero_mem ?_, fun _ _ ↦ hx₀⟩
        simp [bistableFilippovField]
  have hdiss : HasConstructalDissipation symmUnitInterval bistableFilippovField
      quarticResistance (1 / 2) quarticDissipationPsi := by
    refine ⟨by norm_num, continuous_quarticDissipationPsi.continuousOn,
      fun _ _ ↦ by unfold quarticDissipationPsi; positivity,
      fun x _ ↦ ?_, fun x hx v hv ↦ ?_⟩
    · obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzOnWith L quarticResistance (Metric.ball x 1) := by
        let M_g : ℝ≥0 := ⟨(|x 0| + 1) * ((|x 0| + 1) ^ 2 + 1), by positivity⟩
        refine ⟨M_g, convex_ball x 1 |>.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
          (fun y _ ↦ (hasStrictFDerivAt_quarticResistance y).hasFDerivAt.hasFDerivWithinAt)
          fun y hy ↦ ?_⟩
        rw [← NNReal.coe_le_coe]
        change ‖innerSL ℝ (WithLp.toLp 2 ![-y 0 * (1 - (y 0) ^ 2)])‖ ≤ (M_g : ℝ)
        rw [innerSL_apply_norm, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs, abs_mul, abs_neg]
        have hy_abs : |y 0| ≤ |x 0| + 1 := by
          have hd : |y 0 - x 0| < 1 := by
            rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hy
            simpa [Real.sqrt_sq_eq_abs] using hy
          have htri := abs_sub_abs_le_abs_sub (y 0) (x 0)
          linarith
        have h1_abs : |1 - (y 0) ^ 2| ≤ (|x 0| + 1) ^ 2 + 1 := by
          rw [abs_le]
          have hsq : (y 0) ^ 2 ≤ (|x 0| + 1) ^ 2 := by
            have hysq : (y 0) ^ 2 = |y 0| ^ 2 := (sq_abs (y 0)).symm
            nlinarith [abs_nonneg (y 0)]
          exact ⟨by linarith, by nlinarith [sq_nonneg (y 0)]⟩
        exact mul_le_mul hy_abs h1_abs (abs_nonneg _) (by positivity)
      exact (VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
        ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hL⟩).isLocallyLipschitzAt
    · rw [clarkeDirDerivReal_of_hasStrictFDerivAt (hasStrictFDerivAt_quarticResistance x),
        PiLp.inner_apply]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial,
        quarticDissipationPsi]
      dsimp [bistableFilippovField] at hv
      split_ifs at hv with hlt hgt
      · rw [hv]
        simp only [Matrix.cons_val_zero]
        have hident : (-x 0 - 1) * (-x 0 * (1 - (x 0) ^ 2)) +
            (1 / 2 : ℝ) * ((x 0) ^ 2 * (1 - (x 0) ^ 2) ^ 2) =
            (1 / 2 : ℝ) * x 0 * (1 + x 0) ^ 3 * (1 - x 0) * (2 - x 0) := by ring
        have hnp : (1 / 2 : ℝ) * x 0 * (1 + x 0) ^ 3 * (1 - x 0) * (2 - x 0) ≤ 0 := by
          have h1 : 0 ≤ (1 + x 0) ^ 3 * (1 - x 0) * (2 - x 0) :=
            mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hx.1]) 3) (by linarith [hx.2]))
              (by linarith [hx.2])
          nlinarith [hlt]
        linarith
      · rw [hv]
        simp only [Matrix.cons_val_zero]
        have hident : (-x 0 + 1) * (-x 0 * (1 - (x 0) ^ 2)) +
            (1 / 2 : ℝ) * ((x 0) ^ 2 * (1 - (x 0) ^ 2) ^ 2) =
            -(1 / 2 : ℝ) * x 0 * (1 - x 0) ^ 3 * (1 + x 0) * (2 + x 0) := by ring
        have hnp : -(1 / 2 : ℝ) * x 0 * (1 - x 0) ^ 3 * (1 + x 0) * (2 + x 0) ≤ 0 := by
          have h1 : 0 ≤ (1 - x 0) ^ 3 * (1 + x 0) * (2 + x 0) :=
            mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hx.2]) 3) (by linarith [hx.1]))
              (by linarith [hx.1])
          nlinarith [hgt]
        linarith
      · have hx0 : x 0 = 0 := by linarith
        simp [hx0]
  have hmetric : IsMetricRegular symmUnitInterval bistableFilippovField (fun _ ↦ 1) 1 1 := by
    refine ⟨zero_lt_one, le_rfl, (LipschitzWith.const _).locallyLipschitz,
      fun _ _ ↦ Matrix.isSymm_one, fun _ _ _ ↦ ?_, ⟨0, le_rfl, fun x _ _ _ i j ↦ ?_⟩⟩
    · simp
    · have hconst : HasStrictFDerivAt (fun _ : ArchSpace 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
          (innerSL ℝ (0 : ArchSpace 1)) x := by
        simpa using hasStrictFDerivAt_const ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j) x
      rw [clarkeDirDerivReal_of_hasStrictFDerivAt hconst]
      simp
  have hcl_ne : ∀ x ∈ symmUnitInterval,
      (clarkeLimitJacobian bistableRegimeField bistableSwitchingSet x).Nonempty :=
    fun x _ ↦ by
      rw [clarkeLimitJacobian_bistableRegimeField]
      exact ⟨-(1 : Matrix (Fin 1) (Fin 1) ℝ), rfl⟩
  have hmu : ∀ x ∈ symmUnitInterval,
      ∀ A ∈ clarkeLimitJacobian bistableRegimeField bistableSwitchingSet x,
        euclideanMatrixMeasure A ≤ -1 ∧
        ∀ d : ArchSpace 1,
          ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (1 * A + Aᵀ * 1) d⟫_ℝ ≤
            -2 * 1 * ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) 1 d⟫_ℝ := by
    intro x _ A hA
    rw [clarkeLimitJacobian_bistableRegimeField, Set.mem_singleton_iff] at hA
    rw [hA]
    refine ⟨?_, fun d ↦ ?_⟩
    · have hmat : -(1 : Matrix (Fin 1) (Fin 1) ℝ) = !![(-1 : ℝ)] := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hmat, euclideanMatrixMeasure_fin_one]
    · simp only [PiLp.inner_apply, Fin.sum_univ_one, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
      simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.mul_one, Matrix.transpose_neg,
        Matrix.transpose_one, Matrix.neg_apply, Matrix.one_apply_eq]
      linarith
  exact ⟨hK_fin, hconv, isClosed_bistableSwitchingSet, volume_bistableSwitchingSet,
    contDiffOn_bistableRegimeField,
    fun x _ ↦ (filippovRegularization_bistableRegimeField x).symm,
    hF_reg, hviab, hinv, hcomp, hdiss, hmetric, hcl_ne, hmu⟩

/-- Formal refutation of Theorem 2.18 (`thm:constructal_selection`, `paper_00-5.tex:1390-1477`):
under Persistence (`IsFiniteArchitecture`, `Convex`, closed Lebesgue-null switching surface `S`,
piecewise-$C^1$ regime field `f`, Filippov regularization `F x = filippovRegularization f S x`,
`IsFilippovRegularOn`, `IsViableOn`, `IsForwardInvariant`, `IsForwardCompleteOn`), Constructal
dissipation (`HasConstructalDissipation`), `IsMetricRegular`, and uniform Clarke-limit and
metric contraction across `clarkeLimitJacobian f S x` ($\nu > 0$), uniqueness of the equilibrium
$0 \in F(x^\ast)$ and global exponential convergence both fail. -/
theorem not_constructal_architecture_selection :
    ¬ (∀ (n : ℕ) (K : Set (ArchSpace n))
        (f : ArchSpace n → ArchSpace n) (S : Set (ArchSpace n))
        (F : ArchSpace n → Set (ArchSpace n))
        (R : ArchSpace n → ℝ) (W : ArchSpace n → Matrix (Fin n) (Fin n) ℝ)
        (α : ℝ) (Ψ : ArchSpace n → ℝ) (nu lamLower lamUpper : ℝ),
      IsFiniteArchitecture K →
      Convex ℝ K →
      IsClosed S →
      volume S = 0 →
      ContDiffOn ℝ 1 f Sᶜ →
      (∀ x ∈ K, F x = filippovRegularization f S x) →
      IsFilippovRegularOn K F →
      IsViableOn K F →
      IsForwardInvariant K F →
      IsForwardCompleteOn K F →
      HasConstructalDissipation K F R α Ψ →
      IsMetricRegular K F W lamLower lamUpper →
      0 < nu →
      (∀ x ∈ K, (clarkeLimitJacobian f S x).Nonempty) →
      (∀ x ∈ K, ∀ A ∈ clarkeLimitJacobian f S x,
        euclideanMatrixMeasure A ≤ -nu ∧
        ∀ d : ArchSpace n,
          ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (W x * A + Aᵀ * W x) d⟫_ℝ ≤
            -2 * nu * ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (W x) d⟫_ℝ) →
      ∃! xStar : ArchSpace n, xStar ∈ K ∧ (0 : ArchSpace n) ∈ F xStar) := by
  intro hclaim
  obtain ⟨hK_fin, hconv, hS_closed, hS_vol, hf_c1, hF_fil, hF_reg, hviab, hinv, hcomp,
    hdiss, hmetric, hcl_ne, hmu⟩ := joint_assumptions_bistableFilippov
  obtain ⟨xStar, _, huniq⟩ := hclaim 1 symmUnitInterval bistableRegimeField
    bistableSwitchingSet bistableFilippovField quarticResistance (fun _ ↦ 1) (1 / 2)
    quarticDissipationPsi 1 1 1 hK_fin hconv hS_closed hS_vol hf_c1 hF_fil hF_reg hviab
    hinv hcomp hdiss hmetric zero_lt_one hcl_ne hmu
  have heq_pos : unitBasisVec1 ∈ symmUnitInterval ∧
      (0 : ArchSpace 1) ∈ bistableFilippovField unitBasisVec1 := by
    refine ⟨by simp [symmUnitInterval_def, unitBasisVec1_def], ?_⟩
    have hgt : 0 < unitBasisVec1 0 := by simp [unitBasisVec1_def]
    have hnlt : ¬ unitBasisVec1 0 < 0 := by simp [unitBasisVec1_def]
    simp only [bistableFilippovField, hnlt, hgt, ↓reduceIte, Set.mem_singleton_iff]
    ext i; fin_cases i; simp [unitBasisVec1_def]
  have heq_neg : -unitBasisVec1 ∈ symmUnitInterval ∧
      (0 : ArchSpace 1) ∈ bistableFilippovField (-unitBasisVec1) := by
    refine ⟨by simp [symmUnitInterval_def, unitBasisVec1_def], ?_⟩
    have hlt : (-unitBasisVec1) 0 < 0 := by simp [unitBasisVec1_def]
    simp only [bistableFilippovField, hlt, ↓reduceIte, Set.mem_singleton_iff]
    ext i; fin_cases i; simp [unitBasisVec1_def]
  have h1 := huniq unitBasisVec1 heq_pos
  have h2 := huniq (-unitBasisVec1) heq_neg
  have h_eq : unitBasisVec1 = -unitBasisVec1 := h1.trans h2.symm
  have hcoord := congrArg (fun z : ArchSpace 1 ↦ z 0) h_eq
  simp [unitBasisVec1_def] at hcoord
  linarith

/-! ### 2. Section 3 Bejan Hierarchy (`paper_00-5.tex:1992-2348`): Sound Calculus and Disproofs -/

/-- Normalized level-$i$ resistance cost $\frac{C_i}{m_i} = \alpha_i K_{i-1} A_i r_i +
\beta_i K_i \frac{A_i}{r_i}$ from Eq. (35) (`eq:Ci_over_mi_in_ri`, `paper_00-5.tex:2099-2104`). -/
def bejanNormalizedCost (α β Kprev Kcurr A r : ℝ) : ℝ :=
  α * Kprev * A * r + β * Kcurr * A / r

/-- Minimizing aspect ratio $r_{i,\mathrm{opt}} = \sqrt{\frac{\beta_i}{\alpha_i}}
\sqrt{\frac{K_i}{K_{i-1}}}$ from Eq. (36) (`eq:ri_opt_general`, `paper_00-5.tex:2108-2114`). -/
def bejanOptAspectRatio (α β Kprev Kcurr : ℝ) : ℝ :=
  Real.sqrt (β / α) * Real.sqrt (Kcurr / Kprev)

/-- Two-level total resistance functional $\mathcal{R}(r_1, r_2, n_2)$ from Eq. (41)
(`eq:R_total`, `paper_00-5.tex:2221-2228`) with $A_2 = n_2 A_1$ (`eq:assembly_relations`) and
quadratic branching penalty $\frac{\kappa_2}{2}(n_2 - n_{2,\mathrm{opt}})^2$. -/
def bejanTwoLevelTotalResistance (K₀ K₁ K₂ A₁ κ₂ r₁ r₂ n₂ : ℝ) : ℝ :=
  ((1 / 4 : ℝ) * K₀ * A₁ * r₁ + (1 / 2 : ℝ) * K₁ * A₁ / r₁) +
  ((1 / 2 : ℝ) * K₁ * (n₂ * A₁) * r₂ + (1 / 2 : ℝ) * K₂ * (n₂ * A₁) / r₂) +
  (κ₂ / 2) * (n₂ - 2 * (K₀ / K₂)) ^ 2

/-- Sound Section 3 elemental optimization (`eq:ri_opt_general`, `paper_00-5.tex:2106-2123`):
for $\alpha, \beta, K_{\mathrm{prev}}, K_{\mathrm{curr}}, A > 0$, `bejanOptAspectRatio` is the
unique global minimizer of `bejanNormalizedCost` on $(0, \infty)$, with minimum value
$2 \sqrt{\alpha \beta} \sqrt{K_{\mathrm{prev}} K_{\mathrm{curr}}} A$ (linear in $A$, contrasting
with the $A^{1/2}$ typo in Eq. (37)). -/
theorem isMinOn_bejanNormalizedCost {α β Kprev Kcurr A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hKp : 0 < Kprev) (hKc : 0 < Kcurr) (hA : 0 < A) :
    let rOpt := bejanOptAspectRatio α β Kprev Kcurr
    0 < rOpt ∧
    bejanNormalizedCost α β Kprev Kcurr A rOpt =
      2 * Real.sqrt (α * β) * Real.sqrt (Kprev * Kcurr) * A ∧
    IsMinOn (bejanNormalizedCost α β Kprev Kcurr A) (Set.Ioi 0) rOpt ∧
    (∀ r ∈ Set.Ioi (0 : ℝ),
      bejanNormalizedCost α β Kprev Kcurr A r ≤
        bejanNormalizedCost α β Kprev Kcurr A rOpt → r = rOpt) := by
  intro rOpt
  have hrOpt_pos : 0 < rOpt :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hβ hα)) (Real.sqrt_pos.mpr (div_pos hKc hKp))
  have hrOpt_sq : rOpt ^ 2 = (β * Kcurr) / (α * Kprev) := by
    dsimp [rOpt, bejanOptAspectRatio]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hβ.le hα.le), Real.sq_sqrt (div_nonneg hKc.le hKp.le)]
    field_simp
  have hval : bejanNormalizedCost α β Kprev Kcurr A rOpt =
      2 * Real.sqrt (α * β) * Real.sqrt (Kprev * Kcurr) * A := by
    dsimp [bejanNormalizedCost, rOpt, bejanOptAspectRatio]
    rw [Real.sqrt_div hβ.le, Real.sqrt_div hKc.le, Real.sqrt_mul hα.le, Real.sqrt_mul hKp.le]
    have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hsKp : 0 < Real.sqrt Kprev := Real.sqrt_pos.mpr hKp
    have hsKc : 0 < Real.sqrt Kcurr := Real.sqrt_pos.mpr hKc
    field_simp [hsα.ne', hsβ.ne', hsKp.ne', hsKc.ne']
    rw [Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le, Real.sq_sqrt hKp.le, Real.sq_sqrt hKc.le]
    ring
  have hdiff_id : ∀ r : ℝ, 0 < r →
      bejanNormalizedCost α β Kprev Kcurr A r -
        bejanNormalizedCost α β Kprev Kcurr A rOpt =
      α * Kprev * A / r * (r - rOpt) ^ 2 := fun r hr ↦ by
    dsimp [bejanNormalizedCost]
    have hprod : β * Kcurr = α * Kprev * rOpt ^ 2 := by
      rw [hrOpt_sq]
      field_simp [hα.ne', hKp.ne']
    have h1 : β * Kcurr * A / r = (α * Kprev * rOpt ^ 2) * A / r := by rw [hprod]
    have h2 : β * Kcurr * A / rOpt = (α * Kprev * rOpt ^ 2) * A / rOpt := by rw [hprod]
    rw [h1, h2]
    field_simp [hr.ne', hrOpt_pos.ne']
    ring
  refine ⟨hrOpt_pos, hval, isMinOn_iff.mpr fun r (hr : 0 < r) ↦ ?_, fun r (hr : 0 < r) hle ↦ ?_⟩
  · have hid := hdiff_id r hr
    have hnn : 0 ≤ α * Kprev * A / r * (r - rOpt) ^ 2 := by positivity
    linarith
  · have hid := hdiff_id r hr
    have hpos_coef : 0 < α * Kprev * A / r := by positivity
    have hsq_np : (r - rOpt) ^ 2 ≤ 0 := by nlinarith
    have hsq_zero : (r - rOpt) ^ 2 = 0 := le_antisymm hsq_np (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq_zero]

/-- Formal refutation of the Section 3 prefactor identification (`eq:alpha_beta_choice`,
`paper_00-5.tex:2127-2149`): for $K_0 > K_1 > K_2 > 0$ with $2 K_1 \neq K_0$, setting
$(\alpha_1, \beta_1) = (1/4, 1/2)$ and $(\alpha_2, \beta_2) = (1/2, 1/2)$ gives
$r_{1,\mathrm{opt}} = \sqrt{2 K_1 / K_0} \neq 2 K_1 / K_0$ and
$r_{2,\mathrm{opt}} = \sqrt{K_2 / K_1} \neq K_2 / K_1$. -/
theorem not_bejan_prefactor_aspect_ratio_identification {K₀ K₁ K₂ : ℝ}
    (hK₂ : 0 < K₂) (hK₁₂ : K₂ < K₁) (hK₀₁ : K₁ < K₀) (hne : 2 * K₁ ≠ K₀) :
    bejanOptAspectRatio (1 / 4) (1 / 2) K₀ K₁ ≠ 2 * (K₁ / K₀) ∧
    bejanOptAspectRatio (1 / 2) (1 / 2) K₁ K₂ ≠ K₂ / K₁ := by
  have hK₁ : 0 < K₁ := hK₂.trans hK₁₂
  have hK₀ : 0 < K₀ := hK₁.trans hK₀₁
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hsq := congrArg (fun z : ℝ ↦ z ^ 2) h1
    dsimp [bejanOptAspectRatio] at hsq
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (div_nonneg hK₁.le hK₀.le)] at hsq
    have hpos : 0 < K₁ / K₀ := div_pos hK₁ hK₀
    have hdiv_eq : K₁ / K₀ = 1 / 2 := by nlinarith
    rw [div_eq_iff hK₀.ne'] at hdiv_eq
    exact hne (by linarith)
  · have hsq := congrArg (fun z : ℝ ↦ z ^ 2) h2
    dsimp [bejanOptAspectRatio] at hsq
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (div_nonneg hK₂.le hK₁.le)] at hsq
    have hpos : 0 < K₂ / K₁ := div_pos hK₂ hK₁
    have hlt1 : K₂ / K₁ < 1 := (div_lt_one hK₁).mpr hK₁₂
    nlinarith

/-- Formal refutation of the Section 3 coupled branching-number optimality claim
(`eq:R_total`, `paper_00-5.tex:2221-2235, 2391-2393`): because $A_2 = n_2 A_1$ multiplies the
strictly positive level-$2$ transport term, the partial derivative $\partial_{n_2} \mathcal{R}$ at
$n_2 = n_{2,\mathrm{opt}} = 2 K_0 / K_2$ is strictly positive, so $n_2 = n_{2,\mathrm{opt}}$ is
not a minimizer of $\mathcal{R}$ on $[1, \overline{n}]$ when $1 < 2 K_0 / K_2 \le \overline{n}$. -/
theorem not_bejan_total_resistance_minimized_at_opt {K₀ K₁ K₂ A₁ κ₂ r₁ r₂ nMax : ℝ}
    (_hK₀ : 0 < K₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hA₁ : 0 < A₁) (hκ₂ : 0 < κ₂)
    (_hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hn_gt : 1 < 2 * (K₀ / K₂)) (hn_le : 2 * (K₀ / K₂) ≤ nMax) :
    let n₂Opt := 2 * (K₀ / K₂)
    HasDerivAt (fun n₂ ↦ bejanTwoLevelTotalResistance K₀ K₁ K₂ A₁ κ₂ r₁ r₂ n₂)
      ((1 / 2 : ℝ) * K₁ * A₁ * r₂ + (1 / 2 : ℝ) * K₂ * A₁ / r₂) n₂Opt ∧
    ¬ IsMinOn (fun n₂ ↦ bejanTwoLevelTotalResistance K₀ K₁ K₂ A₁ κ₂ r₁ r₂ n₂)
      (Set.Icc 1 nMax) n₂Opt := by
  intro n₂Opt
  set c₂ : ℝ := (1 / 2 : ℝ) * K₁ * A₁ * r₂ + (1 / 2 : ℝ) * K₂ * A₁ / r₂
  have hc₂_pos : 0 < c₂ := by positivity
  have hfun_eq : (fun n₂ ↦ bejanTwoLevelTotalResistance K₀ K₁ K₂ A₁ κ₂ r₁ r₂ n₂) =
      fun n₂ ↦ ((1 / 4 : ℝ) * K₀ * A₁ * r₁ + (1 / 2 : ℝ) * K₁ * A₁ / r₁) +
        c₂ * n₂ + (κ₂ / 2) * (n₂ - n₂Opt) ^ 2 := by
    ext n₂
    dsimp [bejanTwoLevelTotalResistance, c₂, n₂Opt]
    ring
  have hderiv : HasDerivAt (fun n₂ ↦ bejanTwoLevelTotalResistance K₀ K₁ K₂ A₁ κ₂ r₁ r₂ n₂)
      c₂ n₂Opt := by
    rw [hfun_eq]
    have h1 := (hasDerivAt_id n₂Opt).const_mul c₂
    have h2 := (((hasDerivAt_id n₂Opt).sub_const n₂Opt).pow 2).const_mul (κ₂ / 2)
    have h3 := ((hasDerivAt_const n₂Opt
      ((1 / 4 : ℝ) * K₀ * A₁ * r₁ + (1 / 2 : ℝ) * K₁ * A₁ / r₁)).add h1).add h2
    have hfun_add : (fun n₂ : ℝ ↦ ((1 / 4 : ℝ) * K₀ * A₁ * r₁ + (1 / 2 : ℝ) * K₁ * A₁ / r₁) +
        c₂ * n₂ + (κ₂ / 2) * (n₂ - n₂Opt) ^ 2) =
        (((fun _ : ℝ ↦ (1 / 4 : ℝ) * K₀ * A₁ * r₁ + (1 / 2 : ℝ) * K₁ * A₁ / r₁) +
          (fun n₂ : ℝ ↦ c₂ * id n₂)) +
          (fun n₂ : ℝ ↦ (κ₂ / 2) * (id n₂ - n₂Opt) ^ 2)) := rfl
    rw [hfun_add]
    refine h3.congr_deriv ?_
    simp
  refine ⟨hderiv, fun hmin ↦ ?_⟩
  let δ : ℝ := min (n₂Opt - 1) (c₂ / κ₂)
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hc₂_pos hκ₂)
  have hmem : n₂Opt - δ ∈ Set.Icc 1 nMax :=
    ⟨by have := min_le_left (n₂Opt - 1) (c₂ / κ₂); linarith, by linarith⟩
  have hle : bejanTwoLevelTotalResistance K₀ K₁ K₂ A₁ κ₂ r₁ r₂ n₂Opt ≤
      bejanTwoLevelTotalResistance K₀ K₁ K₂ A₁ κ₂ r₁ r₂ (n₂Opt - δ) :=
    isMinOn_iff.mp hmin (n₂Opt - δ) hmem
  rw [congrFun hfun_eq n₂Opt, congrFun hfun_eq (n₂Opt - δ)] at hle
  have hδ_le : δ ≤ c₂ / κ₂ := min_le_right _ _
  have hκδ : δ * κ₂ ≤ c₂ := (le_div_iff₀ hκ₂).mp hδ_le
  have hdrop : -c₂ * δ + (κ₂ / 2) * (n₂Opt - δ - n₂Opt) ^ 2 < 0 := by
    have hsq : (n₂Opt - δ - n₂Opt) ^ 2 = δ ^ 2 := by ring
    rw [hsq]
    nlinarith
  linarith

/-- Formal refutation of the Section 3.4 sign-descent regime contraction claim
(`eq:sign_descent`, `paper_00-5.tex:2263-2268, 2328-2339`): on any open smooth regime $\Omega$
where a discontinuous sign-descent field $f$ takes a constant regime velocity $c \in \mathbb{R}^n$,
its Jacobian vanishes ($\nabla f(x) = 0$) and has Euclidean matrix measure $\mu(0) = 0$, violating
uniform contraction $\mu(\nabla f(x)) \le -\nu$ for every $\nu > 0$. -/
theorem signDescent_regime_jacobian_matrixMeasure_zero {n : ℕ}
    {Ω : Set (ArchSpace n)} (hΩ : IsOpen Ω) (c : ArchSpace n)
    {x : ArchSpace n} (hx : x ∈ Ω) :
    fderiv ℝ (Ω.indicator (fun _ ↦ c)) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) ∧
    euclideanMatrixMeasure (0 : Matrix (Fin n) (Fin n) ℝ) = 0 ∧
    ∀ nu > (0 : ℝ), ¬ euclideanMatrixMeasure (0 : Matrix (Fin n) (Fin n) ℝ) ≤ -nu := by
  have hev : Ω.indicator (fun _ ↦ c) =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.Eventually.mono (hΩ.mem_nhds hx) fun _ hy ↦ Set.indicator_of_mem hy (fun _ ↦ c)
  have hfderiv : fderiv ℝ (Ω.indicator (fun _ ↦ c)) x = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply c
  have hmu0 : euclideanMatrixMeasure (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
    euclideanMatrixMeasure_zero
  exact ⟨by simp [hfderiv], hmu0, fun nu hnu hle ↦ by linarith⟩

end Papers.arxiv_2603_06705

end
