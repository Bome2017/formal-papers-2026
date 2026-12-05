module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_25745.EuclideanEstimates
public import Papers.arxiv_2610_25745.HyperbolicEstimates

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2610_25745.ExhaustionODE

/-!
# Short-Time Uniqueness of the Combinatorial Calabi Flow

Proves short-time uniqueness of the Euclidean and hyperbolic combinatorial Calabi flows on
infinitely triangulated surfaces with uniformly bounded vertex degree under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_25745.calabiUniquenessConst`,
  `Papers.arxiv_2610_25745.calabiUniquenessConst_def`,
  `Papers.arxiv_2610_25745.calabiUniquenessConst_pos`,
  `Papers.arxiv_2610_25745.hyper_ratio_eq_four_D_cot`,
  `Papers.arxiv_2610_25745.four_D_cot_one_add_cot_sq_le_hyper_ratio`: explicit Lipschitz
  constant $C(\epsilon, D)$ and comparison between the Euclidean and hyperbolic curvature
  derivative variation bounds.
- `Papers.arxiv_2610_25745.euclidCurvatureFlowRHS_linf_lipschitz_of_delta0`,
  `Papers.arxiv_2610_25745.euclidCurvatureFlowRHS_linf_lipschitz`,
  `Papers.arxiv_2610_25745.hyperCurvatureFlowRHS_linf_lipschitz_of_delta0`,
  `Papers.arxiv_2610_25745.hyperCurvatureFlowRHS_linf_lipschitz`: uniform $L^\infty$ Lipschitz
  estimates for the Euclidean and hyperbolic Calabi flow operators (`rev:lipschitz`).
- `Papers.arxiv_2610_25745.euclidCalabiFlow_linfNorm_le_half_delta0`,
  `Papers.arxiv_2610_25745.hyperCalabiFlow_linfNorm_le_half_delta0`,
  `Papers.arxiv_2610_25745.euclidCalabiFlow_linfNorm_sub_le_integral`,
  `Papers.arxiv_2610_25745.hyperCalabiFlow_linfNorm_sub_le_integral`,
  `Papers.arxiv_2610_25745.euclidCalabiFlow_shortTime_unique`,
  `Papers.arxiv_2610_25745.hyperCalabiFlow_shortTime_unique`: `a priori` $L^\infty$ bootstrap,
  integral difference inequalities, and short-time uniqueness (`thm:VCLBF_uniqueness`).
- `Papers.arxiv_2610_25745.euclidCalabiFlow_linf_lipschitz_and_continuousInLInf`,
  `Papers.arxiv_2610_25745.hyperCalabiFlow_linf_lipschitz_and_continuousInLInf`,
  `Papers.arxiv_2610_25745.euclidCalabiFlow_shortTime_unique_of_nondegenerate`,
  `Papers.arxiv_2610_25745.hyperCalabiFlow_shortTime_unique_of_nondegenerate`: $L^\infty$ time
  continuity and short-time uniqueness under uniform interior-angle lower bounds along the flow.

## Source correspondence

Corresponds to Theorem `thm:VCLBF_uniqueness` in Section 1.2 and all of Section 4
(`rev:lipschitz`, `eq:calabi-uniqueness-constant`, the proof of `thm:VCLBF_uniqueness`, and the
closing remark on $L^\infty$ continuity from uniform angle lower bounds) of Yuerong Bian and
Xu Xu, *Combinatorial Calabi Flows on Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex
open Filter Metric Set Topology
open scoped ContDiff

section UniquenessSection

variable {V : Type*}

/-! ### 1. Uniqueness Constant and Algebraic Coefficient Comparison -/

/-- Explicit $L^\infty$ Lipschitz constant
$C(\epsilon, D) = 16 D^2 \cot^2(\epsilon / 2) +
(D + 2)\pi \frac{2 D \mathcal C_B(\epsilon / 2, D) + \mathcal C_A(\epsilon / 2, D)}
{\mathcal C_1(\epsilon / 2, D)}$
for the combinatorial Calabi flow operator in both Euclidean and hyperbolic background
geometries. -/
noncomputable def calabiUniquenessConst (ε : ℝ) (D : ℕ) : ℝ :=
  16 * (D : ℝ) ^ 2 * Real.cot (ε / 2) ^ 2 +
    ((D : ℝ) + 2) * Real.pi *
      ((2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D) / hyperC1 (ε / 2) D)

/-- Defining formula for `calabiUniquenessConst`. -/
theorem calabiUniquenessConst_def (ε : ℝ) (D : ℕ) :
    calabiUniquenessConst ε D =
      16 * (D : ℝ) ^ 2 * Real.cot (ε / 2) ^ 2 +
        ((D : ℝ) + 2) * Real.pi *
          ((2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D) / hyperC1 (ε / 2) D) := by
  rfl

/-- Strict positivity of `calabiUniquenessConst ε D` for `ε ∈ (0, π)` and `0 < D`. -/
theorem calabiUniquenessConst_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi)
    (hD : 0 < D) : 0 < calabiUniquenessConst ε D := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hpi2 : ε / 2 < Real.pi / 2 := by linarith
  have := cot_pos_of_pos_lt_pi_div_two hε2 hpi2
  have := hyperCB_pos hε2 hpi2 hD
  have := hyperCA_pos hε2 hpi2 hD
  have := hyperC1_pos hε2 hpi2 hD
  have : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have := Real.pi_pos
  rw [calabiUniquenessConst_def]
  positivity

private lemma hyperCB_div_hyperC1 {η : ℝ} {D : ℕ} (hη : 0 < η) (hpi : η < Real.pi / 2)
    (hD : 0 < D) :
    hyperCB η D / hyperC1 η D =
      2 * Real.cot η + (3 / 2 : ℝ) * (1 + Real.cot η ^ 2) *
        ((2 / Real.sin η ^ 2 + 1) * Real.cot η) := by
  have hc1 : hyperC1 η D ≠ 0 := (hyperC1_pos hη hpi hD).ne'
  have hnum : hyperCB η D =
      (2 * Real.cot η + (3 / 2 : ℝ) * (1 + Real.cot η ^ 2) *
        ((2 / Real.sin η ^ 2 + 1) * Real.cot η)) * hyperC1 η D := by
    rw [hyperCB_def, hyperC2_def]; ring
  rw [hnum, mul_div_cancel_right₀ _ hc1]

private lemma hyperCA_div_hyperC1 {η : ℝ} {D : ℕ} (hη : 0 < η) (hpi : η < Real.pi / 2)
    (hD : 0 < D) :
    hyperCA η D / hyperC1 η D =
      (D : ℝ) * (4 * Real.cot η + 3 * (1 + Real.cot η ^ 2) *
        ((2 / Real.sin η ^ 2 + 1) * Real.cot η)) := by
  have hc1 : hyperC1 η D ≠ 0 := (hyperC1_pos hη hpi hD).ne'
  have hnum : hyperCA η D =
      ((D : ℝ) * (4 * Real.cot η + 3 * (1 + Real.cot η ^ 2) *
        ((2 / Real.sin η ^ 2 + 1) * Real.cot η))) * hyperC1 η D := by
    rw [hyperCA_def, hyperC2_def]; ring
  rw [hnum, mul_div_cancel_right₀ _ hc1]

/-- Exact trigonometric simplification of the hyperbolic coefficient ratio
$(2 D \mathcal C_B(\epsilon / 2, D) + \mathcal C_A(\epsilon / 2, D)) /
\mathcal C_1(\epsilon / 2, D)$. -/
theorem hyper_ratio_eq_four_D_cot {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi)
    (hD : 0 < D) :
    (2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D) / hyperC1 (ε / 2) D =
      4 * (D : ℝ) * Real.cot (ε / 2) *
        (2 + (3 / 2 : ℝ) * (1 + Real.cot (ε / 2) ^ 2) *
          (2 / Real.sin (ε / 2) ^ 2 + 1)) := by
  have hc1 : hyperC1 (ε / 2) D ≠ 0 := (hyperC1_pos (half_pos hε) (by linarith) hD).ne'
  have hnum : 2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D =
      (4 * (D : ℝ) * Real.cot (ε / 2) *
        (2 + (3 / 2 : ℝ) * (1 + Real.cot (ε / 2) ^ 2) *
          (2 / Real.sin (ε / 2) ^ 2 + 1))) * hyperC1 (ε / 2) D := by
    rw [hyperCA_eq_two_mul_D_mul_hyperCB, hyperCB_def, hyperC2_def]
    ring
  rw [hnum, mul_div_cancel_right₀ _ hc1]

/-- The Euclidean curvature-derivative variation factor
$4 D \cot(\epsilon / 2) (1 + \cot^2(\epsilon / 2))$ is bounded above by the hyperbolic ratio
$(2 D \mathcal C_B(\epsilon / 2, D) + \mathcal C_A(\epsilon / 2, D)) /
\mathcal C_1(\epsilon / 2, D)$. -/
theorem four_D_cot_one_add_cot_sq_le_hyper_ratio {ε : ℝ} {D : ℕ}
    (hε : 0 < ε) (hpi : ε < Real.pi) (hD : 0 < D) :
    4 * (D : ℝ) * Real.cot (ε / 2) * (1 + Real.cot (ε / 2) ^ 2) ≤
      (2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D) / hyperC1 (ε / 2) D := by
  rw [hyper_ratio_eq_four_D_cot hε hpi hD]
  have hcot : 0 ≤ Real.cot (ε / 2) :=
    (cot_pos_of_pos_lt_pi_div_two (half_pos hε) (by linarith)).le
  have hfac : 0 ≤ 4 * (D : ℝ) * Real.cot (ε / 2) := by positivity
  have hinner : 1 + Real.cot (ε / 2) ^ 2 ≤
      2 + (3 / 2 : ℝ) * (1 + Real.cot (ε / 2) ^ 2) *
        (2 / Real.sin (ε / 2) ^ 2 + 1) := by
    have hprod : 0 ≤ (1 + Real.cot (ε / 2) ^ 2) * (2 / Real.sin (ε / 2) ^ 2) := by positivity
    have hid : 2 + (3 / 2 : ℝ) * (1 + Real.cot (ε / 2) ^ 2) *
          (2 / Real.sin (ε / 2) ^ 2 + 1) - (1 + Real.cot (ε / 2) ^ 2) =
        2 + (1 / 2 : ℝ) * (1 + Real.cot (ε / 2) ^ 2) +
          (3 / 2 : ℝ) * ((1 + Real.cot (ε / 2) ^ 2) * (2 / Real.sin (ε / 2) ^ 2)) := by ring
    linarith [sq_nonneg (Real.cot (ε / 2))]
  exact mul_le_mul_of_nonneg_left hinner hfac

/-! ### 2. Shared Segment-Variation and Bilinear Star Helpers -/

private lemma abs_sub_le_of_hasDerivWithinAt_Icc_unit {f f' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, |f' s| ≤ C) :
    |f 1 - f 0| ≤ C := by
  simpa using lipschitz_on_Icc_of_hasDerivWithinAt_bound hderiv hbound
    1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩

private lemma hasDerivWithinAt_segment (u v : V → ℝ) (s : ℝ) (r : V) :
    HasDerivWithinAt (fun τ ↦ (1 - τ) * v r + τ * u r) (u r - v r) (Icc 0 1) s := by
  have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (v r))
  have h2 := (hasDerivAt_id s).mul_const (u r)
  exact (h1.add h2).hasDerivWithinAt.congr_deriv (by ring)

private lemma hasDerivAt_cot_of_sin_ne_zero {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-(1 / Real.sin x ^ 2)) x := by
  rw [show Real.cot = fun y ↦ Real.cos y / Real.sin y from funext Real.cot_eq_cos_div_sin]
  refine ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx).congr_deriv ?_
  field_simp
  linarith [Real.sin_sq_add_cos_sq x]

private lemma abs_bilinear_star_sub_le {ι : Type*} [Fintype ι]
    (a₁ a₂ b₁ b₂ : ℝ) (f₁ f₂ g₁ g₂ : ι → ℝ) {CK CdK ΔK ΔdK : ℝ}
    (hCK : 0 ≤ CK) (hΔK : 0 ≤ ΔK)
    (hb₁ : |b₁| ≤ CK) (hg₁ : ∀ j, |g₁ j| ≤ CK)
    (hdb : |b₁ - b₂| ≤ ΔK) (hdg : ∀ j, |g₁ j - g₂ j| ≤ ΔK)
    (hdK₂ : |a₂| + ∑ j, |f₂ j| ≤ CdK)
    (hddK : |a₁ - a₂| + ∑ j, |f₁ j - f₂ j| ≤ ΔdK) :
    |(-a₁ * b₁ - ∑ j, f₁ j * g₁ j) - (-a₂ * b₂ - ∑ j, f₂ j * g₂ j)| ≤
      CK * ΔdK + CdK * ΔK := by
  have hsplit : (-a₁ * b₁ - ∑ j, f₁ j * g₁ j) - (-a₂ * b₂ - ∑ j, f₂ j * g₂ j) =
      -((a₁ - a₂) * b₁ + ∑ j, (f₁ j - f₂ j) * g₁ j) -
        (a₂ * (b₁ - b₂) + ∑ j, f₂ j * (g₁ j - g₂ j)) := by
    have hsum : (∑ j, f₁ j * g₁ j) - (∑ j, f₂ j * g₂ j) =
        (∑ j, (f₁ j - f₂ j) * g₁ j) + ∑ j, f₂ j * (g₁ j - g₂ j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have ht1a : |(a₁ - a₂) * b₁| ≤ |a₁ - a₂| * CK := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _)
  have ht1b : |∑ j, (f₁ j - f₂ j) * g₁ j| ≤ (∑ j, |f₁ j - f₂ j|) * CK := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg₁ j) (abs_nonneg _)
  have ht1 : |(a₁ - a₂) * b₁ + ∑ j, (f₁ j - f₂ j) * g₁ j| ≤ CK * ΔdK := by
    have hadd := (abs_add_le _ _).trans (add_le_add ht1a ht1b)
    have hmul := mul_le_mul_of_nonneg_right hddK hCK
    linarith
  have ht2a : |a₂ * (b₁ - b₂)| ≤ |a₂| * ΔK := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdb (abs_nonneg _)
  have ht2b : |∑ j, f₂ j * (g₁ j - g₂ j)| ≤ (∑ j, |f₂ j|) * ΔK := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdg j) (abs_nonneg _)
  have ht2 : |a₂ * (b₁ - b₂) + ∑ j, f₂ j * (g₁ j - g₂ j)| ≤ CdK * ΔK := by
    have hadd := (abs_add_le _ _).trans (add_le_add ht2a ht2b)
    have hmul := mul_le_mul_of_nonneg_right hdK₂ hΔK
    linarith
  rw [hsplit]
  have habs := abs_sub
    (-((a₁ - a₂) * b₁ + ∑ j, (f₁ j - f₂ j) * g₁ j))
    (a₂ * (b₁ - b₂) + ∑ j, f₂ j * (g₁ j - g₂ j))
  rw [abs_neg] at habs
  linarith

/-! ### 3. Uniform $L^\infty$ Lipschitz Estimate for the Flow Operator -/

/-- General threshold form of the Euclidean right-hand-side Lipschitz estimate: for any
`δ₀ : ℝ` such that `‖w‖_{L^∞} ≤ δ₀` implies `w * l₀` is an `(ε / 2)`-uniformly nondegenerate
PL metric, the Euclidean Calabi flow operator satisfies
`‖F(u) - F(v)‖_{L^∞} ≤ calabiUniquenessConst ε D * ‖u - v‖_{L^∞}` whenever
`‖u‖_{L^∞}, ‖v‖_{L^∞} ≤ δ₀`. -/
theorem euclidCurvatureFlowRHS_linf_lipschitz_of_delta0 {T : AbstractSimplicialComplex V}
    {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {ε δ₀ : ℝ}
    (hδ₀_nd : ∀ w : V → ℝ, IsLInfBounded w → linfNorm w ≤ δ₀ →
      IsPLMetric T (conformalScale w l₀) ∧
        IsUniformlyNondegenerate T (conformalScale w l₀) (ε / 2))
    {u v : V → ℝ} (hu_bdd : IsLInfBounded u) (hv_bdd : IsLInfBounded v)
    (hu_norm : linfNorm u ≤ δ₀) (hv_norm : linfNorm v ≤ δ₀) :
    IsLInfBounded (fun i ↦ euclidCurvatureFlowRHS T l₀ u i - euclidCurvatureFlowRHS T l₀ v i) ∧
      linfNorm (fun i ↦ euclidCurvatureFlowRHS T l₀ u i - euclidCurvatureFlowRHS T l₀ v i) ≤
        calabiUniquenessConst ε D * linfNorm (fun i ↦ u i - v i) := by
  classical
  have : Nonempty V := hT.nonempty
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  let h : V → ℝ := fun r ↦ u r - v r
  let H : ℝ := linfNorm h
  have hh_bdd : IsLInfBounded h := hu_bdd.sub hv_bdd
  have hH_nn : 0 ≤ H := linfNorm_nonneg hh_bdd
  have hh_le : ∀ r : V, |h r| ≤ H := fun r ↦ abs_le_linfNorm hh_bdd r
  let w : ℝ → V → ℝ := fun s r ↦ (1 - s) * v r + s * u r
  have hw0 : w 0 = v := by ext r; simp [w]
  have hw1 : w 1 = u := by ext r; simp [w]
  have hw_bdd : ∀ s ∈ Icc (0 : ℝ) 1, IsLInfBounded (w s) := fun s _ ↦
    (hv_bdd.smul (1 - s)).add (hu_bdd.smul s)
  have hw_norm : ∀ s ∈ Icc (0 : ℝ) 1, linfNorm (w s) ≤ δ₀ := fun s hs ↦ by
    have hconv := linfNorm_convex_combo_le hu_bdd hv_bdd hs.1 hs.2
    have h1 : (1 - s) * linfNorm v ≤ (1 - s) * δ₀ :=
      mul_le_mul_of_nonneg_left hv_norm (sub_nonneg.mpr hs.2)
    have h2 : s * linfNorm u ≤ s * δ₀ := mul_le_mul_of_nonneg_left hu_norm hs.1
    linarith
  have hw_nd : ∀ s ∈ Icc (0 : ℝ) 1,
      IsPLMetric T (conformalScale (w s) l₀) ∧
        IsUniformlyNondegenerate T (conformalScale (w s) l₀) (ε / 2) :=
    fun s hs ↦ hδ₀_nd (w s) (hw_bdd s hs) (hw_norm s hs)
  obtain ⟨hl_u, hnd_u⟩ := hδ₀_nd u hu_bdd hu_norm
  obtain ⟨hl_v, hnd_v⟩ := hδ₀_nd v hv_bdd hv_norm
  have hε2 : 0 < ε / 2 := hnd_u.1
  have hε : 0 < ε := by linarith
  have hpi3 : ε / 2 ≤ Real.pi / 3 := hT.epsilon_le_pi_div_three hl_u hnd_u
  have hpi : ε < Real.pi := by linarith [Real.pi_pos]
  have hcot_nn : 0 ≤ Real.cot (ε / 2) :=
    (cot_pos_of_pos_lt_pi_div_two hε2 (by linarith [Real.pi_pos])).le
  have hK_diff : ∀ x : V,
      |discreteCurvature T (conformalScale u l₀) x -
          discreteCurvature T (conformalScale v l₀) x| ≤
        4 * (D : ℝ) * Real.cot (ε / 2) * H := fun x ↦ by
    have hder : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ discreteCurvature T (conformalScale (w τ) l₀) x)
          (euclidCurvatureTimeDeriv T l₀ (w s) h x) (Icc 0 1) s := fun s hs ↦
      (hasDerivWithinAt_discreteCurvature_conformalScale' hl₀.symm (hT.linkCycle x)
        (isStarAdmissible_of_isPLMetric hl₀ (hw_nd s hs).1 x)
        (hasDerivWithinAt_segment u v s x)
        (fun j _ ↦ hasDerivWithinAt_segment u v s j)).congr_deriv
        (by rw [euclidCurvatureTimeDeriv_apply])
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
        |euclidCurvatureTimeDeriv T l₀ (w s) h x| ≤
          4 * (D : ℝ) * Real.cot (ε / 2) * H := fun s hs ↦ by
      have h2 := abs_euclidCurvatureTimeDeriv_le hT l₀ (hw_nd s hs).1 (hw_nd s hs).2
        (hh_le x) (fun j _ ↦ hh_le j)
      have hnonneg : 0 ≤ 2 * (D : ℝ) * Real.cot (ε / 2) * H := by positivity
      linarith
    simpa [hw1, hw0] using abs_sub_le_of_hasDerivWithinAt_Icc_unit hder hbd
  have hdK_off : ∀ i j : V, T.oneSkeleton.Adj i j →
      |euclidCurvatureDeriv T l₀ u i j - euclidCurvatureDeriv T l₀ v i j| ≤
        2 * Real.cot (ε / 2) * (1 + Real.cot (ε / 2) ^ 2) * H := fun i j hij ↦ by
    obtain ⟨k₁, k₂, hne, hopp⟩ := hT.exists_two_opp hij
    have hcot_der : ∀ (k : V) (htri : IsTriangle T i j k) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1),
        HasDerivWithinAt (fun τ ↦ Real.cot (triAngle (conformalScale (w τ) l₀) k i j))
          (-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k i j) ^ 2) *
            euclidTriAngleTimeDeriv l₀ (w s) h k i j) (Icc 0 1) s ∧
        |-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k i j) ^ 2) *
            euclidTriAngleTimeDeriv l₀ (w s) h k i j| ≤
          2 * Real.cot (ε / 2) * (1 + Real.cot (ε / 2) ^ 2) * H := by
      intro k htri s hs
      obtain ⟨h1, h2, h3, hadm_k⟩ :=
        (isStarAdmissible_iff.mp (isStarAdmissible_of_isPLMetric hl₀ (hw_nd s hs).1 k))
          i j htri.rot'
      have hθ := (hasDerivWithinAt_triAngle_conformalScale hl₀.symm h1 h2 h3 hadm_k
        (hasDerivWithinAt_segment u v s k) (hasDerivWithinAt_segment u v s i)
        (hasDerivWithinAt_segment u v s j)).congr_deriv
        (by rw [← euclidTriAngleTimeDeriv_apply l₀ (w s) h k i j])
      have hsin : Real.sin (triAngle (conformalScale (w s) l₀) k i j) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi
          (triAngle_pos (hw_nd s hs).1 htri.rot')
          (triAngle_lt_pi (hw_nd s hs).1 htri.rot')).ne'
      have hcot_d := HasDerivAt.comp_hasDerivWithinAt s
        (hasDerivAt_cot_of_sin_ne_zero hsin) hθ
      refine ⟨hcot_d, ?_⟩
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      have h1s := one_div_sin_sq_triAngle_le (hw_nd s hs).1 (hw_nd s hs).2 htri.rot'
      have hθ_bd := abs_euclidTriAngleTimeDeriv_le hT l₀ (hw_nd s hs).1 htri.rot'
        (hw_nd s hs).2 (hh_le k) (hh_le i) (hh_le j)
      exact (mul_le_mul h1s hθ_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have htri1 : IsTriangle T i j k₁ := (hopp k₁).mpr (Or.inl rfl)
    have htri2 : IsTriangle T i j k₂ := (hopp k₂).mpr (Or.inr rfl)
    have hder : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ euclidCurvatureDeriv T l₀ (w τ) i j)
          (-(1 / 2 : ℝ) *
            ((-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k₁ i j) ^ 2) *
                euclidTriAngleTimeDeriv l₀ (w s) h k₁ i j) +
              (-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k₂ i j) ^ 2) *
                euclidTriAngleTimeDeriv l₀ (w s) h k₂ i j))) (Icc 0 1) s := by
      intro s hs
      have hsum := ((hcot_der k₁ htri1 s hs).1.add (hcot_der k₂ htri2 s hs).1).const_mul
        (-(1 / 2 : ℝ))
      have hfun : (fun τ ↦ euclidCurvatureDeriv T l₀ (w τ) i j) = fun τ ↦
          -(1 / 2 : ℝ) * (Real.cot (triAngle (conformalScale (w τ) l₀) k₁ i j) +
            Real.cot (triAngle (conformalScale (w τ) l₀) k₂ i j)) :=
        funext fun τ ↦ euclidCurvatureDeriv_offDiag_two_opp T l₀ (w τ) hij hne hopp
      rwa [hfun]
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
        |-(1 / 2 : ℝ) *
          ((-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k₁ i j) ^ 2) *
              euclidTriAngleTimeDeriv l₀ (w s) h k₁ i j) +
            (-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k₂ i j) ^ 2) *
              euclidTriAngleTimeDeriv l₀ (w s) h k₂ i j))| ≤
          2 * Real.cot (ε / 2) * (1 + Real.cot (ε / 2) ^ 2) * H := by
      intro s hs
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le
        (-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k₁ i j) ^ 2) *
          euclidTriAngleTimeDeriv l₀ (w s) h k₁ i j)
        (-(1 / Real.sin (triAngle (conformalScale (w s) l₀) k₂ i j) ^ 2) *
          euclidTriAngleTimeDeriv l₀ (w s) h k₂ i j),
        (hcot_der k₁ htri1 s hs).2, (hcot_der k₂ htri2 s hs).2]
    simpa [hw1, hw0] using abs_sub_le_of_hasDerivWithinAt_Icc_unit hder hbd
  have hpointwise : ∀ i : V,
      |euclidCurvatureFlowRHS T l₀ u i - euclidCurvatureFlowRHS T l₀ v i| ≤
        calabiUniquenessConst ε D * H := fun i ↦ by
    let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
    have hsum_adj : ∑ j : {j : V // T.oneSkeleton.Adj i j},
          |euclidCurvatureDeriv T l₀ u i j.1 - euclidCurvatureDeriv T l₀ v i j.1| ≤
        (D : ℝ) * (2 * Real.cot (ε / 2) * (1 + Real.cot (ε / 2) ^ 2) * H) := by
      have h := hT.finsum_adj_le i
        (fun j ↦ |euclidCurvatureDeriv T l₀ u i j - euclidCurvatureDeriv T l₀ v i j|)
        (by positivity) (fun j hij ↦ hdK_off i j hij) (fun _ _ ↦ abs_nonneg _)
      rwa [finsum_eq_sum_of_fintype] at h
    have hdiag_diff : |euclidCurvatureDeriv T l₀ u i i - euclidCurvatureDeriv T l₀ v i i| ≤
        ∑ j : {j : V // T.oneSkeleton.Adj i j},
          |euclidCurvatureDeriv T l₀ u i j.1 - euclidCurvatureDeriv T l₀ v i j.1| := by
      have h0u := euclidCurvatureDeriv_sum_eq_zero (hT.linkCycle i) l₀ u
      have h0v := euclidCurvatureDeriv_sum_eq_zero (hT.linkCycle i) l₀ v
      rw [finsum_eq_sum_of_fintype] at h0u h0v
      have heq : euclidCurvatureDeriv T l₀ u i i - euclidCurvatureDeriv T l₀ v i i =
          -∑ j : {j : V // T.oneSkeleton.Adj i j},
            (euclidCurvatureDeriv T l₀ u i j.1 - euclidCurvatureDeriv T l₀ v i j.1) := by
        rw [Finset.sum_sub_distrib]; linarith
      rw [heq, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hddK : |euclidCurvatureDeriv T l₀ u i i - euclidCurvatureDeriv T l₀ v i i| +
          ∑ j : {j : V // T.oneSkeleton.Adj i j},
            |euclidCurvatureDeriv T l₀ u i j.1 - euclidCurvatureDeriv T l₀ v i j.1| ≤
        ((2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D) / hyperC1 (ε / 2) D) * H := by
      have h1 : |euclidCurvatureDeriv T l₀ u i i - euclidCurvatureDeriv T l₀ v i i| +
            ∑ j : {j : V // T.oneSkeleton.Adj i j},
              |euclidCurvatureDeriv T l₀ u i j.1 - euclidCurvatureDeriv T l₀ v i j.1| ≤
          (4 * (D : ℝ) * Real.cot (ε / 2) * (1 + Real.cot (ε / 2) ^ 2)) * H := by
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right
        (four_D_cot_one_add_cot_sq_le_hyper_ratio hε hpi hD) hH_nn)
    have hdK_v : |euclidCurvatureDeriv T l₀ v i i| +
          ∑ j : {j : V // T.oneSkeleton.Adj i j}, |euclidCurvatureDeriv T l₀ v i j.1| ≤
        4 * (D : ℝ) * Real.cot (ε / 2) := by
      have hv_bd := (euclidCurvatureDeriv_bounds hT l₀ hl_v hnd_v).2.2 i
      rw [finsum_eq_sum_of_fintype] at hv_bd
      have hnn : 0 ≤ 2 * (D : ℝ) * Real.cot (ε / 2) := by positivity
      linarith
    rw [euclidCurvatureFlowRHS_eq_neg_sum_deriv (hT.linkCycle i) l₀ u,
      euclidCurvatureFlowRHS_eq_neg_sum_deriv (hT.linkCycle i) l₀ v,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hbilin := abs_bilinear_star_sub_le
      (euclidCurvatureDeriv T l₀ u i i) (euclidCurvatureDeriv T l₀ v i i)
      (discreteCurvature T (conformalScale u l₀) i)
      (discreteCurvature T (conformalScale v l₀) i)
      (fun j : {j : V // T.oneSkeleton.Adj i j} ↦ euclidCurvatureDeriv T l₀ u i j.1)
      (fun j ↦ euclidCurvatureDeriv T l₀ v i j.1)
      (fun j ↦ discreteCurvature T (conformalScale u l₀) j.1)
      (fun j ↦ discreteCurvature T (conformalScale v l₀) j.1)
      (by have := Real.pi_pos; positivity) (by positivity)
      (abs_discreteCurvature_le hT hl_u i)
      (fun j ↦ abs_discreteCurvature_le hT hl_u j.1)
      (hK_diff i) (fun j ↦ hK_diff j.1) hdK_v hddK
    rw [calabiUniquenessConst_def]
    linarith
  exact ⟨isLInfBounded_of_forall_abs_le hpointwise, linfNorm_le_of_forall_abs_le hpointwise⟩

/-- Uniform $L^\infty$ Lipschitz estimate for the Euclidean Calabi flow operator on the
explicit stability ball `‖u‖_{L^∞}, ‖v‖_{L^∞} ≤ euclidDelta0 ε`. -/
theorem euclidCurvatureFlowRHS_linf_lipschitz {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε) {u v : V → ℝ}
    (hu_bdd : IsLInfBounded u) (hv_bdd : IsLInfBounded v)
    (hu_norm : linfNorm u ≤ euclidDelta0 ε) (hv_norm : linfNorm v ≤ euclidDelta0 ε) :
    IsLInfBounded (fun i ↦ euclidCurvatureFlowRHS T l₀ u i - euclidCurvatureFlowRHS T l₀ v i) ∧
      linfNorm (fun i ↦ euclidCurvatureFlowRHS T l₀ u i - euclidCurvatureFlowRHS T l₀ v i) ≤
        calabiUniquenessConst ε D * linfNorm (fun i ↦ u i - v i) :=
  euclidCurvatureFlowRHS_linf_lipschitz_of_delta0 hT hl₀
    (fun _ hw_bdd hw_norm ↦ isUniformlyNondegenerate_conformalScale_of_linfNorm_le
      hl₀ hnd hw_bdd hw_norm)
    hu_bdd hv_bdd hu_norm hv_norm

/-- General threshold form of the hyperbolic right-hand-side Lipschitz estimate: for any
`δ₀ : ℝ` such that `‖w‖_{L^∞} ≤ δ₀` implies `w * d₀` is an `(ε / 2)`-uniformly nondegenerate
PH metric, the hyperbolic Calabi flow operator satisfies
`‖F(u) - F(v)‖_{L^∞} ≤ calabiUniquenessConst ε D * ‖u - v‖_{L^∞}` whenever
`‖u‖_{L^∞}, ‖v‖_{L^∞} ≤ δ₀`. -/
theorem hyperCurvatureFlowRHS_linf_lipschitz_of_delta0 {T : AbstractSimplicialComplex V}
    {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε δ₀ : ℝ}
    (hδ₀_nd : ∀ w : V → ℝ, IsLInfBounded w → linfNorm w ≤ δ₀ →
      IsPHMetric T (hyperConformalScale w d₀) ∧
        IsPHUniformlyNondegenerate T (hyperConformalScale w d₀) (ε / 2))
    {u v : V → ℝ} (hu_bdd : IsLInfBounded u) (hv_bdd : IsLInfBounded v)
    (hu_norm : linfNorm u ≤ δ₀) (hv_norm : linfNorm v ≤ δ₀) :
    IsLInfBounded (fun i ↦ hyperCurvatureFlowRHS T d₀ u i - hyperCurvatureFlowRHS T d₀ v i) ∧
      linfNorm (fun i ↦ hyperCurvatureFlowRHS T d₀ u i - hyperCurvatureFlowRHS T d₀ v i) ≤
        calabiUniquenessConst ε D * linfNorm (fun i ↦ u i - v i) := by
  classical
  have : Nonempty V := hT.nonempty
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  let h : V → ℝ := fun r ↦ u r - v r
  let H : ℝ := linfNorm h
  have hh_bdd : IsLInfBounded h := hu_bdd.sub hv_bdd
  have hH_nn : 0 ≤ H := linfNorm_nonneg hh_bdd
  have hh_le : ∀ r : V, |h r| ≤ H := fun r ↦ abs_le_linfNorm hh_bdd r
  let w : ℝ → V → ℝ := fun s r ↦ (1 - s) * v r + s * u r
  have hw0 : w 0 = v := by ext r; simp [w]
  have hw1 : w 1 = u := by ext r; simp [w]
  have hw_bdd : ∀ s ∈ Icc (0 : ℝ) 1, IsLInfBounded (w s) := fun s _ ↦
    (hv_bdd.smul (1 - s)).add (hu_bdd.smul s)
  have hw_norm : ∀ s ∈ Icc (0 : ℝ) 1, linfNorm (w s) ≤ δ₀ := fun s hs ↦ by
    have hconv := linfNorm_convex_combo_le hu_bdd hv_bdd hs.1 hs.2
    have h1 : (1 - s) * linfNorm v ≤ (1 - s) * δ₀ :=
      mul_le_mul_of_nonneg_left hv_norm (sub_nonneg.mpr hs.2)
    have h2 : s * linfNorm u ≤ s * δ₀ := mul_le_mul_of_nonneg_left hu_norm hs.1
    linarith
  have hw_nd : ∀ s ∈ Icc (0 : ℝ) 1,
      IsPHMetric T (hyperConformalScale (w s) d₀) ∧
        IsPHUniformlyNondegenerate T (hyperConformalScale (w s) d₀) (ε / 2) :=
    fun s hs ↦ hδ₀_nd (w s) (hw_bdd s hs) (hw_norm s hs)
  obtain ⟨hd_u, hnd_u⟩ := hδ₀_nd u hu_bdd hu_norm
  obtain ⟨hd_v, hnd_v⟩ := hδ₀_nd v hv_bdd hv_norm
  have hε2 : 0 < ε / 2 := (isPHUniformlyNondegenerate_iff.mp hnd_u).1
  have hpi3 : ε / 2 < Real.pi / 3 := hyper_epsilon_lt_pi_div_three hT hd_u hnd_u
  have hpi2 : ε / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcot_nn : 0 ≤ Real.cot (ε / 2) := (cot_pos_of_pos_lt_pi_div_two hε2 hpi2).le
  have hCB_c1_nn : 0 ≤ hyperCB (ε / 2) D / hyperC1 (ε / 2) D :=
    div_nonneg (hyperCB_pos hε2 hpi2 hD).le (hyperC1_pos hε2 hpi2 hD).le
  have hK_diff : ∀ x : V,
      |hyperCurvature T (hyperConformalScale u d₀) x -
          hyperCurvature T (hyperConformalScale v d₀) x| ≤
        4 * (D : ℝ) * Real.cot (ε / 2) * H := fun x ↦ by
    have hder : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ hyperCurvature T (hyperConformalScale (w τ) d₀) x)
          (hyperCurvatureTimeDeriv T d₀ (w s) h x) (Icc 0 1) s := fun s hs ↦
      (hasDerivWithinAt_hyperCurvature_conformalScale' hT hd₀
        (isHyperStarAdmissible_of_isPHMetric hd₀ (hw_nd s hs).1 x)
        (hasDerivWithinAt_segment u v s x)
        (fun j _ ↦ hasDerivWithinAt_segment u v s j)).congr_deriv
        (by rw [hyperCurvatureTimeDeriv_apply])
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
        |hyperCurvatureTimeDeriv T d₀ (w s) h x| ≤
          4 * (D : ℝ) * Real.cot (ε / 2) * H := fun s hs ↦
      abs_hyperCurvatureTimeDeriv_le hT d₀ (hw_nd s hs).1 (hw_nd s hs).2
        (hh_le x) (fun j _ ↦ hh_le j)
    simpa [hw1, hw0] using abs_sub_le_of_hasDerivWithinAt_Icc_unit hder hbd
  have hB_diff : ∀ i j : V, T.oneSkeleton.Adj i j →
      |hyperEdgeWeightB T (hyperConformalScale u d₀) i j -
          hyperEdgeWeightB T (hyperConformalScale v d₀) i j| ≤
        (hyperCB (ε / 2) D / hyperC1 (ε / 2) D) * H := fun i j hij ↦ by
    have hder : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ hyperEdgeWeightB T (hyperConformalScale (w τ) d₀) i j)
          (hyperEdgeWeightBTimeDeriv T d₀ (w s) h i j) (Icc 0 1) s := fun s hs ↦
      hasDerivWithinAt_hyperEdgeWeightB hT d₀ (hw_nd s hs).1
        (hasDerivWithinAt_segment u v s i) (hasDerivWithinAt_segment u v s j)
        (fun k _ ↦ hasDerivWithinAt_segment u v s k)
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
        |hyperEdgeWeightBTimeDeriv T d₀ (w s) h i j| ≤
          (hyperCB (ε / 2) D / hyperC1 (ε / 2) D) * H := fun s hs ↦ by
      rw [hyperCB_div_hyperC1 hε2 hpi2 hD]
      exact abs_hyperEdgeWeightBTimeDeriv_le hT d₀ hij (hw_nd s hs).1 (hw_nd s hs).2
        (hh_le i) (hh_le j) (fun k _ ↦ hh_le k)
    simpa [hw1, hw0] using abs_sub_le_of_hasDerivWithinAt_Icc_unit hder hbd
  have hA_diff : ∀ i : V,
      |hyperAreaWeightA T (hyperConformalScale u d₀) i -
          hyperAreaWeightA T (hyperConformalScale v d₀) i| ≤
        (hyperCA (ε / 2) D / hyperC1 (ε / 2) D) * H := fun i ↦ by
    have hder : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ hyperAreaWeightA T (hyperConformalScale (w τ) d₀) i)
          (hyperAreaWeightATimeDeriv T d₀ (w s) h i) (Icc 0 1) s := fun s hs ↦
      hasDerivWithinAt_hyperAreaWeightA hT d₀ (hw_nd s hs).1
        (hasDerivWithinAt_segment u v s i)
        (fun j _ ↦ hasDerivWithinAt_segment u v s j)
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
        |hyperAreaWeightATimeDeriv T d₀ (w s) h i| ≤
          (hyperCA (ε / 2) D / hyperC1 (ε / 2) D) * H := fun s hs ↦ by
      rw [hyperCA_div_hyperC1 hε2 hpi2 hD]
      exact abs_hyperAreaWeightATimeDeriv_le hT d₀ (hw_nd s hs).1 (hw_nd s hs).2
        (hh_le i) (fun j _ ↦ hh_le j)
    simpa [hw1, hw0] using abs_sub_le_of_hasDerivWithinAt_Icc_unit hder hbd
  have hpointwise : ∀ i : V,
      |hyperCurvatureFlowRHS T d₀ u i - hyperCurvatureFlowRHS T d₀ v i| ≤
        calabiUniquenessConst ε D * H := fun i ↦ by
    let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
    have hsum_B : ∑ j : {j : V // T.oneSkeleton.Adj i j},
          |hyperEdgeWeightB T (hyperConformalScale u d₀) i j.1 -
            hyperEdgeWeightB T (hyperConformalScale v d₀) i j.1| ≤
        (D : ℝ) * ((hyperCB (ε / 2) D / hyperC1 (ε / 2) D) * H) := by
      have h := hT.finsum_adj_le i
        (fun j ↦ |hyperEdgeWeightB T (hyperConformalScale u d₀) i j -
          hyperEdgeWeightB T (hyperConformalScale v d₀) i j|)
        (mul_nonneg hCB_c1_nn hH_nn) (fun j hij ↦ hB_diff i j hij) (fun _ _ ↦ abs_nonneg _)
      rwa [finsum_eq_sum_of_fintype] at h
    have hoff_sum : ∑ j : {j : V // T.oneSkeleton.Adj i j},
          |hyperCurvatureDeriv T d₀ u i j.1 - hyperCurvatureDeriv T d₀ v i j.1| =
        ∑ j : {j : V // T.oneSkeleton.Adj i j},
          |hyperEdgeWeightB T (hyperConformalScale u d₀) i j.1 -
            hyperEdgeWeightB T (hyperConformalScale v d₀) i j.1| :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hyperCurvatureDeriv_offDiag T d₀ u j.2, hyperCurvatureDeriv_offDiag T d₀ v j.2]
        simpa [sub_eq_add_neg, add_comm] using
          abs_neg (hyperEdgeWeightB T (hyperConformalScale u d₀) i j.1 -
            hyperEdgeWeightB T (hyperConformalScale v d₀) i j.1)
    have hdiag_diff : |hyperCurvatureDeriv T d₀ u i i - hyperCurvatureDeriv T d₀ v i i| ≤
        (∑ j : {j : V // T.oneSkeleton.Adj i j},
          |hyperEdgeWeightB T (hyperConformalScale u d₀) i j.1 -
            hyperEdgeWeightB T (hyperConformalScale v d₀) i j.1|) +
          |hyperAreaWeightA T (hyperConformalScale u d₀) i -
            hyperAreaWeightA T (hyperConformalScale v d₀) i| := by
      rw [hyperCurvatureDeriv_diag, hyperCurvatureDeriv_diag,
        finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      have heq : ((∑ k : {k : V // T.oneSkeleton.Adj i k},
              hyperEdgeWeightB T (hyperConformalScale u d₀) i k.1) +
            hyperAreaWeightA T (hyperConformalScale u d₀) i) -
          ((∑ k : {k : V // T.oneSkeleton.Adj i k},
              hyperEdgeWeightB T (hyperConformalScale v d₀) i k.1) +
            hyperAreaWeightA T (hyperConformalScale v d₀) i) =
          (∑ k : {k : V // T.oneSkeleton.Adj i k},
            (hyperEdgeWeightB T (hyperConformalScale u d₀) i k.1 -
              hyperEdgeWeightB T (hyperConformalScale v d₀) i k.1)) +
          (hyperAreaWeightA T (hyperConformalScale u d₀) i -
            hyperAreaWeightA T (hyperConformalScale v d₀) i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    have hddK : |hyperCurvatureDeriv T d₀ u i i - hyperCurvatureDeriv T d₀ v i i| +
          ∑ j : {j : V // T.oneSkeleton.Adj i j},
            |hyperCurvatureDeriv T d₀ u i j.1 - hyperCurvatureDeriv T d₀ v i j.1| ≤
        ((2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D) / hyperC1 (ε / 2) D) * H := by
      rw [hoff_sum]
      have hAi := hA_diff i
      have hratio : 2 * ((D : ℝ) * ((hyperCB (ε / 2) D / hyperC1 (ε / 2) D) * H)) +
            (hyperCA (ε / 2) D / hyperC1 (ε / 2) D) * H =
          ((2 * (D : ℝ) * hyperCB (ε / 2) D + hyperCA (ε / 2) D) / hyperC1 (ε / 2) D) * H := by
        ring
      linarith
    have hdK_v : |hyperCurvatureDeriv T d₀ v i i| +
          ∑ j : {j : V // T.oneSkeleton.Adj i j}, |hyperCurvatureDeriv T d₀ v i j.1| ≤
        4 * (D : ℝ) * Real.cot (ε / 2) := by
      have hv_bd := (hyperCurvatureDeriv_bounds hT hd₀ hd_v hnd_v).2.2.2 i
      rwa [finsum_eq_sum_of_fintype] at hv_bd
    rw [hyperCurvatureFlowRHS_eq_neg_sum_deriv hT d₀ u i,
      hyperCurvatureFlowRHS_eq_neg_sum_deriv hT d₀ v i,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hbilin := abs_bilinear_star_sub_le
      (hyperCurvatureDeriv T d₀ u i i) (hyperCurvatureDeriv T d₀ v i i)
      (hyperCurvature T (hyperConformalScale u d₀) i)
      (hyperCurvature T (hyperConformalScale v d₀) i)
      (fun j : {j : V // T.oneSkeleton.Adj i j} ↦ hyperCurvatureDeriv T d₀ u i j.1)
      (fun j ↦ hyperCurvatureDeriv T d₀ v i j.1)
      (fun j ↦ hyperCurvature T (hyperConformalScale u d₀) j.1)
      (fun j ↦ hyperCurvature T (hyperConformalScale v d₀) j.1)
      (by have := Real.pi_pos; positivity) (by positivity)
      (abs_hyperCurvature_le hT hd_u i)
      (fun j ↦ abs_hyperCurvature_le hT hd_u j.1)
      (hK_diff i) (fun j ↦ hK_diff j.1) hdK_v hddK
    rw [calabiUniquenessConst_def]
    linarith
  exact ⟨isLInfBounded_of_forall_abs_le hpointwise, linfNorm_le_of_forall_abs_le hpointwise⟩

/-- Uniform $L^\infty$ Lipschitz estimate for the hyperbolic Calabi flow operator on the
explicit stability ball `‖u‖_{L^∞}, ‖v‖_{L^∞} ≤ hyperDelta0 ε`. -/
theorem hyperCurvatureFlowRHS_linf_lipschitz {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε) {u v : V → ℝ}
    (hu_bdd : IsLInfBounded u) (hv_bdd : IsLInfBounded v)
    (hu_norm : linfNorm u ≤ hyperDelta0 ε) (hv_norm : linfNorm v ≤ hyperDelta0 ε) :
    IsLInfBounded (fun i ↦ hyperCurvatureFlowRHS T d₀ u i - hyperCurvatureFlowRHS T d₀ v i) ∧
      linfNorm (fun i ↦ hyperCurvatureFlowRHS T d₀ u i - hyperCurvatureFlowRHS T d₀ v i) ≤
        calabiUniquenessConst ε D * linfNorm (fun i ↦ u i - v i) :=
  hyperCurvatureFlowRHS_linf_lipschitz_of_delta0 hT hd₀
    (fun _ hw_bdd hw_norm ↦
      isPHUniformlyNondegenerate_hyperConformalScale_of_linfNorm_le hd₀ hnd hw_bdd hw_norm)
    hu_bdd hv_bdd hu_norm hv_norm

/-! ### 4. Bootstrap, Integral Inequality, and Grönwall Uniqueness Core -/

private theorem linfNorm_le_half_delta0_of_deriv_bound [Nonempty V]
    {T_end δ₀ M₁ : ℝ} (hT_pos : 0 < T_end) (hδ₀ : 0 < δ₀) (hM₁ : 0 ≤ M₁)
    (hMT : M₁ * T_end ≤ δ₀ / 2) {u du : ℝ → V → ℝ}
    (hu_cont : ContinuousInLInf u T_end)
    (hu0 : ∀ i : V, u 0 i = 0)
    (hderiv : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ u s i) (du t i) (Icc 0 T_end) t)
    (hbound : ∀ t ∈ Icc 0 T_end, linfNorm (u t) ≤ δ₀ → ∀ i : V, |du t i| ≤ M₁) :
    ∀ t ∈ Icc 0 T_end, linfNorm (u t) ≤ δ₀ / 2 := by
  let g : ℝ → ℝ := fun t ↦ linfNorm (u t)
  have hg_cont : ContinuousOn g (Icc 0 T_end) := continuousOn_linfNorm hu_cont
  have hg0 : g 0 = 0 := by
    change linfNorm (u 0) = 0
    rw [show u 0 = (0 : V → ℝ) from funext hu0, linfNorm_zero]
  let B : Set ℝ := Icc 0 T_end ∩ g ⁻¹' Ici δ₀
  have hlt_all : ∀ t ∈ Icc 0 T_end, g t < δ₀ := by
    by_contra! h_ex
    obtain ⟨t₁, ht₁_mem, ht₁_ge⟩ := h_ex
    have hB_ne : B.Nonempty := ⟨t₁, ht₁_mem, ht₁_ge⟩
    have hB_closed : IsClosed B :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ := sInf B
    have ht₀_mem : t₀ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ht₀_Icc : t₀ ∈ Icc 0 T_end := ht₀_mem.1
    have ht₀_ge : δ₀ ≤ g t₀ := ht₀_mem.2
    have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ by linarith [h0 ▸ ht₀_ge, hg0]
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 ht₀_ne.symm
    have h_sub_half : ∀ t ∈ Ico 0 t₀, g t ≤ δ₀ / 2 := by
      intro t ht
      have hsub : Icc 0 t ⊆ Icc 0 T_end := Icc_subset_Icc le_rfl (ht.2.le.trans ht₀_Icc.2)
      refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
      have hlip := lipschitz_on_Icc_of_hasDerivWithinAt_bound
        (fun s hs ↦ (hderiv s (hsub hs) i).mono hsub)
        (fun s hs ↦ by
          have hs_lt : s < t₀ := hs.2.trans_lt ht.2
          have hs_not : s ∉ B := notMem_of_lt_csInf hs_lt hB_bdd
          have hs_lt_δ : g s < δ₀ := by
            by_contra! hge
            exact hs_not ⟨hsub hs, hge⟩
          exact hbound s (hsub hs) hs_lt_δ.le i)
        t ⟨ht.1, le_rfl⟩ 0 ⟨le_rfl, ht.1⟩
      rw [hu0 i, sub_zero, sub_zero, abs_of_nonneg ht.1] at hlip
      exact hlip.trans ((mul_le_mul_of_nonneg_left (ht.2.le.trans ht₀_Icc.2) hM₁).trans hMT)
    have hle_nhds : 𝓝[<] t₀ ≤ 𝓝[Icc 0 T_end] t₀ := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht using ⟨ht.1.le, ht.2.le.trans ht₀_Icc.2⟩
    have htend : Filter.Tendsto g (𝓝[<] t₀) (𝓝 (g t₀)) :=
      (hg_cont t₀ ht₀_Icc).tendsto.mono_left hle_nhds
    have hev : ∀ᶠ t in 𝓝[<] t₀, g t ≤ δ₀ / 2 := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht using h_sub_half t ⟨ht.1.le, ht.2⟩
    have hle_lim : g t₀ ≤ δ₀ / 2 := le_of_tendsto htend hev
    linarith
  intro t ht
  refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
  have hlip := lipschitz_on_Icc_of_hasDerivWithinAt_bound
    (fun s hs ↦ hderiv s hs i)
    (fun s hs ↦ hbound s hs (hlt_all s hs).le i)
    t ht 0 ⟨le_rfl, hT_pos.le⟩
  rw [hu0 i, sub_zero, sub_zero, abs_of_nonneg ht.1] at hlip
  exact hlip.trans ((mul_le_mul_of_nonneg_left ht.2 hM₁).trans hMT)

private theorem linfNorm_sub_le_mul_intervalIntegral_of_contDiffOn [Nonempty V]
    {T_end C : ℝ} (hT_pos : 0 < T_end) {u v du dv : ℝ → V → ℝ}
    (hu_cd : ∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end))
    (hv_cd : ∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ v t i) (Icc 0 T_end))
    (hu_cont : ContinuousInLInf u T_end) (hv_cont : ContinuousInLInf v T_end)
    (hu0 : ∀ i : V, u 0 i = 0) (hv0 : ∀ i : V, v 0 i = 0)
    (hu_deriv : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ u s i) (du t i) (Icc 0 T_end) t)
    (hv_deriv : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ v s i) (dv t i) (Icc 0 T_end) t)
    (hlip : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      |du t i - dv t i| ≤ C * linfNorm (fun j ↦ u t j - v t j)) :
    ∀ t ∈ Icc 0 T_end,
      linfNorm (fun i ↦ u t i - v t i) ≤
        C * ∫ s in (0 : ℝ)..t, linfNorm (fun i ↦ u s i - v s i) := by
  let f : ℝ → ℝ := fun s ↦ linfNorm (fun i ↦ u s i - v s i)
  have hf_cont : ContinuousOn f (Icc 0 T_end) := continuousOn_linfNorm_sub hu_cont hv_cont
  have huniq : UniqueDiffOn ℝ (Icc 0 T_end) := uniqueDiffOn_Icc hT_pos
  intro t ht
  have hsub_uIcc : uIcc (0 : ℝ) t ⊆ Icc 0 T_end :=
    uIcc_subset_Icc ⟨le_rfl, hT_pos.le⟩ ht
  refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
  have hdu_cont : ContinuousOn (fun s ↦ du s i) (Icc 0 T_end) := by
    refine ((hu_cd i).continuousOn_derivWithin huniq (by simp)).congr fun s hs ↦ ?_
    exact ((hu_deriv s hs i).derivWithin (huniq s hs)).symm
  have hdv_cont : ContinuousOn (fun s ↦ dv s i) (Icc 0 T_end) := by
    refine ((hv_cd i).continuousOn_derivWithin huniq (by simp)).congr fun s hs ↦ ?_
    exact ((hv_deriv s hs i).derivWithin (huniq s hs)).symm
  have hftc : ∫ s in (0 : ℝ)..t, (du s i - dv s i) = u t i - v t i := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (((hu_cd i).continuousOn.sub (hv_cd i).continuousOn).mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 T_end := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        exact (((hu_deriv s hs_Icc i).sub (hv_deriv s hs_Icc i)).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
      ((hdu_cont.sub hdv_cont).mono hsub_uIcc).intervalIntegrable
    simpa [hu0 i, hv0 i] using hint
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht.1
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hlip s ⟨hs.1.le, hs.2.trans ht.2⟩ i)
    ((continuousOn_const.mul hf_cont).mono hsub_uIcc).intervalIntegrable
  simpa [Real.norm_eq_abs] using hnorm

private lemma ContinuousInLInf.bdd {u : ℝ → V → ℝ} {T_end : ℝ}
    (hu : ContinuousInLInf u T_end) {t : ℝ} (ht : t ∈ Icc 0 T_end) :
    IsLInfBounded (u t) :=
  (continuousInLInf_iff.mp hu).1 t ht

private theorem linfNorm_eq_zero_of_hasDerivWithinAt_lipschitz [Nonempty V]
    {T_end C : ℝ} {u v du dv : ℝ → V → ℝ}
    (hu_cont : ContinuousInLInf u T_end) (hv_cont : ContinuousInLInf v T_end)
    (hu0 : ∀ i : V, u 0 i = 0) (hv0 : ∀ i : V, v 0 i = 0)
    (hu_deriv : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ u s i) (du t i) (Icc 0 T_end) t)
    (hv_deriv : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ v s i) (dv t i) (Icc 0 T_end) t)
    (hlip : ∀ t ∈ Icc 0 T_end, ∀ i : V,
      |du t i - dv t i| ≤ C * linfNorm (fun j ↦ u t j - v t j)) :
    ∀ t ∈ Icc 0 T_end, ∀ i : V, u t i = v t i := by
  let f : ℝ → ℝ := fun t ↦ linfNorm (fun i ↦ u t i - v t i)
  have hf_cont : ContinuousOn f (Icc 0 T_end) := continuousOn_linfNorm_sub hu_cont hv_cont
  have hf0 : f 0 ≤ 0 := by
    change linfNorm (fun i ↦ u 0 i - v 0 i) ≤ 0
    rw [show (fun i : V ↦ u 0 i - v 0 i) = (0 : V → ℝ) from
      funext (fun i ↦ by rw [hu0 i, hv0 i, sub_self]; rfl), linfNorm_zero]
  have hf_nn : ∀ t ∈ Icc 0 T_end, 0 ≤ f t :=
    fun t ht ↦ linfNorm_nonneg ((hu_cont.bdd ht).sub (hv_cont.bdd ht))
  have hCf_cont : ContinuousOn (fun t ↦ C * f t) (Icc 0 T_end) :=
    continuousOn_const.mul hf_cont
  have hf' : ∀ x ∈ Ico 0 T_end, ∀ r : ℝ, C * f x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r := by
    intro x hx r hr
    have hx_Icc : x ∈ Icc 0 T_end := ⟨hx.1, hx.2.le⟩
    let r_mid : ℝ := (C * f x + r) / 2
    have hr_mid_gt : C * f x < r_mid := by dsimp [r_mid]; linarith
    have hr_mid_lt : r_mid < r := by dsimp [r_mid]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hCf_cont x hx_Icc) (r_mid - C * f x) (sub_pos.mpr hr_mid_gt)
    let b₁ : ℝ := min (x + δ / 2) T_end
    have hxb₁ : x < b₁ := lt_min (by linarith) hx.2
    have hb₁_le : b₁ ≤ T_end := min_le_right _ _
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hxb₁] with z hz
    have hsub_Icc : Icc x z ⊆ Icc 0 T_end :=
      Icc_subset_Icc hx.1 (hz.2.le.trans hb₁_le)
    have hCf_le : ∀ s ∈ Icc x z, C * f s ≤ r_mid := by
      intro s hs
      have hdist : dist s x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : z < x + δ / 2 := hz.2.trans_le (min_le_left _ _)
        linarith [hs.2]
      have hlt := hδ (hsub_Icc hs) hdist
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).2]
    have hfz_le : f z ≤ f x + r_mid * (z - x) := by
      refine linfNorm_le_of_forall_abs_le fun i ↦ ?_
      have hmv := lipschitz_on_Icc_of_hasDerivWithinAt_bound
        (fun s hs ↦ ((hu_deriv s (hsub_Icc hs) i).sub
          (hv_deriv s (hsub_Icc hs) i)).mono hsub_Icc)
        (fun s hs ↦ (hlip s (hsub_Icc hs) i).trans (hCf_le s hs))
        z ⟨hz.1.le, le_rfl⟩ x ⟨le_rfl, hz.1.le⟩
      simp only [Pi.sub_apply] at hmv
      rw [abs_of_pos (sub_pos.mpr hz.1)] at hmv
      have hgx : |u x i - v x i| ≤ f x :=
        abs_le_linfNorm ((hu_cont.bdd hx_Icc).sub (hv_cont.bdd hx_Icc)) i
      have htri : |u z i - v z i| ≤ |u x i - v x i| + |(u z i - v z i) - (u x i - v x i)| := by
        simpa [add_comm] using abs_sub_le (u z i - v z i) (u x i - v x i) 0
      linarith
    have hzx_pos : 0 < z - x := sub_pos.mpr hz.1
    have hslope : (z - x)⁻¹ * (f z - f x) ≤ r_mid := by
      calc (z - x)⁻¹ * (f z - f x)
          ≤ (z - x)⁻¹ * (r_mid * (z - x)) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hzx_pos.le)
        _ = r_mid := by field_simp [hzx_pos.ne']
    exact hslope.trans_lt hr_mid_lt
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun x ↦ C * f x) (δ := 0) (K := C) (ε := 0) hf_cont hf' hf0
    (fun _ _ ↦ by simp)
  intro t ht i
  have hft_le : f t ≤ 0 := by
    simpa [gronwallBound_ε0_δ0] using hgron t ht
  have hft_eq : f t = 0 := le_antisymm hft_le (hf_nn t ht)
  exact sub_eq_zero.mp
    ((linfNorm_eq_zero_iff ((hu_cont.bdd ht).sub (hv_cont.bdd ht))).mp hft_eq i)

/-! ### 5. Short-Time Uniqueness of the Combinatorial Calabi Flow -/

/-- Bootstrap `a priori` bound for any solution `u ∈ C([0, T_end]; L^∞(V))` of the Euclidean
combinatorial Calabi flow on `[0, T_end]` with `T_end ≤ euclidExistenceTime ε D`:
`‖u(t)‖_{L^∞} ≤ euclidDelta0 ε / 2` for all `t ∈ [0, T_end]`. -/
theorem euclidCalabiFlow_linfNorm_le_half_delta0 {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε) {T_end : ℝ} (hT_pos : 0 < T_end)
    (hT_le : T_end ≤ euclidExistenceTime ε D) {u : ℝ → V → ℝ}
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end) (hu_cont : ContinuousInLInf u T_end) :
    ∀ t ∈ Icc 0 T_end, linfNorm (u t) ≤ euclidDelta0 ε / 2 := by
  have : Nonempty V := hT.nonempty
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hε : 0 < ε := hnd.1
  have hpi3 : ε ≤ Real.pi / 3 := hT.epsilon_le_pi_div_three hl₀ hnd
  have hpi : ε < Real.pi := by linarith [Real.pi_pos]
  have hcot_nn : 0 ≤ Real.cot (ε / 2) :=
    (cot_pos_of_pos_lt_pi_div_two (half_pos hε) (by linarith)).le
  let M₁ : ℝ := Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2)
  have hM₁_nn : 0 ≤ M₁ := by have := Real.pi_pos; positivity
  have hMT : M₁ * T_end ≤ euclidDelta0 ε / 2 :=
    (mul_le_mul_of_nonneg_left hT_le hM₁_nn).trans_eq
      (pi_mul_sq_mul_cot_mul_euclidExistenceTime hε hpi hD)
  exact linfNorm_le_half_delta0_of_deriv_bound hT_pos (euclidDelta0_pos hε) hM₁_nn hMT
    hu_cont hu.init (fun t ht i ↦ hu.hasDerivWithinAt ht i)
    (fun t ht hnorm i ↦ by
      obtain ⟨hpl_t, hnd_t⟩ := isUniformlyNondegenerate_conformalScale_of_linfNorm_le
        hl₀ hnd (hu_cont.bdd ht) hnorm
      exact abs_euclidCurvatureFlowRHS_le hT l₀ hpl_t hnd_t i)

/-- Bootstrap `a priori` bound for any solution `u ∈ C([0, T_end]; L^∞(V))` of the hyperbolic
combinatorial Calabi flow on `[0, T_end]` with `T_end ≤ hyperExistenceTime ε D`:
`‖u(t)‖_{L^∞} ≤ hyperDelta0 ε / 2` for all `t ∈ [0, T_end]`. -/
theorem hyperCalabiFlow_linfNorm_le_half_delta0 {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε) {T_end : ℝ} (hT_pos : 0 < T_end)
    (hT_le : T_end ≤ hyperExistenceTime ε D) {u : ℝ → V → ℝ}
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end) (hu_cont : ContinuousInLInf u T_end) :
    ∀ t ∈ Icc 0 T_end, linfNorm (u t) ≤ hyperDelta0 ε / 2 := by
  have : Nonempty V := hT.nonempty
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hε : 0 < ε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hpi3 : ε < Real.pi / 3 := hyper_epsilon_lt_pi_div_three hT hd₀ hnd
  have hpi : ε < Real.pi := by linarith [Real.pi_pos]
  let M₁ : ℝ := hyperC1 (ε / 2) D
  have hM₁_nn : 0 ≤ M₁ := (hyperC1_pos (half_pos hε) (by linarith) hD).le
  have hMT : M₁ * T_end ≤ hyperDelta0 ε / 2 :=
    (mul_le_mul_of_nonneg_left hT_le hM₁_nn).trans_eq
      (hyperC1_mul_hyperExistenceTime hε hpi hD)
  exact linfNorm_le_half_delta0_of_deriv_bound hT_pos (hyperDelta0_pos hε) hM₁_nn hMT
    hu_cont hu.init (fun t ht i ↦ hu.hasDerivWithinAt ht i)
    (fun t ht hnorm i ↦ by
      obtain ⟨hph_t, hnd_t⟩ :=
        isPHUniformlyNondegenerate_hyperConformalScale_of_linfNorm_le
          hd₀ hnd (hu_cont.bdd ht) hnorm
      exact abs_hyperCurvatureFlowRHS_le hT d₀ hph_t hnd_t i)

/-- Integral Grönwall hypothesis for two $L^\infty$-continuous solutions of the Euclidean
combinatorial Calabi flow on `[0, T_end]` (`T_end ≤ euclidExistenceTime ε D`):
`‖u(t) - v(t)‖_{L^∞} ≤ calabiUniquenessConst ε D * ∫ s in 0..t, ‖u(s) - v(s)‖_{L^∞}`. -/
theorem euclidCalabiFlow_linfNorm_sub_le_integral {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε) {T_end : ℝ} (hT_pos : 0 < T_end)
    (hT_le : T_end ≤ euclidExistenceTime ε D) {u v : ℝ → V → ℝ}
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    (hv : IsEuclidCalabiFlowSolution T l₀ v T_end)
    (hu_cont : ContinuousInLInf u T_end) (hv_cont : ContinuousInLInf v T_end) :
    ∀ t ∈ Icc 0 T_end,
      linfNorm (fun i ↦ u t i - v t i) ≤
        calabiUniquenessConst ε D *
          ∫ s in (0 : ℝ)..t, linfNorm (fun i ↦ u s i - v s i) := by
  have : Nonempty V := hT.nonempty
  have hδ : 0 < euclidDelta0 ε := euclidDelta0_pos hnd.1
  have hu_half := euclidCalabiFlow_linfNorm_le_half_delta0 hT hl₀ hnd hT_pos hT_le hu hu_cont
  have hv_half := euclidCalabiFlow_linfNorm_le_half_delta0 hT hl₀ hnd hT_pos hT_le hv hv_cont
  exact linfNorm_sub_le_mul_intervalIntegral_of_contDiffOn hT_pos
    hu.contDiffOn hv.contDiffOn hu_cont hv_cont hu.init hv.init
    (fun t ht i ↦ hu.hasDerivWithinAt ht i) (fun t ht i ↦ hv.hasDerivWithinAt ht i)
    (fun t ht i ↦ by
      have hlip := euclidCurvatureFlowRHS_linf_lipschitz hT hl₀ hnd
        (hu_cont.bdd ht) (hv_cont.bdd ht)
        ((hu_half t ht).trans (by linarith)) ((hv_half t ht).trans (by linarith))
      exact (abs_le_linfNorm hlip.1 i).trans hlip.2)

/-- Integral Grönwall hypothesis for two $L^\infty$-continuous solutions of the hyperbolic
combinatorial Calabi flow on `[0, T_end]` (`T_end ≤ hyperExistenceTime ε D`):
`‖u(t) - v(t)‖_{L^∞} ≤ calabiUniquenessConst ε D * ∫ s in 0..t, ‖u(s) - v(s)‖_{L^∞}`. -/
theorem hyperCalabiFlow_linfNorm_sub_le_integral {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε) {T_end : ℝ} (hT_pos : 0 < T_end)
    (hT_le : T_end ≤ hyperExistenceTime ε D) {u v : ℝ → V → ℝ}
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    (hv : IsHyperCalabiFlowSolution T d₀ v T_end)
    (hu_cont : ContinuousInLInf u T_end) (hv_cont : ContinuousInLInf v T_end) :
    ∀ t ∈ Icc 0 T_end,
      linfNorm (fun i ↦ u t i - v t i) ≤
        calabiUniquenessConst ε D *
          ∫ s in (0 : ℝ)..t, linfNorm (fun i ↦ u s i - v s i) := by
  have : Nonempty V := hT.nonempty
  have hδ : 0 < hyperDelta0 ε := hyperDelta0_pos (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hu_half := hyperCalabiFlow_linfNorm_le_half_delta0 hT hd₀ hnd hT_pos hT_le hu hu_cont
  have hv_half := hyperCalabiFlow_linfNorm_le_half_delta0 hT hd₀ hnd hT_pos hT_le hv hv_cont
  exact linfNorm_sub_le_mul_intervalIntegral_of_contDiffOn hT_pos
    hu.contDiffOn hv.contDiffOn hu_cont hv_cont hu.init hv.init
    (fun t ht i ↦ hu.hasDerivWithinAt ht i) (fun t ht i ↦ hv.hasDerivWithinAt ht i)
    (fun t ht i ↦ by
      have hlip := hyperCurvatureFlowRHS_linf_lipschitz hT hd₀ hnd
        (hu_cont.bdd ht) (hv_cont.bdd ht)
        ((hu_half t ht).trans (by linarith)) ((hv_half t ht).trans (by linarith))
      exact (abs_le_linfNorm hlip.1 i).trans hlip.2)

/-- Short-time uniqueness of the Euclidean combinatorial Calabi flow: on an infinitely
triangulated surface of degree at most `D` with an `ε`-uniformly nondegenerate initial PL
metric `l₀`, any two solutions `u, v ∈ C_t^∞(V × [0, T_end]) ∩ C([0, T_end]; L^∞(V))` on
`0 < T_end ≤ euclidExistenceTime ε D` coincide identically on `[0, T_end] × V`. -/
theorem euclidCalabiFlow_shortTime_unique {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε) {T_end : ℝ} (hT_pos : 0 < T_end)
    (hT_le : T_end ≤ euclidExistenceTime ε D) {u v : ℝ → V → ℝ}
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    (hv : IsEuclidCalabiFlowSolution T l₀ v T_end)
    (hu_cont : ContinuousInLInf u T_end) (hv_cont : ContinuousInLInf v T_end) :
    ∀ t ∈ Icc 0 T_end, ∀ i : V, u t i = v t i := by
  have : Nonempty V := hT.nonempty
  have hδ : 0 < euclidDelta0 ε := euclidDelta0_pos hnd.1
  have hu_half := euclidCalabiFlow_linfNorm_le_half_delta0 hT hl₀ hnd hT_pos hT_le hu hu_cont
  have hv_half := euclidCalabiFlow_linfNorm_le_half_delta0 hT hl₀ hnd hT_pos hT_le hv hv_cont
  exact linfNorm_eq_zero_of_hasDerivWithinAt_lipschitz
    hu_cont hv_cont hu.init hv.init
    (fun t ht i ↦ hu.hasDerivWithinAt ht i) (fun t ht i ↦ hv.hasDerivWithinAt ht i)
    (fun t ht i ↦ by
      have hlip := euclidCurvatureFlowRHS_linf_lipschitz hT hl₀ hnd
        (hu_cont.bdd ht) (hv_cont.bdd ht)
        ((hu_half t ht).trans (by linarith)) ((hv_half t ht).trans (by linarith))
      exact (abs_le_linfNorm hlip.1 i).trans hlip.2)

/-- Short-time uniqueness of the hyperbolic combinatorial Calabi flow: on an infinitely
triangulated surface of degree at most `D` with an `ε`-uniformly nondegenerate initial PH
metric `d₀`, any two solutions `u, v ∈ C_t^∞(V × [0, T_end]) ∩ C([0, T_end]; L^∞(V))` on
`0 < T_end ≤ hyperExistenceTime ε D` coincide identically on `[0, T_end] × V`. -/
theorem hyperCalabiFlow_shortTime_unique {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε) {T_end : ℝ} (hT_pos : 0 < T_end)
    (hT_le : T_end ≤ hyperExistenceTime ε D) {u v : ℝ → V → ℝ}
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    (hv : IsHyperCalabiFlowSolution T d₀ v T_end)
    (hu_cont : ContinuousInLInf u T_end) (hv_cont : ContinuousInLInf v T_end) :
    ∀ t ∈ Icc 0 T_end, ∀ i : V, u t i = v t i := by
  have : Nonempty V := hT.nonempty
  have hδ : 0 < hyperDelta0 ε := hyperDelta0_pos (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hu_half := hyperCalabiFlow_linfNorm_le_half_delta0 hT hd₀ hnd hT_pos hT_le hu hu_cont
  have hv_half := hyperCalabiFlow_linfNorm_le_half_delta0 hT hd₀ hnd hT_pos hT_le hv hv_cont
  exact linfNorm_eq_zero_of_hasDerivWithinAt_lipschitz
    hu_cont hv_cont hu.init hv.init
    (fun t ht i ↦ hu.hasDerivWithinAt ht i) (fun t ht i ↦ hv.hasDerivWithinAt ht i)
    (fun t ht i ↦ by
      have hlip := hyperCurvatureFlowRHS_linf_lipschitz hT hd₀ hnd
        (hu_cont.bdd ht) (hv_cont.bdd ht)
        ((hu_half t ht).trans (by linarith)) ((hv_half t ht).trans (by linarith))
      exact (abs_le_linfNorm hlip.1 i).trans hlip.2)

/-! ### 6. $L^\infty$ Continuity and Uniqueness from Uniform Angle Lower Bounds -/

/-- Any Euclidean combinatorial Calabi flow solution whose interior angles remain uniformly
bounded below by `η > 0` on `[0, T_end]` is Lipschitz in time in $L^\infty(V)$ with constant
`π D^2 cot η` (in particular `π D^2 cot(ε / 2)` when `η = ε / 2`) and hence belongs to
`C([0, T_end]; L^∞(V))`. -/
theorem euclidCalabiFlow_linf_lipschitz_and_continuousInLInf
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    {l₀ : V → V → ℝ} {u : ℝ → V → ℝ} {T_end η : ℝ} (hT_nn : 0 ≤ T_end)
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    (hnd_flow : ∀ t ∈ Icc 0 T_end, IsUniformlyNondegenerate T (conformalScale (u t) l₀) η) :
    (∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
      linfNorm (fun i ↦ u t i - u s i) ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot η * |t - s|) ∧
      ContinuousInLInf u T_end := by
  have : Nonempty V := hT.nonempty
  have h0_mem : (0 : ℝ) ∈ Icc 0 T_end := ⟨le_rfl, hT_nn⟩
  have hη : 0 < η := (hnd_flow 0 h0_mem).1
  have hpi3 : η ≤ Real.pi / 3 :=
    hT.epsilon_le_pi_div_three (hu.isPLMetric h0_mem) (hnd_flow 0 h0_mem)
  have hcot_nn : 0 ≤ Real.cot η :=
    (cot_pos_of_pos_lt_pi_div_two hη (by linarith [Real.pi_pos])).le
  have hC_nn : 0 ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot η := by
    have := Real.pi_pos; positivity
  have hpt : ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end, ∀ i : V,
      |u t i - u s i| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot η * |t - s| := by
    intro s hs t ht i
    exact lipschitz_on_Icc_of_hasDerivWithinAt_bound
      (fun τ hτ ↦ hu.hasDerivWithinAt hτ i)
      (fun τ hτ ↦ abs_euclidCurvatureFlowRHS_le hT l₀ (hu.isPLMetric hτ) (hnd_flow τ hτ) i)
      t ht s hs
  have hu0_bdd : IsLInfBounded (u 0) := by
    rw [show u 0 = (0 : V → ℝ) from funext hu.init]
    exact isLInfBounded_zero
  exact ⟨fun s hs t ht ↦ linfNorm_le_of_forall_abs_le (hpt s hs t ht),
    continuousInLInf_of_lipschitz hT_nn hu0_bdd
      ⟨Real.pi * (D : ℝ) ^ 2 * Real.cot η, hC_nn, fun s hs t ht i ↦ hpt t ht s hs i⟩⟩

/-- Any hyperbolic combinatorial Calabi flow solution whose interior angles remain uniformly
bounded below by `η > 0` on `[0, T_end]` is Lipschitz in time in $L^\infty(V)$ with constant
`hyperC1 η D` (in particular `hyperC1 (ε / 2) D` when `η = ε / 2`) and hence belongs to
`C([0, T_end]; L^∞(V))`. -/
theorem hyperCalabiFlow_linf_lipschitz_and_continuousInLInf
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    {d₀ : V → V → ℝ} {u : ℝ → V → ℝ} {T_end η : ℝ} (hT_nn : 0 ≤ T_end)
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    (hnd_flow : ∀ t ∈ Icc 0 T_end,
      IsPHUniformlyNondegenerate T (hyperConformalScale (u t) d₀) η) :
    (∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
      linfNorm (fun i ↦ u t i - u s i) ≤ hyperC1 η D * |t - s|) ∧
      ContinuousInLInf u T_end := by
  have : Nonempty V := hT.nonempty
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have h0_mem : (0 : ℝ) ∈ Icc 0 T_end := ⟨le_rfl, hT_nn⟩
  have hη : 0 < η := (isPHUniformlyNondegenerate_iff.mp (hnd_flow 0 h0_mem)).1
  have hpi3 : η < Real.pi / 3 :=
    hyper_epsilon_lt_pi_div_three hT (hu.isPHMetric h0_mem) (hnd_flow 0 h0_mem)
  have hC_nn : 0 ≤ hyperC1 η D := (hyperC1_pos hη (by linarith [Real.pi_pos]) hD).le
  have hpt : ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end, ∀ i : V,
      |u t i - u s i| ≤ hyperC1 η D * |t - s| := by
    intro s hs t ht i
    exact lipschitz_on_Icc_of_hasDerivWithinAt_bound
      (fun τ hτ ↦ hu.hasDerivWithinAt hτ i)
      (fun τ hτ ↦ abs_hyperCurvatureFlowRHS_le hT d₀ (hu.isPHMetric hτ) (hnd_flow τ hτ) i)
      t ht s hs
  have hu0_bdd : IsLInfBounded (u 0) := by
    rw [show u 0 = (0 : V → ℝ) from funext hu.init]
    exact isLInfBounded_zero
  exact ⟨fun s hs t ht ↦ linfNorm_le_of_forall_abs_le (hpt s hs t ht),
    continuousInLInf_of_lipschitz hT_nn hu0_bdd
      ⟨hyperC1 η D, hC_nn, fun s hs t ht i ↦ hpt t ht s hs i⟩⟩

/-- Short-time uniqueness of the Euclidean combinatorial Calabi flow under uniform positive
interior-angle lower bounds along the two solutions (without assuming `ContinuousInLInf` a
priori). -/
theorem euclidCalabiFlow_shortTime_unique_of_nondegenerate
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀) {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε)
    {T_end η₁ η₂ : ℝ} (hT_pos : 0 < T_end) (hT_le : T_end ≤ euclidExistenceTime ε D)
    {u v : ℝ → V → ℝ}
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    (hv : IsEuclidCalabiFlowSolution T l₀ v T_end)
    (hu_nd : ∀ t ∈ Icc 0 T_end, IsUniformlyNondegenerate T (conformalScale (u t) l₀) η₁)
    (hv_nd : ∀ t ∈ Icc 0 T_end, IsUniformlyNondegenerate T (conformalScale (v t) l₀) η₂) :
    ∀ t ∈ Icc 0 T_end, ∀ i : V, u t i = v t i :=
  euclidCalabiFlow_shortTime_unique hT hl₀ hnd hT_pos hT_le hu hv
    (euclidCalabiFlow_linf_lipschitz_and_continuousInLInf hT hT_pos.le hu hu_nd).2
    (euclidCalabiFlow_linf_lipschitz_and_continuousInLInf hT hT_pos.le hv hv_nd).2

/-- Short-time uniqueness of the hyperbolic combinatorial Calabi flow under uniform positive
interior-angle lower bounds along the two solutions (without assuming `ContinuousInLInf` a
priori). -/
theorem hyperCalabiFlow_shortTime_unique_of_nondegenerate
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T d₀ ε)
    {T_end η₁ η₂ : ℝ} (hT_pos : 0 < T_end) (hT_le : T_end ≤ hyperExistenceTime ε D)
    {u v : ℝ → V → ℝ}
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    (hv : IsHyperCalabiFlowSolution T d₀ v T_end)
    (hu_nd : ∀ t ∈ Icc 0 T_end,
      IsPHUniformlyNondegenerate T (hyperConformalScale (u t) d₀) η₁)
    (hv_nd : ∀ t ∈ Icc 0 T_end,
      IsPHUniformlyNondegenerate T (hyperConformalScale (v t) d₀) η₂) :
    ∀ t ∈ Icc 0 T_end, ∀ i : V, u t i = v t i :=
  hyperCalabiFlow_shortTime_unique hT hd₀ hnd hT_pos hT_le hu hv
    (hyperCalabiFlow_linf_lipschitz_and_continuousInLInf hT hT_pos.le hu hu_nd).2
    (hyperCalabiFlow_linf_lipschitz_and_continuousInLInf hT hT_pos.le hv hv_nd).2

end UniquenessSection

end Papers.arxiv_2610_25745
