module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2610_30670.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Timescale Projected Gradient Ascent and Boundary Armijo Repair

Formalizes Section IV-B-2 and the projected gradient ascent building blocks of Algorithm 2
under standard Lean axioms, together with a boundary-sound repair of Eq. (54):

1. **Box projection and Eq. (54) Armijo backtracking**: `smallFeasibleBox`, `boxProj`,
   `boxProj_eq_metricProj`, `pgAscentStep`, `armijoAscentCond`, `exists_armijoAscent_interior`,
   `armijoBacktrackStep`, and `alg2Iterate`.
2. **Repaired boundary Armijo condition and global termination**: `repairedArmijoAscentCond`
   tests `R (P(x + ϖ grad)) ≥ R x + ξ ⟪grad, P(x + ϖ grad) - x⟫_ℝ`, reducing to Eq. (54) in
   the interior and guaranteeing finite termination and strict ascent at every non-stationary
   feasible point (`exists_repairedArmijoAscent`, `repairedAlg2Iterate_strict_asc`). A genuine
   PASS `Robj` boundary counterexample to Eq. (54) is proved in `MultiUserAlg2Counterexample`.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section IV-B-2 and Algorithm 2 (`\label{alg2}`), Eqs. (52)--(54).

## Formalization notes

In Section IV-B-2, Eq. (54) checks `R(x^(t)) ≥ R(x^(t-1)) + ξ ϖ^(t) ‖∇_x R(x^(t-1))‖₂²` using
the unconstrained gradient norm squared rather than the feasible step inner product, which can
fail for every `ϖ > 0` at a non-stationary boundary point. `repairedArmijoAscentCond` terminates
finitely with strict ascent at every non-stationary feasible point.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real
open scoped InnerProductSpace

private theorem smallRegion_eq_Icc {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (n : Fin N) :
    smallRegion g x₀ n = Set.Icc (x₀ n - g.smallLength n / 2) (x₀ n + g.smallLength n / 2) := by
  ext t; rw [mem_smallRegion_iff, Set.mem_Icc]

private theorem smallLength_nonneg_of_mem_box {N K : ℕ} {g : PassGeometry N K}
    {x₀ : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ n : Fin N, x n ∈ smallRegion g x₀ n) (n : Fin N) : 0 ≤ g.smallLength n := by
  have hn := (mem_smallRegion_iff g x₀ n (x n)).mp (hx n); linarith

private lemma tendsto_geom_nhdsWithin_Ioi {ϖ₀ δ : ℝ} (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ ϖ₀ * δ ^ m) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀.le hδ₁).const_mul ϖ₀,
    Filter.Eventually.of_forall fun m ↦ mul_pos hϖ₀ (pow_pos hδ₀ m)⟩

/-! ### 1. Box Projection and Original Eq. (54) Armijo Backtracking -/

/-- Small-timescale feasible box `\prod_n [x_n^\circ - D_n/2, x_n^\circ + D_n/2]`. -/
def smallFeasibleBox {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  Optimization.productSet (fun n ↦ smallRegion g x₀ n)

/-- Definitional unfolding of `smallFeasibleBox`. -/
theorem smallFeasibleBox_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) :
    smallFeasibleBox g x₀ = Optimization.productSet (fun n ↦ smallRegion g x₀ n) := by
  rw [smallFeasibleBox]

/-- Membership characterization for `smallFeasibleBox`. -/
@[simp, grind =]
theorem mem_smallFeasibleBox_iff {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ smallFeasibleBox g x₀ ↔ ∀ n : Fin N, x n ∈ smallRegion g x₀ n := by
  rw [smallFeasibleBox_def, Optimization.mem_productSet_iff]

/-- Nonemptiness of `smallFeasibleBox g x₀` when all small-region lengths are nonnegative. -/
theorem smallFeasibleBox_nonempty {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) : (smallFeasibleBox g x₀).Nonempty := by
  rw [smallFeasibleBox_def, Optimization.nonempty_productSet_iff]
  exact fun n ↦ ⟨x₀ n, (mem_smallRegion_iff g x₀ n (x₀ n)).mpr
    ⟨by linarith [hD n], by linarith [hD n]⟩⟩

/-- Closedness of `smallFeasibleBox g x₀`. -/
theorem isClosed_smallFeasibleBox {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) :
    IsClosed (smallFeasibleBox g x₀) := by
  rw [smallFeasibleBox_def]
  exact Optimization.isClosed_productSet fun n ↦ by rw [smallRegion_eq_Icc]; exact isClosed_Icc

/-- Convexity of `smallFeasibleBox g x₀`. -/
theorem convex_smallFeasibleBox {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) :
    Convex ℝ (smallFeasibleBox g x₀) := by
  rw [smallFeasibleBox_def]
  exact Optimization.convex_productSet fun n ↦ by rw [smallRegion_eq_Icc]; exact convex_Icc _ _

/-- Coordinatewise interval clamping projection `P(x)` onto `smallFeasibleBox g x₀`. -/
def boxProj {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦
    min (max (x n) (x₀ n - g.smallLength n / 2)) (x₀ n + g.smallLength n / 2)

/-- Definitional unfolding of `boxProj`. -/
theorem boxProj_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    boxProj g x₀ x = WithLp.toLp 2 fun n ↦
      min (max (x n) (x₀ n - g.smallLength n / 2)) (x₀ n + g.smallLength n / 2) := by
  rw [boxProj]

/-- Coordinate evaluation of `boxProj`. -/
@[simp, grind =]
theorem boxProj_apply {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    boxProj g x₀ x n =
      min (max (x n) (x₀ n - g.smallLength n / 2)) (x₀ n + g.smallLength n / 2) := by
  rw [boxProj_def]

/-- Every coordinate of `boxProj g x₀ x` lies in the corresponding `smallRegion`. -/
theorem boxProj_mem_smallRegion {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    boxProj g x₀ x n ∈ smallRegion g x₀ n := by
  rw [mem_smallRegion_iff, boxProj_apply]
  exact ⟨le_min (le_max_right _ _) (by linarith [hD n]), min_le_right _ _⟩

/-- `boxProj g x₀ x` lies in `smallFeasibleBox g x₀` when region lengths are nonnegative. -/
theorem boxProj_mem_smallFeasibleBox {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (x : EuclideanSpace ℝ (Fin N)) :
    boxProj g x₀ x ∈ smallFeasibleBox g x₀ :=
  (mem_smallFeasibleBox_iff g x₀ _).mpr fun n ↦ boxProj_mem_smallRegion x₀ hD x n

/-- `boxProj g x₀` acts as the identity on points inside `smallFeasibleBox g x₀`. -/
theorem boxProj_eq_self {N K : ℕ} {g : PassGeometry N K} {x₀ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ smallFeasibleBox g x₀) : boxProj g x₀ x = x := by
  ext n
  have hn := (mem_smallRegion_iff g x₀ n (x n)).mp ((mem_smallFeasibleBox_iff g x₀ x).mp hx n)
  rw [boxProj_apply, max_eq_left hn.1, min_eq_left hn.2]

private theorem metricProj_Icc {a b t : ℝ} (hab : a ≤ b) :
    Optimization.metricProj (Set.Icc a b) t = min (max t a) b := by
  symm
  rw [Optimization.eq_metricProj_iff ⟨a, Set.left_mem_Icc.mpr hab⟩ isClosed_Icc (convex_Icc a b)]
  refine ⟨⟨le_min (le_max_right t a) hab, min_le_right _ b⟩, fun y hy ↦ ?_⟩
  rcases lt_or_ge t a with hta | hat
  · rw [max_eq_right hta.le, min_eq_left hab, RCLike.inner_apply, conj_trivial, mul_comm]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hy.1)
  · rcases le_or_gt t b with htb | hbt
    · rw [max_eq_left hat, min_eq_left htb, sub_self, inner_zero_left]
    · rw [max_eq_left hat, min_eq_right hbt.le, RCLike.inner_apply, conj_trivial, mul_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hy.2)

/-- Closed-form clamping `boxProj g x₀` equals the Hilbert metric projection onto
`smallFeasibleBox g x₀`. -/
theorem boxProj_eq_metricProj {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (x : EuclideanSpace ℝ (Fin N)) :
    boxProj g x₀ x = Optimization.metricProj (smallFeasibleBox g x₀) x := by
  ext n
  have hne : ∀ m : Fin N, (smallRegion g x₀ m).Nonempty := fun m ↦
    ⟨x₀ m, (mem_smallRegion_iff g x₀ m (x₀ m)).mpr ⟨by linarith [hD m], by linarith [hD m]⟩⟩
  have hcl : ∀ m : Fin N, IsClosed (smallRegion g x₀ m) := fun m ↦ by
    rw [smallRegion_eq_Icc]; exact isClosed_Icc
  have hcv : ∀ m : Fin N, Convex ℝ (smallRegion g x₀ m) := fun m ↦ by
    rw [smallRegion_eq_Icc]; exact convex_Icc _ _
  rw [smallFeasibleBox_def, Optimization.metricProj_productSet hne hcl hcv x n,
    smallRegion_eq_Icc, boxProj_apply]
  exact (metricProj_Icc (by linarith [hD n])).symm

/-- Projected gradient ascent update `P(x + ϖ ∇ R(x))` from Eq. (53). -/
def pgAscentStep {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (x grad : EuclideanSpace ℝ (Fin N)) (varpi : ℝ) : EuclideanSpace ℝ (Fin N) :=
  boxProj g x₀ (x + varpi • grad)

/-- Definitional unfolding of `pgAscentStep`. -/
theorem pgAscentStep_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (x grad : EuclideanSpace ℝ (Fin N)) (varpi : ℝ) :
    pgAscentStep g x₀ x grad varpi = boxProj g x₀ (x + varpi • grad) := by rw [pgAscentStep]

/-- At step size `0`, `pgAscentStep` returns `x` whenever `x ∈ smallFeasibleBox g x₀`. -/
theorem pgAscentStep_zero {N K : ℕ} {g : PassGeometry N K} {x₀ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ smallFeasibleBox g x₀)
    (grad : EuclideanSpace ℝ (Fin N)) : pgAscentStep g x₀ x grad 0 = x := by
  rw [pgAscentStep_def, zero_smul, add_zero, boxProj_eq_self hx]

/-- `pgAscentStep` equals `Optimization.metricProj (smallFeasibleBox g x₀) (x - ϖ • (-grad))`. -/
theorem pgAscentStep_eq_metricProj {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (x grad : EuclideanSpace ℝ (Fin N)) (varpi : ℝ) :
    pgAscentStep g x₀ x grad varpi =
      Optimization.metricProj (smallFeasibleBox g x₀) (x - varpi • (-grad)) := by
  rw [pgAscentStep_def, smul_neg, sub_neg_eq_add, boxProj_eq_metricProj x₀ hD]

/-- Every projected gradient ascent update remains in `smallFeasibleBox g x₀`. -/
theorem pgAscentStep_mem_smallFeasibleBox {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (x grad : EuclideanSpace ℝ (Fin N)) (varpi : ℝ) :
    pgAscentStep g x₀ x grad varpi ∈ smallFeasibleBox g x₀ := by
  rw [pgAscentStep_def]; exact boxProj_mem_smallFeasibleBox x₀ hD _

/-- Armijo-Goldstein sufficient ascent condition from Eq. (54). -/
def armijoAscentCond {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    (ξ varpi : ℝ) : Prop :=
  R (pgAscentStep g x₀ x grad varpi) ≥ R x + ξ * varpi * ‖grad‖ ^ 2

/-- Inequality characterization of `armijoAscentCond`. -/
theorem armijoAscentCond_iff {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N)) (ξ varpi : ℝ) :
    armijoAscentCond g x₀ R x grad ξ varpi ↔
      R x + ξ * varpi * ‖grad‖ ^ 2 ≤ R (pgAscentStep g x₀ x grad varpi) := by
  rw [armijoAscentCond]

/-- At any interior point of `smallFeasibleBox g x₀` with nonzero gradient, Armijo backtracking
with `ϖ = ϖ₀ δ^m` terminates in finitely many steps. -/
theorem exists_armijoAscent_interior {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    (hgrad : HasFDerivAt R (innerSL ℝ grad) x) (hgrad_ne : grad ≠ 0)
    (hx_int : ∀ n : Fin N,
      x n ∈ Set.Ioo (x₀ n - g.smallLength n / 2) (x₀ n + g.smallLength n / 2))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (_hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) :
    ∃ m : ℕ, armijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m) := by
  let U : Set (EuclideanSpace ℝ (Fin N)) := ⋂ n : Fin N, (fun y : EuclideanSpace ℝ (Fin N) ↦ y n)
    ⁻¹' Set.Ioo (x₀ n - g.smallLength n / 2) (x₀ n + g.smallLength n / 2)
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun n ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ n)
  have hxU : x ∈ U := Set.mem_iInter.mpr hx_int
  have htU : ∀ᶠ t in nhds (0 : ℝ), x + t • grad ∈ U :=
    (hU_open.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
      (by simpa [U] using hxU)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • grad) grad 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • grad) ((1 : ℝ) • grad) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const grad
    simpa only [one_smul] using h1.const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ R (x + t • grad)) (‖grad‖ ^ 2) 0 := by
    simpa [Function.comp_def, real_inner_self_eq_norm_sq] using
      hgrad.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (R (x + t • grad) - R x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖grad‖ ^ 2)) := by simpa using hφ.tendsto_slope_zero_right
  have hgt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ξ * ‖grad‖ ^ 2 < t⁻¹ * (R (x + t • grad) - R x) := hslope.eventually (Ioi_mem_nhds
    (mul_lt_of_lt_one_left (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hgrad_ne)) hξ₁))
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t ∧ x + t • grad ∈ U ∧ ξ * ‖grad‖ ^ 2 < t⁻¹ * (R (x + t • grad) - R x) :=
    eventually_mem_nhdsWithin.and ((htU.filter_mono nhdsWithin_le_nhds).and hgt)
  obtain ⟨m, hm_pos, hmU, hm_gt⟩ :=
    ((tendsto_geom_nhdsWithin_Ioi hϖ₀ hδ₀ hδ₁).eventually hev).exists
  refine ⟨m, (armijoAscentCond_iff _ _ _ _ _ _ _).mpr ?_⟩
  have hm_box : x + (ϖ₀ * δ ^ m) • grad ∈ smallFeasibleBox g x₀ :=
    (mem_smallFeasibleBox_iff _ _ _).mpr fun n ↦
      (mem_smallRegion_iff _ _ _ _).mpr (Set.Ioo_subset_Icc_self (Set.mem_iInter.mp hmU n))
  rw [pgAscentStep_def, boxProj_eq_self hm_box]
  have hmul := mul_lt_mul_of_pos_left hm_gt hm_pos
  rw [← mul_assoc (ϖ₀ * δ ^ m) (ϖ₀ * δ ^ m)⁻¹, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
  linarith

/-- Backtracking step size `ϖ^(t) = ϖ₀ δ^m` selecting the first `m` satisfying Eq. (54), or `0`
if none exists. -/
def armijoBacktrackStep {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) : ℝ :=
  @dite ℝ (∃ m : ℕ, armijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m)) (Classical.propDecidable _)
    (fun h ↦ ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `armijoBacktrackStep`. -/
theorem armijoBacktrackStep_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) :
    armijoBacktrackStep g x₀ R x grad ϖ₀ δ ξ =
      @dite ℝ (∃ m : ℕ, armijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m))
        (Classical.propDecidable _)
        (fun h ↦ ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  rw [armijoBacktrackStep]

/-- Nonnegativity of `armijoBacktrackStep` for `0 ≤ ϖ₀` and `0 ≤ δ`. -/
theorem armijoBacktrackStep_nonneg {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) :
    0 ≤ armijoBacktrackStep g x₀ R x grad ϖ₀ δ ξ := by
  rw [armijoBacktrackStep_def]; split_ifs with h <;> [positivity; exact le_rfl]

/-- Iterative projected gradient ascent sequence `x^(t)` of Algorithm 2 starting from `x₀`. -/
def alg2Iterate {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => WithLp.toLp 2 x₀
  | t + 1 =>
    let x := alg2Iterate g x₀ R grad ϖ₀ δ ξ t
    pgAscentStep g x₀ x (grad x) (armijoBacktrackStep g x₀ R x (grad x) ϖ₀ δ ξ)

/-- Initial iterate `alg2Iterate ... 0 = WithLp.toLp 2 x₀`. -/
theorem alg2Iterate_zero {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) :
    alg2Iterate g x₀ R grad ϖ₀ δ ξ 0 = WithLp.toLp 2 x₀ := by rw [alg2Iterate]

/-- Recurrence relation for `alg2Iterate ... (t + 1)`. -/
theorem alg2Iterate_succ {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) (t : ℕ) :
    alg2Iterate g x₀ R grad ϖ₀ δ ξ (t + 1) =
      let x := alg2Iterate g x₀ R grad ϖ₀ δ ξ t
      pgAscentStep g x₀ x (grad x) (armijoBacktrackStep g x₀ R x (grad x) ϖ₀ δ ξ) := by
  rw [alg2Iterate]

/-- Feasibility preservation: every iterate `x^(t)` of Algorithm 2 lies in
`smallFeasibleBox g x₀`. -/
theorem alg2Iterate_mem_smallFeasibleBox {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) (t : ℕ) :
    alg2Iterate g x₀ R grad ϖ₀ δ ξ t ∈ smallFeasibleBox g x₀ := by
  cases t with
  | zero =>
    rw [alg2Iterate_zero, mem_smallFeasibleBox_iff]
    exact fun n ↦ (mem_smallRegion_iff _ _ _ _).mpr ⟨by linarith [hD n], by linarith [hD n]⟩
  | succ t => rw [alg2Iterate_succ]; exact pgAscentStep_mem_smallFeasibleBox x₀ hD _ _ _

/-- Single-step monotonic ascent along Algorithm 2 iterates. -/
theorem alg2Iterate_succ_ge {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (t : ℕ) :
    R (alg2Iterate g x₀ R grad ϖ₀ δ ξ t) ≤ R (alg2Iterate g x₀ R grad ϖ₀ δ ξ (t + 1)) := by
  classical
  rw [alg2Iterate_succ]; dsimp only; set x := alg2Iterate g x₀ R grad ϖ₀ δ ξ t
  rw [armijoBacktrackStep_def]; split_ifs with h
  · have hcond :=
      (armijoAscentCond_iff _ _ _ _ _ _ _).mp (@Nat.find_spec _ (Classical.decPred _) h)
    linarith [show 0 ≤ ξ * (ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) h) * ‖grad x‖ ^ 2 by
      positivity]
  · rw [pgAscentStep_zero (alg2Iterate_mem_smallFeasibleBox x₀ hD R grad ϖ₀ δ ξ t)]

/-- Monotonicity of objective values across all iterations `t₁ ≤ t₂` of Algorithm 2. -/
theorem alg2Iterate_monotone {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) :
    Monotone (fun t ↦ R (alg2Iterate g x₀ R grad ϖ₀ δ ξ t)) :=
  monotone_nat_of_le_succ fun t ↦ alg2Iterate_succ_ge x₀ hD R grad hϖ₀ hδ hξ t

/-- Strict ascent at any interior iterate `x^(t)` where `R` has nonzero gradient `grad x^(t)`. -/
theorem alg2Iterate_strict_asc_of_interior {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) {t : ℕ}
    (hgrad : HasFDerivAt R (innerSL ℝ (grad (alg2Iterate g x₀ R grad ϖ₀ δ ξ t)))
      (alg2Iterate g x₀ R grad ϖ₀ δ ξ t))
    (hgrad_ne : grad (alg2Iterate g x₀ R grad ϖ₀ δ ξ t) ≠ 0)
    (hx_int : ∀ n : Fin N, alg2Iterate g x₀ R grad ϖ₀ δ ξ t n ∈
      Set.Ioo (x₀ n - g.smallLength n / 2) (x₀ n + g.smallLength n / 2)) :
    R (alg2Iterate g x₀ R grad ϖ₀ δ ξ t) < R (alg2Iterate g x₀ R grad ϖ₀ δ ξ (t + 1)) := by
  classical
  have hex := exists_armijoAscent_interior g x₀ R (alg2Iterate g x₀ R grad ϖ₀ δ ξ t)
    (grad (alg2Iterate g x₀ R grad ϖ₀ δ ξ t)) hgrad hgrad_ne hx_int hϖ₀ hδ₀ hδ₁ hξ₀ hξ₁
  rw [alg2Iterate_succ]; dsimp only; set x := alg2Iterate g x₀ R grad ϖ₀ δ ξ t
  rw [armijoBacktrackStep_def, dite_eq_left hex]
  have hcond :=
    (armijoAscentCond_iff _ _ _ _ _ _ _).mp (@Nat.find_spec _ (Classical.decPred _) hex)
  have hinc : 0 < ξ * (ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) hex) * ‖grad x‖ ^ 2 :=
    mul_pos (mul_pos hξ₀ (mul_pos hϖ₀ (pow_pos hδ₀ _)))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hgrad_ne))
  linarith

/-! ### 2. Repaired Boundary Armijo Condition and Global Termination -/

/-- Repaired Armijo-Goldstein sufficient ascent condition along the projected gradient arc:
checks `R (P(x + ϖ grad)) ≥ R x + ξ ⟪grad, P(x + ϖ grad) - x⟫_ℝ`. -/
def repairedArmijoAscentCond {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    (ξ varpi : ℝ) : Prop :=
  R (pgAscentStep g x₀ x grad varpi) ≥
    R x + ξ * ⟪grad, pgAscentStep g x₀ x grad varpi - x⟫_ℝ

/-- Inequality characterization of `repairedArmijoAscentCond`. -/
theorem repairedArmijoAscentCond_iff {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N)) (ξ varpi : ℝ) :
    repairedArmijoAscentCond g x₀ R x grad ξ varpi ↔
      R x + ξ * ⟪grad, pgAscentStep g x₀ x grad varpi - x⟫_ℝ ≤
        R (pgAscentStep g x₀ x grad varpi) := by rw [repairedArmijoAscentCond]

/-- Whenever `x + ϖ • grad` stays in `smallFeasibleBox g x₀`, `repairedArmijoAscentCond`
coincides with the original Eq. (54) condition `armijoAscentCond`. -/
theorem repairedArmijoAscentCond_iff_armijoAscentCond_of_mem {N K : ℕ} {g : PassGeometry N K}
    {x₀ : Fin N → ℝ} (R : EuclideanSpace ℝ (Fin N) → ℝ) {x grad : EuclideanSpace ℝ (Fin N)}
    {ξ varpi : ℝ} (hmem : x + varpi • grad ∈ smallFeasibleBox g x₀) :
    repairedArmijoAscentCond g x₀ R x grad ξ varpi ↔
      armijoAscentCond g x₀ R x grad ξ varpi := by
  rw [repairedArmijoAscentCond_iff, armijoAscentCond_iff, pgAscentStep_def, boxProj_eq_self hmem,
    add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc]

/-- Projected-arc inner-product lower bound: for every `x ∈ smallFeasibleBox g x₀` and `0 < ϖ`,
`(1 / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2 ≤ ⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ`. -/
theorem inner_grad_pgAscentStep_sub_ge {N K : ℕ} {g : PassGeometry N K} {x₀ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ smallFeasibleBox g x₀)
    (grad : EuclideanSpace ℝ (Fin N)) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    (1 / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2 ≤
      ⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ := by
  have hD := smallLength_nonneg_of_mem_box ((mem_smallFeasibleBox_iff g x₀ x).mp hx)
  have hle := Optimization.inner_neg_smul_metricProj_le (isClosed_smallFeasibleBox g x₀)
    (convex_smallFeasibleBox g x₀) hx (-grad) hϖ
  rw [← pgAscentStep_eq_metricProj x₀ hD, inner_neg_left] at hle; linarith

/-- Nonnegativity of `⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ` for `x ∈ smallFeasibleBox g x₀`
and `0 ≤ ϖ`. -/
theorem inner_grad_pgAscentStep_sub_nonneg {N K : ℕ} {g : PassGeometry N K} {x₀ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ smallFeasibleBox g x₀)
    (grad : EuclideanSpace ℝ (Fin N)) {ϖ : ℝ} (hϖ : 0 ≤ ϖ) :
    0 ≤ ⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ := by
  rcases hϖ.eq_or_lt with rfl | hpos
  · rw [pgAscentStep_zero hx, sub_self, inner_zero_right]
  · exact (by positivity : 0 ≤ (1 / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2).trans
      (inner_grad_pgAscentStep_sub_ge hx grad hpos)

/-- `repairedArmijoAscentCond` implies quadratic sufficient ascent
`R x + (ξ / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2 ≤ R (pgAscentStep g x₀ x grad ϖ)`. -/
theorem repairedArmijoAscentCond_implies_quadratic {N K : ℕ} {g : PassGeometry N K}
    {x₀ : Fin N → ℝ} {R : EuclideanSpace ℝ (Fin N) → ℝ} {x grad : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ smallFeasibleBox g x₀) {ξ ϖ : ℝ} (hξ : 0 ≤ ξ) (hϖ : 0 < ϖ)
    (hcond : repairedArmijoAscentCond g x₀ R x grad ξ ϖ) :
    R x + (ξ / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2 ≤
      R (pgAscentStep g x₀ x grad ϖ) := by
  have hmul := mul_le_mul_of_nonneg_left (inner_grad_pgAscentStep_sub_ge hx grad hϖ) hξ
  have hcond' := (repairedArmijoAscentCond_iff _ _ _ _ _ _ _).mp hcond
  have heq : (ξ / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2 =
      ξ * ((1 / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2) := by ring
  linarith

/-- 4-way first-order stationarity equivalence on `smallFeasibleBox g x₀` for maximizing with
ascent direction `grad`. -/
theorem smallFeasibleBox_criticality_tfae {N K : ℕ} {g : PassGeometry N K} {x₀ : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ smallFeasibleBox g x₀)
    (grad : EuclideanSpace ℝ (Fin N)) :
    List.TFAE
      [ pgAscentStep g x₀ x grad 1 = x,
        ∀ y ∈ smallFeasibleBox g x₀, ⟪grad, y - x⟫_ℝ ≤ 0,
        grad ∈ Optimization.normalCone (smallFeasibleBox g x₀) x,
        Optimization.projectedGradient (smallFeasibleBox g x₀) (-grad) x = 0 ] := by
  have hD := smallLength_nonneg_of_mem_box ((mem_smallFeasibleBox_iff g x₀ x).mp hx)
  have htfae := Optimization.criticality_tfae (isClosed_smallFeasibleBox g x₀)
    (convex_smallFeasibleBox g x₀) hx (-grad)
  tfae_have 1 ↔ 4 := by rw [pgAscentStep_eq_metricProj x₀ hD, one_smul]; exact htfae.out 1 4
  tfae_have 2 ↔ 4 := by
    have h2 : (∀ y ∈ smallFeasibleBox g x₀, ⟪grad, y - x⟫_ℝ ≤ 0) ↔
        ∀ y ∈ smallFeasibleBox g x₀, 0 ≤ ⟪-grad, y - x⟫_ℝ := by
      simp only [inner_neg_left, neg_nonneg]
    exact h2.trans (htfae.out 2 4)
  tfae_have 3 ↔ 4 := by
    have h3 : grad ∈ Optimization.normalCone (smallFeasibleBox g x₀) x ↔
        - -grad ∈ Optimization.normalCone (smallFeasibleBox g x₀) x := by rw [neg_neg]
    exact h3.trans (htfae.out 3 4)
  tfae_finish

/-- At any non-stationary feasible point `x`, every positive step size `ϖ > 0` yields a strictly
nonzero projected gradient step `pgAscentStep g x₀ x grad ϖ ≠ x`. -/
theorem pgAscentStep_ne_self_of_nonstationary {N K : ℕ} {g : PassGeometry N K} {x₀ : Fin N → ℝ}
    {x grad : EuclideanSpace ℝ (Fin N)} (hx : x ∈ smallFeasibleBox g x₀)
    (hstat : Optimization.projectedGradient (smallFeasibleBox g x₀) (-grad) x ≠ 0)
    {ϖ : ℝ} (hϖ : 0 < ϖ) : pgAscentStep g x₀ x grad ϖ ≠ x := by
  have hD := smallLength_nonneg_of_mem_box ((mem_smallFeasibleBox_iff g x₀ x).mp hx)
  have h1_ne : pgAscentStep g x₀ x grad 1 ≠ x := fun h1 ↦
    hstat (((smallFeasibleBox_criticality_tfae hx grad).out 1 4).mp h1)
  have h1_pos : 0 < ‖pgAscentStep g x₀ x grad 1 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1_ne)
  have hϖ_pos : 0 < ‖pgAscentStep g x₀ x grad ϖ - x‖ := by
    rcases le_or_gt ϖ 1 with hle | hlt
    · have hant := Optimization.norm_metricProj_sub_smul_div_antitone
        (isClosed_smallFeasibleBox g x₀) (convex_smallFeasibleBox g x₀) hx (-grad) hϖ hle
      rw [← pgAscentStep_eq_metricProj x₀ hD, ← pgAscentStep_eq_metricProj x₀ hD, div_one] at hant
      exact (mul_pos h1_pos hϖ).trans_le ((le_div_iff₀ hϖ).mp hant)
    · have hmono := Optimization.norm_metricProj_sub_smul_mono
        (isClosed_smallFeasibleBox g x₀) (convex_smallFeasibleBox g x₀) hx (-grad) one_pos hlt.le
      rw [← pgAscentStep_eq_metricProj x₀ hD, ← pgAscentStep_eq_metricProj x₀ hD] at hmono
      exact h1_pos.trans_le hmono
  exact sub_ne_zero.mp (norm_pos_iff.mp hϖ_pos)

/-- At any non-stationary feasible point `x`, every positive step size `ϖ > 0` yields a strictly
positive feasible directional inner product `0 < ⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ`. -/
theorem inner_grad_pgAscentStep_sub_pos {N K : ℕ} {g : PassGeometry N K} {x₀ : Fin N → ℝ}
    {x grad : EuclideanSpace ℝ (Fin N)} (hx : x ∈ smallFeasibleBox g x₀)
    (hstat : Optimization.projectedGradient (smallFeasibleBox g x₀) (-grad) x ≠ 0)
    {ϖ : ℝ} (hϖ : 0 < ϖ) : 0 < ⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ := by
  have hne := sub_ne_zero.mpr (pgAscentStep_ne_self_of_nonstationary hx hstat hϖ)
  exact (by positivity : 0 < (1 / ϖ) * ‖pgAscentStep g x₀ x grad ϖ - x‖ ^ 2).trans_le
    (inner_grad_pgAscentStep_sub_ge hx grad hϖ)

/-- Global finite termination and strict ascent of the repaired Armijo backtracking rule: for any
feasible point `x ∈ smallFeasibleBox g x₀` (interior or boundary) that is non-stationary,
backtracking with `ϖ = ϖ₀ δ^m` finds `m` satisfying `repairedArmijoAscentCond` and strictly
increasing `R`. -/
theorem exists_repairedArmijoAscent {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    (hx : x ∈ smallFeasibleBox g x₀) (hgrad : HasFDerivAt R (innerSL ℝ grad) x)
    (hstat : Optimization.projectedGradient (smallFeasibleBox g x₀) (-grad) x ≠ 0)
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) :
    ∃ m : ℕ,
      repairedArmijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m) ∧
      R x < R (pgAscentStep g x₀ x grad (ϖ₀ * δ ^ m)) := by
  have hD := smallLength_nonneg_of_mem_box ((mem_smallFeasibleBox_iff g x₀ x).mp hx)
  set c : ℝ := ‖pgAscentStep g x₀ x grad 1 - x‖
  have hc : 0 < c :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (pgAscentStep_ne_self_of_nonstationary hx hstat one_pos))
  set ε : ℝ := (1 - ξ) * c
  have hp_cont : Continuous (fun ϖ : ℝ ↦ pgAscentStep g x₀ x grad ϖ) := by
    rw [show (fun ϖ : ℝ ↦ pgAscentStep g x₀ x grad ϖ) =
        fun ϖ : ℝ ↦ Optimization.metricProj (smallFeasibleBox g x₀) (x - ϖ • (-grad)) from
      funext (pgAscentStep_eq_metricProj x₀ hD x grad)]
    exact (Optimization.continuous_metricProj (smallFeasibleBox g x₀)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))
  have hp0 : Filter.Tendsto (fun ϖ : ℝ ↦ pgAscentStep g x₀ x grad ϖ) (nhds (0 : ℝ)) (nhds x) := by
    simpa [pgAscentStep_zero hx grad] using hp_cont.tendsto (0 : ℝ)
  have hbound : ∀ᶠ ϖ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |R (pgAscentStep g x₀ x grad ϖ) - R x - ⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ| ≤
        ε * ‖pgAscentStep g x₀ x grad ϖ - x‖ := by
    simpa [Real.norm_eq_abs, innerSL_apply_apply] using
      (hp0.mono_left nhdsWithin_le_nhds).eventually
        (hgrad.isLittleO.bound (mul_pos (sub_pos.mpr hξ₁) hc))
  have hev : ∀ᶠ ϖ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ϖ ∧ ϖ < 1 ∧
      |R (pgAscentStep g x₀ x grad ϖ) - R x - ⟪grad, pgAscentStep g x₀ x grad ϖ - x⟫_ℝ| ≤
        ε * ‖pgAscentStep g x₀ x grad ϖ - x‖ :=
    eventually_mem_nhdsWithin.and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)).and hbound)
  obtain ⟨m, hm_pos, hm_lt, hm_bd⟩ :=
    ((tendsto_geom_nhdsWithin_Ioi hϖ₀ hδ₀ hδ₁).eventually hev).exists
  set ϖ : ℝ := ϖ₀ * δ ^ m; set d : EuclideanSpace ℝ (Fin N) := pgAscentStep g x₀ x grad ϖ - x
  have hant := Optimization.norm_metricProj_sub_smul_div_antitone
    (isClosed_smallFeasibleBox g x₀) (convex_smallFeasibleBox g x₀) hx (-grad) hm_pos hm_lt.le
  rw [← pgAscentStep_eq_metricProj x₀ hD, ← pgAscentStep_eq_metricProj x₀ hD, div_one] at hant
  have hcϖ : c * ϖ ≤ ‖d‖ := (le_div_iff₀ hm_pos).mp hant
  have hdesc := inner_grad_pgAscentStep_sub_ge hx grad hm_pos
  have hcd_le : c * ‖d‖ ≤ ⟪grad, d⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hcϖ (by positivity : 0 ≤ (1 / ϖ) * ‖d‖)
    have h1 : ((1 / ϖ) * ‖d‖) * (c * ϖ) = c * ‖d‖ := by field_simp [hm_pos.ne']
    have h2 : ((1 / ϖ) * ‖d‖) * ‖d‖ = (1 / ϖ) * ‖d‖ ^ 2 := by ring
    linarith
  have hεd : ε * ‖d‖ ≤ (1 - ξ) * ⟪grad, d⟫_ℝ := by
    change ((1 - ξ) * c) * ‖d‖ ≤ (1 - ξ) * ⟪grad, d⟫_ℝ
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcd_le (sub_nonneg.mpr hξ₁.le)
  have hneg_abs := (neg_le_abs (R (pgAscentStep g x₀ x grad ϖ) - R x - ⟪grad, d⟫_ℝ)).trans hm_bd
  have hcond : repairedArmijoAscentCond g x₀ R x grad ξ ϖ :=
    (repairedArmijoAscentCond_iff _ _ _ _ _ _ _).mpr (by linarith)
  have hcond' := (repairedArmijoAscentCond_iff _ _ _ _ _ _ _).mp hcond
  exact ⟨m, hcond, by linarith [mul_pos hξ₀ (inner_grad_pgAscentStep_sub_pos hx hstat hm_pos)]⟩

/-- Corollary of `exists_repairedArmijoAscent` using `pgAscentStep g x₀ x grad 1 ≠ x`. -/
theorem exists_repairedArmijoAscent_of_step_ne {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    (hx : x ∈ smallFeasibleBox g x₀) (hgrad : HasFDerivAt R (innerSL ℝ grad) x)
    (hstep : pgAscentStep g x₀ x grad 1 ≠ x)
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) :
    ∃ m : ℕ,
      repairedArmijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m) ∧
      R x < R (pgAscentStep g x₀ x grad (ϖ₀ * δ ^ m)) :=
  exists_repairedArmijoAscent g x₀ R x grad hx hgrad
    (fun h0 ↦ hstep (((smallFeasibleBox_criticality_tfae hx grad).out 1 4).mpr h0))
    hϖ₀ hδ₀ hδ₁ hξ₀ hξ₁

/-- Corollary of `exists_repairedArmijoAscent` assuming a strictly ascending feasible direction
`∃ y ∈ smallFeasibleBox g x₀, 0 < ⟪grad, y - x⟫_ℝ`. -/
theorem exists_repairedArmijoAscent_of_exists_inner_pos {N K : ℕ} (g : PassGeometry N K)
    (x₀ : Fin N → ℝ) (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    (hx : x ∈ smallFeasibleBox g x₀) (hgrad : HasFDerivAt R (innerSL ℝ grad) x)
    (hdir : ∃ y ∈ smallFeasibleBox g x₀, 0 < ⟪grad, y - x⟫_ℝ)
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) :
    ∃ m : ℕ,
      repairedArmijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m) ∧
      R x < R (pgAscentStep g x₀ x grad (ϖ₀ * δ ^ m)) := by
  refine exists_repairedArmijoAscent g x₀ R x grad hx hgrad (fun h0 ↦ ?_) hϖ₀ hδ₀ hδ₁ hξ₀ hξ₁
  obtain ⟨y, hy, hy_pos⟩ := hdir
  have hle : ∀ z ∈ smallFeasibleBox g x₀, ⟪grad, z - x⟫_ℝ ≤ 0 :=
    ((smallFeasibleBox_criticality_tfae hx grad).out 2 4).mpr h0
  exact absurd (hle y hy) (not_le_of_gt hy_pos)

/-- Backtracking step size `ϖ^(t) = ϖ₀ δ^m` for `repairedArmijoAscentCond`, or `0`. -/
def repairedArmijoBacktrackStep {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) : ℝ :=
  @dite ℝ (∃ m : ℕ, repairedArmijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m))
    (Classical.propDecidable _)
    (fun h ↦ ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `repairedArmijoBacktrackStep`. -/
theorem repairedArmijoBacktrackStep_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) :
    repairedArmijoBacktrackStep g x₀ R x grad ϖ₀ δ ξ =
      @dite ℝ (∃ m : ℕ, repairedArmijoAscentCond g x₀ R x grad ξ (ϖ₀ * δ ^ m))
        (Classical.propDecidable _)
        (fun h ↦ ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  rw [repairedArmijoBacktrackStep]

/-- Nonnegativity of `repairedArmijoBacktrackStep` for `0 ≤ ϖ₀` and `0 ≤ δ`. -/
theorem repairedArmijoBacktrackStep_nonneg {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (x grad : EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) :
    0 ≤ repairedArmijoBacktrackStep g x₀ R x grad ϖ₀ δ ξ := by
  rw [repairedArmijoBacktrackStep_def]; split_ifs with h <;> [positivity; exact le_rfl]

/-- Repaired Algorithm 2 sequence `x^(t)` starting from `x₀` via `repairedArmijoBacktrackStep`. -/
def repairedAlg2Iterate {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => WithLp.toLp 2 x₀
  | t + 1 =>
    let x := repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t
    pgAscentStep g x₀ x (grad x) (repairedArmijoBacktrackStep g x₀ R x (grad x) ϖ₀ δ ξ)

/-- Initial iterate `repairedAlg2Iterate ... 0 = WithLp.toLp 2 x₀`. -/
theorem repairedAlg2Iterate_zero {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) :
    repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ 0 = WithLp.toLp 2 x₀ := by rw [repairedAlg2Iterate]

/-- Recurrence relation for `repairedAlg2Iterate ... (t + 1)`. -/
theorem repairedAlg2Iterate_succ {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) (t : ℕ) :
    repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ (t + 1) =
      let x := repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t
      pgAscentStep g x₀ x (grad x) (repairedArmijoBacktrackStep g x₀ R x (grad x) ϖ₀ δ ξ) := by
  rw [repairedAlg2Iterate]

/-- Feasibility preservation along `repairedAlg2Iterate`. -/
theorem repairedAlg2Iterate_mem_smallFeasibleBox {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (ϖ₀ δ ξ : ℝ) (t : ℕ) :
    repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t ∈ smallFeasibleBox g x₀ := by
  cases t with
  | zero =>
    rw [repairedAlg2Iterate_zero, mem_smallFeasibleBox_iff]
    exact fun n ↦ (mem_smallRegion_iff _ _ _ _).mpr ⟨by linarith [hD n], by linarith [hD n]⟩
  | succ t => rw [repairedAlg2Iterate_succ]; exact pgAscentStep_mem_smallFeasibleBox x₀ hD _ _ _

/-- Single-step monotonic ascent along `repairedAlg2Iterate`. -/
theorem repairedAlg2Iterate_succ_ge {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (t : ℕ) :
    R (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t) ≤
      R (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ (t + 1)) := by
  classical
  rw [repairedAlg2Iterate_succ]; dsimp only; set x := repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t
  have hx_mem := repairedAlg2Iterate_mem_smallFeasibleBox x₀ hD R grad ϖ₀ δ ξ t
  rw [repairedArmijoBacktrackStep_def]; split_ifs with h
  · have hcond :=
      (repairedArmijoAscentCond_iff _ _ _ _ _ _ _).mp (@Nat.find_spec _ (Classical.decPred _) h)
    linarith [mul_nonneg hξ (inner_grad_pgAscentStep_sub_nonneg hx_mem (grad x)
      (by positivity : 0 ≤ ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) h))]
  · rw [pgAscentStep_zero hx_mem]

/-- Monotonicity of objective values along `repairedAlg2Iterate`. -/
theorem repairedAlg2Iterate_monotone {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) :
    Monotone (fun t ↦ R (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t)) :=
  monotone_nat_of_le_succ fun t ↦ repairedAlg2Iterate_succ_ge x₀ hD R grad hϖ₀ hδ hξ t

/-- Strict ascent at any non-stationary feasible iterate of `repairedAlg2Iterate`. -/
theorem repairedAlg2Iterate_strict_asc {N K : ℕ} {g : PassGeometry N K} (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) {t : ℕ}
    (hgrad : HasFDerivAt R (innerSL ℝ (grad (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t)))
      (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t))
    (hstat : Optimization.projectedGradient (smallFeasibleBox g x₀)
      (-grad (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t))
      (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t) ≠ 0) :
    R (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t) <
      R (repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ (t + 1)) := by
  classical
  set x := repairedAlg2Iterate g x₀ R grad ϖ₀ δ ξ t
  have hx_mem := repairedAlg2Iterate_mem_smallFeasibleBox x₀ hD R grad ϖ₀ δ ξ t
  have hex : ∃ m : ℕ, repairedArmijoAscentCond g x₀ R x (grad x) ξ (ϖ₀ * δ ^ m) :=
    (exists_repairedArmijoAscent g x₀ R x (grad x) hx_mem hgrad hstat hϖ₀ hδ₀ hδ₁ hξ₀ hξ₁).imp
      fun _ h ↦ h.1
  rw [repairedAlg2Iterate_succ]; dsimp only
  rw [repairedArmijoBacktrackStep_def, dite_eq_left hex]
  have hcond :=
    (repairedArmijoAscentCond_iff _ _ _ _ _ _ _).mp (@Nat.find_spec _ (Classical.decPred _) hex)
  linarith [mul_pos hξ₀ (inner_grad_pgAscentStep_sub_pos hx_mem hstat
    (mul_pos hϖ₀ (pow_pos hδ₀ (@Nat.find _ (Classical.decPred _) hex))))]

end Papers.arxiv_2610_30670

end
end
