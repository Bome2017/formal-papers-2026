module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Euclidean and Periodized Gaussian Features and Nonperiodic Universal Approximation

This module formalizes the Euclidean and multi-periodized Gaussian radial basis candidate
features, the random-feature trial space and expansion, and deterministic fixed-width universal
approximation in uniform and $L^2$ topologies on compact domains with nonempty interior from
`arXiv:2608.25300v1`.

## Main declarations

- **Euclidean Gaussian Features**: `euclideanGaussianFeature`,
  `contDiff_euclideanGaussianFeature`, `euclideanGaussianContinuousMap`,
  `continuous_euclideanGaussianContinuousMap`, `euclideanGaussianLp`.
- **Periodized Gaussian Features and Torus Lift**:
  `periodizedGaussian1D`, `periodizedGaussianFeature`, `summable_periodizedGaussian1D`,
  `summable_periodizedGaussianFeature`, `periodizedGaussianFeature_eq_prod`,
  `periodizedGaussianFeature_add_int_mul`, `periodizedGaussianTorus`,
  `continuous_periodizedGaussianTorus`, `continuousOn_periodizedGaussianTorus`.
- **Random-Feature Trial Spaces**: `rfTrialSpace`, `rfExpansion`,
  `rfExpansion_mem_rfTrialSpace`, `mem_rfTrialSpace_iff_exists_rfExpansion`.
- **Deterministic Nonperiodic Universal Approximation and $L^2$ Lift**:
  `span_euclideanGaussianContinuousMap_closure_eq_top`,
  `span_euclideanGaussianLp_closure_eq_top`, `memLpTwoSubmodule`, `lpLinearLift`,
  `lpLinearLift_of_memLp`, `coeFn_lpLinearLift`.

## Source correspondence

- **Section 3.1, Eq. (3.1)**:
  `euclideanGaussianFeature`, `euclideanGaussianContinuousMap`, `euclideanGaussianLp`.
- **Section 3.1, Eq. (3.2)**:
  `periodizedGaussian1D`, `periodizedGaussianFeature`, `periodizedGaussianTorus`.
- **Section 3.1, Eqs. (3.3)–(3.4)**:
  `rfTrialSpace`, `rfExpansion`.
- **Appendix D (nonperiodic fixed-width density)**:
  `span_euclideanGaussianContinuousMap_closure_eq_top`,
  `span_euclideanGaussianLp_closure_eq_top`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Real Topology ENNReal RealInnerProductSpace
open Set Filter MeasureTheory TopologicalSpace

namespace Papers.arxiv_2608_25300

/-- The Euclidean Gaussian radial basis feature centered at `c` with width parameter `σ`,
evaluating `x ↦ exp (-‖x - c‖ ^ 2 / (2 * σ ^ 2))` on `EuclideanSpace ℝ (Fin d)`. -/
def euclideanGaussianFeature {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - c‖ ^ 2 / (2 * σ ^ 2))

theorem euclideanGaussianFeature_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGaussianFeature c σ x = Real.exp (-‖x - c‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Every Euclidean Gaussian radial basis feature is strictly positive everywhere. -/
theorem euclideanGaussianFeature_pos {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < euclideanGaussianFeature c σ x :=
  Real.exp_pos _

/-- Every Euclidean Gaussian radial basis feature is nonnegative everywhere. -/
theorem euclideanGaussianFeature_nonneg {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ euclideanGaussianFeature c σ x :=
  (euclideanGaussianFeature_pos c σ x).le

/-- Every Euclidean Gaussian radial basis feature with nonzero width `σ` is bounded above by `1`. -/
theorem euclideanGaussianFeature_le_one {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {σ : ℝ}
    (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) : euclideanGaussianFeature c σ x ≤ 1 := by
  rw [euclideanGaussianFeature_def, Real.exp_le_one_iff, div_le_iff₀ (by positivity), zero_mul]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- At its center `c`, a Euclidean Gaussian feature with nonzero width evaluates to `1`. -/
@[simp, grind =]
theorem euclideanGaussianFeature_self {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {σ : ℝ}
    (hσ : σ ≠ 0) : euclideanGaussianFeature c σ c = 1 := by
  rw [euclideanGaussianFeature_def, Real.exp_eq_one_iff]
  rw [div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)), zero_mul, sub_self, norm_zero,
    zero_pow two_ne_zero, neg_zero]

/-- Symmetry of `euclideanGaussianFeature` in center `c` and evaluation point `x`. -/
theorem euclideanGaussianFeature_symm {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGaussianFeature c σ x = euclideanGaussianFeature x σ c := by
  simp only [euclideanGaussianFeature_def, norm_sub_rev]

/-- For nonzero width `σ`, `euclideanGaussianFeature c σ` is $C^n$ on $\mathbb{R}^d$. -/
theorem contDiff_euclideanGaussianFeature {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {σ : ℝ}
    (hσ : σ ≠ 0) {n : WithTop ℕ∞} : ContDiff ℝ n (euclideanGaussianFeature c σ) :=
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div contDiff_const
    fun _ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)).exp

/-- Continuity of `euclideanGaussianFeature c σ` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_euclideanGaussianFeature {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Continuous (euclideanGaussianFeature c σ) := by
  unfold euclideanGaussianFeature; fun_prop

/-- The Euclidean Gaussian radial basis feature restricted to `Ω ⊆ EuclideanSpace ℝ (Fin d)` as a
bundled continuous map in `C(Ω, ℝ)`. -/
def euclideanGaussianContinuousMap {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : C(Ω, ℝ) where
  toFun x := euclideanGaussianFeature c σ x.1
  continuous_toFun := (continuous_euclideanGaussianFeature c σ).comp continuous_subtype_val

theorem euclideanGaussianContinuousMap_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (euclideanGaussianContinuousMap Ω c σ : Ω → ℝ) = fun x ↦ euclideanGaussianFeature c σ x.1 := rfl

@[simp, grind =]
theorem euclideanGaussianContinuousMap_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : Ω) :
    euclideanGaussianContinuousMap Ω c σ x = euclideanGaussianFeature c σ x.1 := rfl

/-- Joint continuity of `(c, σ) ↦ euclideanGaussianContinuousMap Ω c σ` from `Ω × [σ_min, σ_max]`
into `C(Ω, ℝ)` whenever `0 < σ_min`. -/
theorem continuous_euclideanGaussianContinuousMap {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) :
    Continuous (fun p : Ω × Set.Icc σ_min σ_max ↦
      euclideanGaussianContinuousMap Ω p.1.1 p.2.1) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hne : ∀ q : (Ω × Set.Icc σ_min σ_max) × Ω, 2 * q.1.2.1 ^ 2 ≠ 0 := fun q ↦ by
    have hpos : 0 < q.1.2.1 := lt_of_lt_of_le hσ_min q.1.2.2.1; positivity
  change Continuous (fun q : (Ω × Set.Icc σ_min σ_max) × Ω ↦
    Real.exp (-‖q.2.1 - q.1.1.1‖ ^ 2 / (2 * q.1.2.1 ^ 2)))
  exact Real.continuous_exp.comp <| Continuous.div
    (((continuous_snd.subtype_val.sub
      (continuous_fst.comp continuous_fst).subtype_val).norm.pow 2).neg)
    (continuous_const.mul ((continuous_snd.comp continuous_fst).subtype_val.pow 2)) hne

/-! ### Periodized Gaussian features and torus lift -/

/-- One-dimensional periodized Gaussian feature of period `L`, center `c`, and width `σ`. -/
def periodizedGaussian1D (L c σ x : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(x - c + (k : ℝ) * L) ^ 2 / (2 * σ ^ 2))

theorem periodizedGaussian1D_def (L c σ x : ℝ) :
    periodizedGaussian1D L c σ x =
      ∑' k : ℤ, Real.exp (-(x - c + (k : ℝ) * L) ^ 2 / (2 * σ ^ 2)) := rfl

/-- Multi-dimensional periodized Gaussian feature on `EuclideanSpace ℝ (Fin d)` with period vector
`L`, center `c`, and width `σ`. -/
def periodizedGaussianFeature {d : ℕ} (L : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' k : Fin d → ℤ,
    Real.exp (-‖x - c + WithLp.toLp 2 (fun ℓ ↦ (k ℓ : ℝ) * L ℓ)‖ ^ 2 / (2 * σ ^ 2))

theorem periodizedGaussianFeature_def {d : ℕ} (L : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    periodizedGaussianFeature L c σ x = ∑' k : Fin d → ℤ,
      Real.exp (-‖x - c + WithLp.toLp 2 (fun ℓ ↦ (k ℓ : ℝ) * L ℓ)‖ ^ 2 / (2 * σ ^ 2)) := rfl

private lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-a)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_) hgeom
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      linarith [mul_le_mul_of_nonneg_left (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2) ha.le]
  exact Summable.of_nat_of_neg hnat
    (by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat)

private lemma exp_shifted_sq_le {L B S y σ : ℝ} (hB : 0 ≤ B) (hS : 0 < S)
    (hy : |y| ≤ B) (hσ0 : σ ≠ 0) (hσS : |σ| ≤ S) (k : ℤ) :
    Real.exp (-(y + (k : ℝ) * L) ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (B ^ 2 / (2 * S ^ 2)) * Real.exp (-(L ^ 2 / (4 * S ^ 2)) * (k : ℝ) ^ 2) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  have hy2 : y ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
  have hσ2 : σ ^ 2 ≤ S ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hS.le])
  have hσpos : 0 < 2 * σ ^ 2 := by positivity
  have hSpos : 0 < 2 * S ^ 2 := by positivity
  set t : ℝ := (k : ℝ) * L
  have hquad : t ^ 2 / 2 - B ^ 2 ≤ (y + t) ^ 2 := by nlinarith [sq_nonneg (t + 2 * y)]
  have hmain : (t ^ 2 / 2 - B ^ 2) / (2 * S ^ 2) ≤ (y + t) ^ 2 / (2 * σ ^ 2) := by
    rcases le_or_gt 0 (t ^ 2 / 2 - B ^ 2) with hnn | hneg
    · exact (div_le_div_of_nonneg_right hquad hSpos.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hσpos (by linarith))
    · exact (div_nonpos_of_nonpos_of_nonneg hneg.le hSpos.le).trans (by positivity)
  have hrew : B ^ 2 / (2 * S ^ 2) + -(L ^ 2 / (4 * S ^ 2)) * (k : ℝ) ^ 2 =
      -((t ^ 2 / 2 - B ^ 2) / (2 * S ^ 2)) := by dsimp [t]; ring
  rw [hrew, neg_div]; linarith

/-- Summability of the lattice series defining `periodizedGaussian1D L c σ x` when `0 < L` and
`σ ≠ 0`. -/
theorem summable_periodizedGaussian1D {L : ℝ} (hL : 0 < L) (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-(x - c + (k : ℝ) * L) ^ 2 / (2 * σ ^ 2))) :=
  Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _)
    (fun k ↦ exp_shifted_sq_le (abs_nonneg (x - c)) (abs_pos.mpr hσ) le_rfl hσ le_rfl k)
    ((summable_exp_neg_mul_int_sq (by have := abs_pos.mpr hσ; positivity)).mul_left _)

/-- Strict positivity of `periodizedGaussian1D L c σ x` when `0 < L` and `σ ≠ 0`. -/
theorem periodizedGaussian1D_pos {L : ℝ} (hL : 0 < L) (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    0 < periodizedGaussian1D L c σ x :=
  lt_of_lt_of_le (Real.exp_pos _)
    ((summable_periodizedGaussian1D hL c hσ x).le_tsum (0 : ℤ) fun _ _ ↦ Real.exp_nonneg _)

/-- Nonnegativity of `periodizedGaussian1D L c σ x`. -/
theorem periodizedGaussian1D_nonneg (L c σ x : ℝ) : 0 ≤ periodizedGaussian1D L c σ x :=
  tsum_nonneg fun _ ↦ Real.exp_nonneg _

/-- Shifting `x` by an integer multiple of `L` leaves `periodizedGaussian1D L c σ` invariant. -/
theorem periodizedGaussian1D_add_int_mul (L c σ x : ℝ) (m : ℤ) :
    periodizedGaussian1D L c σ (x + (m : ℝ) * L) = periodizedGaussian1D L c σ x := by
  rw [periodizedGaussian1D_def, periodizedGaussian1D_def, ← (Equiv.addRight (-m)).tsum_eq]
  congr 1 with k; congr 2; simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg]; ring

/-- Periodicity of `periodizedGaussian1D L c σ` with period `L`. -/
theorem periodizedGaussian1D_periodic (L c σ : ℝ) :
    Function.Periodic (periodizedGaussian1D L c σ) L := fun x ↦ by
  simpa using periodizedGaussian1D_add_int_mul L c σ x 1

/-- Shifting the center `c` by an integer multiple of `L` leaves `periodizedGaussian1D L c σ`
invariant. -/
theorem periodizedGaussian1D_add_int_mul_center (L c σ x : ℝ) (m : ℤ) :
    periodizedGaussian1D L (c + (m : ℝ) * L) σ x = periodizedGaussian1D L c σ x := by
  rw [periodizedGaussian1D_def, periodizedGaussian1D_def, ← (Equiv.addRight m).tsum_eq]
  congr 1 with k; congr 2; simp only [Equiv.coe_addRight, Int.cast_add]; ring

/-- Joint continuity of `(c, σ, x) ↦ periodizedGaussian1D L c σ x` for `0 < L` and
`σ ∈ [σ_min, σ_max]` with `0 < σ_min`. -/
theorem continuous_periodizedGaussian1D_uncurry {L σ_min σ_max : ℝ} (hL : 0 < L)
    (hσ_min : 0 < σ_min) :
    Continuous (fun p : ℝ × Set.Icc σ_min σ_max × ℝ ↦
      periodizedGaussian1D L p.1 p.2.1.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  rcases le_or_gt σ_min σ_max with hle | hgt
  · have hS : 0 < σ_max := lt_of_lt_of_le hσ_min hle
    let B : ℝ := |p₀.2.2 - p₀.1| + 2
    let U : Set (ℝ × Set.Icc σ_min σ_max × ℝ) := { p | |p.2.2 - p.1| < B }
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_snd.snd.sub continuous_fst).abs continuous_const
    have hp₀U : p₀ ∈ U := by dsimp [U, B]; linarith
    have hu : Summable (fun k : ℤ ↦ Real.exp (B ^ 2 / (2 * σ_max ^ 2)) *
        Real.exp (-(L ^ 2 / (4 * σ_max ^ 2)) * (k : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_int_sq (by positivity)).mul_left _
    refine (continuousOn_tsum (fun k ↦ Continuous.continuousOn ?_) hu
      (fun k p hp ↦ ?_)).continuousAt (hU_open.mem_nhds hp₀U)
    · have hne : ∀ q : ℝ × Set.Icc σ_min σ_max × ℝ, 2 * q.2.1.1 ^ 2 ≠ 0 := fun q ↦ by
        have hq : 0 < q.2.1.1 := lt_of_lt_of_le hσ_min q.2.1.2.1; positivity
      exact Real.continuous_exp.comp <| Continuous.div
        ((((continuous_snd.snd.sub continuous_fst).add continuous_const).pow 2).neg)
        (continuous_const.mul (continuous_snd.fst.subtype_val.pow 2)) hne
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hσ_pos : 0 < p.2.1.1 := lt_of_lt_of_le hσ_min p.2.1.2.1
      exact exp_shifted_sq_le (by positivity) hS (le_of_lt hp) hσ_pos.ne'
        ((abs_of_pos hσ_pos).symm ▸ p.2.1.2.2) k
  · exact False.elim (not_le_of_gt hgt (p₀.2.1.2.1.trans p₀.2.1.2.2))

/-- Continuity of `periodizedGaussian1D L c σ` when `0 < L`. -/
theorem continuous_periodizedGaussian1D {L : ℝ} (hL : 0 < L) (c σ : ℝ) :
    Continuous (periodizedGaussian1D L c σ) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [show periodizedGaussian1D L c 0 = fun _ ↦ ∑' _ : ℤ, (1 : ℝ) by
      ext x; simp [periodizedGaussian1D_def, zero_pow two_ne_zero]]
    exact continuous_const
  · rw [show periodizedGaussian1D L c σ = periodizedGaussian1D L c |σ| by
      ext x; simp only [periodizedGaussian1D_def, sq_abs]]
    let σ' : Set.Icc |σ| |σ| := ⟨|σ|, le_rfl, le_rfl⟩
    exact (continuous_periodizedGaussian1D_uncurry hL (abs_pos.mpr hσ)).comp
      (continuous_const.prodMk ((continuous_const (y := σ')).prodMk continuous_id))

private lemma summable_and_tsum_prod_pi :
    ∀ (d : ℕ) (g : Fin d → ℤ → ℝ), (∀ ℓ k, 0 ≤ g ℓ k) → (∀ ℓ, Summable (g ℓ)) →
      Summable (fun k : Fin d → ℤ ↦ ∏ ℓ : Fin d, g ℓ (k ℓ)) ∧
        (∑' k : Fin d → ℤ, ∏ ℓ : Fin d, g ℓ (k ℓ)) = ∏ ℓ : Fin d, ∑' k : ℤ, g ℓ k
  | 0, _, _, _ => ⟨Summable.of_finite, by rw [tsum_fintype]; simp⟩
  | d + 1, g, hg_nn, hg_sum => by
      obtain ⟨hsum_tail, htsum_tail⟩ := summable_and_tsum_prod_pi d (fun ℓ ↦ g ℓ.succ)
        (fun ℓ k ↦ hg_nn ℓ.succ k) (fun ℓ ↦ hg_sum ℓ.succ)
      have hnorm0 : Summable (fun k₀ : ℤ ↦ ‖g 0 k₀‖) := by
        convert hg_sum 0 with k₀; rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn 0 k₀)]
      have hnorm_tail : Summable (fun k' : Fin d → ℤ ↦ ‖∏ ℓ : Fin d, g ℓ.succ (k' ℓ)‖) := by
        convert hsum_tail with k'
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun ℓ _ ↦ hg_nn ℓ.succ (k' ℓ))]
      let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)
      have hcongr : (fun p : ℤ × (Fin d → ℤ) ↦ ∏ ℓ : Fin (d + 1), g ℓ (e p ℓ)) =
          fun p ↦ g 0 p.1 * ∏ ℓ : Fin d, g ℓ.succ (p.2 ℓ) := by
        ext p; rw [Fin.prod_univ_succ]; rfl
      refine ⟨?_, ?_⟩
      · rw [← e.summable_iff]
        change Summable (fun p : ℤ × (Fin d → ℤ) ↦ ∏ ℓ : Fin (d + 1), g ℓ (e p ℓ))
        rw [hcongr]; exact summable_mul_of_summable_norm hnorm0 hnorm_tail
      · rw [← e.tsum_eq, Fin.prod_univ_succ, ← htsum_tail,
          tsum_mul_tsum_of_summable_norm hnorm0 hnorm_tail]
        exact congrArg tsum hcongr

private lemma periodizedGaussianFeature_term_eq_prod {d : ℕ} (L : Fin d → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    Real.exp (-‖x - c + WithLp.toLp 2 (fun ℓ ↦ (k ℓ : ℝ) * L ℓ)‖ ^ 2 / (2 * σ ^ 2)) =
      ∏ ℓ : Fin d, Real.exp (-(x.ofLp ℓ - c.ofLp ℓ + (k ℓ : ℝ) * L ℓ) ^ 2 / (2 * σ ^ 2)) := by
  rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]; congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [neg_div]; rfl

/-- Summability of the lattice series defining `periodizedGaussianFeature L c σ x` when
`∀ ℓ, 0 < L ℓ` and `σ ≠ 0`. -/
theorem summable_periodizedGaussianFeature {d : ℕ} {L : Fin d → ℝ} (hL : ∀ ℓ, 0 < L ℓ)
    (c : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : Fin d → ℤ ↦
      Real.exp (-‖x - c + WithLp.toLp 2 (fun ℓ ↦ (k ℓ : ℝ) * L ℓ)‖ ^ 2 / (2 * σ ^ 2))) := by
  simp_rw [periodizedGaussianFeature_term_eq_prod]
  exact (summable_and_tsum_prod_pi d _ (fun _ _ ↦ Real.exp_nonneg _)
    (fun ℓ ↦ summable_periodizedGaussian1D (hL ℓ) (c.ofLp ℓ) hσ (x.ofLp ℓ))).1

/-- Tensor-product factorization of `periodizedGaussianFeature` into one-dimensional factors. -/
theorem periodizedGaussianFeature_eq_prod {d : ℕ} {L : Fin d → ℝ} (hL : ∀ ℓ, 0 < L ℓ)
    (c : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    periodizedGaussianFeature L c σ x =
      ∏ ℓ : Fin d, periodizedGaussian1D (L ℓ) (c.ofLp ℓ) σ (x.ofLp ℓ) := by
  rw [periodizedGaussianFeature_def]
  simp_rw [periodizedGaussianFeature_term_eq_prod, periodizedGaussian1D_def]
  exact (summable_and_tsum_prod_pi d _ (fun _ _ ↦ Real.exp_nonneg _)
    (fun ℓ ↦ summable_periodizedGaussian1D (hL ℓ) (c.ofLp ℓ) hσ (x.ofLp ℓ))).2

/-- Strict positivity of `periodizedGaussianFeature L c σ x` when `∀ ℓ, 0 < L ℓ` and `σ ≠ 0`. -/
theorem periodizedGaussianFeature_pos {d : ℕ} {L : Fin d → ℝ} (hL : ∀ ℓ, 0 < L ℓ)
    (c : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    0 < periodizedGaussianFeature L c σ x := by
  rw [periodizedGaussianFeature_eq_prod hL c hσ x]
  exact Finset.prod_pos fun ℓ _ ↦ periodizedGaussian1D_pos (hL ℓ) (c.ofLp ℓ) hσ (x.ofLp ℓ)

/-- Nonnegativity of `periodizedGaussianFeature L c σ x`. -/
theorem periodizedGaussianFeature_nonneg {d : ℕ} (L : Fin d → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ periodizedGaussianFeature L c σ x :=
  tsum_nonneg fun _ ↦ Real.exp_nonneg _

/-- Exact multi-periodicity of `periodizedGaussianFeature` under integer lattice shifts `m ⊙ L`. -/
theorem periodizedGaussianFeature_add_int_mul {d : ℕ} (L : Fin d → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    periodizedGaussianFeature L c σ (x + WithLp.toLp 2 (fun ℓ ↦ (m ℓ : ℝ) * L ℓ)) =
      periodizedGaussianFeature L c σ x := by
  rw [periodizedGaussianFeature_def, periodizedGaussianFeature_def, ← (Equiv.addRight (-m)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [show x + WithLp.toLp 2 (fun ℓ ↦ (m ℓ : ℝ) * L ℓ) - c +
      WithLp.toLp 2 (fun ℓ ↦ (Equiv.addRight (-m) k ℓ : ℝ) * L ℓ) =
      x - c + WithLp.toLp 2 (fun ℓ ↦ (k ℓ : ℝ) * L ℓ) by
    ext ℓ; simp only [PiLp.add_apply, PiLp.sub_apply, Equiv.coe_addRight, Pi.add_apply,
      Pi.neg_apply, Int.cast_add, Int.cast_neg]; ring]

/-- Joint continuity of `(c, σ, x) ↦ periodizedGaussianFeature L c σ x` for `∀ ℓ, 0 < L ℓ` and
`σ ∈ [σ_min, σ_max]` with `0 < σ_min`. -/
theorem continuous_periodizedGaussianFeature_uncurry {d : ℕ} {L : Fin d → ℝ}
    (hL : ∀ ℓ, 0 < L ℓ) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × Set.Icc σ_min σ_max ×
      EuclideanSpace ℝ (Fin d) ↦ periodizedGaussianFeature L p.1 p.2.1.1 p.2.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × Set.Icc σ_min σ_max ×
        EuclideanSpace ℝ (Fin d) ↦ periodizedGaussianFeature L p.1 p.2.1.1 p.2.2) =
      fun p ↦ ∏ ℓ : Fin d, periodizedGaussian1D (L ℓ) (p.1.ofLp ℓ) p.2.1.1 (p.2.2.ofLp ℓ) from
    funext fun p ↦ periodizedGaussianFeature_eq_prod hL p.1
      (lt_of_lt_of_le hσ_min p.2.1.2.1).ne' p.2.2]
  have hfac : ∀ ℓ : Fin d, Continuous (fun p : EuclideanSpace ℝ (Fin d) × Set.Icc σ_min σ_max ×
      EuclideanSpace ℝ (Fin d) ↦
      periodizedGaussian1D (L ℓ) (p.1.ofLp ℓ) p.2.1.1 (p.2.2.ofLp ℓ)) := fun ℓ ↦ by
    let g : EuclideanSpace ℝ (Fin d) × Set.Icc σ_min σ_max × EuclideanSpace ℝ (Fin d) →
        ℝ × Set.Icc σ_min σ_max × ℝ := fun p ↦ (p.1.ofLp ℓ, p.2.1, p.2.2.ofLp ℓ)
    have hg : Continuous g := by fun_prop
    exact (continuous_periodizedGaussian1D_uncurry (hL ℓ) hσ_min).comp hg
  fun_prop

/-- Continuity of `periodizedGaussianFeature L c σ` when `∀ ℓ, 0 < L ℓ`. -/
theorem continuous_periodizedGaussianFeature {d : ℕ} {L : Fin d → ℝ} (hL : ∀ ℓ, 0 < L ℓ)
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Continuous (periodizedGaussianFeature L c σ) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [show periodizedGaussianFeature L c 0 = fun _ ↦ ∑' _ : Fin d → ℤ, (1 : ℝ) by
      ext x; simp [periodizedGaussianFeature_def, zero_pow two_ne_zero]]
    exact continuous_const
  · rw [show periodizedGaussianFeature L c σ = periodizedGaussianFeature L c |σ| by
      ext x; simp only [periodizedGaussianFeature_def, sq_abs]]
    let σ' : Set.Icc |σ| |σ| := ⟨|σ|, le_rfl, le_rfl⟩
    rw [show periodizedGaussianFeature L c |σ| =
        (fun p : EuclideanSpace ℝ (Fin d) × Set.Icc |σ| |σ| × EuclideanSpace ℝ (Fin d) ↦
          periodizedGaussianFeature L p.1 p.2.1.1 p.2.2) ∘ fun x ↦ (c, σ', x) from
      funext fun _ ↦ rfl]
    exact (continuous_periodizedGaussianFeature_uncurry hL (abs_pos.mpr hσ)).comp
      (continuous_const.prodMk ((continuous_const (y := σ')).prodMk continuous_id))

private lemma periodizedGaussianFeature_rep_eq {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (y : Fin d → ℝ) :
    periodizedGaussianFeature L c σ
        (WithLp.toLp 2 (fun ℓ ↦ (AddCircle.equivIco (L ℓ) 0 (y ℓ : AddCircle (L ℓ)) : ℝ))) =
      periodizedGaussianFeature L c σ (WithLp.toLp 2 y) := by
  have hm : ∀ ℓ : Fin d, ∃ m : ℤ,
      (AddCircle.equivIco (L ℓ) 0 (y ℓ : AddCircle (L ℓ)) : ℝ) = y ℓ + (m : ℝ) * L ℓ := fun ℓ ↦ by
    set r : ℝ := (AddCircle.equivIco (L ℓ) 0 (y ℓ : AddCircle (L ℓ)) : ℝ)
    have hsub : ((r - y ℓ : ℝ) : AddCircle (L ℓ)) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (L ℓ)).mp hsub
    exact ⟨m, by rw [zsmul_eq_mul] at hm; linarith⟩
  choose m hm using hm
  rw [show WithLp.toLp 2 (fun ℓ ↦ (AddCircle.equivIco (L ℓ) 0 (y ℓ : AddCircle (L ℓ)) : ℝ)) =
      WithLp.toLp 2 y + WithLp.toLp 2 (fun ℓ ↦ (m ℓ : ℝ) * L ℓ) by ext ℓ; simp [hm ℓ],
    periodizedGaussianFeature_add_int_mul]

/-- Continuous lift of `periodizedGaussianFeature L c σ` to `∀ ℓ : Fin d, AddCircle (L ℓ)`. -/
def periodizedGaussianTorus {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ) where
  toFun u := periodizedGaussianFeature L c σ
    (WithLp.toLp 2 (fun ℓ ↦ (AddCircle.equivIco (L ℓ) 0 (u ℓ) : ℝ)))
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Pi.map fun ℓ (t : ℝ) ↦ (t : AddCircle (L ℓ))) :=
      IsOpenQuotientMap.piMap fun ℓ ↦ QuotientAddGroup.isOpenQuotientMap_mk
    rw [hq.isQuotientMap.continuous_iff, show ((fun u : ∀ ℓ, AddCircle (L ℓ) ↦
        periodizedGaussianFeature L c σ
          (WithLp.toLp 2 (fun ℓ ↦ (AddCircle.equivIco (L ℓ) 0 (u ℓ) : ℝ)))) ∘
        Pi.map fun ℓ (t : ℝ) ↦ (t : AddCircle (L ℓ))) =
        fun y : Fin d → ℝ ↦ periodizedGaussianFeature L c σ (WithLp.toLp 2 y) from
      funext fun y ↦ periodizedGaussianFeature_rep_eq L c σ y]
    exact (continuous_periodizedGaussianFeature (fun ℓ ↦ Fact.out) c σ).comp
      (PiLp.continuous_toLp 2 _)

theorem periodizedGaussianTorus_def {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (u : ∀ ℓ : Fin d, AddCircle (L ℓ)) :
    periodizedGaussianTorus L c σ u = periodizedGaussianFeature L c σ
      (WithLp.toLp 2 (fun ℓ ↦ (AddCircle.equivIco (L ℓ) 0 (u ℓ) : ℝ))) := rfl

@[simp]
theorem periodizedGaussianTorus_coe {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (y : Fin d → ℝ) :
    periodizedGaussianTorus L c σ (fun ℓ ↦ (y ℓ : AddCircle (L ℓ))) =
      periodizedGaussianFeature L c σ (WithLp.toLp 2 y) :=
  periodizedGaussianFeature_rep_eq L c σ y

/-- Evaluation of `periodizedGaussianTorus` on the quotient image of `x` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem periodizedGaussianTorus_coe_ofLp {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    periodizedGaussianTorus L c σ (fun ℓ ↦ (x.ofLp ℓ : AddCircle (L ℓ))) =
      periodizedGaussianFeature L c σ x := by simp

/-- Strict positivity of `periodizedGaussianTorus L c σ` when `σ ≠ 0`. -/
theorem periodizedGaussianTorus_pos {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (u : ∀ ℓ : Fin d, AddCircle (L ℓ)) :
    0 < periodizedGaussianTorus L c σ u :=
  periodizedGaussianFeature_pos (fun _ ↦ Fact.out) c hσ _

/-- Joint continuity of `(c, σ) ↦ periodizedGaussianTorus L c σ` on `Ω × [σ_min, σ_max]` whenever
`0 < σ_min`. -/
theorem continuous_periodizedGaussianTorus {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) :
    Continuous (fun p : Ω × Set.Icc σ_min σ_max ↦ periodizedGaussianTorus L p.1.1 p.2.1) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hq : IsOpenQuotientMap (Prod.map (@id (Ω × Set.Icc σ_min σ_max))
      (Pi.map fun ℓ (t : ℝ) ↦ (t : AddCircle (L ℓ)))) :=
    IsOpenQuotientMap.id.prodMap
      (IsOpenQuotientMap.piMap fun ℓ ↦ QuotientAddGroup.isOpenQuotientMap_mk)
  let g : (Ω × Set.Icc σ_min σ_max) × (Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) × Set.Icc σ_min σ_max × EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (q.1.1.1, q.1.2, WithLp.toLp 2 q.2)
  have hg : Continuous g := by fun_prop
  rw [hq.isQuotientMap.continuous_iff, show (Function.uncurry (fun p : Ω × Set.Icc σ_min σ_max ↦
      fun u : ∀ ℓ, AddCircle (L ℓ) ↦ periodizedGaussianTorus L p.1.1 p.2.1 u) ∘
      Prod.map id (Pi.map fun ℓ (t : ℝ) ↦ (t : AddCircle (L ℓ)))) =
      (fun r : EuclideanSpace ℝ (Fin d) × Set.Icc σ_min σ_max × EuclideanSpace ℝ (Fin d) ↦
        periodizedGaussianFeature L r.1 r.2.1.1 r.2.2) ∘ g from
    funext fun ⟨p, y⟩ ↦ periodizedGaussianTorus_coe L p.1.1 p.2.1 y]
  exact (continuous_periodizedGaussianFeature_uncurry (fun ℓ ↦ Fact.out) hσ_min).comp hg

/-- Continuity of `(c, σ) ↦ periodizedGaussianTorus L c σ` on `Ω ×ˢ Set.Icc σ_min σ_max` whenever
`0 < σ_min`. -/
theorem continuousOn_periodizedGaussianTorus {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      periodizedGaussianTorus L p.1 p.2) (Ω ×ˢ Set.Icc σ_min σ_max) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e : ↥(Ω ×ˢ Set.Icc σ_min σ_max) → Ω × Set.Icc σ_min σ_max :=
    fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  have he : Continuous e := Continuous.prodMk
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) fun x ↦ x.2.1)
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun x ↦ x.2.2)
  rw [show (Ω ×ˢ Set.Icc σ_min σ_max).domRestrict
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ periodizedGaussianTorus L p.1 p.2) =
      (fun p : Ω × Set.Icc σ_min σ_max ↦ periodizedGaussianTorus L p.1.1 p.2.1) ∘ e from
    funext fun _ ↦ rfl]
  exact (continuous_periodizedGaussianTorus L Ω hσ_min).comp he

/-! ### Random-feature trial space and expansion -/

/-- The random-feature trial space
$V_M^{\mathrm{RF}} = \mathrm{span}\{\varphi_1, \dots, \varphi_M\}$ spanned by $M$ candidate
functions $\varphi : \mathrm{Fin}\,M \to X \to \mathbb{R}$. -/
def rfTrialSpace {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range φ)

theorem rfTrialSpace_def {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) :
    rfTrialSpace φ = Submodule.span ℝ (Set.range φ) := rfl

/-- Random-feature expansion $\sum_{j=1}^M a_j \varphi_j(x)$ with coefficient vector `a`. -/
def rfExpansion {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) (a : Fin M → ℝ) (x : X) : ℝ :=
  ∑ j : Fin M, a j * φ j x

theorem rfExpansion_def {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) (a : Fin M → ℝ) (x : X) :
    rfExpansion φ a x = ∑ j : Fin M, a j * φ j x := rfl

@[simp, grind =]
theorem rfExpansion_zero {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) (x : X) :
    rfExpansion φ 0 x = 0 := by simp [rfExpansion_def]

@[simp, grind =]
theorem rfExpansion_add {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) (a b : Fin M → ℝ) (x : X) :
    rfExpansion φ (a + b) x = rfExpansion φ a x + rfExpansion φ b x := by
  simp [rfExpansion_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem rfExpansion_smul {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) (r : ℝ) (a : Fin M → ℝ)
    (x : X) : rfExpansion φ (r • a) x = r * rfExpansion φ a x := by
  simp [rfExpansion_def, mul_assoc, Finset.mul_sum]

/-- Each basis candidate `φ j` belongs to `rfTrialSpace φ`. -/
theorem mem_rfTrialSpace_of_index {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) (j : Fin M) :
    φ j ∈ rfTrialSpace φ := Submodule.subset_span ⟨j, rfl⟩

/-- Every random-feature expansion belongs to `rfTrialSpace φ`. -/
theorem rfExpansion_mem_rfTrialSpace {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ) (a : Fin M → ℝ) :
    rfExpansion φ a ∈ rfTrialSpace φ := by
  rw [show rfExpansion φ a = ∑ j : Fin M, a j • φ j by ext x; simp [rfExpansion_def]]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ (a j) (mem_rfTrialSpace_of_index φ j)

/-- A function belongs to `rfTrialSpace φ` if and only if it is `rfExpansion φ a` for some `a`. -/
@[simp, grind =]
theorem mem_rfTrialSpace_iff_exists_rfExpansion {X : Type*} {M : ℕ} (φ : Fin M → X → ℝ)
    {f : X → ℝ} : f ∈ rfTrialSpace φ ↔ ∃ a : Fin M → ℝ, rfExpansion φ a = f := by
  rw [rfTrialSpace_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun a ↦ by
    rw [show (∑ j : Fin M, a j • φ j) = rfExpansion φ a by ext x; simp [rfExpansion_def]]

/-! ### Deterministic fixed-width universal approximation (nonperiodic) -/

private lemma topologicalClosure_span_eq_top_of_denseRange
    {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {L : E →L[ℝ] F} (hL : DenseRange L) {S : Set E}
    (hS : (Submodule.span ℝ S).topologicalClosure = ⊤) {T : Set F} (hT : L '' S = T) :
    (Submodule.span ℝ T).topologicalClosure = ⊤ := by
  have hmap := hL.topologicalClosure_map_submodule hS
  rw [Submodule.map_span] at hmap
  rwa [show (L.toLinearMap : E → F) '' S = T from hT] at hmap

private lemma tendsto_exp_diff_quotient_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {α : ℝ} (hα : 0 < α) (L w : C(X, ℝ)) (g : ℝ → C(X, ℝ))
    (hg : ∀ h x, g h x = w x * Real.exp (2 * α * h * L x)) :
    Tendsto (fun h : ℝ ↦ (2 * α * h)⁻¹ • (g h - w)) (𝓝[≠] (0 : ℝ)) (𝓝 (L * w)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let M : ℝ := 2 * α * (‖L‖ + 1)
  have hM : 0 < M := by positivity
  let K : ℝ := (‖w‖ + 1) * (M ^ 2 / (2 * α)) + 1
  have hK : 0 < K := by positivity
  refine ⟨min (1 / M) (ε / K), by positivity, fun {h} hh_ne hh_dist ↦ ?_⟩
  rw [Real.dist_0_eq_abs] at hh_dist
  have hhM : |h| ≤ 1 / M := le_of_lt (lt_of_lt_of_le hh_dist (min_le_left _ _))
  have hhK : |h| < ε / K := lt_of_lt_of_le hh_dist (min_le_right _ _)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := K * |h|) ?_ ((lt_div_iff₀' hK).mp hhK)
  rw [ContinuousMap.norm_le _ (by positivity)]; intro x
  have hLx : |L x| ≤ ‖L‖ := Real.norm_eq_abs (L x) ▸ L.norm_coe_le_norm x
  have hwx : |w x| ≤ ‖w‖ := Real.norm_eq_abs (w x) ▸ w.norm_coe_le_norm x
  have hh0 : h ≠ 0 := hh_ne
  have hα0 : α ≠ 0 := hα.ne'
  have hu_le : |2 * α * h * L x| ≤ 1 := calc
    |2 * α * h * L x| = 2 * α * |h| * |L x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * α)]
    _ ≤ 2 * α * |h| * (‖L‖ + 1) := by gcongr; linarith
    _ = |h| * M := by dsimp [M]; ring
    _ ≤ (1 / M) * M := by gcongr
    _ = 1 := one_div_mul_cancel hM.ne'
  have hexp_tay : |Real.exp (2 * α * h * L x) - 1 - 2 * α * h * L x| ≤ M ^ 2 * |h| ^ 2 := calc
    |Real.exp (2 * α * h * L x) - 1 - 2 * α * h * L x|
        ≤ (2 * α * h * L x) ^ 2 := Real.abs_exp_sub_one_sub_id_le hu_le
    _ = (2 * α * |L x|) ^ 2 * |h| ^ 2 := by
        rw [mul_pow, mul_pow, ← sq_abs h, ← sq_abs (L x)]; ring
    _ ≤ M ^ 2 * |h| ^ 2 := by gcongr; dsimp [M]; nlinarith [hLx, hα]
  have hpt_eq : ((2 * α * h)⁻¹ • (g h - w) - L * w) x =
      w x * ((2 * α * h)⁻¹ * (Real.exp (2 * α * h * L x) - 1 - 2 * α * h * L x)) := by
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      smul_eq_mul, hg]
    field_simp [hα0, hh0]
  rw [hpt_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * α)]
  have hdiv_le : (2 * α * |h|)⁻¹ * |Real.exp (2 * α * h * L x) - 1 - 2 * α * h * L x|
      ≤ (M ^ 2 / (2 * α)) * |h| := calc
    (2 * α * |h|)⁻¹ * |Real.exp (2 * α * h * L x) - 1 - 2 * α * h * L x|
        ≤ (2 * α * |h|)⁻¹ * (M ^ 2 * |h| ^ 2) := by gcongr
    _ = (M ^ 2 / (2 * α)) * |h| := by
        have habs0 : |h| ≠ 0 := abs_ne_zero.mpr hh0; field_simp [hα0, habs0]
  calc
    |w x| * ((2 * α * |h|)⁻¹ * |Real.exp (2 * α * h * L x) - 1 - 2 * α * h * L x|)
        ≤ (‖w‖ + 1) * ((M ^ 2 / (2 * α)) * |h|) := by gcongr; linarith
    _ ≤ K * |h| := by dsimp [K]; nlinarith [abs_nonneg h]

/-- Fixed-width Euclidean Gaussian radial basis functions with centers in `Ω` span a dense
subspace of `C(Ω, ℝ)` whenever `Ω` is compact with nonempty interior and `0 < σ₀`. -/
theorem span_euclideanGaussianContinuousMap_closure_eq_top {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    (Submodule.span ℝ
      { g : C(Ω, ℝ) | ∃ c ∈ Ω, euclideanGaussianContinuousMap Ω c σ₀ = g }).topologicalClosure =
      ⊤ := by
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_compact
  let α : ℝ := 1 / (2 * σ₀ ^ 2)
  have hα : 0 < α := by positivity
  set S : Submodule ℝ C(Ω, ℝ) :=
    Submodule.span ℝ { g : C(Ω, ℝ) | ∃ c ∈ Ω, euclideanGaussianContinuousMap Ω c σ₀ = g }
  let Sbar : Submodule ℝ C(Ω, ℝ) := S.topologicalClosure
  have hSbar_closed : IsClosed (Sbar : Set C(Ω, ℝ)) := S.isClosed_topologicalClosure
  let f : EuclideanSpace ℝ (Fin d) → C(Ω, ℝ) :=
    fun c ↦ Real.exp (α * ‖c‖ ^ 2) • euclideanGaussianContinuousMap Ω c σ₀
  have hf_mem : ∀ c ∈ Ω, f c ∈ Sbar := fun c hc ↦
    S.le_topologicalClosure (S.smul_mem _ (Submodule.subset_span ⟨c, hc, rfl⟩))
  have hf_eval : ∀ (c : EuclideanSpace ℝ (Fin d)) (x : Ω),
      f c x = Real.exp (-α * ‖x.1‖ ^ 2 + 2 * α * ⟪x.1, c⟫) := fun c x ↦ by
    change Real.exp (α * ‖c‖ ^ 2) * Real.exp (-‖x.1 - c‖ ^ 2 / (2 * σ₀ ^ 2)) = _
    rw [← Real.exp_add]; congr 1; rw [norm_sub_sq_real]; dsimp [α]; field_simp; ring
  have hf_shift : ∀ (c v : EuclideanSpace ℝ (Fin d)) (h : ℝ) (x : Ω),
      f (c + h • v) x = f c x * Real.exp (2 * α * h * ⟪x.1, v⟫) := fun c v h x ↦ by
    rw [hf_eval, hf_eval, ← Real.exp_add]; congr 1
    rw [inner_add_right, real_inner_smul_right]; ring
  let A : Subalgebra ℝ C(Ω, ℝ) :=
    { carrier := { p : C(Ω, ℝ) | ∀ q : C(Ω, ℝ),
        (∀ c ∈ interior Ω, q * f c ∈ Sbar) → ∀ c ∈ interior Ω, (p * q) * f c ∈ Sbar }
      mul_mem' := fun {p₁ p₂} hp₁ hp₂ q hq c hc ↦ by
        simpa [mul_assoc] using hp₁ (p₂ * q) (hp₂ q hq) c hc
      one_mem' := fun q hq c hc ↦ by simpa using hq c hc
      add_mem' := fun {p₁ p₂} hp₁ hp₂ q hq c hc ↦ by
        rw [show ((p₁ + p₂) * q) * f c = (p₁ * q) * f c + (p₂ * q) * f c by ring]
        exact Sbar.add_mem (hp₁ q hq c hc) (hp₂ q hq c hc)
      zero_mem' := fun _ _ _ _ ↦ by simp
      algebraMap_mem' := fun r q hq c hc ↦ by
        rw [show (algebraMap ℝ C(Ω, ℝ) r * q) * f c = r • (q * f c) by ext x; simp [mul_assoc]]
        exact Sbar.smul_mem r (hq c hc) }
  let linMap : EuclideanSpace ℝ (Fin d) → C(Ω, ℝ) := fun v ↦
    ⟨fun x ↦ ⟪x.1, v⟫, (continuous_id.inner continuous_const).comp continuous_subtype_val⟩
  have hlin_mem : ∀ v : EuclideanSpace ℝ (Fin d), linMap v ∈ A := by
    intro v q hq c hc
    have hcont_shift : Continuous (fun h : ℝ ↦ c + h • v) := by fun_prop
    have hnhds : ∀ᶠ h in 𝓝 (0 : ℝ), c + h • v ∈ interior Ω :=
      hcont_shift.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hc))
    have h_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        (2 * α * h)⁻¹ • (q * f (c + h • v) - q * f c) ∈ (Sbar : Set C(Ω, ℝ)) :=
      (hnhds.filter_mono nhdsWithin_le_nhds).mono fun h hh ↦
        Sbar.smul_mem _ (Sbar.sub_mem (hq (c + h • v) hh) (hq c hc))
    have h_tendsto : Tendsto (fun h : ℝ ↦ (2 * α * h)⁻¹ • (q * f (c + h • v) - q * f c))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((linMap v * q) * f c)) := by
      simpa [mul_assoc] using tendsto_exp_diff_quotient_compact hα (linMap v) (q * f c)
        (fun h ↦ q * f (c + h • v))
        (fun h x ↦ by simp only [ContinuousMap.mul_apply, hf_shift, mul_assoc]; rfl)
    exact hSbar_closed.mem_of_tendsto h_tendsto h_ev
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨_, ⟨linMap (x.1 - y.1), hlin_mem (x.1 - y.1), rfl⟩, fun heq ↦
      sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
        (inner_self_eq_zero (𝕜 := ℝ) |>.mp (by rw [inner_sub_left]; exact sub_eq_zero.mpr heq))⟩
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  obtain ⟨c₀, hc₀⟩ := hΩ_int
  have hall_fc₀ : ∀ p : C(Ω, ℝ), p * f c₀ ∈ Sbar := by
    have hA_fc₀ : (A : Set C(Ω, ℝ)) ⊆ { p : C(Ω, ℝ) | p * f c₀ ∈ (Sbar : Set C(Ω, ℝ)) } :=
      fun p hp ↦ by
        simpa using hp 1 (fun c hc ↦ by simpa using hf_mem c (interior_subset hc)) c₀ hc₀
    exact fun _ ↦ closure_minimal hA_fc₀
      (hSbar_closed.preimage (continuous_id.mul continuous_const))
      (by rw [← Subalgebra.topologicalClosure_coe, hA_dense]; trivial)
  rw [eq_top_iff]; rintro g -
  let finv : C(Ω, ℝ) := ⟨fun x ↦ (f c₀ x)⁻¹,
    Continuous.inv₀ (f c₀).continuous fun x ↦ by rw [hf_eval]; exact (Real.exp_pos _).ne'⟩
  rw [← show (g * finv) * f c₀ = g by
    ext x; simp only [ContinuousMap.mul_apply, finv, ContinuousMap.coe_mk]
    rw [mul_assoc, inv_mul_cancel₀ (by rw [hf_eval]; exact (Real.exp_pos _).ne'), mul_one]]
  exact hall_fc₀ (g * finv)

private lemma isFiniteMeasure_restrict_of_isCompact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private def continuousMapExtendZero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : C(Ω, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Function.extend Subtype.val (g : Ω → ℝ) (fun _ ↦ 0)

private lemma continuousMapExtendZero_of_mem {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : C(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    continuousMapExtendZero Ω g x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply (g : Ω → ℝ) (fun _ ↦ 0) ⟨x, hx⟩

private lemma memLp_continuousMapExtendZero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (g : C(Ω, ℝ)) :
    MemLp (continuousMapExtendZero Ω g) 2 (volume.restrict Ω) := by
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isCompact hΩ
  have hmeas : Measurable (continuousMapExtendZero Ω g) :=
    (MeasurableEmbedding.subtype_coe hΩ.isClosed.measurableSet).measurable_extend
      g.continuous.measurable measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable ‖g‖ (.of_forall fun x ↦ ?_)
  classical
  by_cases hx : x ∈ Ω
  · rw [continuousMapExtendZero_of_mem Ω g hx]; exact g.norm_coe_le_norm ⟨x, hx⟩
  · rw [show continuousMapExtendZero Ω g x = 0 from
      Function.extend_apply' (g : Ω → ℝ) (fun _ ↦ 0) x fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2), norm_zero]
    exact norm_nonneg g

private def continuousToLpRestrict {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) :
    let _ := isCompact_iff_compactSpace.mp hΩ
    C(Ω, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := by
  let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isCompact hΩ
  refine LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_continuousMapExtendZero hΩ g).toLp (continuousMapExtendZero Ω g)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
        simp [continuousMapExtendZero_of_mem Ω _ hx]
      map_smul' := fun r g ↦ by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
        simp [continuousMapExtendZero_of_mem Ω _ hx] }
    ((volume.restrict Ω Set.univ).toReal ^ (1 / 2 : ℝ)) (fun g ↦ ?_)
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp]
  have heLp : eLpNorm (continuousMapExtendZero Ω g) 2 (volume.restrict Ω) ≤
      (volume.restrict Ω Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖g‖ := by
    refine eLpNorm_le_of_ae_bound (memLp_continuousMapExtendZero hΩ g).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
    rw [continuousMapExtendZero_of_mem Ω g hx]; exact g.norm_coe_le_norm ⟨x, hx⟩
  have htop : (volume.restrict Ω Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖g‖ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top
  calc
    (eLpNorm (continuousMapExtendZero Ω g) 2 (volume.restrict Ω)).toReal
        ≤ ((volume.restrict Ω Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
            ENNReal.ofReal ‖g‖).toReal := ENNReal.toReal_mono htop heLp
    _ = (volume.restrict Ω Set.univ).toReal ^ (1 / 2 : ℝ) * ‖g‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg g), ← ENNReal.toReal_rpow]
          norm_num

private lemma denseRange_continuousToLpRestrict {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) :
    let _ := isCompact_iff_compactSpace.mp hΩ
    DenseRange (continuousToLpRestrict hΩ) := by
  let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isCompact hΩ
  refine (BoundedContinuousFunction.toLp_denseRange ℝ (volume.restrict Ω) ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mono ?_
  rintro _ ⟨F, rfl⟩; refine ⟨F.toContinuousMap.restrict Ω, Lp.ext_iff.mpr ?_⟩
  have h1 := (memLp_continuousMapExtendZero hΩ (F.toContinuousMap.restrict Ω)).coeFn_toLp
  have h2 := BoundedContinuousFunction.coeFn_toLp (p := 2) (volume.restrict Ω) ℝ F
  refine h1.trans (Filter.EventuallyEq.trans ?_ h2.symm)
  filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
  exact continuousMapExtendZero_of_mem Ω (F.toContinuousMap.restrict Ω) hx

/-- Every Euclidean Gaussian radial basis feature belongs to `MemLp · p μ` for any finite measure
`μ` on `EuclideanSpace ℝ (Fin d)`. -/
theorem memLp_euclideanGaussianFeature {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {p : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] :
    MemLp (euclideanGaussianFeature c σ) p μ := by
  refine MemLp.of_bound (continuous_euclideanGaussianFeature c σ).aestronglyMeasurable 1
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (euclideanGaussianFeature_pos c σ x)]
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [euclideanGaussianFeature_def]
  · exact euclideanGaussianFeature_le_one c hσ x

/-- The Euclidean Gaussian radial basis feature on a compact domain `Ω` in
`Lp ℝ 2 (volume.restrict Ω)`. -/
def euclideanGaussianLp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsCompact Ω)
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Lp ℝ 2 (volume.restrict Ω) :=
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  (memLp_euclideanGaussianFeature c σ).toLp (euclideanGaussianFeature c σ)

theorem euclideanGaussianLp_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsCompact Ω) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    let _ : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
    euclideanGaussianLp Ω hΩ c σ =
      (memLp_euclideanGaussianFeature c σ).toLp (euclideanGaussianFeature c σ) := rfl

/-- Almost-everywhere evaluation of `euclideanGaussianLp Ω hΩ c σ` on `Ω`. -/
theorem coeFn_euclideanGaussianLp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsCompact Ω) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (euclideanGaussianLp Ω hΩ c σ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      euclideanGaussianFeature c σ := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isCompact hΩ
  exact (memLp_euclideanGaussianFeature (p := 2) (μ := volume.restrict Ω) c σ).coeFn_toLp

private lemma continuousToLpRestrict_gaussian {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    let _ := isCompact_iff_compactSpace.mp hΩ
    continuousToLpRestrict hΩ (euclideanGaussianContinuousMap Ω c σ) =
      euclideanGaussianLp Ω hΩ c σ := by
  let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  apply Lp.ext_iff.mpr
  refine (memLp_continuousMapExtendZero hΩ (euclideanGaussianContinuousMap Ω c σ)).coeFn_toLp.trans
    (Filter.EventuallyEq.trans ?_ (coeFn_euclideanGaussianLp Ω hΩ c σ).symm)
  filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
  exact continuousMapExtendZero_of_mem Ω (euclideanGaussianContinuousMap Ω c σ) hx

/-- Fixed-width Euclidean Gaussian radial basis features with centers in `Ω` span a dense
subspace of `Lp ℝ 2 (volume.restrict Ω)` whenever `Ω` is compact with nonempty interior and
`0 < σ₀`. -/
theorem span_euclideanGaussianLp_closure_eq_top {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    (Submodule.span ℝ
      { g : Lp ℝ 2 (volume.restrict Ω) |
        ∃ c ∈ Ω, euclideanGaussianLp Ω hΩ_compact c σ₀ = g }).topologicalClosure = ⊤ := by
  let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_compact
  refine topologicalClosure_span_eq_top_of_denseRange
    (denseRange_continuousToLpRestrict hΩ_compact)
    (span_euclideanGaussianContinuousMap_closure_eq_top hΩ_compact hΩ_int hσ₀) ?_
  ext g; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h⟩ ↦
      ⟨c, hc, (continuousToLpRestrict_gaussian hΩ_compact c σ₀).symm.trans h⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨euclideanGaussianContinuousMap Ω c σ₀, ⟨c, hc, rfl⟩,
      (continuousToLpRestrict_gaussian hΩ_compact c σ₀).trans h⟩⟩

/-- The `ℝ`-submodule of square-integrable functions `{u : Y → ℝ | MemLp u 2 μ}` for a
measure `μ`. -/
def memLpTwoSubmodule {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) : Submodule ℝ (Y → ℝ) where
  carrier := { u : Y → ℝ | MemLp u 2 μ }
  zero_mem' := MemLp.zero
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.const_smul c

@[simp, grind =]
theorem mem_memLpTwoSubmodule_iff {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (u : Y → ℝ) :
    u ∈ memLpTwoSubmodule μ ↔ MemLp u 2 μ := Iff.rfl

/-- Canonical `ℝ`-linear map `(Y → ℝ) →ₗ[ℝ] Lp ℝ 2 μ` extending `MemLp.toLp` from
`memLpTwoSubmodule μ` to all functions `Y → ℝ`, mapping every square-integrable function to its
exact `Lp ℝ 2 μ` equivalence class. -/
def lpLinearLift {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) :
    (Y → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
  Classical.choose <| LinearMap.exists_extend
    ({ toFun := fun u : memLpTwoSubmodule μ ↦ u.2.toLp u.1
       map_add' := fun u v ↦ MemLp.toLp_add u.2 v.2
       map_smul' := fun c u ↦ MemLp.toLp_const_smul c u.2 } :
      memLpTwoSubmodule μ →ₗ[ℝ] Lp ℝ 2 μ)

/-- On every square-integrable function `u` (`MemLp u 2 μ`), `lpLinearLift μ u` coincides with
`hu.toLp u`. -/
@[simp, grind =]
theorem lpLinearLift_of_memLp {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {u : Y → ℝ}
    (hu : MemLp u 2 μ) : lpLinearLift μ u = hu.toLp u := by
  have hspec := Classical.choose_spec <| LinearMap.exists_extend
    ({ toFun := fun w : memLpTwoSubmodule μ ↦ w.2.toLp w.1
       map_add' := fun w₁ w₂ ↦ MemLp.toLp_add w₁.2 w₂.2
       map_smul' := fun c w ↦ MemLp.toLp_const_smul c w.2 } :
      memLpTwoSubmodule μ →ₗ[ℝ] Lp ℝ 2 μ)
  exact LinearMap.congr_fun hspec ⟨u, hu⟩

/-- Almost-everywhere evaluation of `lpLinearLift μ u` for any `MemLp u 2 μ` function `u`. -/
theorem coeFn_lpLinearLift {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {u : Y → ℝ}
    (hu : MemLp u 2 μ) : (lpLinearLift μ u : Y → ℝ) =ᵐ[μ] u := by
  rw [lpLinearLift_of_memLp μ hu]
  exact hu.coeFn_toLp

end Papers.arxiv_2608_25300
