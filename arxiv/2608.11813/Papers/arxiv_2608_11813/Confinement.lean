module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11813.ConfinementBasic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2608_11813.RadialConvolution
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Half-Space Confinement Dichotomy (Theorem 2.2)

Formalizes Theorem 2.2 (`thm: fully confined`) of *Confinement transitions in half-space
constrained Riesz gases* (`arXiv:2608.11813v1`) under standard Lean axioms, building on the
Euler--Lagrange equivalence and Lemma 4.1 established in `ConfinementBasic`:

1. Theorem 2.2(i) (`weakly_long_ranged_not_fully_confined`): in the weakly long-ranged regime
   `s ∈ (d - 2, d)`, the equilibrium measure never concentrates full mass on the hard wall
   (`wallMass m a μ < 1` for all `a ∈ ℝ`).
2. Radial convolution monotonicity (`wallPotentialF_ge_zero_xhat`): in the strongly long-ranged
   regime `s ∈ (d - 3, d - 2]` (`d ≥ 2`), `F(0, t) - F(0, 0) ≤ F(\hat x, t) - F(\hat x, 0)` for
   all `t ≥ 0` via parametric differentiation and Lemma 4.2
   (`integral_radialConvolution_le_zero`).
3. Theorem 2.2(ii) (`strongly_long_ranged_fully_confined_iff`, `thm_fully_confined`): for
   `s ∈ (d - 3, d - 2]`, `wallMass m a μ = 1 ↔ critValue d s ≤ a` (and `μ = confinedMeasure`).
4. Intended-domain non-vacuity witnesses across all parameter regimes (`d = 1, 2`).

## Main declarations

- `Papers.«arxiv-2608.11813».weakly_long_ranged_not_fully_confined`
- `Papers.«arxiv-2608.11813».wallPotentialF_ge_zero_xhat`
- `Papers.«arxiv-2608.11813».isRieszEquilibriumMeasure_confinedMeasure_of_critValue_le`
- `Papers.«arxiv-2608.11813».eq_confinedMeasure_of_critValue_le`
- `Papers.«arxiv-2608.11813».strongly_long_ranged_fully_confined_iff`
- `Papers.«arxiv-2608.11813».thm_fully_confined`
- `Papers.«arxiv-2608.11813».witness_unconstrained_nonvacuous`,
  `Papers.«arxiv-2608.11813».witness_weakly_long_ranged_not_confined`,
  `Papers.«arxiv-2608.11813».witness_strongly_long_ranged_confined_coulomb`,
  `Papers.«arxiv-2608.11813».witness_strongly_long_ranged_confined_dim_one`,
  `Papers.«arxiv-2608.11813».witness_strongly_long_ranged_not_confined`

## Source correspondence

- `main.tex` (`arXiv:2608.11813v1`): Section 2
  (`thm: fully confined`, `thm: fully confined weak`, `thm: fully confined strong`,
  lines 884--920) and Section 4 (lines 1559--1726).
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 3: Theorem 2.2 (`thm: fully confined`) -/

private lemma wall_quadConst_pos'' {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    0 < quadConst (m + 1) s :=
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  quadConst_pos (by linarith) (by push_cast; linarith)

private lemma wallRadius_pos'' {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    0 < wallRadius (m + 1) s :=
  wallRadius_pos (Nat.succ_pos m) (by push_cast; linarith) (by push_cast; linarith)

private lemma quadPotential_le_halfSpacePotential (m : ℕ) (s a : ℝ) (x : Euc (m + 1)) :
    quadPotential (quadConst (m + 1) s) x ≤ halfSpacePotential m s a x := by
  rw [quadPotential_def, halfSpacePotential_def]
  split_ifs <;> simp

private lemma norm_appendCoord_ge_abs' {m : ℕ} (z : Euc m) (t : ℝ) :
    |t| ≤ ‖appendCoord m z t‖ := by
  have hsq : |t| ^ 2 ≤ ‖appendCoord m z t‖ ^ 2 := by
    rw [sq_abs, norm_sq_appendCoord]; linarith [sq_nonneg ‖z‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_appendCoord_le_add' {m : ℕ} (z : Euc m) (t : ℝ) :
    ‖appendCoord m z t‖ ≤ ‖z‖ + |t| := by
  have hsq : ‖appendCoord m z t‖ ^ 2 ≤ (‖z‖ + |t|) ^ 2 := by
    rw [norm_sq_appendCoord, add_pow_two, sq_abs]
    nlinarith [norm_nonneg z, abs_nonneg t]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma rieszKernelReal_abs_le_of_bounds' {s r_lo r_hi r : ℝ} (hlo : 0 < r_lo)
    (h1 : r_lo ≤ r) (h2 : r ≤ r_hi) :
    (if s = 0 then |-Real.log r| else |(1 / s) * r ^ (-s)|) ≤
      if s = 0 then max |-Real.log r_lo| |-Real.log r_hi|
      else (1 / |s|) * max (r_lo ^ (-s)) (r_hi ^ (-s)) := by
  have hr : 0 < r := hlo.trans_le h1
  split_ifs with hs
  · have hlog1 : Real.log r_lo ≤ Real.log r := Real.log_le_log hlo h1
    have hlog2 : Real.log r ≤ Real.log r_hi := Real.log_le_log hr h2
    rw [abs_neg, abs_neg, abs_neg]
    rcases le_total 0 (Real.log r) with h | h
    · rw [abs_of_nonneg h]
      exact hlog2.trans ((le_abs_self _).trans (le_max_right _ _))
    · rw [abs_of_nonpos h]
      exact (neg_le_neg hlog1).trans ((neg_le_abs _).trans (le_max_left _ _))
  · rw [abs_mul, abs_div, abs_one, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total 0 s with hs0 | hs0
    · exact (Real.rpow_le_rpow_of_nonpos hlo h1 (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hr.le h2 (by linarith)).trans (le_max_right _ _)

private lemma rieszKernelReal_appendCoord_abs_le' {m : ℕ} {s r_lo r_hi : ℝ} (hlo : 0 < r_lo)
    {z : Euc m} {t : ℝ} (h1 : r_lo ≤ ‖appendCoord m z t‖) (h2 : ‖appendCoord m z t‖ ≤ r_hi) :
    |rieszKernelReal s (appendCoord m z t)| ≤
      if s = 0 then max |-Real.log r_lo| |-Real.log r_hi|
      else (1 / |s|) * max (r_lo ^ (-s)) (r_hi ^ (-s)) := by
  have h := rieszKernelReal_abs_le_of_bounds' (s := s) hlo h1 h2
  by_cases hs : s = 0
  · subst hs; simpa [rieszKernelReal_zero] using h
  · simpa [rieszKernelReal_of_ne_zero hs, hs] using h

private lemma integrable_rieszKernelReal_appendCoord_pos' {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1)
    (xhat : Euc m) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : Euc m ↦ rieszKernelReal s (appendCoord m (xhat - y) t))
      (wallMeasure m s) := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  set R := wallRadius (m + 1) s
  let M : ℝ := if s = 0 then max |-Real.log t| |-Real.log (‖xhat‖ + R + t)|
    else (1 / |s|) * max (t ^ (-s)) ((‖xhat‖ + R + t) ^ (-s))
  have hmeas : Measurable (fun y : Euc m ↦ rieszKernelReal s (appendCoord m (xhat - y) t)) :=
    (measurable_rieszKernelReal s).comp ((measurable_appendCoord m).comp
      ((measurable_const.sub measurable_id).prodMk measurable_const))
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ y ∂(wallMeasure m s), y ∈ Metric.closedBall (0 : Euc m) R := by
    rw [ae_iff]; exact wallMeasure_support_subset m s
  filter_upwards [hae] with y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hlo : t ≤ ‖appendCoord m (xhat - y) t‖ := by
    simpa [abs_of_pos ht] using norm_appendCoord_ge_abs' (xhat - y) t
  have hhi : ‖appendCoord m (xhat - y) t‖ ≤ ‖xhat‖ + R + t := by
    calc ‖appendCoord m (xhat - y) t‖ ≤ ‖xhat - y‖ + |t| := norm_appendCoord_le_add' _ _
      _ ≤ (‖xhat‖ + ‖y‖) + t := by rw [abs_of_pos ht]; exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖xhat‖ + R + t := by linarith
  rw [Real.norm_eq_abs]
  exact rieszKernelReal_appendCoord_abs_le' ht hlo hhi

private lemma appendCoord_euclideanDropLast {m : ℕ} (y : Euc (m + 1)) :
    appendCoord m (euclideanDropLast m y) (y (Fin.last m)) = y := by
  ext i
  exact Fin.lastCases (by simp) (fun j ↦ by simp [euclideanDropLast_apply]) i

private lemma euclideanDropLast_appendCoord {m : ℕ} (xhat : Euc m) (z : ℝ) :
    euclideanDropLast m (appendCoord m xhat z) = xhat := by
  ext i
  rw [euclideanDropLast_apply, appendCoord_castSucc]

private lemma continuousAt_wallPotentialF_prod {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ)
    (x₀ : Euc m) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : Euc m × ℝ ↦ wallPotentialF m s a p.1 p.2) (x₀, t₀) := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  set R := wallRadius (m + 1) s
  let F : Euc m × ℝ → Euc m → ℝ := fun p y ↦ rieszKernelReal s (appendCoord m (p.1 - y) p.2)
  let r_lo : ℝ := t₀ / 2
  let r_hi : ℝ := (1 + ‖x₀‖ + R) + 3 * t₀ / 2
  have hr_lo : 0 < r_lo := by positivity
  let M : ℝ := if s = 0 then max |-Real.log r_lo| |-Real.log r_hi|
    else (1 / |s|) * max (r_lo ^ (-s)) (r_hi ^ (-s))
  have hnhds : Metric.ball x₀ 1 ×ˢ Metric.ball t₀ (t₀ / 2) ∈ 𝓝 (x₀, t₀) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self (by positivity)⟩
  have hF_meas : ∀ᶠ p in 𝓝 (x₀, t₀), AEStronglyMeasurable (F p) (wallMeasure m s) :=
    Eventually.of_forall fun p ↦ ((measurable_rieszKernelReal s).comp
      ((measurable_appendCoord m).comp ((measurable_const.sub measurable_id).prodMk
        measurable_const))).aestronglyMeasurable
  have h_bound : ∀ᶠ p in 𝓝 (x₀, t₀), ∀ᵐ y ∂(wallMeasure m s), ‖F p y‖ ≤ M := by
    refine eventually_of_mem hnhds fun p hp ↦ ?_
    have hae : ∀ᵐ y ∂(wallMeasure m s), y ∈ Metric.closedBall (0 : Euc m) R := by
      rw [ae_iff]; exact wallMeasure_support_subset m s
    filter_upwards [hae] with y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    obtain ⟨hp1, hp2⟩ := hp
    rw [Metric.mem_ball, dist_eq_norm] at hp1
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hp2
    have hp2_lo : r_lo < p.2 := by dsimp only [r_lo]; linarith
    have hp2_hi : p.2 < 3 * t₀ / 2 := by linarith
    have hp1_le : ‖p.1‖ ≤ 1 + ‖x₀‖ := by
      calc ‖p.1‖ = ‖(p.1 - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖p.1 - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := add_le_add hp1.le le_rfl
    have hlo : r_lo ≤ ‖appendCoord m (p.1 - y) p.2‖ := by
      have habs : r_lo ≤ |p.2| := hp2_lo.le.trans (le_abs_self _)
      exact habs.trans (norm_appendCoord_ge_abs' _ _)
    have hhi : ‖appendCoord m (p.1 - y) p.2‖ ≤ r_hi := by
      calc ‖appendCoord m (p.1 - y) p.2‖
          ≤ ‖p.1 - y‖ + |p.2| := norm_appendCoord_le_add' _ _
        _ ≤ (‖p.1‖ + ‖y‖) + 3 * t₀ / 2 := by
            rw [abs_of_pos (hr_lo.trans hp2_lo)]
            exact add_le_add (norm_sub_le _ _) hp2_hi.le
        _ ≤ r_hi := by dsimp only [r_hi]; linarith
    rw [Real.norm_eq_abs]
    exact rieszKernelReal_appendCoord_abs_le' hr_lo hlo hhi
  have h_cont : ∀ᵐ y ∂(wallMeasure m s), ContinuousAt (fun p ↦ F p y) (x₀, t₀) := by
    refine ae_of_all _ fun y ↦ ?_
    have hne0 : appendCoord m (x₀ - y) t₀ ≠ 0 := fun h ↦
      ht₀.ne' (by simpa using congrArg (fun v : Euc (m + 1) ↦ v (Fin.last m)) h)
    have hnorm_ne : ‖appendCoord m (x₀ - y) t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne0
    have hker : ContinuousAt (rieszKernelReal s) (appendCoord m (x₀ - y) t₀) := by
      by_cases hs0 : s = 0
      · subst hs0
        have heq : rieszKernelReal (d := m + 1) 0 = fun z ↦ -Real.log ‖z‖ :=
          funext rieszKernelReal_zero
        rw [heq]
        exact ((Real.continuousAt_log hnorm_ne).comp continuous_norm.continuousAt).neg
      · have heq : rieszKernelReal (d := m + 1) s = fun z ↦ (1 / s) * ‖z‖ ^ (-s) :=
          funext (rieszKernelReal_of_ne_zero hs0)
        rw [heq]
        exact continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inl hnorm_ne))
    have happ : Continuous (fun p : Euc m × ℝ ↦ appendCoord m (p.1 - y) p.2) :=
      (continuous_appendCoord m).comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    exact hker.comp_of_eq happ.continuousAt rfl
  have hint_cont := MeasureTheory.continuousAt_of_dominated hF_meas h_bound
    (integrable_const M) h_cont
  have hquad_cont : Continuous (fun p : Euc m × ℝ ↦
      quadConst (m + 1) s * (‖p.1‖ ^ 2 + (a + p.2) ^ 2)) := by fun_prop
  have heq : (fun p : Euc m × ℝ ↦ wallPotentialF m s a p.1 p.2) =
      fun p ↦ 2 * (∫ y, F p y ∂wallMeasure m s) +
        quadConst (m + 1) s * (‖p.1‖ ^ 2 + (a + p.2) ^ 2) :=
    funext fun p ↦ wallPotentialF_def m s a p.1 p.2
  rw [heq]
  exact (continuousAt_const.mul hint_cont).add hquad_cont.continuousAt

private lemma ae_last_eq_confinedMeasure {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ) :
    ∀ᵐ x ∂(confinedMeasure m s a), x (Fin.last m) = a := by
  have := isProbabilityMeasure_confinedMeasure hs_low hs_high a
  have hwall := wallMass_confinedMeasure_eq_one hs_low hs_high a
  rw [wallMass_def, Measure.real] at hwall
  have hne := measure_ne_top (confinedMeasure m s a) (wallHyperplane m a)
  rw [ae_iff,
    show {x : Euc (m + 1) | ¬x (Fin.last m) = a} = (wallHyperplane m a)ᶜ by ext; simp,
    measure_compl (measurableSet_wallHyperplane m a) hne,
    show (confinedMeasure m s a) (wallHyperplane m a) = 1 by
      rw [← ENNReal.ofReal_toReal hne, hwall]; simp]
  simp

private lemma not_isRieszEquilibriumMeasure_confinedMeasure_of_exists_wallPotentialF_lt
    {m : ℕ} {s a : ℝ} (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hlt : wallPotentialF m s a 0 t₀ < wallPotentialF m s a 0 0) :
    ¬ IsRieszEquilibriumMeasure s (halfSpacePotential m s a) (confinedMeasure m s a) := by
  have := isProbabilityMeasure_confinedMeasure hs_low hs_high a
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs2 : -2 < s := by linarith
  have hs_d : s < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hC := wall_quadConst_pos'' hs_low hs_high
  have hfin := rieszEnergy_confinedMeasure_ne_top hs_low hs_high a
  have hsq : Integrable (fun x ↦ ‖x‖ ^ 2) (confinedMeasure m s a) :=
    integrable_norm_sq_of_rieszEnergy_ne_top hs2 hC (measurable_halfSpacePotential m s a)
      (quadPotential_le_halfSpacePotential m s a) hfin
  let y₀ : Euc (m + 1) := appendCoord m 0 (a + t₀)
  let φ : Euc (m + 1) → ℝ := fun y ↦
    wallPotentialF m s a (euclideanDropLast m y) (y (Fin.last m) - a)
  have hφ_y₀ : φ y₀ = wallPotentialF m s a 0 t₀ := by
    dsimp only [φ, y₀]
    rw [euclideanDropLast_appendCoord, appendCoord_last, add_sub_cancel_left]
  have hφ_cont : ContinuousAt φ y₀ := by
    have hp : Continuous (fun y : Euc (m + 1) ↦ (euclideanDropLast m y, y (Fin.last m) - a)) :=
      (continuous_euclideanDropLast m).prodMk
        ((EuclideanSpace.proj (Fin.last m)).continuous.sub continuous_const)
    have hprod := continuousAt_wallPotentialF_prod hs_low hs_high a 0 ht₀
    exact hprod.comp_of_eq hp.continuousAt
      (Prod.ext (by simp [y₀, euclideanDropLast_appendCoord]) (by simp [y₀]))
  set ε : ℝ := (wallPotentialF m s a 0 0 - wallPotentialF m s a 0 t₀) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have h_open1 : {y : Euc (m + 1) | φ y < wallPotentialF m s a 0 0 - ε} ∈ 𝓝 y₀ :=
    hφ_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds
      (Set.mem_Iio.mpr (by dsimp only [ε]; rw [hφ_y₀]; linarith)))
  have h_open2 : {y : Euc (m + 1) | 0 < y (Fin.last m) - a} ∈ 𝓝 y₀ :=
    ((EuclideanSpace.proj (Fin.last m)).continuous.sub
      continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (by simpa [y₀] using ht₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h_open1 h_open2)
  refine not_isRieszEquilibriumMeasure_of_ball_lt (Nat.succ_pos m) hs2 hs_d hC
    (measurable_halfSpacePotential m s a) (quadPotential_le_halfSpacePotential m s a) hfin
    (c := wallPotentialF m s a 0 0) ?_ hδ hε (y₀ := y₀)
    (M_V := quadConst (m + 1) s * (‖y₀‖ + δ) ^ 2)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · filter_upwards [ae_last_eq_confinedMeasure hs_low hs_high a] with x hx
    have hx_eq : x = appendCoord m (euclideanDropLast m x) (a + 0) := by
      rw [add_zero, ← hx]; exact (appendCoord_euclideanDropLast x).symm
    have hge := wallPotentialF_ge_at_zero hs_low hs_high a (euclideanDropLast m x)
    have hr := (rieszPotential_confinedMeasure_appendCoord hs_low hs_high a
      (euclideanDropLast m x) le_rfl).2
    rw [← hx_eq] at hr
    rw [halfSpacePotential_of_ge (by linarith : a ≤ x (Fin.last m)), EReal.toReal_coe]
    linarith
  · have hlast : 0 < y (Fin.last m) - a := (hball hy).2
    have hge : a ≤ y (Fin.last m) := by linarith
    have hnorm : ‖y‖ ≤ ‖y₀‖ + δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - y₀) + y₀‖ := by abel_nf
        _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
        _ ≤ δ + ‖y₀‖ := add_le_add hy.le le_rfl
        _ = ‖y₀‖ + δ := by ring
    have hsq_le : ‖y‖ ^ 2 ≤ (‖y₀‖ + δ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg y, norm_nonneg y₀, hδ]) hnorm
    rw [halfSpacePotential_of_ge hge, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left hsq_le hC.le
  · have hφ_lt : wallPotentialF m s a (euclideanDropLast m y) (y (Fin.last m) - a) <
        wallPotentialF m s a 0 0 - ε := (hball hy).1
    have hlast : 0 < y (Fin.last m) - a := (hball hy).2
    have ht_nn : 0 ≤ y (Fin.last m) - a := hlast.le
    have hy_eq : y = appendCoord m (euclideanDropLast m y) (a + (y (Fin.last m) - a)) := by
      rw [add_sub_cancel]; exact (appendCoord_euclideanDropLast y).symm
    have hpot := rieszPotential_confinedMeasure_appendCoord hs_low hs_high a
      (euclideanDropLast m y) ht_nn
    rw [← hy_eq] at hpot
    have hbot := rieszPotential_ne_bot hs2 hsq y
    rw [← EReal.coe_toReal hpot.1 hbot,
      halfSpacePotential_of_ge (by linarith : a ≤ y (Fin.last m)),
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, hpot.2]
    exact hφ_lt.le

/-- **Theorem 2.2(i) (`thm: fully confined weak`)**: in the weakly long-ranged regime
`s ∈ (d - 2, d)` (`d = m + 1`), the half-space equilibrium measure never puts full mass on the
hard wall (`wallMass m a μ < 1` for every `a : ℝ`). -/
theorem weakly_long_ranged_not_fully_confined (m : ℕ) {s a : ℝ}
    (hs_low : (m + 1 : ℝ) - 2 < s) (hs_high : s < (m + 1 : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    (hμ : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ) :
    wallMass m a μ < 1 := by
  by_cases hs_ge : (m : ℝ) ≤ s
  · exact wallMass_lt_one_of_isRieszEquilibriumMeasure_hypersingular m hs_ge
      (by linarith) hμ
  · have hs_lt : s < (m : ℝ) := not_le.mp hs_ge
    have hs_low3 : (m + 1 : ℝ) - 3 < s := by linarith
    have hs_lt1 : s < (m + 1 : ℝ) - 1 := by linarith
    have hs0 : s ≠ 0 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Nat.cast_zero] at hs_lt; exact hs_lt.ne
      · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
        linarith
    have : IsProbabilityMeasure μ := ((isRieszEquilibriumMeasure_iff _ _ _).mp hμ).1
    have hle1 : wallMass m a μ ≤ 1 := by
      rw [wallMass_def, ← probReal_univ (μ := μ)]
      exact measureReal_mono (subset_univ _)
    refine lt_of_le_of_ne hle1 fun hwall ↦ ?_
    have hconf : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) (confinedMeasure m s a) :=
      eq_confinedMeasure_of_isRieszEquilibriumMeasure_wallMass_eq_one hs_low3 hs_lt1 hμ hwall ▸ hμ
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hR := wallRadius_pos'' hs_low3 hs_lt1
    have hC := wall_quadConst_pos'' hs_low3 hs_lt1
    have hα := rieszAlpha_pos (d := m + 1) (s := s) (by push_cast; linarith)
    have hRpow : 0 < wallRadius (m + 1) s ^ (s + 1) := Real.rpow_pos_of_pos hR _
    set A := quadConst (m + 1) s * (4 * a / (s + 2))
    set B := rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1)
    have hB : 0 < B := mul_pos hα hRpow
    have hlim_aux : Tendsto (fun t : ℝ ↦ auxFunc (m + 1) s (t / wallRadius (m + 1) s))
        (𝓝[>] 0) atTop := by
      have htend : Tendsto (fun t : ℝ ↦ t / wallRadius (m + 1) s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h := ((continuous_id (X := ℝ)).div_const (wallRadius (m + 1) s)).tendsto 0
          simp only [id_eq, zero_div] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact div_pos ht hR
      exact (tendsto_auxFunc_zero_right_gt (Nat.succ_pos m) (by push_cast; linarith)
        (by push_cast; linarith)).comp htend
    obtain ⟨t₀, ht₀_gt, ht₀_pos⟩ := (((hlim_aux.eventually_gt_atTop (B * (A + 1)))).and
      self_mem_nhdsWithin).exists
    have hdiff := wallPotentialF_zero_sub_zero_eq_auxFunc hs_low3 hs_lt1 hs0 a ht₀_pos.le
    have hs2_pos : 0 < (s / 2 + 1) * t₀ := mul_pos (by linarith) ht₀_pos
    have hneg_rhs : A - (1 / B) * auxFunc (m + 1) s (t₀ / wallRadius (m + 1) s) < 0 := by
      have h1 : A + 1 < (1 / B) * auxFunc (m + 1) s (t₀ / wallRadius (m + 1) s) := by
        rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hB]
        linarith
      linarith
    have hlt : wallPotentialF m s a 0 t₀ < wallPotentialF m s a 0 0 := by
      have : wallPotentialF m s a 0 t₀ - wallPotentialF m s a 0 0 < 0 := by
        rw [hdiff]
        exact mul_neg_of_pos_of_neg hs2_pos hneg_rhs
      linarith
    exact not_isRieszEquilibriumMeasure_confinedMeasure_of_exists_wallPotentialF_lt
      hs_low3 hs_lt1 ht₀_pos hlt hconf

private lemma hasDerivAt_wallPotentialF {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ)
    (y₀ : Euc m) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (wallPotentialF m s a y₀)
      (-2 * ∫ y : Euc m, t₀ * (‖y₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-(s / 2 + 1)) ∂(wallMeasure m s) +
        2 * quadConst (m + 1) s * (a + t₀)) t₀ := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hs_gt_neg1 : -1 < s := by linarith
  have hexp_neg : -(s / 2 + 1) ≤ 0 := by linarith
  let F : ℝ → Euc m → ℝ := fun τ y ↦ rieszKernelReal s (appendCoord m (y₀ - y) τ)
  let F' : ℝ → Euc m → ℝ := fun τ y ↦ -τ * (‖y₀ - y‖ ^ 2 + τ ^ 2) ^ (-(s / 2 + 1))
  let r : ℝ := t₀ / 2
  have hr : 0 < r := by positivity
  let M : ℝ := (t₀ + r) * (r ^ 2) ^ (-(s / 2 + 1))
  have hF_meas : ∀ᶠ τ in 𝓝 t₀, AEStronglyMeasurable (F τ) (wallMeasure m s) :=
    Eventually.of_forall fun τ ↦ ((measurable_rieszKernelReal s).comp
      ((measurable_appendCoord m).comp ((measurable_const.sub measurable_id).prodMk
        measurable_const))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) (wallMeasure m s) :=
    integrable_rieszKernelReal_appendCoord_pos' hs_low hs_high y₀ ht₀
  have hF'_meas : AEStronglyMeasurable (F' t₀) (wallMeasure m s) := by
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_const.mul (((continuous_norm.comp
      (continuous_const.sub continuous_id)).pow 2 |>.add continuous_const).rpow_const
      fun y ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)).ne')
  have h_bound : ∀ᵐ y ∂(wallMeasure m s), ∀ τ ∈ Metric.ball t₀ r, ‖F' τ y‖ ≤ M := by
    refine ae_of_all _ fun y τ hτ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
    dsimp only [r] at hτ
    have hτ_lo : r ≤ τ := by dsimp only [r]; linarith
    have hτ_hi : τ ≤ t₀ + r := by dsimp only [r]; linarith
    have hτ_pos : 0 < τ := lt_of_lt_of_le hr hτ_lo
    have hbase : r ^ 2 ≤ ‖y₀ - y‖ ^ 2 + τ ^ 2 := by
      nlinarith [sq_nonneg ‖y₀ - y‖, sq_le_sq' (by linarith) hτ_lo]
    have hrpow : (‖y₀ - y‖ ^ 2 + τ ^ 2) ^ (-(s / 2 + 1)) ≤ (r ^ 2) ^ (-(s / 2 + 1)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) hbase hexp_neg
    have hnn : 0 ≤ τ * (‖y₀ - y‖ ^ 2 + τ ^ 2) ^ (-(s / 2 + 1)) := by positivity
    rw [show F' τ y = -(τ * (‖y₀ - y‖ ^ 2 + τ ^ 2) ^ (-(s / 2 + 1))) by dsimp only [F']; ring,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
    exact mul_le_mul hτ_hi hrpow (by positivity) (by linarith)
  have h_diff : ∀ᵐ y ∂(wallMeasure m s),
      ∀ τ ∈ Metric.ball t₀ r, HasDerivAt (fun τ' ↦ F τ' y) (F' τ y) τ := by
    refine ae_of_all _ fun y τ hτ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
    dsimp only [r] at hτ
    have hτ_pos : 0 < τ := by linarith
    let u : ℝ := ‖y₀ - y‖ ^ 2
    have hu : 0 ≤ u := sq_nonneg _
    have hpos : 0 < u + τ ^ 2 := by positivity
    by_cases hs0 : s = 0
    · subst hs0
      have heq : (fun τ' : ℝ ↦ F τ' y) =ᶠ[𝓝 τ] fun τ' ↦ -(Real.log (u + τ' ^ 2) / 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds hτ_pos] with τ' (hτ' : 0 < τ')
        have hnorm : ‖appendCoord m (y₀ - y) τ'‖ = Real.sqrt (u + τ' ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_appendCoord]
        dsimp only [F]
        rw [rieszKernelReal_zero, hnorm, Real.log_sqrt (by positivity)]
      have hd := ((((hasDerivAt_pow 2 τ).const_add u).log hpos.ne').div_const 2).fun_neg
      refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
      dsimp only [F', u]
      rw [zero_div, zero_add, Real.rpow_neg_one]
      push_cast; field_simp [hpos.ne']
    · have heq : (fun τ' : ℝ ↦ F τ' y) =ᶠ[𝓝 τ] fun τ' ↦ (1 / s) * (u + τ' ^ 2) ^ (-s / 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds hτ_pos] with τ' (hτ' : 0 < τ')
        have hnorm : ‖appendCoord m (y₀ - y) τ'‖ = Real.sqrt (u + τ' ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_appendCoord]
        dsimp only [F]
        rw [rieszKernelReal_of_ne_zero hs0, hnorm, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hd := (((hasDerivAt_pow 2 τ).const_add u).rpow_const (p := -s / 2)
        (Or.inl hpos.ne')).const_mul (1 / s)
      refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
      dsimp only [F', u]
      rw [show -s / 2 - 1 = -(s / 2 + 1) by ring]
      push_cast; field_simp [hs0]
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hr)
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff
  have hd_quad : HasDerivAt (fun τ : ℝ ↦ quadConst (m + 1) s * (‖y₀‖ ^ 2 + (a + τ) ^ 2))
      (2 * quadConst (m + 1) s * (a + t₀)) t₀ := by
    have h1 := (((hasDerivAt_id' t₀).const_add a).fun_pow 2).const_add (‖y₀‖ ^ 2)
    refine (h1.const_mul (quadConst (m + 1) s)).congr_deriv ?_
    push_cast; ring
  have hd_comb := (hd_int.2.const_mul 2).fun_add hd_quad
  refine (hd_comb.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ wallPotentialF_def m s a y₀ τ)).congr_deriv ?_
  have hneg_int : ∫ y : Euc m, F' t₀ y ∂(wallMeasure m s) =
      -∫ y : Euc m, t₀ * (‖y₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-(s / 2 + 1)) ∂(wallMeasure m s) := by
    have hfn : F' t₀ = fun y ↦ -(t₀ * (‖y₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-(s / 2 + 1))) := by
      ext y; dsimp only [F']; ring
    rw [hfn, integral_neg]
  rw [hneg_int]; ring

private lemma wallDensity_isRadiallyAntitone {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s ≤ (m + 1 : ℝ) - 2) :
    IsRadiallyAntitone (wallDensity m s) := by
  have hs_lt1 : s < (m + 1 : ℝ) - 1 := by linarith
  have hnn : ∀ y : Euc m, 0 ≤ wallDensity m s y := fun y ↦ by
    rw [wallDensity_eq_unconstrainedDensity]
    exact unconstrainedDensity_nonneg hm (by linarith) (by linarith)
      (wall_quadConst_pos'' hs_low hs_lt1) y
  have hR := wallRadius_pos'' hs_low hs_lt1
  have hα := rieszAlpha_pos (d := m + 1) (s := s) (by push_cast; linarith)
  set R := wallRadius (m + 1) s
  set c := Real.Gamma (2 + s / 2) /
    (Real.Gamma ((5 + s - ((m + 1 : ℕ) : ℝ)) / 2) * (Real.sqrt Real.pi * R) ^ m)
  have hc : 0 ≤ c := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hg1 : 0 < Real.Gamma (2 + s / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma ((5 + s - ((m + 1 : ℕ) : ℝ)) / 2) :=
      Real.Gamma_pos_of_pos (by push_cast; linarith)
    positivity
  rw [isRadiallyAntitone_iff]
  intro y₁ y₂ hnorm
  by_cases hy₂ : ‖y₂‖ ≤ R
  · have hy₁ : ‖y₁‖ ≤ R := hnorm.trans hy₂
    rw [wallDensity_def, wallDensity_def,
      ite_eq_left_of_eq_true _ _ (eq_true hy₂),
      ite_eq_left_of_eq_true _ _ (eq_true hy₁)]
    have hbase_nn : 0 ≤ 1 - ‖y₂‖ ^ 2 / R ^ 2 := by
      have hsq : ‖y₂‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg y₂]) hy₂
      linarith [(div_le_one (sq_pos_of_pos hR)).mpr hsq]
    have hbase_le : 1 - ‖y₂‖ ^ 2 / R ^ 2 ≤ 1 - ‖y₁‖ ^ 2 / R ^ 2 := by
      have hsq : ‖y₁‖ ^ 2 ≤ ‖y₂‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y₁]) hnorm
      gcongr
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase_nn hbase_le hα.le) hc
  · rw [wallDensity_def, ite_eq_right_of_eq_false _ _ (eq_false hy₂)]
    exact hnn y₁

/-- Radial convolution monotonicity for `wallPotentialF`: in dimension `d = m + 1 ≥ 2` and the
strongly long-ranged regime `s ∈ (d - 3, d - 2]`,
`F(0, t) - F(0, 0) ≤ F(\hat x, t) - F(\hat x, 0)` for all `\hat x : ℝ^m` and `t ≥ 0`. -/
theorem wallPotentialF_ge_zero_xhat {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s ≤ (m + 1 : ℝ) - 2) (a : ℝ)
    (xhat : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    wallPotentialF m s a 0 t - wallPotentialF m s a 0 0 ≤
      wallPotentialF m s a xhat t - wallPotentialF m s a xhat 0 := by
  have hs_lt1 : s < (m + 1 : ℝ) - 1 := by linarith
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hexp_neg : -(s / 2 + 1) ≤ 0 := by linarith
  have hφ_meas : Measurable (wallDensity m s) := by
    have heq : wallDensity m s = unconstrainedDensity m s (quadConst (m + 1) s) :=
      funext wallDensity_eq_unconstrainedDensity
    rw [heq]; exact measurable_unconstrainedDensity m s (quadConst (m + 1) s)
  have hφ_nn : ∀ y : Euc m, 0 ≤ wallDensity m s y := fun y ↦ by
    rw [wallDensity_eq_unconstrainedDensity]
    exact unconstrainedDensity_nonneg hm (by linarith) (by linarith)
      (wall_quadConst_pos'' hs_low hs_lt1) y
  have hφ_anti := wallDensity_isRadiallyAntitone hm hs_low hs_high
  have := isProbabilityMeasure_wallMeasure hs_low hs_lt1
  let g : ℝ → ℝ := fun τ ↦ wallPotentialF m s a xhat τ - wallPotentialF m s a 0 τ
  have hg_cont : ContinuousOn g (Ici 0) := by
    intro τ hτ
    rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | hτ_pos
    · exact (continuousWithinAt_wallPotentialF_zero hm hs_low hs_lt1 a xhat).sub
        (continuousWithinAt_wallPotentialF_zero hm hs_low hs_lt1 a 0)
    · exact ((hasDerivAt_wallPotentialF hm hs_low hs_lt1 a xhat hτ_pos).sub
        (hasDerivAt_wallPotentialF hm hs_low hs_lt1 a 0 hτ_pos)).continuousAt.continuousWithinAt
  have hg_deriv : ∀ τ ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv g τ := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := by simpa [interior_Ici] using hτ
    let ψ : Euc m → ℝ := fun z ↦ τ * (‖z‖ ^ 2 + τ ^ 2) ^ (-(s / 2 + 1))
    have hψ_meas : Measurable ψ := by fun_prop
    have hψ_nn : ∀ z : Euc m, 0 ≤ ψ z := fun z ↦ by dsimp only [ψ]; positivity
    have hψ_anti : IsRadiallyAntitone ψ :=
      (isRadiallyAntitone_iff ψ).mpr fun y₁ y₂ hle ↦ by
        dsimp only [ψ]
        have hsq : ‖y₁‖ ^ 2 ≤ ‖y₂‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y₁]) hle
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp_neg) hτ_pos.le
    have hψ_wm : Integrable ψ (wallMeasure m s) := by
      refine (integrable_const (τ * (τ ^ 2) ^ (-(s / 2 + 1)))).mono' hψ_meas.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hψ_nn z)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hτ_pos)
        (by linarith [sq_nonneg ‖z‖]) hexp_neg) hτ_pos.le
    have hint0 : Integrable (fun y : Euc m ↦ ψ y * wallDensity m s y) volume := by
      rw [wallMeasure_def, integrable_withDensity_iff_integrable_smul' hφ_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hψ_wm
      refine hψ_wm.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [ψ]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hφ_nn y), mul_comm]
    have hconv := integral_radialConvolution_le_zero hψ_meas hφ_meas hψ_nn hφ_nn
      hψ_anti hφ_anti hint0 xhat
    have hconv_eq (y₀ : Euc m) :
        ∫ y : Euc m, τ * (‖y₀ - y‖ ^ 2 + τ ^ 2) ^ (-(s / 2 + 1)) ∂(wallMeasure m s) =
          ∫ y : Euc m, ψ (y₀ - y) * wallDensity m s y ∂volume := by
      rw [wallMeasure_def, integral_withDensity_eq_integral_toReal_smul hφ_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [ψ]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hφ_nn y), mul_comm]
    have h0_eq : ∫ y : Euc m, ψ (0 - y) * wallDensity m s y ∂volume =
        ∫ y : Euc m, ψ y * wallDensity m s y ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [zero_sub, hψ_anti.isRadiallySymmetric.neg]
    have hdx := hasDerivAt_wallPotentialF hm hs_low hs_lt1 a xhat hτ_pos
    have hd0 := hasDerivAt_wallPotentialF hm hs_low hs_lt1 a 0 hτ_pos
    dsimp only [g]
    rw [(hdx.fun_sub hd0).deriv, hconv_eq xhat, hconv_eq 0, h0_eq]
    linarith
  have hg_diff : DifferentiableOn ℝ g (interior (Ici 0)) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := by simpa [interior_Ici] using hτ
    exact ((hasDerivAt_wallPotentialF hm hs_low hs_lt1 a xhat hτ_pos).fun_sub
      (hasDerivAt_wallPotentialF hm hs_low hs_lt1 a 0
        hτ_pos)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont hg_diff hg_deriv
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  dsimp only [g] at hle
  linarith

private lemma critValue_dim_two_coulomb : critValue 2 0 = Real.sqrt 2 := by
  have h : critValue 2 (((2 : ℕ) : ℝ) - 2) =
      2 * (Real.Gamma (((2 : ℝ) + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((2 : ℝ) / 2 + 1))) ^ (((2 : ℝ) - 1) / 2) :=
    critValue_coulomb (by omega)
  norm_num at h
  rw [h, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq,
    show 1 / 2 * Real.sqrt Real.pi / Real.sqrt Real.pi = 1 / 2 by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'],
    ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  exact hsq.symm

private lemma wallPotentialF_zero_le_of_critValue_le {m : ℕ} {s a : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s ≤ (m + 1 : ℝ) - 2)
    (ha : critValue (m + 1) s ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    wallPotentialF m s a 0 0 ≤ wallPotentialF m s a 0 t := by
  have hs_lt1 : s < (m + 1 : ℝ) - 1 := by linarith
  by_cases hs0 : s = 0
  · subst hs0
    have hm_lt : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < 2)
    have hm_ge : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
    have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [show (1 + 1 : ℕ) = 2 from rfl, critValue_dim_two_coulomb] at ha
    have haux := auxFunc_le_auxFunc_critPoint (d := 2) (s := 0) (by omega) (by norm_num)
      (by norm_num) (div_nonneg ht (Real.sqrt_nonneg 2))
    have hc2 : critPoint 2 0 = 0 := by simpa using critPoint_coulomb 2
    have ha2 : auxFunc 2 0 0 = 2 := by simpa using auxFunc_zero_coulomb 2
    rw [hc2, ha2] at haux
    have hsub := wallPotentialF_dim_two_log_sub a ht
    have hpos : 0 ≤ t * (2 * a - Real.sqrt 2 * auxFunc 2 0 (t / Real.sqrt 2)) :=
      mul_nonneg ht (by nlinarith [Real.sqrt_nonneg 2])
    linarith
  · have hR := wallRadius_pos'' hs_low hs_lt1
    have hC := wall_quadConst_pos'' hs_low hs_lt1
    have hα := rieszAlpha_pos (d := m + 1) (s := s) (by push_cast; linarith)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hs2_pos : 0 < s / 2 + 1 := by linarith
    have hs2_sum : 0 < s + 2 := by linarith
    have hRpow : 0 < wallRadius (m + 1) s ^ (s + 1) := Real.rpow_pos_of_pos hR _
    have haux := auxFunc_le_auxFunc_critPoint (d := m + 1) (s := s) (Nat.succ_pos m)
      (by push_cast; linarith) (by push_cast; linarith) (div_nonneg ht hR.le)
    have hcrit : quadConst (m + 1) s * (4 * critValue (m + 1) s / (s + 2)) =
        (1 / (rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1))) *
          auxFunc (m + 1) s (critPoint (m + 1) s) := by
      rw [critValue_def (m + 1) s]
      field_simp [hC.ne', hα.ne', hRpow.ne', hs2_pos.ne', hs2_sum.ne']
      ring
    have hsub := wallPotentialF_zero_sub_zero_eq_auxFunc hs_low hs_lt1 hs0 a ht
    have hge1 : (1 / (rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1))) *
        auxFunc (m + 1) s (t / wallRadius (m + 1) s) ≤
        quadConst (m + 1) s * (4 * a / (s + 2)) := by
      calc (1 / (rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1))) *
            auxFunc (m + 1) s (t / wallRadius (m + 1) s)
          ≤ (1 / (rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1))) *
              auxFunc (m + 1) s (critPoint (m + 1) s) :=
            mul_le_mul_of_nonneg_left haux (by positivity)
        _ = quadConst (m + 1) s * (4 * critValue (m + 1) s / (s + 2)) := hcrit.symm
        _ ≤ quadConst (m + 1) s * (4 * a / (s + 2)) := by gcongr
    have hpos : 0 ≤ (s / 2 + 1) * t * (quadConst (m + 1) s * (4 * a / (s + 2)) -
        (1 / (rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1))) *
          auxFunc (m + 1) s (t / wallRadius (m + 1) s)) :=
      mul_nonneg (mul_nonneg hs2_pos.le ht) (by linarith)
    linarith

/-- **Theorem 2.2(ii) (sufficiency)**: in the strongly long-ranged regime `s ∈ (d - 3, d - 2]`
(`d = m + 1`), if `critValue (m + 1) s ≤ a`, then `confinedMeasure m s a` is the half-space
Riesz equilibrium measure. -/
theorem isRieszEquilibriumMeasure_confinedMeasure_of_critValue_le {m : ℕ} {s a : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s ≤ (m + 1 : ℝ) - 2)
    (ha : critValue (m + 1) s ≤ a) :
    IsRieszEquilibriumMeasure s (halfSpacePotential m s a) (confinedMeasure m s a) := by
  have hs_lt1 : s < (m + 1 : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs2 : -2 < s := by linarith
  have hC := wall_quadConst_pos'' hs_low hs_lt1
  have := isProbabilityMeasure_wallMeasure hs_low hs_lt1
  have := isProbabilityMeasure_confinedMeasure hs_low hs_lt1 a
  have hfin := rieszEnergy_confinedMeasure_ne_top hs_low hs_lt1 a
  have hsq : Integrable (fun x ↦ ‖x‖ ^ 2) (confinedMeasure m s a) :=
    integrable_norm_sq_of_rieszEnergy_ne_top hs2 hC (measurable_halfSpacePotential m s a)
      (quadPotential_le_halfSpacePotential m s a) hfin
  let S : Set (Euc (m + 1)) :=
    wallHyperplane m a ∩
      (euclideanDropLast m) ⁻¹' Metric.closedBall (0 : Euc m) (wallRadius (m + 1) s)
  have hS_meas : MeasurableSet S :=
    (measurableSet_wallHyperplane m a).inter
      (measurableSet_closedBall.preimage (measurable_euclideanDropLast m))
  have hsupp : confinedMeasure m s a Sᶜ = 0 := by
    rw [confinedMeasure_def, Measure.prod_dirac,
      Measure.map_map (measurable_appendCoord m) measurable_prodMk_right]
    have hm_emb : Measurable ((fun p : Euc m × ℝ ↦ appendCoord m p.1 p.2) ∘ fun x ↦ (x, a)) :=
      (measurable_appendCoord m).comp measurable_prodMk_right
    rw [Measure.map_apply hm_emb hS_meas.compl]
    have hpre : ((fun p : Euc m × ℝ ↦ appendCoord m p.1 p.2) ∘ fun x ↦ (x, a)) ⁻¹' Sᶜ =
        (Metric.closedBall (0 : Euc m) (wallRadius (m + 1) s))ᶜ := by
      ext y
      simp [S, euclideanDropLast_appendCoord]
    rw [hpre, wallMeasure_support_subset]
  refine isRieszEquilibriumMeasure_of_eulerLagrange_support hs2 hC
    (measurable_halfSpacePotential m s a) (quadPotential_le_halfSpacePotential m s a)
    hfin hsupp (c := wallPotentialF m s a 0 0) (fun x hx ↦ ?_) (fun y ↦ ?_)
  · have hx_last : x (Fin.last m) = a := (mem_wallHyperplane_iff m a x).mp hx.1
    have hx_ball : ‖euclideanDropLast m x‖ ≤ wallRadius (m + 1) s := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hx_eq : x = appendCoord m (euclideanDropLast m x) (a + 0) := by
      rw [add_zero, ← hx_last]; exact (appendCoord_euclideanDropLast x).symm
    have hpot := (rieszPotential_confinedMeasure_appendCoord hs_low hs_lt1 a
      (euclideanDropLast m x) le_rfl).2
    rw [← hx_eq] at hpot
    rw [halfSpacePotential_of_ge (by linarith : a ≤ x (Fin.last m)), EReal.toReal_coe, hpot]
    rcases eq_or_ne m 0 with rfl | hm0'
    · rw [Subsingleton.elim (euclideanDropLast 0 x) 0]
    · exact wallPotentialF_eq_on_ball (Nat.pos_of_ne_zero hm0') hs_low hs_lt1 a hx_ball
  · by_cases hy : a ≤ y (Fin.last m)
    · have ht_nn : 0 ≤ y (Fin.last m) - a := by linarith
      have hy_eq : y = appendCoord m (euclideanDropLast m y) (a + (y (Fin.last m) - a)) := by
        rw [add_sub_cancel]; exact (appendCoord_euclideanDropLast y).symm
      have hpot := rieszPotential_confinedMeasure_appendCoord hs_low hs_lt1 a
        (euclideanDropLast m y) ht_nn
      rw [← hy_eq] at hpot
      have hbot := rieszPotential_ne_bot hs2 hsq y
      rw [← EReal.coe_toReal hpot.1 hbot, halfSpacePotential_of_ge hy,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, hpot.2]
      have h0t := wallPotentialF_zero_le_of_critValue_le hs_low hs_high ha ht_nn
      rcases eq_or_ne m 0 with rfl | hm0'
      · rw [Subsingleton.elim (euclideanDropLast 0 y) 0]; exact h0t
      · have hxt := wallPotentialF_ge_zero_xhat (Nat.pos_of_ne_zero hm0') hs_low hs_high a
          (euclideanDropLast m y) ht_nn
        have hx0 := wallPotentialF_ge_at_zero hs_low hs_lt1 a (euclideanDropLast m y)
        linarith
    · have hy_lt : y (Fin.last m) < a := not_le.mp hy
      have hbot := rieszPotential_ne_bot hs2 hsq y
      have hmul_nb : ((2 : ℝ) : EReal) * rieszPotential s (confinedMeasure m s a) y ≠ ⊥ := by
        intro h
        induction hpot : rieszPotential s (confinedMeasure m s a) y using EReal.rec with
        | bot => exact hbot hpot
        | top =>
          rw [hpot, EReal.mul_top_of_pos (by norm_num : (0 : EReal) < (2 : ℝ))] at h
          exact top_ne_bot h
        | coe r =>
          rw [hpot, ← EReal.coe_mul] at h
          exact EReal.coe_ne_bot _ h
      rw [halfSpacePotential_of_lt hy_lt, EReal.add_top_of_ne_bot hmul_nb]
      exact le_top

/-- **Theorem 2.2(ii) (uniqueness)**: in the strongly long-ranged regime `s ∈ (d - 3, d - 2]`
(`d = m + 1`), if `critValue (m + 1) s ≤ a`, then any equilibrium measure equals
`confinedMeasure m s a`. -/
theorem eq_confinedMeasure_of_critValue_le {m : ℕ} {s a : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s ≤ (m + 1 : ℝ) - 2)
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    (hμ : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ)
    (ha : critValue (m + 1) s ≤ a) : μ = confinedMeasure m s a :=
  have hs_lt1 : s < (m + 1 : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  isRieszEquilibriumMeasure_unique (by linarith) (wall_quadConst_pos'' hs_low hs_lt1)
    (measurable_halfSpacePotential m s a) (quadPotential_le_halfSpacePotential m s a) hμ
    (isRieszEquilibriumMeasure_confinedMeasure_of_critValue_le hs_low hs_high ha)

/-- **Theorem 2.2(ii) (`thm: fully confined strong`)**: in the strongly long-ranged regime
`s ∈ (d - 3, d - 2]` (`d = m + 1`), the half-space equilibrium measure has full wall mass `1`
if and only if `critValue (m + 1) s ≤ a`. -/
theorem strongly_long_ranged_fully_confined_iff {m : ℕ} {s a : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s ≤ (m + 1 : ℝ) - 2)
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    (hμ : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ) :
    wallMass m a μ = 1 ↔ critValue (m + 1) s ≤ a := by
  have hs_lt1 : s < (m + 1 : ℝ) - 1 := by linarith
  refine ⟨fun hwall ↦ ?_, fun ha ↦ ?_⟩
  · by_contra ha_lt
    push Not at ha_lt
    have hconf : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) (confinedMeasure m s a) :=
      eq_confinedMeasure_of_isRieszEquilibriumMeasure_wallMass_eq_one hs_low hs_lt1 hμ hwall ▸ hμ
    obtain ⟨t₀, ht₀_pos, ht₀_lt⟩ :
        ∃ t₀ > 0, wallPotentialF m s a 0 t₀ < wallPotentialF m s a 0 0 := by
      by_cases hs0 : s = 0
      · subst hs0
        have hm_lt : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < 2)
        have hm_ge : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
        have hm_eq : m = 1 := by omega
        subst hm_eq
        rw [show (1 + 1 : ℕ) = 2 from rfl, critValue_dim_two_coulomb] at ha_lt
        have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hlim : Tendsto (fun t : ℝ ↦ auxFunc 2 0 (t / Real.sqrt 2)) (𝓝[>] 0) (𝓝 2) := by
          have hcoul := tendsto_auxFunc_zero_right_coulomb (d := 2) (by omega)
          norm_num at hcoul
          have htend : Tendsto (fun t : ℝ ↦ t / Real.sqrt 2) (𝓝[>] 0) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have h := ((continuous_id (X := ℝ)).div_const (Real.sqrt 2)).tendsto 0
              simp only [id_eq, zero_div] at h
              exact h.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              exact div_pos ht hs2_pos
          exact hcoul.comp htend
        have hlt2 : 2 * a / Real.sqrt 2 < 2 := by
          rw [div_lt_iff₀ hs2_pos]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        obtain ⟨t₀, ht₀_gt, ht₀_pos⟩ :=
          ((hlim.eventually (Ioi_mem_nhds hlt2)).and self_mem_nhdsWithin).exists
        have hsub := wallPotentialF_dim_two_log_sub a ht₀_pos.le
        have hneg : 2 * a - Real.sqrt 2 * auxFunc 2 0 (t₀ / Real.sqrt 2) < 0 := by
          have h1 : 2 * a < Real.sqrt 2 * auxFunc 2 0 (t₀ / Real.sqrt 2) := by
            rwa [← div_lt_iff₀' hs2_pos]
          linarith
        refine ⟨t₀, ht₀_pos, ?_⟩
        have hlt_sub : wallPotentialF 1 0 a 0 t₀ - wallPotentialF 1 0 a 0 0 < 0 := by
          rw [hsub]
          exact mul_neg_of_pos_of_neg ht₀_pos hneg
        linarith
      · have hR := wallRadius_pos'' hs_low hs_lt1
        have hC := wall_quadConst_pos'' hs_low hs_lt1
        have hα := rieszAlpha_pos (d := m + 1) (s := s) (by push_cast; linarith)
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hs2_pos : 0 < s / 2 + 1 := by linarith
        have hs2_sum : 0 < s + 2 := by linarith
        have hRpow : 0 < wallRadius (m + 1) s ^ (s + 1) := Real.rpow_pos_of_pos hR _
        set A := quadConst (m + 1) s * (4 * a / (s + 2))
        set B := rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1)
        have hB : 0 < B := mul_pos hα hRpow
        have hcrit : A < (1 / B) * auxFunc (m + 1) s (critPoint (m + 1) s) := by
          have hcrit_eq : quadConst (m + 1) s * (4 * critValue (m + 1) s / (s + 2)) =
              (1 / B) * auxFunc (m + 1) s (critPoint (m + 1) s) := by
            rw [critValue_def (m + 1) s]
            dsimp only [B]
            field_simp [hC.ne', hα.ne', hRpow.ne', hs2_pos.ne', hs2_sum.ne']
            ring
          rw [← hcrit_eq]
          dsimp only [A]
          gcongr
        rcases eq_or_lt_of_le hs_high with hs_coul | hs_lt2
        · have hlim : Tendsto (fun t : ℝ ↦ auxFunc (m + 1) s (t / wallRadius (m + 1) s))
              (𝓝[>] 0) (𝓝 2) := by
            have hcoul := tendsto_auxFunc_zero_right_coulomb (d := m + 1) (Nat.succ_pos m)
            rw [show ((m + 1 : ℕ) : ℝ) - 2 = s by push_cast; exact hs_coul.symm] at hcoul
            have htend : Tendsto (fun t : ℝ ↦ t / wallRadius (m + 1) s) (𝓝[>] 0) (𝓝[>] 0) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · have h := ((continuous_id (X := ℝ)).div_const (wallRadius (m + 1) s)).tendsto 0
                simp only [id_eq, zero_div] at h
                exact h.mono_left nhdsWithin_le_nhds
              · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
                exact div_pos ht hR
            exact hcoul.comp htend
          have hcrit_coul : auxFunc (m + 1) s (critPoint (m + 1) s) = 2 := by
            have hs_eq : s = ((m + 1 : ℕ) : ℝ) - 2 := by push_cast; exact hs_coul
            rw [hs_eq, critPoint_coulomb, auxFunc_zero_coulomb]
          rw [hcrit_coul] at hcrit
          have hlt_ba : B * A < 2 := by
            have := mul_lt_mul_of_pos_left hcrit hB
            have hinv : B * (1 / B * 2) = 2 := by field_simp [hB.ne']
            linarith
          obtain ⟨t₀, ht₀_gt, ht₀_pos⟩ :=
            ((hlim.eventually (Ioi_mem_nhds hlt_ba)).and self_mem_nhdsWithin).exists
          have hneg : A - (1 / B) * auxFunc (m + 1) s (t₀ / wallRadius (m + 1) s) < 0 := by
            have h1 : A < (1 / B) * auxFunc (m + 1) s (t₀ / wallRadius (m + 1) s) := by
              rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hB]
              linarith
            linarith
          refine ⟨t₀, ht₀_pos, ?_⟩
          have hsub := wallPotentialF_zero_sub_zero_eq_auxFunc hs_low hs_lt1 hs0 a ht₀_pos.le
          have hlt_sub : wallPotentialF m s a 0 t₀ - wallPotentialF m s a 0 0 < 0 := by
            rw [hsub]
            exact mul_neg_of_pos_of_neg (mul_pos hs2_pos ht₀_pos) hneg
          linarith
        · have hx₀ : 0 < critPoint (m + 1) s := critPoint_pos (Nat.succ_pos m)
            (by push_cast; linarith) (by push_cast; linarith)
          set t₀ := wallRadius (m + 1) s * critPoint (m + 1) s
          have ht₀_pos : 0 < t₀ := mul_pos hR hx₀
          have htr : t₀ / wallRadius (m + 1) s = critPoint (m + 1) s := by
            dsimp only [t₀]; field_simp [hR.ne']
          refine ⟨t₀, ht₀_pos, ?_⟩
          have hsub := wallPotentialF_zero_sub_zero_eq_auxFunc hs_low hs_lt1 hs0 a ht₀_pos.le
          rw [htr] at hsub
          have hlt_sub : wallPotentialF m s a 0 t₀ - wallPotentialF m s a 0 0 < 0 := by
            rw [hsub]
            exact mul_neg_of_pos_of_neg (mul_pos hs2_pos ht₀_pos) (by linarith)
          linarith
    exact not_isRieszEquilibriumMeasure_confinedMeasure_of_exists_wallPotentialF_lt
      hs_low hs_lt1 ht₀_pos ht₀_lt hconf
  · rw [eq_confinedMeasure_of_critValue_le hs_low hs_high hμ ha]
    exact wallMass_confinedMeasure_eq_one hs_low hs_lt1 a

/-- **Theorem 2.2 (`thm: fully confined`)**: interaction-range dichotomy for full confinement of
the half-space Riesz equilibrium measure `μ` in dimension `d = m + 1 ≥ 1` with `s ∈ (d - 3, d)`:
(i) if `s ∈ (d - 2, d)`, then `wallMass m a μ < 1`;
(ii) if `s ∈ (d - 3, d - 2]`, then `wallMass m a μ = 1 ↔ critValue (m + 1) s ≤ a`, and when this
holds `μ = confinedMeasure m s a`. -/
theorem thm_fully_confined (m : ℕ) {s a : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    (hμ : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ) :
    (((m + 1 : ℝ) - 2 < s ∧ s < (m + 1 : ℝ)) → wallMass m a μ < 1) ∧
      (((m + 1 : ℝ) - 3 < s ∧ s ≤ (m + 1 : ℝ) - 2) →
        (wallMass m a μ = 1 ↔ critValue (m + 1) s ≤ a) ∧
          (critValue (m + 1) s ≤ a → μ = confinedMeasure m s a)) :=
  ⟨fun ⟨h1, h2⟩ ↦ weakly_long_ranged_not_fully_confined m h1 h2 hμ,
   fun ⟨h1, h2⟩ ↦ ⟨strongly_long_ranged_fully_confined_iff h1 h2 hμ,
     eq_confinedMeasure_of_critValue_le h1 h2 hμ⟩⟩

/-! ### Section 4: Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Proposition 2.1 in dimension `d = 2` with `s = -1/2` and `C = 1`. -/
theorem witness_unconstrained_nonvacuous :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsRieszEquilibriumMeasure (-1 / 2 : ℝ) (quadPotential (1 : ℝ)) μ ∧
        μ = unconstrainedMeasure 2 (-1 / 2) 1 :=
  ⟨unconstrainedMeasure 2 (-1 / 2) 1,
    isRieszEquilibriumMeasure_unconstrainedMeasure (by omega) (by norm_num) (by norm_num) one_pos,
    rfl⟩

/-- Non-vacuity witness for Theorem 2.2(i) in the weakly long-ranged regime (`d = 2, s = 1/2,
a = 10`): an equilibrium measure exists and has strict partial wall mass `< 1`. -/
theorem witness_weakly_long_ranged_not_confined :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsRieszEquilibriumMeasure (1 / 2 : ℝ) (halfSpacePotential 1 (1 / 2) 10) μ ∧
        wallMass 1 10 μ < 1 := by
  obtain ⟨μ, hμ⟩ := exists_isRieszEquilibriumMeasure_halfSpace 1 (s := 1 / 2) (a := 10)
    (by norm_num) (by push_cast; norm_num)
  exact ⟨μ, hμ, weakly_long_ranged_not_fully_confined 1 (by norm_num) (by norm_num) hμ⟩

/-- Non-vacuity witness for Theorem 2.2(ii) in the 2D Coulomb regime (`d = 2, s = 0, a = 2`):
`a ≥ a_{\mathrm{cri}}(2, 0) = \sqrt{2}`, yielding full wall confinement. -/
theorem witness_strongly_long_ranged_confined_coulomb :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsRieszEquilibriumMeasure (0 : ℝ) (halfSpacePotential 1 0 2) μ ∧
        wallMass 1 2 μ = 1 ∧ μ = confinedMeasure 1 0 2 := by
  have ha : critValue 2 0 ≤ (2 : ℝ) := by
    rw [critValue_dim_two_coulomb]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hμ := isRieszEquilibriumMeasure_confinedMeasure_of_critValue_le (m := 1) (s := 0) (a := 2)
    (by norm_num) (by norm_num) ha
  exact ⟨confinedMeasure 1 0 2, hμ,
    (strongly_long_ranged_fully_confined_iff (m := 1) (s := 0) (a := 2)
      (by norm_num) (by norm_num) hμ).mpr ha, rfl⟩

private lemma quadConst_one_neg_three_halves_eq :
    quadConst 1 (-3 / 2 : ℝ) = (3 / 2) * ProbabilityTheory.beta (5 / 4) (5 / 4) := by
  rw [quadConst_def, ProbabilityTheory.beta, Nat.cast_one]
  have h1 : ((1 : ℝ) - (-3 / 2)) / 2 = 5 / 4 := by norm_num
  have h2 : (-3 / 2 : ℝ) / 2 + 2 = 5 / 4 := by norm_num
  have h3 : (1 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
  have h54 : (5 / 4 : ℝ) + 5 / 4 = 3 / 2 + 1 := by norm_num
  rw [h1, h2, h3, h54, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne']

private lemma beta_three_halves_le_beta_five_fourths :
    ProbabilityTheory.beta (3 / 2) (3 / 2) ≤ ProbabilityTheory.beta (5 / 4) (5 / 4) := by
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (0 : ℝ) < 3 / 2),
    ← TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num : (0 : ℝ) < 5 / 4)
      (by norm_num : (0 : ℝ) < 5 / 4)]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
  · refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  · refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  · have ht1 : 0 ≤ t := ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hp1 : t ^ ((3 / 2 : ℝ) - 1) ≤ t ^ ((5 / 4 : ℝ) - 1) := by
      rcases eq_or_lt_of_le ht1 with rfl | ht0
      · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by norm_num)
    have hp2 : (1 - t) ^ ((3 / 2 : ℝ) - 1) ≤ (1 - t) ^ ((5 / 4 : ℝ) - 1) := by
      rcases eq_or_lt_of_le h1t with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (by norm_num)
    exact mul_le_mul hp1 hp2 (Real.rpow_nonneg h1t _) (Real.rpow_nonneg ht1 _)

/-- Non-vacuity witness for Theorem 2.2(ii) in dimension `d = 1` with `s = -3/2` and `a = 1`:
`a_{\mathrm{cri}}(1, -3/2) < 1`, yielding full wall confinement to `{x₁ = 1}`. -/
theorem witness_strongly_long_ranged_confined_dim_one :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      IsRieszEquilibriumMeasure (-3 / 2 : ℝ) (halfSpacePotential 0 (-3 / 2) 1) μ ∧
        wallMass 0 1 μ = 1 ∧ μ = confinedMeasure 0 (-3 / 2) 1 := by
  have hbeta : 3 / 8 < ProbabilityTheory.beta (5 / 4) (5 / 4) := by
    linarith [beta_three_halves_le_beta_five_fourths,
      ProbabilityTheory.beta_three_halves_three_halves, Real.pi_gt_three]
  have hC1 : 9 / 16 < quadConst 1 (-3 / 2 : ℝ) := by
    rw [quadConst_one_neg_three_halves_eq]; linarith
  have hres := wStar_eq_rescaled_critValue (s := (-3 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [wStar_neg_three_halves] at hres
  have hexp : (1 : ℝ) / (-3 / 2 + 2) = 2 := by norm_num
  have habs : |(-3 / 2 : ℝ)| = 3 / 2 := by norm_num
  rw [hexp, habs, Real.rpow_two] at hres
  have hcrit_pos := critValue_pos (d := 1) le_rfl (s := (-3 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hcrit_le : critValue 1 (-3 / 2 : ℝ) ≤ 1 := by nlinarith
  have hμ := isRieszEquilibriumMeasure_confinedMeasure_of_critValue_le (m := 0) (s := -3 / 2)
    (a := 1) (by norm_num) (by norm_num) hcrit_le
  exact ⟨confinedMeasure 0 (-3 / 2) 1, hμ,
    (strongly_long_ranged_fully_confined_iff (m := 0) (s := -3 / 2) (a := 1)
      (by norm_num) (by norm_num) hμ).mpr hcrit_le, rfl⟩

/-- Non-vacuity witness for Theorem 2.2(ii) below the critical wall position (`d = 2, s = 0,
a = 1 < \sqrt{2}`): an equilibrium measure exists and has strict partial wall mass `< 1`. -/
theorem witness_strongly_long_ranged_not_confined :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsRieszEquilibriumMeasure (0 : ℝ) (halfSpacePotential 1 0 1) μ ∧
        wallMass 1 1 μ < 1 := by
  obtain ⟨μ, hμ⟩ := exists_isRieszEquilibriumMeasure_halfSpace 1 (s := 0) (a := 1)
    (by norm_num) (by push_cast; norm_num)
  have : IsProbabilityMeasure μ := ((isRieszEquilibriumMeasure_iff _ _ _).mp hμ).1
  have hle1 : wallMass 1 1 μ ≤ 1 := by
    rw [wallMass_def, ← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ _)
  have hnot_le : ¬ critValue 2 0 ≤ (1 : ℝ) := by
    rw [critValue_dim_two_coulomb]
    intro hle
    have hsq : Real.sqrt 2 ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hle
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hne : wallMass 1 1 μ ≠ 1 := fun hwall ↦
    hnot_le ((strongly_long_ranged_fully_confined_iff (m := 1) (s := 0) (a := 1)
      (by norm_num) (by norm_num) hμ).mp hwall)
  exact ⟨μ, hμ, lt_of_le_of_ne hle1 hne⟩

end Papers.arxiv_2608_11813
