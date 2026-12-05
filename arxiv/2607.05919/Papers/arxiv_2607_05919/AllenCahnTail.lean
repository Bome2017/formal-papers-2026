/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.CoulombKernel
public import Papers.arxiv_2607_05919.Cutoff
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Asymptotic Dichotomy and Constant-1 Liouville Theorem for Allen–Cahn (`§7`)

This module establishes the radial Coulomb gradient estimates, the $L^p$ / asymptotic dichotomy
(Theorem `\ref{th79}`), the boundary constant identification (Theorem `\ref{th77}`), and the
constant-$1$ Liouville rigidity case (Theorem `\ref{th78}`(ii)) for bounded uniformly continuous
solutions of the Allen–Cahn type integral equation `\eqref{A3}` (`20236.tex`, §1 and §7):
$$
  u(x) = l + C_* \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^{q-1} (1 - u(y)^q)\,dy.
$$

See `Papers/arxiv_2607_05919/AllenCahn.lean` for the Pohozaev identity, the $u \equiv 0$ Liouville
theorem in the regime $1 < q \le 6$ (`th78_i`), and the combined Theorem `\ref{th78}` (`th78`).

## Source correspondence

- Theorem `\ref{th79}` (`20236.tex:2142-2219`): `th79`, `th79_memLp`.
- Theorem `\ref{th77}` (`20236.tex:451-466, 2221-2280`): `th77`.
- Theorem `\ref{th78}`(ii) (`20236.tex:478-479, 2286-2297`): `th78_ii`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### Radial Coulomb Gradient Estimates -/

/-- Radial inner product identity $\langle \nabla \mathcal{K}_a(z), z \rangle =
-\mathcal{K}_a(z) + a^{-1} e^{-\|z\|/a}$ for all $z \in \mathbb{R}^3$. -/
theorem inner_coulombGrad_self {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 3)) :
    ⟪coulombGrad a z, z⟫_ℝ = -coulombKernel a z + a⁻¹ * Real.exp (-‖z‖ / a) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [coulombGrad_zero, coulombKernel_zero]
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [coulombGrad_def, coulombKernel_eq_of_ne_zero ha hz, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp [ha.ne', hnorm.ne']
    ring

private lemma norm_mul_norm_coulombGrad_le_kernel {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ * ‖coulombGrad a z‖ ≤ coulombKernel a z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [coulombGrad_zero, coulombKernel_zero, inv_nonneg.mpr ha.le]
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set s := ‖z‖ / a
    have hs : 0 < s := div_pos hnorm ha
    have hbounds := one_sub_one_add_mul_exp_neg_bounds hs.le
    rw [coulombGrad_def, coulombKernel_eq_of_ne_zero ha hz, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hnorm 3)]
    have heq : |-1 + (s + 1) * Real.exp (-s)| = 1 - (1 + s) * Real.exp (-s) := by
      rw [show -1 + (s + 1) * Real.exp (-s) = -(1 - (1 + s) * Real.exp (-s)) by ring, abs_neg,
        abs_of_nonneg hbounds.1]
    have hs_eq : -‖z‖ / a = -s := by ring
    rw [hs_eq, heq]
    have hle : 1 - (1 + s) * Real.exp (-s) ≤ 1 - Real.exp (-s) := by
      linarith [mul_pos hs (Real.exp_pos (-s))]
    calc ‖z‖ * ((1 - (1 + s) * Real.exp (-s)) / ‖z‖ ^ 3 * ‖z‖)
        = (1 - (1 + s) * Real.exp (-s)) / ‖z‖ := by field_simp [hnorm.ne']
      _ ≤ (1 - Real.exp (-s)) / ‖z‖ := div_le_div_of_nonneg_right hle hnorm.le

/-- Pointwise radial gradient bound $\|z\| \|\nabla \mathcal{K}_a(z)\| \le
(1 - e^{-1})^{-1} \mathcal{K}_a(z)$ for all $z \in \mathbb{R}^3$. -/
theorem norm_mul_norm_coulombGrad_le {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ * ‖coulombGrad a z‖ ≤ (1 - Real.exp (-1))⁻¹ * coulombKernel a z := by
  have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hinv : 1 ≤ (1 - Real.exp (-1))⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr hexp1)).mpr (by linarith [Real.exp_pos (-1)])
  calc ‖z‖ * ‖coulombGrad a z‖
      ≤ 1 * coulombKernel a z := by simpa using norm_mul_norm_coulombGrad_le_kernel ha z
    _ ≤ (1 - Real.exp (-1))⁻¹ * coulombKernel a z :=
        mul_le_mul_of_nonneg_right hinv (coulombKernel_nonneg ha.le z)

/-! ### Asymptotic Dichotomy (`th79`) -/

private lemma tendsto_setIntegral_tail_zero {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (n : ℝ) ≤ ‖y‖}, g y)
      atTop (𝓝 0) := by
  let s : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n ↦ {y | (n : ℝ) ≤ ‖y‖}
  have hsm : ∀ n, MeasurableSet (s n) :=
    fun n ↦ (isClosed_le continuous_const continuous_norm).measurableSet
  have h_anti : Antitone s := by
    intro m n hmn y hy
    exact (Nat.cast_le.mpr hmn).trans (show (n : ℝ) ≤ ‖y‖ from hy)
  have hfi : ∃ n, IntegrableOn g (s n) volume := ⟨0, hg.integrableOn⟩
  have h_inter : ⋂ n, s n = ∅ := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le, s]
    exact exists_nat_gt ‖y‖
  simpa [h_inter] using tendsto_setIntegral_of_antitone hsm h_anti hfi

private lemma volume_real_ball_eq (x : EuclideanSpace ℝ (Fin 3)) (η : ℝ) :
    volume.real (Metric.ball x η) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) := by
  have hpre : Metric.ball x η = (fun y : EuclideanSpace ℝ (Fin 3) ↦ y + (-x)) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η := by
    ext y
    simp [dist_eq_norm, sub_eq_add_neg]
  rw [hpre, Measure.real, measure_preimage_add_right, Measure.real]

private lemma volume_real_ball_pos {η : ℝ} (hη : 0 < η) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hη).ne' measure_ball_lt_top.ne

private lemma exists_radius_outside_mid {q : ℝ} (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_unif : UniformContinuous u)
    (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x) ^ (q - 1) * (1 - (u x) ^ q)) volume) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : EuclideanSpace ℝ (Fin 3), R₀ ≤ ‖x‖ → u x < 1 / 4 ∨ 3 / 4 < u x := by
  by_contra hnot
  have hex : ∀ R₀ : ℝ, 0 < R₀ → ∃ x, R₀ ≤ ‖x‖ ∧ 1 / 4 ≤ u x ∧ u x ≤ 3 / 4 := by
    intro R₀ hR₀
    by_contra h
    exact hnot ⟨R₀, hR₀, fun x hx ↦ by
      by_contra hmid
      exact h ⟨x, hx, not_lt.mp fun hlt ↦ hmid (Or.inl hlt),
        not_lt.mp fun hgt ↦ hmid (Or.inr hgt)⟩⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hu_unif (1 / 8) (by norm_num)
  set η := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
  have hη_lt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := Nat.rec
    (Classical.choose (hex 1 zero_lt_one))
    (fun _ prev ↦ Classical.choose (hex (‖prev‖ + 3 * η + 1) (by positivity)))
  have hx_mid : ∀ n, 1 / 4 ≤ u (x n) ∧ u (x n) ≤ 3 / 4 := by
    intro n
    induction n with
    | zero => exact (Classical.choose_spec (hex 1 zero_lt_one)).2
    | succ n _ =>
      exact (Classical.choose_spec (hex (‖x n‖ + 3 * η + 1) (by positivity))).2
  have hx_step : ∀ n, ‖x n‖ + 3 * η + 1 ≤ ‖x (n + 1)‖ := fun n ↦
    (Classical.choose_spec (hex (‖x n‖ + 3 * η + 1) (by positivity))).1
  have hx_lt : ∀ i j : ℕ, i < j → ‖x i‖ + 3 * η + 1 ≤ ‖x j‖ := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction k with
    | zero => exact hx_step i
    | succ k ih =>
      have h1 : ‖x i‖ + 3 * η + 1 ≤ ‖x (i + k + 1)‖ :=
        ih (Nat.lt_add_of_pos_right (Nat.succ_pos k))
      have h2 := hx_step (i + k + 1)
      linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ Metric.ball (x j) η) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hyi hyj
    have hdist : 2 * η < dist (x i) (x j) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle := hx_lt i j hlt
        have htri : ‖x j‖ - ‖x i‖ ≤ dist (x i) (x j) := by
          rw [dist_comm, dist_eq_norm]
          exact norm_sub_norm_le (x j) (x i)
        linarith
      · have hle := hx_lt j i hgt
        have htri : ‖x i‖ - ‖x j‖ ≤ dist (x i) (x j) := by
          rw [dist_eq_norm]
          exact norm_sub_norm_le (x i) (x j)
        linarith
    have htri2 : dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
    rw [Metric.mem_ball, dist_comm] at hyi
    rw [Metric.mem_ball] at hyj
    linarith
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (u y) ^ (q - 1) * (1 - (u y) ^ q)
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y ↦ by
    refine mul_nonneg (Real.rpow_nonneg (hu_bounds y).1 _) ?_
    linarith [Real.rpow_le_one (hu_bounds y).1 (hu_bounds y).2 (zero_lt_one.trans hq).le]
  let c₀ : ℝ := (1 / 8 : ℝ) ^ (q - 1) * (1 - (7 / 8 : ℝ) ^ q)
  have hc₀_pos : 0 < c₀ := by
    refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ?_
    linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num)
      (zero_lt_one.trans hq)]
  have hball_lb : ∀ j : ℕ,
      c₀ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) ≤
        ∫ y in Metric.ball (x j) η, f y := by
    intro j
    rw [← volume_real_ball_eq (x j) η, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hint.integrableOn measurableSet_ball fun y hy ↦ ?_
    have hdiff : dist (u y) (u (x j)) < 1 / 8 := hδ ((Metric.mem_ball.mp hy).trans hη_lt)
    rw [Real.dist_eq, abs_lt] at hdiff
    have huy1 : 1 / 8 ≤ u y := by linarith [(hx_mid j).1]
    have huy2 : u y ≤ 7 / 8 := by linarith [(hx_mid j).2]
    have hp1 : (1 / 8 : ℝ) ^ (q - 1) ≤ (u y) ^ (q - 1) :=
      Real.rpow_le_rpow (by norm_num) huy1 (sub_pos.mpr hq).le
    have hp2 : (u y) ^ q ≤ (7 / 8 : ℝ) ^ q :=
      Real.rpow_le_rpow (hu_bounds y).1 huy2 (zero_lt_one.trans hq).le
    have h78 : (7 / 8 : ℝ) ^ q ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (zero_lt_one.trans hq).le
    exact mul_le_mul hp1 (by linarith) (by linarith)
      (Real.rpow_nonneg (hu_bounds y).1 _)
  have hvol_pos : 0 < c₀ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) :=
    mul_pos hc₀_pos (volume_real_ball_pos hη_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((∫ y, f y) / (c₀ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η)))
  have hsum : (N : ℝ) * (c₀ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η)) ≤
      ∫ y, f y := by
    calc (N : ℝ) * (c₀ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η))
        = ∑ _j ∈ Finset.range N,
            (c₀ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η)) := by simp
      _ ≤ ∑ j ∈ Finset.range N, ∫ y in Metric.ball (x j) η, f y :=
          Finset.sum_le_sum fun j _ ↦ hball_lb j
      _ = ∫ y in (⋃ j ∈ Finset.range N, Metric.ball (x j) η), f y := by
          rw [← integral_biUnion_finset _ (fun _ _ ↦ measurableSet_ball)
            (hdisj.set_pairwise _) (fun _ _ ↦ hint.integrableOn)]
      _ ≤ ∫ y, f y := setIntegral_le_integral hint (Eventually.of_forall hf_nonneg)
  have hlt := (div_lt_iff₀ hvol_pos).mp hN
  linarith

/-- Theorem `\ref{th79}` (`20236.tex:2142-2219`): any bounded uniformly continuous function $u$ with
$u^{q-1}(1 - u^q) \in L^1(\mathbb{R}^3)$ (in particular, any bounded uniformly continuous solution
of `\eqref{A3}`) satisfies either $u \in L^{q-1}(\mathbb{R}^3)$ with
$\lim_{|x|\to\infty} u(x) = 0$, or $1 - u^q \in L^1(\mathbb{R}^3)$ with
$\lim_{|x|\to\infty} u(x) = 1$. -/
theorem th79 {q : ℝ} (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_unif : UniformContinuous u)
    (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x) ^ (q - 1) * (1 - (u x) ^ q)) volume) :
    (Integrable (fun x ↦ (u x) ^ (q - 1)) volume ∧
      Tendsto u (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0)) ∨
    (Integrable (fun x ↦ 1 - (u x) ^ q) volume ∧
      Tendsto u (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1)) := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_radius_outside_mid hq hu_unif hu_bounds hint
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have hr : Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    rw [hr]
    norm_num
  have hconn : IsPreconnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀)ᶜ :=
    (TauCeti.isPathConnected_compl_closedBall hrank 0 R₀).isConnected.isPreconnected
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀)ᶜ ⊆
      {x | u x < 1 / 4} ∪ {x | 3 / 4 < u x} := by
    intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact hR₀ x hx.le
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin 3) | u x < 1 / 4} {x | 3 / 4 < u x} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [mem_ofPred_eq] at hx1 hx2
    linarith
  have hcases := hconn.subset_or_subset (isOpen_lt hu_unif.continuous continuous_const)
    (isOpen_lt continuous_const hu_unif.continuous) hdisj hsub
  rcases hcases with hlow | hhigh
  · left
    have hmeas_q1 : AEStronglyMeasurable (fun x ↦ (u x) ^ (q - 1)) volume :=
      (hu_unif.continuous.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hq).le).aestronglyMeasurable
    have hL1_ball : IntegrableOn (fun x ↦ (u x) ^ (q - 1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)).mono'
        hmeas_q1.restrict ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_bounds x).1 _)]
      exact Real.rpow_le_one (hu_bounds x).1 (hu_bounds x).2 (sub_pos.mpr hq).le
    let c₁ : ℝ := 1 - (1 / 4 : ℝ) ^ q
    have hc₁_pos : 0 < c₁ := by
      linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (zero_lt_one.trans hq)]
    have hL1_compl : IntegrableOn (fun x ↦ (u x) ^ (q - 1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀)ᶜ volume := by
      refine (hint.const_mul c₁⁻¹).integrableOn.mono' hmeas_q1.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_bounds x).1 _)]
      have hux : u x < 1 / 4 := hlow hx
      have hpow : (u x) ^ q ≤ (1 / 4 : ℝ) ^ q :=
        Real.rpow_le_rpow (hu_bounds x).1 hux.le (zero_lt_one.trans hq).le
      have h1sub : c₁ ≤ 1 - (u x) ^ q := by linarith
      calc (u x) ^ (q - 1) = c₁⁻¹ * (c₁ * (u x) ^ (q - 1)) := by field_simp [hc₁_pos.ne']
        _ ≤ c₁⁻¹ * ((1 - (u x) ^ q) * (u x) ^ (q - 1)) := by
            gcongr
            exact Real.rpow_nonneg (hu_bounds x).1 _
        _ = c₁⁻¹ * ((u x) ^ (q - 1) * (1 - (u x) ^ q)) := by ring
    have hL1 : Integrable (fun x ↦ (u x) ^ (q - 1)) volume :=
      integrableOn_univ.mp (by
        rw [← union_compl_self (Metric.closedBall 0 R₀)]
        exact hL1_ball.union hL1_compl)
    refine ⟨hL1, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hu_unif (ε / 2) (half_pos hε)
    have hvol : 0 < (ε / 2) ^ (q - 1) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) :=
      mul_pos (Real.rpow_pos_of_pos (half_pos hε) _) (volume_real_ball_pos hη_pos)
    have htail := (tendsto_setIntegral_tail_zero hL1).eventually (gt_mem_nhds hvol)
    obtain ⟨N, hN⟩ := htail.exists
    filter_upwards [mem_cocompact.mpr ⟨Metric.closedBall 0 ((N : ℝ) + η),
      isCompact_closedBall 0 _, fun _ hx ↦ hx⟩] with x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_bounds x).1]
    by_contra hge
    push Not at hge
    have hsub_ball : Metric.ball x η ⊆ {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖} := by
      intro y hy
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
      have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      simp only [mem_ofPred_eq]
      linarith
    have hlb : (ε / 2) ^ (q - 1) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) ≤
        ∫ y in Metric.ball x η, (u y) ^ (q - 1) := by
      rw [← volume_real_ball_eq x η, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hL1.integrableOn measurableSet_ball fun y hy ↦ ?_
      have hdiff : dist (u y) (u x) < ε / 2 := hη (Metric.mem_ball.mp hy)
      rw [Real.dist_eq, abs_lt] at hdiff
      exact Real.rpow_le_rpow (half_pos hε).le (by linarith) (sub_pos.mpr hq).le
    have hub : ∫ y in Metric.ball x η, (u y) ^ (q - 1) ≤
        ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖}, (u y) ^ (q - 1) :=
      setIntegral_mono_set hL1.integrableOn
        (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hu_bounds y).1 _)
        (Eventually.of_forall fun _ hy ↦ hsub_ball hy)
    linarith
  · right
    have hmeas_1q : AEStronglyMeasurable (fun x ↦ 1 - (u x) ^ q) volume :=
      (continuous_const.sub (hu_unif.continuous.rpow_const
        fun _ ↦ Or.inr (zero_lt_one.trans hq).le)).aestronglyMeasurable
    have hL1_ball : IntegrableOn (fun x ↦ 1 - (u x) ^ q)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)).mono'
        hmeas_1q.restrict ?_
      filter_upwards with x
      have hpow0 : 0 ≤ (u x) ^ q := Real.rpow_nonneg (hu_bounds x).1 _
      have hpow1 : (u x) ^ q ≤ 1 := Real.rpow_le_one (hu_bounds x).1 (hu_bounds x).2
        (zero_lt_one.trans hq).le
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    let c₂ : ℝ := (3 / 4 : ℝ) ^ (q - 1)
    have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by norm_num) _
    have hL1_compl : IntegrableOn (fun x ↦ 1 - (u x) ^ q)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀)ᶜ volume := by
      refine (hint.const_mul c₂⁻¹).integrableOn.mono' hmeas_1q.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      have hpow1 : (u x) ^ q ≤ 1 := Real.rpow_le_one (hu_bounds x).1 (hu_bounds x).2
        (zero_lt_one.trans hq).le
      rw [Real.norm_of_nonneg (by linarith)]
      have hux : 3 / 4 < u x := hhigh hx
      have hpow : c₂ ≤ (u x) ^ (q - 1) :=
        Real.rpow_le_rpow (by norm_num) hux.le (sub_pos.mpr hq).le
      calc 1 - (u x) ^ q = c₂⁻¹ * (c₂ * (1 - (u x) ^ q)) := by field_simp [hc₂_pos.ne']
        _ ≤ c₂⁻¹ * ((u x) ^ (q - 1) * (1 - (u x) ^ q)) := by gcongr
    have hL1 : Integrable (fun x ↦ 1 - (u x) ^ q) volume :=
      integrableOn_univ.mp (by
        rw [← union_compl_self (Metric.closedBall 0 R₀)]
        exact hL1_ball.union hL1_compl)
    refine ⟨hL1, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hu_unif δ hδ_pos
    have h1d : 0 < 1 - (1 - δ) ^ q := by
      linarith [Real.rpow_lt_one (by linarith [min_le_right (ε / 2) (1 / 2)] : (0 : ℝ) ≤ 1 - δ)
        (by linarith) (zero_lt_one.trans hq)]
    have hvol : 0 < (1 - (1 - δ) ^ q) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) :=
      mul_pos h1d (volume_real_ball_pos hη_pos)
    have htail := (tendsto_setIntegral_tail_zero hL1).eventually (gt_mem_nhds hvol)
    obtain ⟨N, hN⟩ := htail.exists
    filter_upwards [mem_cocompact.mpr ⟨Metric.closedBall 0 ((N : ℝ) + η),
      isCompact_closedBall 0 _, fun _ hx ↦ hx⟩] with x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [(hu_bounds x).2])]
    by_contra hge
    push Not at hge
    have hux_le : u x ≤ 1 - 2 * δ := by
      have h1 : δ ≤ ε / 2 := min_le_left _ _
      linarith
    have hsub_ball : Metric.ball x η ⊆ {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖} := by
      intro y hy
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
      have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      simp only [mem_ofPred_eq]
      linarith
    have hlb : (1 - (1 - δ) ^ q) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η) ≤
        ∫ y in Metric.ball x η, (1 - (u y) ^ q) := by
      rw [← volume_real_ball_eq x η, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hL1.integrableOn measurableSet_ball fun y hy ↦ ?_
      have hdiff : dist (u y) (u x) < δ := hη (Metric.mem_ball.mp hy)
      rw [Real.dist_eq, abs_lt] at hdiff
      have huy : u y ≤ 1 - δ := by linarith
      have hpow : (u y) ^ q ≤ (1 - δ) ^ q :=
        Real.rpow_le_rpow (hu_bounds y).1 huy (zero_lt_one.trans hq).le
      linarith
    have hub : ∫ y in Metric.ball x η, (1 - (u y) ^ q) ≤
        ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖}, (1 - (u y) ^ q) :=
      setIntegral_mono_set hL1.integrableOn
        (Eventually.of_forall fun y ↦ show (0 : ℝ) ≤ 1 - (u y) ^ q by
          linarith [Real.rpow_le_one (hu_bounds y).1 (hu_bounds y).2 (zero_lt_one.trans hq).le])
        (Eventually.of_forall fun _ hy ↦ hsub_ball hy)
    linarith

/-- Corollary of Theorem `\ref{th79}`: in regime (i), $u \in L^{q-1}(\mathbb{R}^3)$. -/
theorem th79_memLp {q : ℝ} (hq : 1 < q) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hL1 : Integrable (fun x ↦ (u x) ^ (q - 1)) volume) :
    MemLp u (ENNReal.ofReal (q - 1)) volume := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp0 : ENNReal.ofReal (q - 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hq1).ne'
  have hp_top : ENNReal.ofReal (q - 1) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff hu_meas hp0 hp_top, ENNReal.toReal_ofReal hq1.le]
  refine hL1.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (hu_nonneg x)]

private lemma not_integrable_of_tendsto_cocompact_one {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Integrable g volume)
    (hlim : Tendsto g (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1)) : False := by
  have hev : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ) ≤ g x :=
    hlim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨K, hKc, hK⟩ := mem_cocompact.mp hev
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ ⊆ Kᶜ :=
    compl_subset_compl.mpr hR
  have hle :
      ENNReal.ofReal (1 / 2) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ ≤
        ∫⁻ x, ‖g x‖ₑ := by
    calc ENNReal.ofReal (1 / 2) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ
        = ∫⁻ _x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ,
            ENNReal.ofReal (1 / 2) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, ‖g x‖ₑ := by
          refine setLIntegral_mono' measurableSet_closedBall.compl fun x hx ↦ ?_
          have hgx : 1 / 2 ≤ g x := hK (hsub hx)
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith)]
          exact ENNReal.ofReal_le_ofReal hgx
      _ ≤ ∫⁻ x, ‖g x‖ₑ := setLIntegral_le_lintegral _ _
  have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ < ∞ := by
    have hlt : ENNReal.ofReal (1 / 2) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ < ∞ :=
      hle.trans_lt hg.2
    rw [ENNReal.mul_lt_top_iff] at hlt
    rcases hlt with ⟨_, h⟩ | h0 | h0
    · exact h
    · exfalso; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h0
    · simp [h0]
  have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin 3))) < ∞ := by
    rw [← union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R),
      measure_union disjoint_compl_right measurableSet_closedBall.compl]
    exact ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, hfin⟩
  simp at huniv

private lemma not_both_integrable_th79 {q : ℝ} (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_unif : UniformContinuous u)
    (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x) ^ (q - 1) * (1 - (u x) ^ q)) volume)
    (hL1_q1 : Integrable (fun x ↦ (u x) ^ (q - 1)) volume)
    (hL1_1q : Integrable (fun x ↦ 1 - (u x) ^ q) volume) : False := by
  rcases th79 hq hu_unif hu_bounds hint with ⟨_, hlim0⟩ | ⟨_, hlim1⟩
  · have hlim : Tendsto (fun x ↦ 1 - (u x) ^ q)
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) := by
      have hp : Tendsto (fun x ↦ (u x) ^ q)
          (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 (0 ^ q)) :=
        (Real.continuousAt_rpow_const _ _ (Or.inr (zero_lt_one.trans hq).le)).tendsto.comp
          hlim0
      rw [Real.zero_rpow (zero_lt_one.trans hq).ne'] at hp
      simpa using tendsto_const_nhds.sub hp
    exact not_integrable_of_tendsto_cocompact_one hL1_1q hlim
  · have hlim : Tendsto (fun x ↦ (u x) ^ (q - 1))
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) := by
      have hp : Tendsto (fun x ↦ (u x) ^ (q - 1))
          (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 (1 ^ (q - 1))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inr (sub_pos.mpr hq).le)).tendsto.comp hlim1
      simpa using hp
    exact not_integrable_of_tendsto_cocompact_one hL1_q1 hlim

/-! ### Boundary Constant Identification (`th77`) -/

/-- Theorem `\ref{th77}` (`20236.tex:451-466, 2221-2280`): any bounded uniformly continuous solution
$u$ of `\eqref{A3}` with $u^{q-1}(1 - u^q) \in L^1(\mathbb{R}^3)$ satisfies either
$u \in L^{q-1}(\mathbb{R}^3)$ and $l = 0$, or $1 - u^q \in L^1(\mathbb{R}^3)$ and $l = 1$. -/
theorem th77 {a l cStar q : ℝ} (ha : 0 < a) (_hc : 0 < cStar) (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_unif : UniformContinuous u)
    (hsol : IsAllenCahnSol a l cStar q u) (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x) ^ (q - 1) * (1 - (u x) ^ q)) volume) :
    (Integrable (fun x ↦ (u x) ^ (q - 1)) volume ∧ l = 0) ∨
    (Integrable (fun x ↦ 1 - (u x) ^ q) volume ∧ l = 1) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (u y) ^ (q - 1) * (1 - (u y) ^ q)
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y ↦ by
    refine mul_nonneg (Real.rpow_nonneg (hu_bounds y).1 _) ?_
    linarith [Real.rpow_le_one (hu_bounds y).1 (hu_bounds y).2 (zero_lt_one.trans hq).le]
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ∫ y, coulombKernel a (x - y) * f y
  have hv_tendsto : Tendsto v (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htail : Tendsto (fun n : ℕ ↦
        a⁻¹ * ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (n : ℝ) ≤ ‖y‖}, f y) atTop (𝓝 0) := by
      simpa using (tendsto_setIntegral_tail_zero hint).const_mul a⁻¹
    obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (half_pos hε))).exists
    set R : ℝ := (N : ℝ)
    set I : ℝ := ∫ y, f y
    have hI_nonneg : 0 ≤ I := integral_nonneg hf_nonneg
    set M : ℝ := max 1 (4 * I / ε)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hMI : M⁻¹ * I < ε / 2 := by
      have hM_ge : 4 * I / ε ≤ M := le_max_right 1 _
      have h1 : I ≤ M * (ε / 4) := by
        have hmul := (div_le_iff₀ hε).mp hM_ge
        linarith
      calc M⁻¹ * I ≤ M⁻¹ * (M * (ε / 4)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
        _ = ε / 4 := by field_simp [hM_pos.ne']
        _ < ε / 2 := by linarith
    filter_upwards [mem_cocompact.mpr ⟨Metric.closedBall 0 (R + M),
      isCompact_closedBall 0 _, fun _ hx ↦ hx⟩] with x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    have hv_nonneg : 0 ≤ v x :=
      integral_nonneg fun y ↦ mul_nonneg (coulombKernel_nonneg ha.le _) (hf_nonneg y)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hv_nonneg]
    let A : Set (EuclideanSpace ℝ (Fin 3)) := {y | ‖y‖ < R}
    have hA_meas : MeasurableSet A := (isOpen_lt continuous_norm continuous_const).measurableSet
    have hsplit : v x = (∫ y in A, coulombKernel a (x - y) * f y) +
        (∫ y in Aᶜ, coulombKernel a (x - y) * f y) :=
      (integral_add_compl hA_meas (hsol.integrable x)).symm
    have hpart1 : ∫ y in A, coulombKernel a (x - y) * f y ≤ M⁻¹ * I := by
      calc ∫ y in A, coulombKernel a (x - y) * f y
          ≤ ∫ y in A, M⁻¹ * f y := by
            refine setIntegral_mono_on (hsol.integrable x).integrableOn
              (hint.const_mul M⁻¹).integrableOn hA_meas fun y hy ↦ ?_
            have hyR : ‖y‖ < R := hy
            have hxy_gt : M < ‖x - y‖ := by
              have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
              linarith
            have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (hM_pos.trans hxy_gt)
            have hK : coulombKernel a (x - y) ≤ M⁻¹ :=
              (coulombKernel_le_inv_norm ha hxy_ne).trans (inv_anti₀ hM_pos hxy_gt.le)
            exact mul_le_mul_of_nonneg_right hK (hf_nonneg y)
        _ = M⁻¹ * ∫ y in A, f y := integral_const_mul _ _
        _ ≤ M⁻¹ * I := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint (Eventually.of_forall hf_nonneg))
            (inv_nonneg.mpr hM_pos.le)
    have hpart2 : ∫ y in Aᶜ, coulombKernel a (x - y) * f y ≤
        a⁻¹ * ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖}, f y := by
      have hAc : Aᶜ = {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖} := by
        ext y
        simp [A, R]
      rw [hAc]
      calc ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖}, coulombKernel a (x - y) * f y
          ≤ ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖}, a⁻¹ * f y := by
            refine setIntegral_mono_on (hsol.integrable x).integrableOn
              (hint.const_mul a⁻¹).integrableOn
              (isClosed_le continuous_const continuous_norm).measurableSet fun y _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (coulombKernel_le_inv ha _) (hf_nonneg y)
        _ = a⁻¹ * ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (N : ℝ) ≤ ‖y‖}, f y :=
            integral_const_mul _ _
    linarith
  have hu_tendsto : Tendsto u (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 l) := by
    have heq : u = fun x ↦ l + cStar * v x := funext hsol.eq
    rw [heq]
    simpa using tendsto_const_nhds.add (hv_tendsto.const_mul cStar)
  have : NoncompactSpace (EuclideanSpace ℝ (Fin 3)) := inferInstance
  rcases th79 hq hu_unif hu_bounds hint with ⟨hL1, h0⟩ | ⟨hL1, h1⟩
  · exact Or.inl ⟨hL1, tendsto_nhds_unique hu_tendsto h0⟩
  · exact Or.inr ⟨hL1, tendsto_nhds_unique hu_tendsto h1⟩

/-! ### Constant-1 Liouville Regime (`th78`(ii)) -/

/-- Theorem `\ref{th78}`(ii) (`20236.tex:478-479, 2286-2297`): if $1 - u^q \in L^1(\mathbb{R}^3)$,
then $l = 1$ and $u \equiv 1$ on $\mathbb{R}^3$. -/
theorem th78_ii {a l cStar q : ℝ} (ha : 0 < a) (hc : 0 < cStar) (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_unif : UniformContinuous u)
    (hsol : IsAllenCahnSol a l cStar q u) (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x) ^ (q - 1) * (1 - (u x) ^ q)) volume)
    (hL1 : Integrable (fun x ↦ 1 - (u x) ^ q) volume) :
    ∀ x : EuclideanSpace ℝ (Fin 3), u x = 1 := by
  have hl : l = 1 := by
    rcases th77 ha hc hq hu_unif hsol hu_bounds hint with ⟨hL1_q1, _⟩ | ⟨_, hl1⟩
    · exfalso
      exact not_both_integrable_th79 hq hu_unif hu_bounds hint hL1_q1 hL1
    · exact hl1
  intro x
  have hge : 1 ≤ u x := by
    rw [hsol.eq x, hl]
    have hint_nn : 0 ≤ ∫ y, coulombKernel a (x - y) * ((u y) ^ (q - 1) * (1 - (u y) ^ q)) := by
      refine integral_nonneg fun y ↦ mul_nonneg (coulombKernel_nonneg ha.le _) ?_
      refine mul_nonneg (Real.rpow_nonneg (hu_bounds y).1 _) ?_
      linarith [Real.rpow_le_one (hu_bounds y).1 (hu_bounds y).2 (zero_lt_one.trans hq).le]
    linarith [mul_nonneg hc.le hint_nn]
  exact le_antisymm (hu_bounds x).2 hge

end Papers.arxiv_2607_05919

end
