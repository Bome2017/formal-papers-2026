module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004 (v2),
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22004.MainDeterminant
public import Papers.arxiv_2606_22004.HomogeneousEvaluation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Asymmetric Five-Vertex Model: Homogeneous Limit (Corollary 1.2)

Formalizes the homogeneous limit (`u_i, v_j, α → 1`, `arXiv:2606.22004v2`) of the determinantal
formula for the rectangular five-vertex partition function `partitionGHom`: the entrywise Möbius
change of variable `w = (r^2 - 1) / (r^2 z - 1)` relating `entryQ` to `homB` up to a diagonal
gauge factor `r^{2(j - i)}` (`entryQ_hom_eq_gauge_mul_homB`), the determinantal identity
`partitionGHom_eq_det_homBMatrix` for all complex weights `r : ℂ` (including `r = 0, ±1` by
continuity), the `r = 1` Lindström-Gessel-Viennot binomial determinant specialization
(`partitionGHom_one_eq_det_choose`), invalid-boundary vanishing
(`partitionGHom_eq_zero_of_exists_lt`), and single-path `k = 1` evaluations
(`partitionGHom_singleton_eq_one_of_eq`, `partitionGHom_singleton_eq_sum_choose`).

## Main declarations

* `Papers.arxiv_2606_22004.entryQ_hom_eq_gauge_mul_homB`: entrywise Möbius transformation
  relating homogeneous `entryQ` on a small circle around `1 / r^2` to `homB`.
* `Papers.arxiv_2606_22004.partitionGHom_eq_det_homBMatrix`: homogeneous determinantal
  formula `G_{x/y}^{hom} = det (B_{i,j})` for all `r : ℂ`.
* `Papers.arxiv_2606_22004.partitionGHom_one_eq_det_choose`: `r = 1` non-intersecting lattice
  path binomial determinant.
* `Papers.arxiv_2606_22004.partitionGHom_singleton_eq_one_of_eq`,
  `Papers.arxiv_2606_22004.partitionGHom_singleton_eq_sum_choose`: single-path (`k = 1`)
  corner-weighted path counts.
* `Papers.arxiv_2606_22004.partitionGHom_eq_zero_of_exists_lt`: vanishing of `partitionGHom`
  when `x_p < y_p` for some `p`.

## Source correspondence

* `main.tex` (lines 305-320): Corollary 1.2 (`cor:homo`),
  diagonal gauge cancellation, and integration-direction sign change.
* `main.tex` (lines 712-736): Section 3 (`se:homlim`) Möbius
  change of variable, gauge cancellation, and homogeneous determinantal formula.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators Topology
open Complex Filter Metric TauCeti.Contour

section AffineResidue

private lemma iteratedDeriv_comp_affine {a z₀ : ℂ} (n : ℕ) :
    ∀ {g : ℂ → ℂ} {w : ℂ}, AnalyticAt ℂ g (a * (w - z₀)) →
      iteratedDeriv n (fun z ↦ g (a * (z - z₀))) w =
        a ^ n * iteratedDeriv n g (a * (w - z₀)) := by
  induction n with
  | zero =>
      intro g w _
      simp
  | succ n ih =>
      intro g w hg
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hcont : ContinuousAt (fun z : ℂ ↦ a * (z - z₀)) w :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
      have hdiff_ev : ∀ᶠ u in 𝓝 (a * (w - z₀)), DifferentiableAt ℂ g u :=
        hg.eventually_analyticAt.mono fun _ hu ↦ hu.differentiableAt
      have hderiv_ev :
          deriv (fun z ↦ g (a * (z - z₀))) =ᶠ[𝓝 w] fun z ↦ a * deriv g (a * (z - z₀)) := by
        refine (hcont.eventually hdiff_ev).mono fun z hz ↦ ?_
        have hlin : HasDerivAt (fun t : ℂ ↦ a * (t - z₀)) a z := by
          simpa using ((hasDerivAt_id z).sub_const z₀).const_mul a
        have hcomp : HasDerivAt (fun t : ℂ ↦ g (a * (t - z₀)))
            (deriv g (a * (z - z₀)) * a) z := by
          simpa [Function.comp_def] using hz.hasDerivAt.comp z hlin
        rw [hcomp.deriv, mul_comm]
      rw [hderiv_ev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ih hg.deriv]
      rw [pow_succ', mul_assoc]

private lemma residue_mul_comp_affine {a z₀ : ℂ} (ha : a ≠ 0) {h : ℂ → ℂ}
    (hh : MeromorphicAt h 0) :
    residue (fun z ↦ a * h (a * (z - z₀))) z₀ = residue h 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : WithTop ℤ) ≤ meromorphicOrderAt h 0 := by
    cases ho : meromorphicOrderAt h 0 with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨m, le_rfl⟩
  obtain ⟨g, hg, hheq⟩ := exists_analyticAt_eventuallyEq_zpow_smul hh hm
  have htend : Tendsto (fun z : ℂ ↦ a * (z - z₀)) (𝓝[≠] z₀) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun z : ℂ ↦ a * (z - z₀)) z₀ :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
      have h0 : a * (z₀ - z₀) = 0 := by ring
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ z₀)
      exact mul_ne_zero ha (sub_ne_zero.mpr hz)
  have hcomp_eq : (fun z ↦ a * h (a * (z - z₀))) =ᶠ[𝓝[≠] z₀]
      fun z ↦ a * ((a * (z - z₀) - 0) ^ m • g (a * (z - z₀))) :=
    (htend.eventually hheq).mono fun z hz ↦ by dsimp only; rw [hz]
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ a * (z - z₀)) z₀ :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hg_comp : AnalyticAt ℂ (fun z : ℂ ↦ g (a * (z - z₀))) z₀ := by
    have h0 : a * (z₀ - z₀) = 0 := by ring
    exact hg.comp_of_eq hlin_an h0
  by_cases hm0 : 0 ≤ m
  · lift m to ℕ using hm0
    have h1 : h =ᶠ[𝓝[≠] 0] fun u ↦ u ^ m * g u :=
      hheq.mono fun u hu ↦ by simpa [sub_zero, zpow_natCast, smul_eq_mul] using hu
    have h2 : (fun z ↦ a * h (a * (z - z₀))) =ᶠ[𝓝[≠] z₀]
        fun z ↦ a * ((a * (z - z₀)) ^ m * g (a * (z - z₀))) :=
      hcomp_eq.mono fun z hz ↦ by simpa [sub_zero, zpow_natCast, smul_eq_mul] using hz
    have han1 : AnalyticAt ℂ (fun u ↦ u ^ m * g u) 0 := (analyticAt_id.pow m).mul hg
    have han2 : AnalyticAt ℂ (fun z ↦ a * ((a * (z - z₀)) ^ m * g (a * (z - z₀)))) z₀ :=
      analyticAt_const.mul ((hlin_an.pow m).mul hg_comp)
    rw [residue_congr_nhdsNE h1, residue_eq_zero_of_analyticAt han1,
      residue_congr_nhdsNE h2, residue_eq_zero_of_analyticAt han2]
  · set n : ℕ := (-m - 1).toNat
    have hm_eq : m = -((n + 1 : ℕ) : ℤ) := by omega
    have h1 : h =ᶠ[𝓝[≠] 0] fun u ↦ g u / (u - 0) ^ (n + 1) := by
      filter_upwards [hheq] with u hu
      rw [hu, hm_eq, zpow_neg, zpow_natCast, smul_eq_mul, inv_mul_eq_div]
    have h2 : (fun z ↦ a * h (a * (z - z₀))) =ᶠ[𝓝[≠] z₀]
        fun z ↦ (a⁻¹ ^ n * g (a * (z - z₀))) / (z - z₀) ^ (n + 1) := by
      filter_upwards [hcomp_eq, self_mem_nhdsWithin] with z hz (hz0 : z ≠ z₀)
      have hzsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz0
      rw [hz, hm_eq, sub_zero, zpow_neg, zpow_natCast, smul_eq_mul, mul_pow, pow_succ', inv_pow]
      field_simp [ha, hzsub]
    have han2 : AnalyticAt ℂ (fun z ↦ a⁻¹ ^ n * g (a * (z - z₀))) z₀ :=
      analyticAt_const.mul hg_comp
    rw [residue_congr_nhdsNE h1, residue_div_sub_pow_of_analyticAt hg n,
      residue_congr_nhdsNE h2, residue_div_sub_pow_of_analyticAt han2 n,
      iteratedDeriv_const_mul_field]
    have h0 : a * (z₀ - z₀) = 0 := by ring
    have hder := iteratedDeriv_comp_affine (a := a) (z₀ := z₀) n (w := z₀) (h0.symm ▸ hg)
    rw [h0] at hder
    rw [hder, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end AffineResidue

section EntrywiseMobius

private lemma entryQIntegrand_hom_eq {M N k : ℕ} {r : ℂ} (x y : Fin k → ℕ) (i j : Fin k)
    (z : ℂ) :
    entryQIntegrand r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y i j z =
      z ^ ((i.1 : ℤ) - (j.1 : ℤ)) * (r ^ 2 / (r ^ 2 * z - 1)) *
        ((r ^ 2 - 1) / (r ^ 2 * z - 1)) ^ (x i) *
        ((r ^ 2 * z - 1) / (r ^ 2 - 1)) ^ (y j) *
        ((1 - r ^ 2) / (1 - 1 / z)) ^ M := by
  have hpad : ∀ n : ℕ, padFin (fun _ : Fin N ↦ (1 : ℂ)) n = 1 := fun n ↦ by
    rw [padFin_apply]; split_ifs <;> rfl
  simp only [entryQIntegrand_apply, hpad, branchingEigenvalue1D_apply, div_one, mul_one, one_pow,
    one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
  simp only [Nat.add_sub_cancel]

private lemma entryQIntegrand_hom_differentiableOn {M N k : ℕ} {r : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (x y : Fin k → ℕ) (i j : Fin k) :
    DifferentiableOn ℂ
      (entryQIntegrand r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y i j)
      (Set.univ \ (↑({(0 : ℂ), 1, 1 / r ^ 2} : Finset ℂ) : Set ℂ)) := by
  have hr1' : r ^ 2 - 1 ≠ 0 := fun h ↦ hr1 (by linear_combination -h)
  intro z hz
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hz
  obtain ⟨hz0, hz1, hzpole⟩ := hz
  have hden : r ^ 2 * z - 1 ≠ 0 := by
    intro h
    have hr2 : r ^ 2 ≠ 0 := fun hr0 ↦ by simp [hr0] at h
    exact hzpole (by rw [eq_div_iff hr2]; linear_combination h)
  have h1z : 1 - 1 / z ≠ 0 := by
    intro h
    have : z = 1 := by
      have := congr_arg (· * z) h
      field_simp [hz0] at this
      linear_combination this
    exact hz1 this
  have heq : entryQIntegrand r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y i j =
      fun w ↦ w ^ ((i.1 : ℤ) - (j.1 : ℤ)) * (r ^ 2 / (r ^ 2 * w - 1)) *
        ((r ^ 2 - 1) / (r ^ 2 * w - 1)) ^ (x i) *
        ((r ^ 2 * w - 1) / (r ^ 2 - 1)) ^ (y j) *
        ((1 - r ^ 2) / (1 - 1 / w)) ^ M := funext (entryQIntegrand_hom_eq x y i j)
  rw [heq]
  have hd_lin : DifferentiableAt ℂ (fun w : ℂ ↦ r ^ 2 * w - 1) z :=
    (differentiableAt_const _ |>.mul differentiableAt_id).sub (differentiableAt_const _)
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ ((i.1 : ℤ) - (j.1 : ℤ))) z :=
    differentiableAt_id.zpow (Or.inl hz0)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ r ^ 2 / (r ^ 2 * w - 1)) z :=
    (differentiableAt_const _).div hd_lin hden
  have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ ((r ^ 2 - 1) / (r ^ 2 * w - 1)) ^ (x i)) z :=
    ((differentiableAt_const _).div hd_lin hden).pow _
  have hd4 : DifferentiableAt ℂ (fun w : ℂ ↦ ((r ^ 2 * w - 1) / (r ^ 2 - 1)) ^ (y j)) z :=
    (hd_lin.div (differentiableAt_const _) hr1').pow _
  have hd5 : DifferentiableAt ℂ (fun w : ℂ ↦ ((1 - r ^ 2) / (1 - 1 / w)) ^ M) z := by
    have hd_sub : DifferentiableAt ℂ (fun w : ℂ ↦ (1 : ℂ) - 1 / w) z :=
      (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (1 : ℂ)).div
        differentiableAt_id hz0)
    exact ((differentiableAt_const (1 - r ^ 2)).div hd_sub h1z).pow M
  exact ((((hd1.mul hd2).mul hd3).mul hd4).mul hd5).differentiableWithinAt

private lemma entryQIntegrand_hom_meromorphicAt {M N k : ℕ} {r : ℂ}
    (x y : Fin k → ℕ) (i j : Fin k) (z : ℂ) :
    MeromorphicAt
      (entryQIntegrand r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y i j) z := by
  have heq : entryQIntegrand r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y i j =
      fun w ↦ w ^ ((i.1 : ℤ) - (j.1 : ℤ)) * (r ^ 2 / (r ^ 2 * w - 1)) *
        ((r ^ 2 - 1) / (r ^ 2 * w - 1)) ^ (x i) *
        ((r ^ 2 * w - 1) / (r ^ 2 - 1)) ^ (y j) *
        ((1 - r ^ 2) / (1 - 1 / w)) ^ M := funext (entryQIntegrand_hom_eq x y i j)
  rw [heq]
  have hm_id : MeromorphicAt (fun w : ℂ ↦ w) z := MeromorphicAt.id z
  have hm_lin : MeromorphicAt (fun w : ℂ ↦ r ^ 2 * w - 1) z :=
    ((MeromorphicAt.const _ z).fun_mul hm_id).fun_sub (MeromorphicAt.const _ z)
  have hm1 : MeromorphicAt (fun w : ℂ ↦ w ^ ((i.1 : ℤ) - (j.1 : ℤ))) z := hm_id.fun_zpow _
  have hm2 : MeromorphicAt (fun w : ℂ ↦ r ^ 2 / (r ^ 2 * w - 1)) z :=
    (MeromorphicAt.const _ z).fun_div hm_lin
  have hm3 : MeromorphicAt (fun w : ℂ ↦ ((r ^ 2 - 1) / (r ^ 2 * w - 1)) ^ (x i)) z :=
    ((MeromorphicAt.const _ z).fun_div hm_lin).fun_pow _
  have hm4 : MeromorphicAt (fun w : ℂ ↦ ((r ^ 2 * w - 1) / (r ^ 2 - 1)) ^ (y j)) z :=
    (hm_lin.fun_div (MeromorphicAt.const _ z)).fun_pow _
  have hm5 : MeromorphicAt (fun w : ℂ ↦ ((1 - r ^ 2) / (1 - 1 / w)) ^ M) z :=
    ((MeromorphicAt.const _ z).fun_div
      ((MeromorphicAt.const _ z).fun_sub ((MeromorphicAt.const _ z).fun_div hm_id))).fun_pow M
  exact (((hm1.fun_mul hm2).fun_mul hm3).fun_mul hm4).fun_mul hm5

/-- Entrywise Möbius change of variable `w = (r^2 - 1) / (r^2 z - 1)` (`main.tex:319, 715-736`)
relating the homogeneous specialization of `entryQ` on a small circle around `1 / r^2` to
`homB` up to the diagonal gauge factor `r^{2(j - i)}`. -/
theorem entryQ_hom_eq_gauge_mul_homB {M N k : ℕ} {r : ℂ} (hr0 : r ≠ 0) (hr1 : 1 - r ^ 2 ≠ 0)
    {c ρ : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (hρ0 : 0 < ρ) (hρ_zero : ρ < ‖(1 : ℂ) / r ^ 2‖) (hρ_one : ρ < ‖(1 : ℂ) - 1 / r ^ 2‖)
    {x y : Fin k → ℕ} (i j : Fin k) :
    entryQ r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) (circleCycle (1 / r ^ 2) ρ) x y i j =
      r ^ (2 * ((j.1 : ℤ) - (i.1 : ℤ))) * homB r c M (x i) (y j) i.1 j.1 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hr1' : r ^ 2 - 1 ≠ 0 := fun h ↦ hr1 (by linear_combination -h)
  let z₀ : ℂ := 1 / r ^ 2
  let C : Cycle := circleCycle z₀ ρ
  let S : Finset ℂ := {0, 1, z₀}
  let f : ℂ → ℂ := entryQIntegrand r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y i j
  have hd0 : ρ < dist (0 : ℂ) z₀ := by
    simpa [z₀, dist_zero_left] using hρ_zero
  have hd1 : ρ < dist (1 : ℂ) z₀ := by
    simpa [z₀, dist_eq_norm] using hρ_one
  have hdz0 : dist z₀ z₀ < ρ := by simpa using hρ0
  have hoff : ∀ s ∈ S, s ∉ Cycle.trace C := by
    intro s hs hmem
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, ← dist_eq_norm, abs_of_pos hρ0] at hmem
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> linarith
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hQ_res : entryQ r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) C x y i j = residue f z₀ := by
    rw [entryQ_apply, normIntegral_apply,
      Cycle.classicalResidueTheorem_nullHomologous isOpen_univ
        (entryQIntegrand_hom_differentiableOn hr1 x y i j)
        (fun s _ _ ↦ entryQIntegrand_hom_meromorphicAt x y i j s)
        (Cycle.isIn_iff.mpr (Set.subset_univ _)) hoff (Cycle.isNullHomologous_univ _)]
    have hsum : (∑ s ∈ S, Cycle.windingNumber s C * residue f s) = residue f z₀ := by
      rw [Finset.sum_eq_single z₀]
      · rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hdz0, one_mul]
      · intro s hs hne
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le hd0, zero_mul]
        · rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le hd1, zero_mul]
        · exact absurd rfl hne
      · intro hm; exact absurd (by simp [S]) hm
    rw [hsum]
    field_simp [h2pi]
  let a : ℂ := r ^ 2 / (r ^ 2 - 1)
  have ha : a ≠ 0 := div_ne_zero hr2 hr1'
  let h : ℂ → ℂ := fun u ↦ homBIntegrand r M (x i) (y j) i.1 j.1 u⁻¹ / u ^ 2
  have hh_mero : MeromorphicAt h 0 :=
    homBIntegrand_inv_sq_meromorphicAt r M (x i) (y j) i.1 j.1
  have hgerm : f =ᶠ[𝓝[≠] z₀]
      fun z ↦ r ^ (2 * ((j.1 : ℤ) - (i.1 : ℤ))) * (a * h (a * (z - z₀))) := by
    have hne0 : ∀ᶠ z : ℂ in 𝓝[≠] z₀, z ≠ 0 :=
      (continuousAt_id.eventually_ne (div_ne_zero one_ne_zero hr2)).filter_mono nhdsWithin_le_nhds
    have hne1 : ∀ᶠ z : ℂ in 𝓝[≠] z₀, z ≠ 1 := by
      have hz0_ne1 : z₀ ≠ 1 := fun h1 ↦ by
        dsimp [z₀] at h1
        rw [div_eq_one_iff_eq hr2] at h1
        exact hr1 (by linear_combination h1)
      exact (continuousAt_id.eventually_ne hz0_ne1).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hne0, hne1] with z (hzz0 : z ≠ z₀) hz0 hz1
    have hden : r ^ 2 * z - 1 ≠ 0 := fun h0 ↦ hzz0 (by
      dsimp [z₀]; rw [eq_div_iff hr2]; linear_combination h0)
    have h1z : 1 - 1 / z ≠ 0 := fun h0 ↦ hz1 (by
      have := congr_arg (· * z) h0; field_simp [hz0] at this; linear_combination this)
    set u : ℂ := a * (z - z₀)
    have hu_eq : u = (r ^ 2 * z - 1) / (r ^ 2 - 1) := by
      dsimp [u, a, z₀]; field_simp [hr2, hr1']
    have hu_ne : u ≠ 0 := by rw [hu_eq]; exact div_ne_zero hden hr1'
    have hw_eq : u⁻¹ = (r ^ 2 - 1) / (r ^ 2 * z - 1) := by
      rw [hu_eq, inv_div]
    have hw_ne : u⁻¹ ≠ 0 := inv_ne_zero hu_ne
    have hA_eq : homA r u⁻¹ = r ^ 2 * z := by
      rw [homA_apply, hw_eq]
      field_simp [hr1', hden]
      ring
    have hlam_eq : homLambda r u⁻¹ = (1 - r ^ 2) / (1 - 1 / z) := by
      rw [homLambda_apply, hw_eq]
      have hnum : (r ^ 2 - 1) / (r ^ 2 * z - 1) + (r ^ 2 - 1) =
          (r ^ 2 - 1) * r ^ 2 * z / (r ^ 2 * z - 1) := by field_simp [hden]; ring
      have hsub : (r ^ 2 - 1) / (r ^ 2 * z - 1) - 1 = r ^ 2 * (1 - z) / (r ^ 2 * z - 1) := by
        field_simp [hden]; ring
      have h1z' : 1 - 1 / z = (z - 1) / z := by field_simp [hz0]
      have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
      have hz1'' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      rw [hnum, hsub, h1z']
      field_simp [hden, hr2, hz1', hz1'', hz0]
      ring
    have hpow_A : r ^ (2 * ((j.1 : ℤ) - (i.1 : ℤ))) * homA r u⁻¹ ^ ((i.1 : ℤ) - (j.1 : ℤ)) =
        z ^ ((i.1 : ℤ) - (j.1 : ℤ)) := by
      rw [hA_eq, mul_zpow, ← zpow_natCast r 2, ← zpow_mul, ← mul_assoc, ← zpow_add₀ hr0]
      have hexp : 2 * ((j.1 : ℤ) - (i.1 : ℤ)) + ((2 : ℕ) : ℤ) * ((i.1 : ℤ) - (j.1 : ℤ)) = 0 := by
        push_cast; ring
      rw [hexp, zpow_zero, one_mul]
    have hpow_w : (u⁻¹) ^ ((x i : ℤ) - (y j : ℤ)) =
        ((r ^ 2 - 1) / (r ^ 2 * z - 1)) ^ (x i) * ((r ^ 2 * z - 1) / (r ^ 2 - 1)) ^ (y j) := by
      rw [zpow_sub₀ hw_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv, hw_eq, ← inv_pow, inv_div]
    have hjac : a * (u⁻¹)⁻¹ / u ^ 2 = r ^ 2 / (r ^ 2 * z - 1) := by
      rw [inv_inv, hu_eq]; dsimp [a]; field_simp [hr1', hden]
    change entryQIntegrand r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) x y i j z =
      r ^ (2 * ((j.1 : ℤ) - (i.1 : ℤ))) *
        (a * (homBIntegrand r M (x i) (y j) i.1 j.1 u⁻¹ / u ^ 2))
    rw [entryQIntegrand_hom_eq, homBIntegrand_apply, hlam_eq, hpow_w]
    calc
      z ^ ((i.1 : ℤ) - (j.1 : ℤ)) * (r ^ 2 / (r ^ 2 * z - 1)) *
          ((r ^ 2 - 1) / (r ^ 2 * z - 1)) ^ (x i) *
          ((r ^ 2 * z - 1) / (r ^ 2 - 1)) ^ (y j) *
          ((1 - r ^ 2) / (1 - 1 / z)) ^ M
        = (r ^ (2 * ((j.1 : ℤ) - (i.1 : ℤ))) * homA r u⁻¹ ^ ((i.1 : ℤ) - (j.1 : ℤ))) *
            (a * (u⁻¹)⁻¹ / u ^ 2) *
            (((r ^ 2 - 1) / (r ^ 2 * z - 1)) ^ (x i) *
              ((r ^ 2 * z - 1) / (r ^ 2 - 1)) ^ (y j)) *
            ((1 - r ^ 2) / (1 - 1 / z)) ^ M := by
          rw [hpow_A, hjac]; ring
      _ = r ^ (2 * ((j.1 : ℤ) - (i.1 : ℤ))) *
            (a * ((u⁻¹)⁻¹ * ((1 - r ^ 2) / (1 - 1 / z)) ^ M *
              (((r ^ 2 - 1) / (r ^ 2 * z - 1)) ^ (x i) *
                ((r ^ 2 * z - 1) / (r ^ 2 - 1)) ^ (y j)) *
              homA r u⁻¹ ^ ((i.1 : ℤ) - (j.1 : ℤ)) / u ^ 2)) := by
          ring
  rw [hQ_res, residue_congr_nhdsNE hgerm, residue_const_mul, residue_mul_comp_affine ha hh_mero,
    homB_eq_residue_div_sq hc]

end EntrywiseMobius

section CorollaryOnePointTwo

private lemma partitionGHom_eq_det_homBMatrix_of_ne {M N k : ℕ} {r : ℂ} (hr0 : r ≠ 0)
    (hr1 : 1 - r ^ 2 ≠ 0) {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c) {x y : Fin k → ℕ}
    (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    partitionGHom r (M := M) (N := N) x y = (homBMatrix r c M x y).det := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hz0_ne : (1 : ℂ) / r ^ 2 ≠ 0 := div_ne_zero one_ne_zero hr2
  have h1z0_ne : (1 : ℂ) - 1 / r ^ 2 ≠ 0 := by
    have hrew : (1 : ℂ) - 1 / r ^ 2 = -(1 - r ^ 2) / r ^ 2 := by field_simp [hr2]; ring
    rw [hrew]
    exact div_ne_zero (neg_ne_zero.mpr hr1) hr2
  let ρ : ℝ := min ‖(1 : ℂ) / r ^ 2‖ ‖(1 : ℂ) - 1 / r ^ 2‖ / 2
  have hmin_pos : 0 < min ‖(1 : ℂ) / r ^ 2‖ ‖(1 : ℂ) - 1 / r ^ 2‖ :=
    lt_min (norm_pos_iff.mpr hz0_ne) (norm_pos_iff.mpr h1z0_ne)
  have hρ0 : 0 < ρ := half_pos hmin_pos
  have hρ_zero : ρ < ‖(1 : ℂ) / r ^ 2‖ :=
    lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
  have hρ_one : ρ < ‖(1 : ℂ) - 1 / r ^ 2‖ :=
    lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_right _ _)
  let C : Cycle := circleCycle (1 / r ^ 2) ρ
  have hd0 : ρ < dist (0 : ℂ) (1 / r ^ 2) := by simpa [dist_zero_left] using hρ_zero
  have hd1 : ρ < dist (1 : ℂ) (1 / r ^ 2) := by simpa [dist_eq_norm] using hρ_one
  have hdz : dist ((1 : ℂ) / r ^ 2) (1 / r ^ 2) < ρ := by simpa using hρ0
  have hC0 : (0 : ℂ) ∉ Cycle.trace C := fun hm ↦ by
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, ← dist_eq_norm, abs_of_pos hρ0] at hm
    linarith
  have hC1 : (1 : ℂ) ∉ Cycle.trace C := fun hm ↦ by
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, ← dist_eq_norm, abs_of_pos hρ0] at hm
    linarith
  have hCz : (1 : ℂ) / r ^ 2 ∉ Cycle.trace C := fun hm ↦ by
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, ← dist_eq_norm, abs_of_pos hρ0] at hm
    linarith
  have hw0 : Cycle.windingNumber 0 C = 0 :=
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le hd0
  have hw1 : Cycle.windingNumber 1 C = 0 :=
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le hd1
  have hwz : Cycle.windingNumber (1 / r ^ 2) C = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hdz
  rw [← partitionG_one_one hr1 x y,
    partitionG_eq_det_Q hr1 hr0 one_ne_zero (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
      (fun _ _ ↦ by simpa using hr1) hC0 hw0
      (fun _ ↦ by simpa using hCz) (fun _ ↦ by simpa using hwz)
      (fun _ ↦ by simpa using hC1) (fun _ ↦ by simpa using hw1) hx hy]
  have hmat :
      (Matrix.of fun i j ↦ entryQ r 1 (fun _ : Fin N ↦ 1) (fun _ : Fin M ↦ 1) C x y i j) =
      Matrix.of fun i j ↦ r ^ (-2 * (i.1 : ℤ)) *
        ((Matrix.of fun a b ↦ r ^ (2 * (b.1 : ℤ)) * homBMatrix r c M x y a b) i j) := by
    ext i j
    simp only [Matrix.of_apply, homBMatrix_apply]
    dsimp only [C]
    rw [entryQ_hom_eq_gauge_mul_homB hr0 hr1 hc hρ0 hρ_zero hρ_one i j, ← mul_assoc,
      ← zpow_add₀ hr0]
    congr 2; ring
  rw [hmat, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin k, r ^ (-2 * (i.1 : ℤ)) * r ^ (2 * (i.1 : ℤ))) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← zpow_add₀ hr0, show (-2 * (i.1 : ℤ) + 2 * (i.1 : ℤ)) = 0 by ring, zpow_zero]
  rw [hprod, one_mul]

private lemma continuousAt_finsetSum' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finsetProd' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun t ↦ ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_lMatrixHom_entry (o i : Bool × Bool) :
    Continuous (fun r : ℂ ↦ lMatrixHom r o i) := by
  simp_rw [lMatrixHom_def, sixVertexMatrix_apply]
  rcases o with ⟨o1, o2⟩; rcases i with ⟨i1, i2⟩
  cases o1 <;> cases o2 <;> cases i1 <;> cases i2 <;> dsimp only
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private lemma continuous_partitionGHom (M N : ℕ) {k : ℕ} (x y : Fin k → ℕ) :
    Continuous (fun r : ℂ ↦ partitionGHom r (M := M) (N := N) x y) := by
  have hrect : ∀ (m : ℕ) (lBC rBC : Fin m → Bool) (bot top : Fin N → Bool),
      Continuous (fun r : ℂ ↦ rectPartition m N (fun _ _ ↦ lMatrixHom r) lBC rBC bot top) := by
    intro m
    induction m with
    | zero =>
        intro lBC rBC bot top
        simp_rw [rectPartition_zero]
        exact continuous_const
    | succ m ih =>
        intro lBC rBC bot top
        simp_rw [rectPartition_succ]
        refine continuous_finsetSum _ fun mid _ ↦ ?_
        have hrow : Continuous
            (fun r : ℂ ↦ rowTransfer N (fun _ ↦ lMatrixHom r) (lBC 0) (rBC 0) mid top) := by
          simp_rw [rowTransfer_def, vertexEntry_apply]
          refine continuous_finsetSum _ fun h _ ↦ ?_
          split_ifs
          · exact continuous_finsetProd _ fun j _ ↦ continuous_lMatrixHom_entry _ _
          · exact continuous_const
        exact hrow.mul (ih (fun i ↦ lBC i.succ) (fun i ↦ rBC i.succ) bot mid)
  simp_rw [partitionGHom_def]
  exact hrect M _ _ _ _

private lemma continuousAt_homB {r : ℂ} {c : ℝ} (hc : max 1 ‖r ^ 2 - 1‖ < c)
    (M xi yj i j : ℕ) :
    ContinuousAt (fun r' : ℂ ↦ homB r' c M xi yj i j) r := by
  have hrad : Continuous (fun r' : ℂ ↦ max (1 : ℝ) ‖r' ^ 2 - 1‖) :=
    continuous_const.max ((continuous_pow 2).sub continuous_const).norm
  have hnear : ∀ᶠ r' : ℂ in 𝓝 r, max 1 ‖r' ^ 2 - 1‖ < c :=
    hrad.continuousAt.eventually (Iio_mem_nhds hc)
  by_cases hle : yj ≤ xi
  · let P (r' : ℂ) : ℂ :=
      ∑ l ∈ Finset.range (xi - yj + 1),
        genBinom ((M : ℤ) + ((i : ℤ) - (j : ℤ))) l *
          genBinom (((xi - yj : ℕ) : ℤ) - 1 - ((i : ℤ) - (j : ℤ))) (xi - yj - l) * (r' ^ 2) ^ l
    have hP : Continuous P :=
      continuous_finsetSum _ fun l _ ↦ continuous_const.mul ((continuous_pow 2).pow l)
    exact hP.continuousAt.congr
      (hnear.mono fun r' hr' ↦ (homB_eq_sum_genBinom hr' M xi yj i j hle).symm)
  · exact continuousAt_const.congr
      (hnear.mono fun r' hr' ↦ (homB_eq_zero_of_lt hr' M xi yj i j (Nat.lt_of_not_ge hle)).symm)

private lemma eventually_ne_nhdsNE (r c₀ : ℂ) : ∀ᶠ r' : ℂ in 𝓝[≠] r, r' ≠ c₀ := by
  by_cases h : r = c₀
  · subst h; exact self_mem_nhdsWithin
  · exact (continuousAt_id.eventually_ne h).filter_mono nhdsWithin_le_nhds

/-- **Corollary 1.2** (homogeneous determinantal formula, `main.tex:305-320, 718-736`): for
every complex weight `r : ℂ` and contour radius `c > max 1 ‖r^2 - 1‖`, the homogeneous rectangular
five-vertex partition function equals the determinant of `homBMatrix`. -/
theorem partitionGHom_eq_det_homBMatrix {M N k : ℕ} (r : ℂ) {c : ℝ}
    (hc : max 1 ‖r ^ 2 - 1‖ < c) {x y : Fin k → ℕ}
    (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    partitionGHom r (M := M) (N := N) x y = (homBMatrix r c M x y).det := by
  have hrad : Continuous (fun r' : ℂ ↦ max (1 : ℝ) ‖r' ^ 2 - 1‖) :=
    continuous_const.max ((continuous_pow 2).sub continuous_const).norm
  have hnear : ∀ᶠ r' : ℂ in 𝓝[≠] r, max 1 ‖r' ^ 2 - 1‖ < c :=
    (hrad.continuousAt.eventually (Iio_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  have hev_eq :
      (fun r' : ℂ ↦ partitionGHom r' (M := M) (N := N) x y) =ᶠ[𝓝[≠] r]
      fun r' : ℂ ↦ (homBMatrix r' c M x y).det := by
    filter_upwards [hnear, eventually_ne_nhdsNE r 0, eventually_ne_nhdsNE r 1,
      eventually_ne_nhdsNE r (-1)] with r' hr' h0 h1 hm1
    have hr1' : 1 - r' ^ 2 ≠ 0 := by
      intro h
      have hfac : (1 - r') * (1 + r') = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact h1 (by linear_combination -h')
      · exact hm1 (by linear_combination h')
    exact partitionGHom_eq_det_homBMatrix_of_ne h0 hr1' hr' hx hy
  have hcont_L : ContinuousAt (fun r' : ℂ ↦ partitionGHom r' (M := M) (N := N) x y) r :=
    (continuous_partitionGHom M N x y).continuousAt
  have hcont_R : ContinuousAt (fun r' : ℂ ↦ (homBMatrix r' c M x y).det) r := by
    simp_rw [Matrix.det_apply', homBMatrix_apply]
    refine continuousAt_finsetSum' _ fun σ _ ↦ continuousAt_const.mul
      (continuousAt_finsetProd' _ fun j _ ↦ continuousAt_homB hc M (x (σ j)) (y j) (σ j).1 j.1)
  exact tendsto_nhds_unique_of_eventuallyEq
    (hcont_L.tendsto.mono_left nhdsWithin_le_nhds)
    (hcont_R.tendsto.mono_left nhdsWithin_le_nhds) hev_eq

end CorollaryOnePointTwo

section Specializations

/-- Lindström-Gessel-Viennot binomial determinant specialization at `r = 1`. -/
theorem partitionGHom_one_eq_det_choose {M N k : ℕ} {x y : Fin k → ℕ}
    (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) :
    partitionGHom (1 : ℂ) (M := M) (N := N) x y =
      (Matrix.of fun i j : Fin k ↦
        if y j ≤ x i then
          if M = 0 then (if x i = y j then (1 : ℂ) else 0)
          else ((M + (x i - y j) - 1).choose (x i - y j) : ℂ)
        else 0).det := by
  have hc : max 1 ‖(1 : ℂ) ^ 2 - 1‖ < (2 : ℝ) := by norm_num
  rw [partitionGHom_eq_det_homBMatrix (1 : ℂ) hc hx hy]
  congr 1
  ext i j
  simp only [homBMatrix_apply, Matrix.of_apply]
  exact homB_one_eq (by norm_num : (1 : ℝ) < 2) M (x i) (y j) i.1 j.1

/-- Single-path (`k = 1`) homogeneous partition function with zero displacement equals `1`. -/
theorem partitionGHom_singleton_eq_one_of_eq {M N : ℕ} (r : ℂ) {x y : Fin 1 → ℕ}
    (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) (hxy : y 0 = x 0) :
    partitionGHom r (M := M) (N := N) x y = 1 := by
  let c : ℝ := max 1 ‖r ^ 2 - 1‖ + 1
  have hc : max 1 ‖r ^ 2 - 1‖ < c := by dsimp [c]; linarith
  rw [partitionGHom_eq_det_homBMatrix r hc hx hy, Matrix.det_fin_one, homBMatrix_apply, hxy]
  exact homB_diag_eq_one_of_eq hc M (x 0) 0

/-- Single-path (`k = 1`) homogeneous partition function for positive displacement `y 0 < x 0`,
enumerating up-right lattice paths weighted by `r` per corner. -/
theorem partitionGHom_singleton_eq_sum_choose {M N : ℕ} (r : ℂ) {x y : Fin 1 → ℕ}
    (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) (hlt : y 0 < x 0) :
    partitionGHom r (M := M) (N := N) x y =
      ∑ l ∈ Finset.range (x 0 - y 0),
        (M.choose (l + 1) : ℂ) * ((x 0 - y 0 - 1).choose l : ℂ) * r ^ (2 * l + 2) := by
  let c : ℝ := max 1 ‖r ^ 2 - 1‖ + 1
  have hc : max 1 ‖r ^ 2 - 1‖ < c := by dsimp [c]; linarith
  rw [partitionGHom_eq_det_homBMatrix r hc hx hy, Matrix.det_fin_one, homBMatrix_apply]
  exact homB_diag_eq_sum_choose hc M (x 0) (y 0) 0 hlt

/-- Invalid boundary vanishing for `partitionGHom`: if `x p < y p` for some `p`, then
`partitionGHom r x y = 0`. -/
theorem partitionGHom_eq_zero_of_exists_lt {M N k : ℕ} (r : ℂ) {x y : Fin k → ℕ}
    (hx : IsBoundedPos N x) (hy : IsBoundedPos N y) (hbad : ∃ p : Fin k, x p < y p) :
    partitionGHom r (M := M) (N := N) x y = 0 := by
  let c : ℝ := max 1 ‖r ^ 2 - 1‖ + 1
  have hc : max 1 ‖r ^ 2 - 1‖ < c := by dsimp [c]; linarith
  rw [partitionGHom_eq_det_homBMatrix r hc hx hy]
  exact det_homBMatrix_eq_zero_of_exists_lt hc M
    ((isBoundedPos_iff N x).mp hx).1.2 ((isBoundedPos_iff N y).mp hy).1.2 hbad

end Specializations

end Papers.arxiv_2606_22004

end
