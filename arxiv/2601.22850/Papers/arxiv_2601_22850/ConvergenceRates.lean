module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glaydston C. Bento, Boris S. Mordukhovich,
   Tiago S. Mota, Antoine Soubeyran, "Convergence Rates for the Alternating Minimization
   Algorithm in Structured Nonsmooth and Nonconvex Optimization", arXiv:2601.22850,
   https://arxiv.org/abs/2601.22850v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_22850/README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.SteepestDescent.RootConvergence
public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_22850.Basic

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Rates for the Proximal Alternating Minimization Algorithm

This module formalizes the global finite-length convergence and sharp value-sequence and
iterate-sequence convergence rates for the proximal alternating minimization algorithm under basic
and exponent Polyak–Łojasiewicz–Kurdyka (`PLK`) conditions under standard Lean axioms:

1. **Global finite-length convergence under basic `PLK`**: on finite-dimensional real Hilbert
   spaces, bounded proximal alternating minimization iterates satisfying `HasBasicPLKAt` on their
   `ω`-limit set (or `IsSubdiffKLFun`) have summable step lengths and converge to an `M`-stationary
   point of `structuredCost f Q g`.
2. **Power-weighted telescoping inequality**: for any antitone nonnegative sequence `a : ℕ → ℝ` and
   `q ∈ (0, 1)`, `∑ j ∈ [k, k + l], (a j - a (j + 1)) / (a j) ^ q ≤
   (1 / (1 - q)) * ((a k) ^ (1 - q) - (a (k + l + 1)) ^ (1 - q))`.
3. **Value-sequence and iterate-sequence convergence rates**: in Hilbert-space generality (with
   Euclidean specializations), under `HasExponentPLKAt` at `zStar` with `q ∈ [0, 1)`, cost gaps and
   iterates exhibit finite termination (`q = 0`), finite termination or Q- and R-superlinear
   convergence (`q ∈ (0, 1 / 2)`), Q- and R-linear convergence (`q = 1 / 2`), and
   `O(k ^ (-1 / (2q - 1)))` / `O(k ^ (-(1 - q) / (2q - 1)))` sublinear decay (`q ∈ (1 / 2, 1)`).
4. **Coupled non-quadratic low-exponent joint non-vacuity**: explicit coupled `C¹` objective
   `L(x, y) = |x| ^ (3 / 2) + (x - y) ^ 2 + |y| ^ (3 / 2)` initialized at `(1, 0) ≠ (0, 0)`,
   witnessing `q = 1 / 3` lower-exponent `PLK` and superlinear value and iterate convergence.

## Main declarations

- `summable_and_tendsto_proximalAM_of_hasBasicPLKAt`,
  `summable_and_tendsto_proximalAM_of_isSubdiffKLFun`.
- `sub_div_rpow_le`, `sum_range_sub_div_rpow_le`, `sum_sub_div_rpow_le`,
  `sum_sub_div_rpow_le_of_pos`.
- `proximalAMValueGap`, `proximalAM_value_descent_recurrence`,
  `proximalAM_value_finite_termination_of_zero`,
  `proximalAM_value_convergesQSuperlinearlyTo_of_lt_half`,
  `proximalAM_value_superlinear_or_finite_of_lt_half`, `proximalAM_value_qLinear_of_half`,
  `proximalAM_value_sublinear_of_gt_half`, `proximalAM_value_convergence_rates`.
- `proximalAM_two_step_kl_and_tail_bound`, `proximalAM_iterate_finite_termination_of_zero`,
  `proximalAM_iterate_convergesRSuperlinearlyTo_of_lt_half`,
  `proximalAM_iterate_superlinear_or_finite_of_lt_half`, `proximalAM_iterate_rLinear_of_half`,
  `proximalAM_iterate_sublinear_of_gt_half`, `proximalAM_iterate_convergence_rates`,
  `proximalAM_value_convergence_rates_euclidean`, `proximalAM_iterate_convergence_rates_euclidean`,
  `exists_coupled_lowExponent_superlinear_proximalAM`.

## Source correspondence

Anchored to `ProximalAlternating30January2026.tex`, Section 4: opening global-convergence
summary, and `\label{iter}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2601_22850

/-! ### Global Finite-Length Convergence under Basic PLK -/

section GlobalConvergence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
  {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}

private lemma partial_sum_le_of_two_step {d φ : ℕ → ℝ} {c : ℝ} {K : ℕ}
    (hd_nn : ∀ k, 0 ≤ d k) (hφ_nn : ∀ k ≥ K + 1, 0 ≤ φ k) (hc_nn : 0 ≤ c)
    (hstep : ∀ m ≥ K, 2 * d (m + 1) ≤ d m + c * (φ (m + 1) - φ (m + 2)))
    {k : ℕ} (hk : K ≤ k) (N : ℕ) :
    ∑ i ∈ Finset.range N, d (k + i + 1) ≤ d k + c * φ (k + 1) := by
  have htel : ∑ i ∈ Finset.range N, (φ (k + i + 1) - φ (k + i + 2)) =
      φ (k + 1) - φ (k + N + 1) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show k + (n + 1) + 1 = k + n + 2 by omega]; ring
  have hsum : 2 * ∑ i ∈ Finset.range N, d (k + i + 1) ≤
      (∑ i ∈ Finset.range N, d (k + i)) +
        c * ∑ i ∈ Finset.range N, (φ (k + i + 1) - φ (k + i + 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hstep (k + i) (hk.trans (Nat.le_add_right k i))
  have hshift : ∑ i ∈ Finset.range N, d (k + i) ≤ d k + ∑ i ∈ Finset.range N, d (k + i + 1) := by
    induction N with
    | zero => simp [hd_nn k]
    | succ n _ =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ, add_zero]
      have hc1 : ∑ i ∈ Finset.range n, d (k + (i + 1)) = ∑ i ∈ Finset.range n, d (k + i + 1) := rfl
      rw [hc1]; linarith [hd_nn (k + n + 1)]
  have hnn : 0 ≤ φ (k + N + 1) := hφ_nn (k + N + 1) (by omega)
  rw [htel] at hsum; nlinarith

private lemma summable_of_two_step {d φ : ℕ → ℝ} {c : ℝ} {K : ℕ}
    (hd_nn : ∀ k, 0 ≤ d k) (hφ_nn : ∀ k ≥ K + 1, 0 ≤ φ k) (hc_nn : 0 ≤ c)
    (hstep : ∀ m ≥ K, 2 * d (m + 1) ≤ d m + c * (φ (m + 1) - φ (m + 2))) :
    Summable d := by
  refine (summable_nat_add_iff (K + 1)).1 (summable_of_sum_range_le (c := d K + c * φ (K + 1))
    (fun _ ↦ hd_nn _) fun N ↦ ?_)
  refine (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)).trans
    (partial_sum_le_of_two_step hd_nn hφ_nn hc_nn hstep le_rfl N)
  exact congrArg d (by omega)

private lemma omegaLimitSet_shift_one {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (z : ℕ → X) :
    PaperLib.Optimization.omegaLimitSet (fun k ↦ z (k + 1)) =
      PaperLib.Optimization.omegaLimitSet z := by
  ext p; simp only [PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq]
  refine ⟨fun ⟨σ, hσ, hlim⟩ ↦ ⟨fun j ↦ σ j + 1, fun _ _ h ↦ Nat.succ_lt_succ (hσ h), hlim⟩, ?_⟩
  rintro ⟨σ, hσ, hlim⟩
  have hpos : ∀ j, 1 ≤ σ (j + 1) := fun j ↦
    Nat.succ_le_of_lt ((Nat.zero_le (σ 0)).trans_lt (hσ (Nat.succ_pos j)))
  refine ⟨fun j ↦ σ (j + 1) - 1, fun i j hij ↦ ?_,
    (hlim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [Nat.sub_add_cancel (hpos j)]⟩
  dsimp only
  have hlt : σ (i + 1) < σ (j + 1) := hσ (show i + 1 < j + 1 by omega)
  have hi1 := hpos i; have hj1 := hpos j; omega

/-- **Global finite-length convergence of proximal alternating minimization under basic `PLK`**. -/
theorem summable_and_tendsto_proximalAM_of_hasBasicPLKAt (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k, y k)))
    (hplk : ∀ z ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ WithLp.toLp 2 (x k, y k)),
      HasBasicPLKAt (structuredCost f Q g) z) :
    Summable (fun k ↦ ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖) ∧
      ∃ zStar : WithLp 2 (E₁ × E₂),
        Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar) ∧
        (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (structuredCost f Q g) zStar := by
  let L := structuredCost f Q g
  let z : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (x k, y k)
  let w : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ z (k + 1)
  have hbdd_w : Bornology.IsBounded (Set.range w) :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩)
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : WithLp 2 (E₁ × E₂))
  have hz_norm : ∀ k, ‖z k‖ ≤ R := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self k)
  obtain ⟨K, hK⟩ := hH.2.2.2.2.2 (2 * max R 0)
  have hr_minus : 0 < r_minus := hH1.2.2.1
  have hr_plus : 0 < r_plus := hr_minus.trans hH1.2.2.2.1
  let a : ℝ := 1 / (2 * r_plus); let b : ℝ := (K : ℝ) + 1 / r_minus
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hΩ_eq :
      PaperLib.Optimization.omegaLimitSet w = PaperLib.Optimization.omegaLimitSet z :=
    omegaLimitSet_shift_one z
  obtain ⟨z₀, hz₀Ω⟩ := PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd_w
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hz₀Ω
  obtain ⟨_, _, _, he_full_lim⟩ := proximalAM_clusterPt_stationarity_and_tendsto_toReal
    hH hH1 hy₀ hseq ((tendsto_add_atTop_nat 1).comp hσ₀_mono.tendsto_atTop) hσ₀_lim
  let c_star : ℝ := (L z₀).toReal; let e : ℕ → ℝ := fun k ↦ (L (w k)).toReal
  have he_anti : Antitone e := antitone_structuredCost_toReal_succ hH hH1 hy₀ hseq
  have he_lim : Tendsto e atTop (𝓝 c_star) := he_full_lim.comp (tendsto_add_atTop_nat 1)
  have hc_le : ∀ k, c_star ≤ e k := fun k ↦
    le_of_tendsto he_lim ((eventually_ge_atTop k).mono fun _ hj ↦ he_anti hj)
  have he_desc : ∀ k, e (k + 1) + a * ‖w (k + 1) - w k‖ ^ 2 ≤ e k := fun k ↦ by
    have hdec := proximalAM_sufficient_decrease hH hH1 hy₀ hseq (Nat.le_add_left 1 k)
    have hpen := div_two_mul_norm_sub_sq_le_proximalAM_penalty (x := x) (y := y)
      (hr_minus.trans (hH1.2.2.2.2 (k + 1)).1.1) (hH1.2.2.2.2 (k + 1)).1.2
      (hr_minus.trans (hH1.2.2.2.2 (k + 1)).2.1) (hH1.2.2.2.2 (k + 1)).2.2
    dsimp only [e, w, z, L, a]; linarith
  have hΩ_const :
      ∀ p ∈ PaperLib.Optimization.omegaLimitSet w, L p = (c_star : EReal) := fun p hp ↦ by
    obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
      PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp
    obtain ⟨hp_top, _, hp_sub, _⟩ := proximalAM_clusterPt_stationarity_and_tendsto_toReal
      hH hH1 hy₀ hseq ((tendsto_add_atTop_nat 1).comp hσ_mono.tendsto_atTop) hσ_lim
    rw [← tendsto_nhds_unique hp_sub (he_lim.comp hσ_mono.tendsto_atTop),
      EReal.coe_toReal hp_top (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _))]
  have hsumm_w : Summable (fun k ↦ ‖w (k + 1) - w k‖) := by
    by_cases hhit : ∃ k₀, e k₀ = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      have hzero : ∀ k ≥ k₀, ‖w (k + 1) - w k‖ = 0 := fun k hk ↦ by
        have h1 := le_antisymm ((he_anti (hk.trans (Nat.le_succ k))).trans_eq hk₀) (hc_le (k + 1))
        have h2 := le_antisymm ((he_anti hk).trans_eq hk₀) (hc_le k)
        exact sq_eq_zero_iff.1 (le_antisymm
          (nonpos_of_mul_nonpos_right (by linarith [he_desc k]) ha) (sq_nonneg _))
      exact (summable_nat_add_iff k₀).1 ((summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
        (hzero (k + k₀) (Nat.le_add_left k₀ k)).symm)
    · push Not at hhit
      have he_gt : ∀ k, c_star < e k := fun k ↦ lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
        (PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hbdd_w) ⟨z₀, hz₀Ω⟩ hΩ_const
        (fun p hp ↦ hplk p (hΩ_eq ▸ hp))
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
        (((PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd_w).eventually
          (Iio_mem_nhds hε_pos)).and
          (he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hKL.1.eta_pos))))
      let d : ℕ → ℝ := fun k ↦ ‖w (k + 1) - w k‖
      refine summable_of_two_step (d := d) (φ := fun k ↦ ψ (e k - c_star)) (c := b / a) (K := M₀)
        (fun _ ↦ norm_nonneg _)
        (fun k hk ↦ hKL.1.nonneg ⟨sub_nonneg.2 (hc_le k), by linarith [(hM₀ k (by omega)).2]⟩)
        (div_pos hb ha).le fun m hm ↦ ?_
      obtain ⟨hdist_m1, he_m1⟩ := hM₀ (m + 1) (hm.trans (Nat.le_succ m))
      let ξ := InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))
        (proximalAMSubgradPair Q lam mu x y (m + 1))
      have hξ_norm : ‖ξ‖ ≤ b * d m := (LinearIsometryEquiv.norm_map _ _).trans_le
        (norm_proximalAMSubgradPair_le_of_norm_le hK (hz_norm (m + 2)) (hz_norm (m + 1))
          hr_minus (hH1.2.2.2.2 (m + 1)).1.1.le (hH1.2.2.2.2 (m + 1)).2.1.le)
      have hkl_m1 := hKL.2 (w (m + 1)) hdist_m1
        (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _))
        (structuredCost_proximalAM_ne_top hH1 hy₀ hseq (m + 1)).2 ⟨he_gt (m + 1), he_m1⟩ ξ
        (toDual_proximalAMSubgradPair_mem_limitingSubdiff hH hH1 hy₀ hseq (m + 1))
      have hd_pos : 0 < deriv ψ (e (m + 1) - c_star) :=
        hKL.1.deriv_pos ⟨sub_pos.2 (he_gt (m + 1)), by linarith⟩
      have h1_le : 1 ≤ deriv ψ (e (m + 1) - c_star) * (b * d m) :=
        hkl_m1.trans (mul_le_mul_of_nonneg_left hξ_norm hd_pos.le)
      have htan : deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2)) ≤
          ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star) := by
        simpa only [sub_sub_sub_cancel_right] using hKL.1.mul_sub_le_sub
          (sub_nonneg.2 (hc_le (m + 2)))
          (sub_le_sub_right (he_anti (Nat.le_succ (m + 1))) c_star) (by linarith)
          (sub_pos.2 (he_gt (m + 1)))
      have hΔ_nn : 0 ≤ ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star) :=
        (mul_nonneg hd_pos.le (sub_nonneg.2 (he_anti (Nat.le_succ (m + 1))))).trans htan
      have hquad : d (m + 1) ^ 2 ≤ ((b / a) *
          (ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star))) * d m := by
        have ha_d : a * d (m + 1) ^ 2 ≤ e (m + 1) - e (m + 2) := by linarith [he_desc (m + 1)]
        have hm1 := mul_le_mul h1_le ha_d (mul_nonneg ha.le (sq_nonneg _))
          (mul_nonneg hd_pos.le (mul_nonneg hb.le (norm_nonneg _)))
        have hd_nn : 0 ≤ d m := norm_nonneg _
        have hm2 := mul_le_mul_of_nonneg_left htan (mul_nonneg hb.le hd_nn)
        rw [show ((b / a) * (ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star))) * d m =
          (b * d m * (ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star))) / a by ring]
        exact (le_div_iff₀ ha).2 (by dsimp only [d] at hm1 ⊢; linarith)
      have hC_nn : 0 ≤ (b / a) * (ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star)) :=
        mul_nonneg (div_pos hb ha).le hΔ_nn
      have hsq : (2 * d (m + 1)) ^ 2 ≤
          (d m + (b / a) * (ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star))) ^ 2 := by
        nlinarith [sq_nonneg (d m - (b / a) * (ψ (e (m + 1) - c_star) - ψ (e (m + 2) - c_star)))]
      nlinarith [norm_nonneg (w (m + 2) - w (m + 1)), norm_nonneg (w (m + 1) - w m)]
  have hsumm_z : Summable (fun k ↦ ‖z (k + 1) - z k‖) := (summable_nat_add_iff 1).1 hsumm_w
  have hsumm_d : Summable (fun k ↦ dist (z k) (z (k + 1))) :=
    hsumm_z.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨zStar, hz_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsumm_d)
  exact ⟨hsumm_z, zStar, hz_lim,
    (proximalAM_tendsto_stationarity_and_toReal hH hH1 hy₀ hseq hz_lim).2.1⟩
/-- **Global finite-length convergence** when `structuredCost f Q g` satisfies `IsSubdiffKLFun`. -/
theorem summable_and_tendsto_proximalAM_of_isSubdiffKLFun (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k, y k)))
    (hkl : VariationalAnalysis.IsSubdiffKLFun (structuredCost f Q g)) :
    Summable (fun k ↦ ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖) ∧
      ∃ zStar : WithLp 2 (E₁ × E₂),
        Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar) ∧
        (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (structuredCost f Q g) zStar := by
  refine summable_and_tendsto_proximalAM_of_hasBasicPLKAt hH hH1 hy₀ hseq hbdd fun z hz ↦ ?_
  obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hz
  obtain ⟨_, h0, _, _⟩ := proximalAM_clusterPt_stationarity_and_tendsto_toReal
    hH hH1 hy₀ hseq hσ_mono.tendsto_atTop hσ_lim
  exact hkl z ⟨0, h0⟩
end GlobalConvergence

/-! ### Power-Weighted Telescoping Inequality -/

section PowerTelescoping
/-- One-step concave power-quotient bound: for `0 ≤ b ≤ a` and `q ∈ (0, 1)`,
`(a - b) / a ^ q ≤ (1 / (1 - q)) * (a ^ (1 - q) - b ^ (1 - q))`. -/
theorem sub_div_rpow_le {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hq : q ∈ Set.Ioo 0 1) :
    (a - b) / a ^ q ≤ (1 / (1 - q)) * (a ^ (1 - q) - b ^ (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  rcases eq_or_lt_of_le (hb.trans hba) with ha0 | ha_pos
  · rw [← ha0, le_antisymm (hba.trans_eq ha0.symm) hb, sub_self, zero_div, sub_self, mul_zero]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hdiv : a / a ^ q = a ^ (1 - q) := by
        nth_rw 1 [← Real.rpow_one a]; exact (Real.rpow_sub ha_pos 1 q).symm
      rw [sub_zero, Real.zero_rpow h1q.ne', sub_zero, hdiv]
      exact le_mul_of_one_le_left (Real.rpow_nonneg ha_pos.le _)
        ((one_le_div h1q).2 (by linarith [hq.1]))
    · have hdes : TauCeti.IsDesingularizingOn (a + 1) (TauCeti.lojasiewiczProfile 1 q) :=
        TauCeti.isDesingularizingOn_lojasiewiczProfile (by linarith) one_pos ⟨hq.1.le, hq.2⟩
      have htan := hdes.mul_sub_le_sub hb hba (lt_add_one a) ha_pos
      rwa [TauCeti.deriv_lojasiewiczProfile hq.2 ha_pos, one_mul,
        TauCeti.lojasiewiczProfile_of_pos ha_pos, TauCeti.lojasiewiczProfile_of_pos hb_pos,
        Real.rpow_neg ha_pos.le, inv_mul_eq_div, ← mul_sub] at htan
/-- Range-indexed power-weighted telescoping inequality for any nonnegative antitone sequence. -/
theorem sum_range_sub_div_rpow_le {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha_anti : Antitone a)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (k l : ℕ) :
    ∑ i ∈ Finset.range (l + 1), (a (k + i) - a (k + i + 1)) / (a (k + i)) ^ q ≤
      (1 / (1 - q)) * ((a k) ^ (1 - q) - (a (k + l + 1)) ^ (1 - q)) := by
  induction l with
  | zero =>
    simpa only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero] using
      sub_div_rpow_le (ha_nn (k + 1)) (ha_anti (Nat.le_succ k)) hq
  | succ l ih =>
    rw [Finset.sum_range_succ]
    have hstep := sub_div_rpow_le (ha_nn (k + (l + 1) + 1))
      (ha_anti (Nat.le_succ (k + (l + 1)))) hq
    rw [show k + (l + 1) + 1 = k + l + 2 by omega,
      show k + (l + 1) = k + l + 1 by omega] at hstep ⊢
    linarith
/-- **Power-weighted telescoping inequality** over `Finset.Icc k (k + l)`. -/
theorem sum_sub_div_rpow_le {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha_anti : Antitone a)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (k l : ℕ) :
    ∑ j ∈ Finset.Icc k (k + l), (a j - a (j + 1)) / (a j) ^ q ≤
      (1 / (1 - q)) * ((a k) ^ (1 - q) - (a (k + l + 1)) ^ (1 - q)) := by
  have hbij : ∑ j ∈ Finset.Icc k (k + l), (a j - a (j + 1)) / (a j) ^ q =
      ∑ i ∈ Finset.range (l + 1), (a (k + i) - a (k + i + 1)) / (a (k + i)) ^ q := by
    refine Finset.sum_bij (fun j _ ↦ j - k)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun _ hj₁ _ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun i hi ↦ by
        rw [Finset.mem_range] at hi; exact ⟨k + i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
      fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show k + (j - k) = j by omega]
  rw [hbij]; exact sum_range_sub_div_rpow_le ha_nn ha_anti hq k l
/-- Strictly positive guarded power-weighted telescoping inequality (`(a j) ^ q ≠ 0`). -/
theorem sum_sub_div_rpow_le_of_pos {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha_anti : Antitone a)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {k l : ℕ} (hpos : 0 < a (k + l)) :
    (∀ j ∈ Finset.Icc k (k + l), (a j) ^ q ≠ 0) ∧
      ∑ j ∈ Finset.Icc k (k + l), (a j - a (j + 1)) / (a j) ^ q ≤
        (1 / (1 - q)) * ((a k) ^ (1 - q) - (a (k + l + 1)) ^ (1 - q)) :=
  ⟨fun _ hj ↦ (Real.rpow_pos_of_pos (hpos.trans_le (ha_anti (Finset.mem_Icc.1 hj).2)) q).ne',
    sum_sub_div_rpow_le ha_nn ha_anti hq k l⟩
end PowerTelescoping

/-! ### Value-Sequence Convergence Rates -/

section ValueGapDef

variable {E₁ E₂ : Type*}

/-- Cost value gap `(structuredCost f Q g (x k, y k)).toReal - (structuredCost f Q g zStar).toReal`
along a proximal alternating minimization trajectory `(x, y)` relative to `zStar`. -/
def proximalAMValueGap (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal)
    (zStar : WithLp 2 (E₁ × E₂)) (x : ℕ → E₁) (y : ℕ → E₂) (k : ℕ) : ℝ :=
  (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal - (structuredCost f Q g zStar).toReal

/-- Definitional unfolding of `proximalAMValueGap`. -/
theorem proximalAMValueGap_def (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal)
    (zStar : WithLp 2 (E₁ × E₂)) (x : ℕ → E₁) (y : ℕ → E₂) :
    proximalAMValueGap f Q g zStar x y = fun k ↦
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
        (structuredCost f Q g zStar).toReal := rfl

/-- Pointwise evaluation of `proximalAMValueGap`. -/
@[simp, grind =]
theorem proximalAMValueGap_apply (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal)
    (zStar : WithLp 2 (E₁ × E₂)) (x : ℕ → E₁) (y : ℕ → E₂) (k : ℕ) :
    proximalAMValueGap f Q g zStar x y k =
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
        (structuredCost f Q g zStar).toReal := rfl

end ValueGapDef

section ValueConvergenceRates

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
  {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
  {zStar : WithLp 2 (E₁ × E₂)} {q : ℝ}

private lemma exists_norm_proximalAMSubgradPair_le_of_tendsto
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar)) :
    ∃ B > (0 : ℝ), ∀ k : ℕ, ‖proximalAMSubgradPair Q lam mu x y k‖ ≤
      B * ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ := by
  let z : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (x k, y k)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
  have hbdd : Bornology.IsBounded (Set.range z) :=
    (((Finset.range N).finite_toSet.image z).isBounded.union
      (Metric.isBounded_closedBall (x := zStar) (r := 1))).subset fun _ ⟨k, hk_eq⟩ ↦ by
      subst hk_eq; rcases lt_or_ge k N with hk | hk
      · exact Or.inl ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 hk), rfl⟩
      · exact Or.inr (Metric.mem_closedBall.2 (hN k hk).le)
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : WithLp 2 (E₁ × E₂))
  have hz_norm : ∀ k, ‖z k‖ ≤ R := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self k)
  obtain ⟨K, hK⟩ := hH.2.2.2.2.2 (2 * max R 0)
  have hr_minus : 0 < r_minus := hH1.2.2.1
  exact ⟨(K : ℝ) + 1 / r_minus, by positivity, fun k ↦
    norm_proximalAMSubgradPair_le_of_norm_le hK (hz_norm (k + 1)) (hz_norm k)
      hr_minus (hH1.2.2.2.2 k).1.1.le (hH1.2.2.2.2 k).2.1.le⟩

private lemma proximalAMValueGap_basic
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar)) :
    let Ψ := proximalAMValueGap f Q g zStar x y
    structuredCost f Q g zStar ≠ ⊤ ∧ Tendsto Ψ atTop (𝓝 0) ∧ (∀ k ≥ 1, 0 ≤ Ψ k) ∧
      (∀ k ≥ 1, (1 / (2 * r_plus)) *
        ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ ^ 2 ≤ Ψ k - Ψ (k + 1)) ∧
      (∀ {j k : ℕ}, 1 ≤ j → j ≤ k → Ψ k ≤ Ψ j) ∧
      (∀ k ≥ 1, Ψ k = 0 →
        structuredCost f Q g (WithLp.toLp 2 (x k, y k)) = structuredCost f Q g zStar) := by
  obtain ⟨hz_top, _, hval_lim, hval_ge⟩ :=
    proximalAM_tendsto_stationarity_and_toReal hH hH1 hy₀ hseq hlim
  have hr_minus : 0 < r_minus := hH1.2.2.1
  have hr_plus : 0 < r_plus := hr_minus.trans hH1.2.2.2.1
  let Ψ := proximalAMValueGap f Q g zStar x y
  have hΨ_lim : Tendsto Ψ atTop (𝓝 0) := by
    dsimp only [Ψ, proximalAMValueGap_def]
    simpa only [sub_self] using hval_lim.sub_const (structuredCost f Q g zStar).toReal
  have hΨ_dec : ∀ k ≥ 1, (1 / (2 * r_plus)) *
      ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ ^ 2 ≤
        Ψ k - Ψ (k + 1) := fun k hk ↦ by
    have hdec := proximalAM_sufficient_decrease hH hH1 hy₀ hseq hk
    have hpen := div_two_mul_norm_sub_sq_le_proximalAM_penalty (x := x) (y := y)
      (hr_minus.trans (hH1.2.2.2.2 k).1.1) (hH1.2.2.2.2 k).1.2
      (hr_minus.trans (hH1.2.2.2.2 k).2.1) (hH1.2.2.2.2 k).2.2
    dsimp only [Ψ, proximalAMValueGap]; linarith
  have hΨ_anti : ∀ {j k : ℕ}, 1 ≤ j → j ≤ k → Ψ k ≤ Ψ j := fun {j k} hj hjk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk; clear hjk
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hΨ_dec (j + m) (hj.trans (Nat.le_add_right j m))
      have hnn : 0 ≤ (1 / (2 * r_plus)) * ‖WithLp.toLp 2 (x (j + m + 1), y (j + m + 1)) -
        WithLp.toLp 2 (x (j + m), y (j + m))‖ ^ 2 := by positivity
      rw [show j + (m + 1) = j + m + 1 by omega]; linarith
  refine ⟨hz_top, hΨ_lim, fun k hk ↦ sub_nonneg.2 (hval_ge k hk), hΨ_dec, hΨ_anti, fun k hk h0 ↦ ?_⟩
  have hbot_k := structuredCost_ne_bot (Q := Q) (z := WithLp.toLp 2 (x k, y k))
    (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
  have hbot_z := structuredCost_ne_bot (Q := Q) (z := zStar) (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
  rw [← EReal.coe_toReal (structuredCost_proximalAM_ne_top_of_pos hH1 hy₀ hseq hk) hbot_k,
    ← EReal.coe_toReal hz_top hbot_z, sub_eq_zero.1 h0]

private lemma extend_poly_bound_to_pos {u : ℕ → ℝ} {p c : ℝ} {M : ℕ}
    (hc : 0 < c) (hM : 1 ≤ M) (htail : ∀ k ≥ M, u k ≤ c * (k : ℝ) ^ (-p)) :
    ∃ γ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → u k ≤ γ * (k : ℝ) ^ (-p) := by
  let S : Finset ℕ := Finset.Ico 1 (M + 1)
  have hSne : S.Nonempty := ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  let g : ℕ → ℝ := fun j ↦ max c (u j / (j : ℝ) ^ (-p))
  let γ : ℝ := S.sup' hSne g
  have hc_le : c ≤ γ :=
    (le_max_left c _).trans (Finset.le_sup' g (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
  refine ⟨γ, hc.trans_le hc_le, fun k hk ↦ ?_⟩
  have hrpow_pos : 0 < (k : ℝ) ^ (-p) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hk) (-p)
  rcases lt_or_ge k M with hlt | hge
  · exact (div_le_iff₀ hrpow_pos).1
      ((le_max_right c _).trans (Finset.le_sup' g (Finset.mem_Ico.2 ⟨hk, by omega⟩)))
  · exact (htail k hge).trans (mul_le_mul_of_nonneg_right hc_le hrpow_pos.le)
/-- **Nonlinear descent recurrence for the cost value gap** under `HasExponentPLKAt`. -/
theorem proximalAM_value_descent_recurrence (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    ∃ C₀ > (0 : ℝ), ∃ K₀ ≥ 2, ∀ k ≥ K₀,
      (0 < proximalAMValueGap f Q g zStar x y k →
        C₀ * (proximalAMValueGap f Q g zStar x y k) ^ (2 * q) ≤
          proximalAMValueGap f Q g zStar x y (k - 1) - proximalAMValueGap f Q g zStar x y k) ∧
      (0 < q →
        C₀ * (proximalAMValueGap f Q g zStar x y k) ^ (2 * q) ≤
          proximalAMValueGap f Q g zStar x y (k - 1) - proximalAMValueGap f Q g zStar x y k) := by
  obtain ⟨_, hΨ_lim, hΨ_nn, hΨ_dec, hΨ_anti, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨B, hB_pos, hB⟩ := exists_norm_proximalAMSubgradPair_le_of_tendsto hH hH1 hlim
  obtain ⟨hq, _, _, U, hU, η, hη, b_plk, hb_plk, hkl⟩ :=
    hasExponentPLKAt_iff_exists_rpow_le_norm.1 hplk
  have hr_plus : 0 < r_plus := hH1.2.2.1.trans hH1.2.2.2.1
  let z : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (x k, y k)
  let Ψ := proximalAMValueGap f Q g zStar x y
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((hlim.eventually hU).and (hΨ_lim.eventually (Iio_mem_nhds hη)))
  let K₀ : ℕ := max N₁ 2; let C₀ : ℝ := b_plk ^ 2 / (2 * r_plus * B ^ 2)
  have hC₀_pos : 0 < C₀ := by positivity
  have hmain : ∀ k ≥ K₀, 0 < Ψ k → C₀ * (Ψ k) ^ (2 * q) ≤ Ψ (k - 1) - Ψ k := by
    intro k hk hΨk_pos
    have hk2 : 2 ≤ k := (le_max_right N₁ 2).trans hk
    obtain ⟨hzU, hΨ_lt⟩ := hN₁ k ((le_max_left N₁ 2).trans hk)
    let m : ℕ := k - 1; have hm1 : 1 ≤ m := by omega
    have hmk : m + 1 = k := by omega
    have hval_mem : (structuredCost f Q g (z k)).toReal ∈
        Set.Ioo (structuredCost f Q g zStar).toReal ((structuredCost f Q g zStar).toReal + η) := by
      have h1 : 0 < (structuredCost f Q g (z k)).toReal - (structuredCost f Q g zStar).toReal :=
        hΨk_pos
      have h2 : (structuredCost f Q g (z k)).toReal - (structuredCost f Q g zStar).toReal < η :=
        hΨ_lt
      exact ⟨by linarith, by linarith⟩
    let ξ := InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂)) (proximalAMSubgradPair Q lam mu x y m)
    have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff (structuredCost f Q g) (z k) := by
      simpa only [z, hmk] using toDual_proximalAMSubgradPair_mem_limitingSubdiff hH hH1 hy₀ hseq m
    have hlb := hkl (z k) hzU (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _))
      (structuredCost_proximalAM_ne_top_of_pos hH1 hy₀ hseq (by omega)) hval_mem ξ hξ_mem
    have hub : ‖ξ‖ ≤ B * ‖z k - z m‖ := by
      rw [LinearIsometryEquiv.norm_map]; simpa only [z, hmk] using hB m
    have hsq := pow_le_pow_left₀ (mul_nonneg hb_plk.le (Real.rpow_nonneg hΨk_pos.le q))
      (hlb.trans hub) 2
    have hrpow_sq : ((Ψ k) ^ q) ^ 2 = (Ψ k) ^ (2 * q) := by
      rw [← Real.rpow_natCast ((Ψ k) ^ q) 2, ← Real.rpow_mul hΨk_pos.le]; congr 1; ring
    have hdec_m : (1 / (2 * r_plus)) * ‖z k - z m‖ ^ 2 ≤ Ψ m - Ψ k := by
      simpa only [z, hmk] using hΨ_dec m hm1
    calc C₀ * (Ψ k) ^ (2 * q)
        = (1 / (2 * r_plus * B ^ 2)) * (b_plk ^ 2 * ((Ψ k) ^ q) ^ 2) := by
            rw [hrpow_sq]; dsimp [C₀]; ring
      _ ≤ (1 / (2 * r_plus * B ^ 2)) * (B ^ 2 * ‖z k - z m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = (1 / (2 * r_plus)) * ‖z k - z m‖ ^ 2 := by field_simp [hr_plus.ne', hB_pos.ne']
      _ ≤ Ψ m - Ψ k := hdec_m
  refine ⟨C₀, hC₀_pos, K₀, le_max_right N₁ 2, fun k hk ↦ ⟨hmain k hk, fun hq_pos ↦ ?_⟩⟩
  have hk2 : 2 ≤ k := (le_max_right N₁ 2).trans hk
  rcases eq_or_lt_of_le (hΨ_nn k (by omega)) with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity : 2 * q ≠ 0), mul_zero, sub_zero]
    exact hΨ_nn (k - 1) (by omega)
  · exact hmain k hk hpos
/-- **Finite termination of cost values for `q = 0`**. -/
theorem proximalAM_value_finite_termination_of_zero (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      structuredCost f Q g (WithLp.toLp 2 (x k, y k)) = structuredCost f Q g zStar ∧
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal =
        (structuredCost f Q g zStar).toReal := by
  obtain ⟨_, _, hΨ_nn, _, hΨ_anti, hΨ_eq0⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨C₀, hC₀_pos, K₀, _, hrec⟩ :=
    proximalAM_value_descent_recurrence hH hH1 hy₀ hseq hlim hplk
  let Ψ := proximalAMValueGap f Q g zStar x y
  have hstep : ∀ k ≥ K₀, 0 < Ψ (k + 1) → C₀ ≤ Ψ k - Ψ (k + 1) := fun k hk hpos ↦ by
    simpa only [mul_zero, Real.rpow_zero, mul_one, Nat.add_sub_cancel] using
      (hrec (k + 1) (hk.trans (Nat.le_succ k))).1 hpos
  obtain ⟨k₁, _, hk₁⟩ := Optimization.exists_forall_eq_zero_of_pos_imp_const_le_sub_succ
    (E := fun k ↦ Ψ (k + 1)) (Δ := Ψ) hC₀_pos (fun k _ ↦ hΨ_nn (k + 1) (by omega))
    (fun k _ ↦ hΨ_anti (by omega) (Nat.le_succ (k + 1))) (fun k hk ↦ hΨ_nn k (by omega)) hstep
  refine ⟨k₁ + 1, fun k hk ↦ ?_⟩
  have h0 : Ψ k = 0 := by simpa only [show k - 1 + 1 = k by omega] using hk₁ (k - 1) (by omega)
  exact ⟨hΨ_eq0 k (by omega) h0, sub_eq_zero.1 h0⟩
/-- **Unconditional Q-superlinear convergence of cost values for `q ∈ (0, 1 / 2)`**. -/
theorem proximalAM_value_convergesQSuperlinearlyTo_of_lt_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hq : q ∈ Set.Ioo 0 (1 / 2)) (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    Optimization.ConvergesQSuperlinearlyTo
      (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
      (structuredCost f Q g zStar).toReal := by
  obtain ⟨_, hΨ_lim, hΨ_nn, _, _, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨C₀, hC₀_pos, K₀, hK₀, hrec⟩ :=
    proximalAM_value_descent_recurrence hH hH1 hy₀ hseq hlim hplk
  let Ψ := proximalAMValueGap f Q g zStar x y
  have hexp_pos : 0 < 1 - 2 * q := by linarith [hq.2]
  let ε : ℕ → ℝ := fun k ↦ (Ψ (k + 1)) ^ (1 - 2 * q) / C₀
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hrpow := (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp
      (hΨ_lim.comp (tendsto_add_atTop_nat 1))
    rw [Real.zero_rpow hexp_pos.ne'] at hrpow
    simpa only [ε, Function.comp_apply, zero_div] using hrpow.div_const C₀
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul hε_lim ?_
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hnn_k : 0 ≤ Ψ k := hΨ_nn k (by omega)
  have hnn_k1 : 0 ≤ Ψ (k + 1) := hΨ_nn (k + 1) (by omega)
  change |Ψ (k + 1)| ≤ ε k * |Ψ k|; rw [abs_of_nonneg hnn_k1, abs_of_nonneg hnn_k]
  rcases eq_or_lt_of_le hnn_k1 with h0 | hpos
  · rw [← h0]; exact mul_nonneg (div_nonneg (Real.rpow_nonneg hnn_k1 _) hC₀_pos.le) hnn_k
  · have hstep := (hrec (k + 1) (hk.trans (Nat.le_succ k))).1 hpos
    simp only [Nat.add_sub_cancel] at hstep
    have hdiv : (Ψ (k + 1)) ^ (2 * q) ≤ Ψ k / C₀ := (le_div_iff₀ hC₀_pos).2 (by linarith)
    calc Ψ (k + 1) = (Ψ (k + 1)) ^ ((1 - 2 * q) + 2 * q) := by
          rw [show (1 - 2 * q) + 2 * q = (1 : ℝ) by ring, Real.rpow_one]
      _ = (Ψ (k + 1)) ^ (1 - 2 * q) * (Ψ (k + 1)) ^ (2 * q) :=
          Real.rpow_add hpos (1 - 2 * q) (2 * q)
      _ ≤ (Ψ (k + 1)) ^ (1 - 2 * q) * (Ψ k / C₀) :=
          mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hpos.le _)
      _ = ε k * Ψ k := by dsimp [ε]; ring
/-- **Finite termination or Q-superlinear value convergence for `q ∈ (0, 1 / 2)`**. -/
theorem proximalAM_value_superlinear_or_finite_of_lt_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hq : q ∈ Set.Ioo 0 (1 / 2)) (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    (∃ k₀ : ℕ, ∀ k ≥ k₀,
      structuredCost f Q g (WithLp.toLp 2 (x k, y k)) = structuredCost f Q g zStar) ∨
    ((∀ k ≥ 1, (structuredCost f Q g zStar).toReal <
        (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal) ∧
      Optimization.ConvergesQSuperlinearlyTo
        (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
        (structuredCost f Q g zStar).toReal ∧
      Tendsto (fun k ↦
        ((structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1)))).toReal -
          (structuredCost f Q g zStar).toReal) /
        ((structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
          (structuredCost f Q g zStar).toReal)) atTop (𝓝 0)) := by
  obtain ⟨_, _, hΨ_nn, _, hΨ_anti, hΨ_eq0⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  let Ψ := proximalAMValueGap f Q g zStar x y
  by_cases hhit : ∃ k₀ ≥ 1, Ψ k₀ = 0
  · rcases hhit with ⟨k₀, hk₀1, hk₀⟩
    exact Or.inl ⟨k₀, fun k hk ↦ hΨ_eq0 k (hk₀1.trans hk)
      (le_antisymm ((hΨ_anti hk₀1 hk).trans_eq hk₀) (hΨ_nn k (hk₀1.trans hk)))⟩
  · push Not at hhit
    have hqsup := proximalAM_value_convergesQSuperlinearlyTo_of_lt_half
      hH hH1 hy₀ hseq hlim hq hplk
    refine Or.inr ⟨fun k hk ↦ sub_pos.1 (lt_of_le_of_ne (hΨ_nn k hk) (Ne.symm (hhit k hk))),
      hqsup, hqsup.tendsto_dist_div_zero.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    change |Ψ (k + 1)| / |Ψ k| = Ψ (k + 1) / Ψ k
    rw [abs_of_nonneg (hΨ_nn (k + 1) (by omega)), abs_of_nonneg (hΨ_nn k hk)]
/-- **Q-linear convergence of cost values for `q = 1 / 2`**. -/
theorem proximalAM_value_qLinear_of_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar (1 / 2)) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      Optimization.ConvergesQLinearlyTo
        (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
        (structuredCost f Q g zStar).toReal r := by
  obtain ⟨_, _, hΨ_nn, _, _, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨C₀, hC₀_pos, K₀, hK₀, hrec⟩ :=
    proximalAM_value_descent_recurrence hH hH1 hy₀ hseq hlim hplk
  let r : ℝ := 1 / (1 + C₀)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
  refine ⟨r, ⟨hr_pos, hr_lt⟩, hr_pos, hr_lt, ?_⟩
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hstep := (hrec (k + 1) (hk.trans (Nat.le_succ k))).2 (by norm_num)
  simp only [Nat.add_sub_cancel, show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one] at hstep
  change |proximalAMValueGap f Q g zStar x y (k + 1)| ≤
    (1 / (1 + C₀)) * |proximalAMValueGap f Q g zStar x y k|
  rw [abs_of_nonneg (hΨ_nn (k + 1) (by omega)), abs_of_nonneg (hΨ_nn k (by omega)),
    one_div_mul_eq_div, le_div_iff₀ (by linarith)]
  linarith
/-- **Sublinear `O(k ^ (-1 / (2q - 1)))` value convergence rate for `q ∈ (1 / 2, 1)`**. -/
theorem proximalAM_value_sublinear_of_gt_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hq : q ∈ Set.Ioo (1 / 2) 1) (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    ∃ γ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
        (structuredCost f Q g zStar).toReal ≤ γ * (k : ℝ) ^ (-(1 / (2 * q - 1))) := by
  obtain ⟨_, hΨ_lim, hΨ_nn, _, hΨ_anti, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨C₀, hC₀_pos, K₀, hK₀, hrec⟩ :=
    proximalAM_value_descent_recurrence hH hH1 hy₀ hseq hlim hplk
  let Ψ := proximalAMValueGap f Q g zStar x y
  have h2q_pos : 0 < 2 * q := by linarith [hq.1]
  have h2q1_pos : 0 < 2 * q - 1 := by linarith [hq.1]
  let δ₀ : ℝ := C₀ * (2 * q - 1) / 2; have hδ₀_pos : 0 < δ₀ := by positivity
  let c_exp : ℝ := (2 : ℝ) ^ ((2 * q - 1) / (2 * q)) - 1
  have hc_exp_pos : 0 < c_exp :=
    sub_pos.2 (Real.one_lt_rpow (by norm_num) (div_pos h2q1_pos h2q_pos))
  let thresh : ℝ := (δ₀ / c_exp) ^ (-(1 / (2 * q - 1)))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (div_pos hδ₀_pos hc_exp_pos) _
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hΨ_lim.eventually (Iic_mem_nhds hthresh_pos))
  let K₁ : ℕ := max K₀ (N₂ + 1)
  have hstep_gap : ∀ j ≥ K₁, 0 < Ψ (j + 1) →
      δ₀ ≤ (Ψ (j + 1)) ^ (1 - 2 * q) - (Ψ j) ^ (1 - 2 * q) := by
    intro j hj hpos_j1
    have hj_pos : 0 < Ψ j := hpos_j1.trans_le (hΨ_anti (by omega) (Nat.le_succ j))
    have hrec_j := (hrec (j + 1) (by omega)).1 hpos_j1
    simp only [Nat.add_sub_cancel] at hrec_j
    by_cases hmu : (Ψ j) ^ (2 * q) ≤ 2 * (Ψ (j + 1)) ^ (2 * q)
    · have hj_lt : Ψ (j + 1) < Ψ j := by
        linarith [mul_pos hC₀_pos (Real.rpow_pos_of_pos hpos_j1 (2 * q))]
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - 2 * q)) (Set.Icc (Ψ (j + 1)) (Ψ j)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t (1 - 2 * q)
          (Or.inl (hpos_j1.trans_le ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (Ψ (j + 1)) (Ψ j),
          HasDerivAt (fun s : ℝ ↦ s ^ (1 - 2 * q)) ((1 - 2 * q) * t ^ (-(2 * q))) t := fun t ht ↦ by
        simpa [show (1 - 2 * q) - 1 = -(2 * q) by ring] using
          Real.hasDerivAt_rpow_const (x := t) (p := 1 - 2 * q) (Or.inl (hpos_j1.trans ht.1).ne')
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - 2 * q))
        (fun t ↦ (1 - 2 * q) * t ^ (-(2 * q))) hj_lt hcont hderiv
      have hc_pos : 0 < c := hpos_j1.trans hc_mem.1
      have hmvt : (Ψ (j + 1)) ^ (1 - 2 * q) - (Ψ j) ^ (1 - 2 * q) =
          (2 * q - 1) * c ^ (-(2 * q)) * (Ψ j - Ψ (j + 1)) := by
        rw [eq_div_iff (sub_pos.2 hj_lt).ne'] at hc_eq; linarith
      have hc_rpow : (2 * (Ψ (j + 1)) ^ (2 * q))⁻¹ ≤ c ^ (-(2 * q)) := by
        rw [Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos (2 * q))
          ((Real.rpow_le_rpow hc_pos.le hc_mem.2.le h2q_pos.le).trans hmu)
      have hpos1 : 0 < (Ψ (j + 1)) ^ (2 * q) := Real.rpow_pos_of_pos hpos_j1 _
      rw [hmvt]
      calc δ₀ = (2 * q - 1) * (2 * (Ψ (j + 1)) ^ (2 * q))⁻¹ * (C₀ * (Ψ (j + 1)) ^ (2 * q)) := by
            dsimp [δ₀]; field_simp [hpos1.ne']
        _ ≤ (2 * q - 1) * c ^ (-(2 * q)) * (Ψ j - Ψ (j + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc_rpow h2q1_pos.le) hrec_j
              (by positivity) (by positivity)
    · push Not at hmu
      have hrpow_lt := Real.rpow_le_rpow
        (mul_pos two_pos (Real.rpow_pos_of_pos hpos_j1 _)).le hmu.le (one_div_pos.2 h2q_pos).le
      rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg hpos_j1.le _),
        ← Real.rpow_mul hpos_j1.le, ← Real.rpow_mul hj_pos.le,
        mul_one_div_cancel h2q_pos.ne', Real.rpow_one, Real.rpow_one] at hrpow_lt
      have hdiv_le : Ψ (j + 1) ≤ (2 : ℝ) ^ (-(1 / (2 * q))) * Ψ j := by
        rw [Real.rpow_neg two_pos.le, inv_mul_eq_div, le_div_iff₀
          (Real.rpow_pos_of_pos two_pos _), mul_comm]; exact hrpow_lt
      have hneg_exp : 1 - 2 * q ≤ 0 := by linarith
      have hrev := Real.rpow_le_rpow_of_nonpos hpos_j1 hdiv_le hneg_exp
      rw [Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hj_pos.le, ← Real.rpow_mul two_pos.le,
        show -(1 / (2 * q)) * (1 - 2 * q) = (2 * q - 1) / (2 * q) by ring] at hrev
      have h1 := Real.rpow_le_rpow_of_nonpos hj_pos (hN₂ j (by omega)) hneg_exp
      dsimp only [thresh] at h1
      rw [← Real.rpow_mul (div_pos hδ₀_pos hc_exp_pos).le,
        show -(1 / (2 * q - 1)) * (1 - 2 * q) = 1 by field_simp [h2q1_pos.ne']; ring,
        Real.rpow_one] at h1
      have hmul_c : δ₀ ≤ (Ψ j) ^ (1 - 2 * q) * c_exp := (div_le_iff₀ hc_exp_pos).1 h1
      dsimp only [c_exp] at hmul_c; linarith
  let c₀ : ℝ := δ₀ / 2; have hc₀_pos : 0 < c₀ := half_pos hδ₀_pos
  refine extend_poly_bound_to_pos (p := 1 / (2 * q - 1)) (c := c₀ ^ (-(1 / (2 * q - 1))))
    (Real.rpow_pos_of_pos hc₀_pos _) (by omega : 1 ≤ 2 * K₁) fun k hk ↦ ?_
  have hkK₁ : K₁ ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  rcases eq_or_lt_of_le (hΨ_nn k (by omega)) with hk0 | hk_val_pos
  · change proximalAMValueGap f Q g zStar x y k ≤ _; rw [← hk0]
    exact mul_nonneg (Real.rpow_nonneg hc₀_pos.le _) (Real.rpow_nonneg hk_pos.le _)
  · have htel : ∀ m : ℕ, K₁ + m ≤ k →
        (m : ℝ) * δ₀ ≤ (Ψ (K₁ + m)) ^ (1 - 2 * q) - (Ψ K₁) ^ (1 - 2 * q) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hle
        have hgap := hstep_gap (K₁ + m) (Nat.le_add_right K₁ m)
          (hk_val_pos.trans_le (hΨ_anti (by omega) hle))
        have hih := ih (by omega)
        rw [show ((m + 1 : ℕ) : ℝ) * δ₀ = (m : ℝ) * δ₀ + δ₀ by push_cast; ring,
          show K₁ + (m + 1) = K₁ + m + 1 by omega]; linarith
    have hsum := htel (k - K₁) (by omega); rw [Nat.add_sub_of_le hkK₁] at hsum
    have hΨK₁_pos : 0 < (Ψ K₁) ^ (1 - 2 * q) :=
      Real.rpow_pos_of_pos (hk_val_pos.trans_le (hΨ_anti (by omega) hkK₁)) _
    have hk_half : (k : ℝ) / 2 ≤ ((k - K₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkK₁]; have : 2 * (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlower : c₀ * (k : ℝ) ≤ (Ψ k) ^ (1 - 2 * q) := by
      calc c₀ * (k : ℝ) = ((k : ℝ) / 2) * δ₀ := by dsimp [c₀]; ring
        _ ≤ ((k - K₁ : ℕ) : ℝ) * δ₀ := mul_le_mul_of_nonneg_right hk_half hδ₀_pos.le
        _ ≤ (Ψ k) ^ (1 - 2 * q) := by linarith
    have hinv : (Ψ k) ^ (2 * q - 1) ≤ (c₀ * (k : ℝ))⁻¹ := by
      rw [show 1 - 2 * q = -(2 * q - 1) by ring, Real.rpow_neg hk_val_pos.le] at hlower
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos hk_val_pos _) (mul_pos hc₀_pos hk_pos)).2 hlower
    have hrpow_le := Real.rpow_le_rpow (Real.rpow_pos_of_pos hk_val_pos _).le hinv
      (one_div_pos.2 h2q1_pos).le
    rw [← Real.rpow_mul hk_val_pos.le, mul_one_div_cancel h2q1_pos.ne', Real.rpow_one,
      ← Real.rpow_neg_one, ← Real.rpow_mul (mul_pos hc₀_pos hk_pos).le, neg_one_mul,
      Real.mul_rpow hc₀_pos.le hk_pos.le] at hrpow_le
    exact hrpow_le
/-- **Four-regime value-sequence convergence rates for proximal alternating minimization**. -/
theorem proximalAM_value_convergence_rates (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    (q = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      structuredCost f Q g (WithLp.toLp 2 (x k, y k)) = structuredCost f Q g zStar) ∧
    (q ∈ Set.Ioo 0 (1 / 2) →
      (∃ k₀ : ℕ, ∀ k ≥ k₀,
        structuredCost f Q g (WithLp.toLp 2 (x k, y k)) = structuredCost f Q g zStar) ∨
      ((∀ k ≥ 1, (structuredCost f Q g zStar).toReal <
          (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal) ∧
        Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
          (structuredCost f Q g zStar).toReal ∧
        Tendsto (fun k ↦
          ((structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1)))).toReal -
            (structuredCost f Q g zStar).toReal) /
          ((structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
            (structuredCost f Q g zStar).toReal)) atTop (𝓝 0))) ∧
    (q = 1 / 2 → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      Optimization.ConvergesQLinearlyTo
        (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
        (structuredCost f Q g zStar).toReal r) ∧
    (q ∈ Set.Ioo (1 / 2) 1 → ∃ γ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
        (structuredCost f Q g zStar).toReal ≤ γ * (k : ℝ) ^ (-(1 / (2 * q - 1)))) :=
  ⟨fun hq0 ↦
      let ⟨k₀, hk₀⟩ := proximalAM_value_finite_termination_of_zero hH hH1 hy₀ hseq hlim (hq0 ▸ hplk)
      ⟨k₀, fun k hk ↦ (hk₀ k hk).1⟩,
    fun hq_lt ↦ proximalAM_value_superlinear_or_finite_of_lt_half hH hH1 hy₀ hseq hlim hq_lt hplk,
    fun hq_half ↦ proximalAM_value_qLinear_of_half hH hH1 hy₀ hseq hlim (hq_half ▸ hplk),
    fun hq_gt ↦ proximalAM_value_sublinear_of_gt_half hH hH1 hy₀ hseq hlim hq_gt hplk⟩
end ValueConvergenceRates

/-! ### Iterate-Sequence Convergence Rates and Euclidean Specializations -/

section IterateConvergenceRates
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
  {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
  {zStar : WithLp 2 (E₁ × E₂)} {q : ℝ}
/-- **Two-step desingularized `PLK` step summability and finite-length tail bound**. -/
theorem proximalAM_two_step_kl_and_tail_bound (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    Summable (fun k ↦ ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖) ∧
      ∃ K₀ ≥ 2, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k ≥ K₀,
        ‖WithLp.toLp 2 (x k, y k) - zStar‖ ≤
          C₁ * (proximalAMValueGap f Q g zStar x y (k - 1)) ^ (1 / 2 : ℝ) +
            C₂ * (proximalAMValueGap f Q g zStar x y k) ^ (1 - q) := by
  obtain ⟨_, hΨ_lim, hΨ_nn, hΨ_dec, hΨ_anti, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨B, hB_pos, hB⟩ := exists_norm_proximalAMSubgradPair_le_of_tendsto hH hH1 hlim
  rcases hplk with ⟨hq, _, _, U, hU, η, hη, M, hM, hdes, hkl⟩
  have hr_plus : 0 < r_plus := hH1.2.2.1.trans hH1.2.2.2.1
  have h2r : (0 : ℝ) < 2 * r_plus := by positivity
  let z : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (x k, y k)
  let Ψ := proximalAMValueGap f Q g zStar x y; let ψ : ℝ → ℝ := fun t ↦ M * t ^ (1 - q)
  let d : ℕ → ℝ := fun k ↦ ‖z (k + 1) - z k‖; let ϑ : ℝ := 2 * r_plus * B
  have hϑ_pos : 0 < ϑ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((hlim.eventually hU).and (hΨ_lim.eventually (Iio_mem_nhds hη)))
  let K₀ : ℕ := max N₁ 2; have hK₀_ge2 : 2 ≤ K₀ := le_max_right N₁ 2
  have htwo_step : ∀ m ≥ K₀ - 1,
      2 * d (m + 1) ≤ d m + ϑ * (ψ (Ψ (m + 1)) - ψ (Ψ (m + 2))) := fun m hm ↦ by
    let j : ℕ := m + 1; have hj : K₀ ≤ j := by omega
    have hj2 : 2 ≤ j := hK₀_ge2.trans hj
    obtain ⟨hzU, hΨ_lt⟩ := hN₁ j ((le_max_left N₁ 2).trans hj)
    rcases eq_or_lt_of_le (hΨ_nn j (by omega)) with hj0 | hj_pos
    · have hj_0 : Ψ j = 0 := hj0.symm
      have hj1_0 : Ψ (j + 1) = 0 :=
        le_antisymm ((hΨ_anti (by omega) (Nat.le_succ j)).trans_eq hj_0)
          (hΨ_nn (j + 1) (by omega))
      have hsq0 : (1 / (2 * r_plus)) * d j ^ 2 ≤ 0 := by have h := hΨ_dec j (by omega); linarith
      have hdj0 : d j = 0 := sq_eq_zero_iff.1
        (le_antisymm (nonpos_of_mul_nonpos_right hsq0 (by positivity)) (sq_nonneg _))
      change 2 * d j ≤ d m + ϑ * (ψ (Ψ j) - ψ (Ψ (j + 1)))
      rw [hdj0, hj_0, hj1_0, sub_self, mul_zero, mul_zero, add_zero]; exact norm_nonneg _
    · have hval_mem : (structuredCost f Q g (z j)).toReal ∈
          Ioo (structuredCost f Q g zStar).toReal ((structuredCost f Q g zStar).toReal + η) := by
        have h1 : 0 < (structuredCost f Q g (z j)).toReal -
            (structuredCost f Q g zStar).toReal := hj_pos
        have h2 : (structuredCost f Q g (z j)).toReal -
            (structuredCost f Q g zStar).toReal < η := hΨ_lt
        exact ⟨by linarith, by linarith⟩
      let ξ :=
        InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂)) (proximalAMSubgradPair Q lam mu x y m)
      have hkl_j := hkl (z j) hzU (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _))
        (structuredCost_proximalAM_ne_top_of_pos hH1 hy₀ hseq (by omega)) hval_mem ξ
        (toDual_proximalAMSubgradPair_mem_limitingSubdiff hH hH1 hy₀ hseq m)
      have hξ_norm : ‖ξ‖ ≤ B * d m := (LinearIsometryEquiv.norm_map _ _).trans_le (hB m)
      have hderiv_pos : 0 < deriv ψ (Ψ j) := hdes.deriv_pos ⟨hj_pos, hΨ_lt⟩
      have h1_le : 1 ≤ deriv ψ (Ψ j) * (B * d m) :=
        hkl_j.trans (mul_le_mul_of_nonneg_left hξ_norm hderiv_pos.le)
      have htan : deriv ψ (Ψ j) * (Ψ j - Ψ (j + 1)) ≤ ψ (Ψ j) - ψ (Ψ (j + 1)) :=
        hdes.mul_sub_le_sub (hΨ_nn (j + 1) (by omega))
          (hΨ_anti (by omega) (Nat.le_succ j)) hΨ_lt hj_pos
      have hΔ_nn : 0 ≤ ψ (Ψ j) - ψ (Ψ (j + 1)) :=
        (mul_nonneg hderiv_pos.le (sub_nonneg.2 (hΨ_anti (by omega) (Nat.le_succ j)))).trans htan
      have hdj_sq : d j ^ 2 ≤ 2 * r_plus * (Ψ j - Ψ (j + 1)) := by
        have hmul := mul_le_mul_of_nonneg_left (hΨ_dec j (by omega)) h2r.le
        rwa [← mul_assoc, mul_one_div_cancel h2r.ne', one_mul] at hmul
      have hprod : d j ^ 2 ≤ (ϑ * (ψ (Ψ j) - ψ (Ψ (j + 1)))) * d m := by
        calc d j ^ 2 = 1 * d j ^ 2 := (one_mul _).symm
          _ ≤ (deriv ψ (Ψ j) * (B * d m)) * (2 * r_plus * (Ψ j - Ψ (j + 1))) :=
              mul_le_mul h1_le hdj_sq (sq_nonneg _)
                (mul_nonneg hderiv_pos.le (mul_nonneg hB_pos.le (norm_nonneg _)))
          _ = (2 * r_plus * B * d m) * (deriv ψ (Ψ j) * (Ψ j - Ψ (j + 1))) := by ring
          _ ≤ (2 * r_plus * B * d m) * (ψ (Ψ j) - ψ (Ψ (j + 1))) :=
              mul_le_mul_of_nonneg_left htan (by positivity)
          _ = (ϑ * (ψ (Ψ j) - ψ (Ψ (j + 1)))) * d m := by dsimp [ϑ]; ring
      change 2 * d j ≤ d m + ϑ * (ψ (Ψ j) - ψ (Ψ (j + 1)))
      have hsq : (2 * d j) ^ 2 ≤ (d m + ϑ * (ψ (Ψ j) - ψ (Ψ (j + 1)))) ^ 2 := by
        nlinarith [sq_nonneg (d m - ϑ * (ψ (Ψ j) - ψ (Ψ (j + 1))))]
      have hnn_rhs : 0 ≤ d m + ϑ * (ψ (Ψ j) - ψ (Ψ (j + 1))) :=
        add_nonneg (norm_nonneg _) (mul_nonneg hϑ_pos.le hΔ_nn)
      nlinarith [norm_nonneg (z (j + 1) - z j)]
  have hφ_nn : ∀ k ≥ K₀ - 1 + 1, 0 ≤ ψ (Ψ k) := fun k hk ↦
    mul_nonneg hM.le (Real.rpow_nonneg (hΨ_nn k (by omega)) _)
  have hsumm : Summable d := summable_of_two_step (d := d)
    (fun _ ↦ norm_nonneg _) hφ_nn hϑ_pos.le htwo_step
  let C₁ : ℝ := Real.sqrt (2 * r_plus); let C₂ : ℝ := ϑ * M
  refine ⟨hsumm, K₀, hK₀_ge2, C₁, Real.sqrt_pos.2 h2r, C₂, mul_pos hϑ_pos hM, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := hK₀_ge2.trans hk
  have hsum_k : ∀ N : ℕ, ∑ i ∈ Finset.range N, d (k + i) ≤ d (k - 1) + ϑ * ψ (Ψ k) := fun N ↦ by
    have hp := partial_sum_le_of_two_step (d := d) (fun _ ↦ norm_nonneg _) hφ_nn hϑ_pos.le htwo_step
      (show K₀ - 1 ≤ k - 1 by omega) N
    rw [show k - 1 + 1 = k by omega] at hp
    exact (le_of_eq (Finset.sum_congr rfl fun i _ ↦ congrArg d (by omega))).trans hp
  have hdist_N : ∀ N : ℕ, ‖z k - z (k + N)‖ ≤ ∑ i ∈ Finset.range N, d (k + i) := fun N ↦ by
    induction N with
    | zero => simp
    | succ n ih =>
      have htri : ‖z k - z (k + n + 1)‖ ≤ ‖z k - z (k + n)‖ + d (k + n) := by
        rw [show z k - z (k + n + 1) = (z k - z (k + n)) - (z (k + n + 1) - z (k + n)) by abel]
        exact norm_sub_le _ _
      rw [Finset.sum_range_succ, show k + (n + 1) = k + n + 1 by omega]; linarith
  have hzk_lim : Tendsto (fun N ↦ z (k + N)) atTop (𝓝 zStar) :=
    (hlim.comp (tendsto_add_atTop_nat k)).congr fun N ↦ by
      dsimp only [Function.comp_apply]; rw [Nat.add_comm]
  have htail_d : ‖z k - zStar‖ ≤ d (k - 1) + ϑ * ψ (Ψ k) :=
    le_of_tendsto (((tendsto_const_nhds (x := z k)).sub hzk_lim).norm)
      (Eventually.of_forall fun N ↦ (hdist_N N).trans (hsum_k N))
  have hdk1_sq : d (k - 1) ^ 2 ≤ 2 * r_plus * Ψ (k - 1) := by
    have hmul := mul_le_mul_of_nonneg_left (hΨ_dec (k - 1) (by omega)) h2r.le
    rw [← mul_assoc, mul_one_div_cancel h2r.ne', one_mul] at hmul
    have hsub : Ψ (k - 1) - Ψ (k - 1 + 1) ≤ Ψ (k - 1) := by
      rw [show k - 1 + 1 = k by omega]; linarith [hΨ_nn k (by omega)]
    exact hmul.trans (mul_le_mul_of_nonneg_left hsub h2r.le)
  have hdk1 : d (k - 1) ≤ C₁ * (Ψ (k - 1)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; have hsq := Real.sqrt_le_sqrt hdk1_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul h2r.le] at hsq
  calc ‖z k - zStar‖ ≤ d (k - 1) + ϑ * ψ (Ψ k) := htail_d
    _ ≤ C₁ * (Ψ (k - 1)) ^ (1 / 2 : ℝ) + C₂ * (Ψ k) ^ (1 - q) := by dsimp [C₂, ψ]; linarith

/-- **Finite termination of iterates for `q = 0`**. -/
theorem proximalAM_iterate_finite_termination_of_zero (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, WithLp.toLp 2 (x k, y k) = zStar := by
  obtain ⟨_, K₀, _, _, _, _, _, htail⟩ :=
    proximalAM_two_step_kl_and_tail_bound hH hH1 hy₀ hseq hlim hplk
  obtain ⟨k₁, hk₁⟩ := proximalAM_value_finite_termination_of_zero hH hH1 hy₀ hseq hlim hplk
  refine ⟨max K₀ (k₁ + 1), fun k hk ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk₁1 : k₁ + 1 ≤ k := (le_max_right _ _).trans hk
  have hle := htail k hkK₀
  dsimp only [proximalAMValueGap] at hle
  rw [sub_eq_zero.2 (hk₁ (k - 1) (by omega)).2, sub_eq_zero.2 (hk₁ k (by omega)).2, sub_zero,
    Real.rpow_one, mul_zero, add_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
    mul_zero] at hle
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
/-- **Unconditional R-superlinear convergence of iterates for `q ∈ (0, 1 / 2)`**. -/
theorem proximalAM_iterate_convergesRSuperlinearlyTo_of_lt_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hq : q ∈ Set.Ioo 0 (1 / 2)) (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    Optimization.ConvergesRSuperlinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) zStar := by
  obtain ⟨_, hΨ_lim, hΨ_nn, _, hΨ_anti, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨_, K₀, hK₀, C₁, hC₁, C₂, hC₂, htail⟩ :=
    proximalAM_two_step_kl_and_tail_bound hH hH1 hy₀ hseq hlim hplk
  have hrsup := (proximalAM_value_convergesQSuperlinearlyTo_of_lt_half
    hH hH1 hy₀ hseq hlim hq hplk).convergesRSuperlinearlyTo
  let Ψ := proximalAMValueGap f Q g zStar x y
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hΨ_lim.eventually (Iic_mem_nhds zero_lt_one))
  rw [Optimization.convergesRSuperlinearlyTo_iff_forall_eventually_le_pow]
  intro r hr
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((Optimization.convergesRSuperlinearlyTo_iff_forall_eventually_le_pow.1 hrsup)
      ((r / 2) ^ 2) (by positivity))
  let A : ℝ := (C₁ + C₂) / (r / 2)
  have hpow_lim : Tendsto (fun k : ℕ ↦ A * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul A
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (hpow_lim.eventually (Iic_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop (max (max K₀ (N₁ + 1)) (max (N₂ + 1) N₃))] with k hk
  have hkK₀ : K₀ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hkN₁ : N₁ + 1 ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hkN₂ : N₂ + 1 ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hkN₃ : N₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hk2 : 2 ≤ k := hK₀.trans hkK₀
  have hΨk_nn : 0 ≤ Ψ k := hΨ_nn k (by omega)
  have hΨk1_nn : 0 ≤ Ψ (k - 1) := hΨ_nn (k - 1) (by omega)
  have hrpow_cmp : (Ψ k) ^ (1 - q) ≤ (Ψ (k - 1)) ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hΨk_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith [hq.2] : 1 - q ≠ 0)]; exact Real.rpow_nonneg hΨk1_nn _
    · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hN₁ k (by omega)) (by linarith [hq.2])).trans
        (Real.rpow_le_rpow hpos.le (hΨ_anti (by omega) (Nat.sub_le k 1)) (by norm_num))
  have hval_pow : Ψ (k - 1) ≤ ((r / 2) ^ 2) ^ (k - 1) := by
    have h := hN₂ (k - 1) (by omega)
    rwa [Real.dist_eq, show (structuredCost f Q g (WithLp.toLp 2 (x (k - 1), y (k - 1)))).toReal -
      (structuredCost f Q g zStar).toReal = Ψ (k - 1) from rfl, abs_of_nonneg hΨk1_nn] at h
  have hsqrt_pow : (Ψ (k - 1)) ^ (1 / 2 : ℝ) ≤ (r / 2) ^ (k - 1) := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (Ψ (k - 1)) ≤ Real.sqrt (((r / 2) ^ 2) ^ (k - 1)) := Real.sqrt_le_sqrt hval_pow
      _ = Real.sqrt (((r / 2) ^ (k - 1)) ^ 2) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (r / 2) ^ (k - 1) := Real.sqrt_sq (pow_nonneg (by positivity) _)
  have hk_split : r ^ k = r * r ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hhalf_split : (1 / 2 : ℝ) ^ k = (1 / 2) * (1 / 2) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [dist_eq_norm]
  calc ‖WithLp.toLp 2 (x k, y k) - zStar‖
      ≤ C₁ * (Ψ (k - 1)) ^ (1 / 2 : ℝ) + C₂ * (Ψ k) ^ (1 - q) := htail k hkK₀
    _ ≤ (C₁ + C₂) * (Ψ (k - 1)) ^ (1 / 2 : ℝ) := by nlinarith
    _ ≤ (C₁ + C₂) * (r / 2) ^ (k - 1) := mul_le_mul_of_nonneg_left hsqrt_pow (by positivity)
    _ = (A * (1 / 2 : ℝ) ^ k) * r ^ k := by
        dsimp [A]; rw [hk_split, hhalf_split, show (r / 2) ^ (k - 1) =
          (1 / 2 : ℝ) ^ (k - 1) * r ^ (k - 1) by rw [← mul_pow]; ring]; field_simp [hr.ne']
    _ ≤ 1 * r ^ k := mul_le_mul_of_nonneg_right (hN₃ k hkN₃) (pow_nonneg hr.le k)
    _ = r ^ k := one_mul _
/-- **Finite termination or R-superlinear iterate convergence for `q ∈ (0, 1 / 2)`**. -/
theorem proximalAM_iterate_superlinear_or_finite_of_lt_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hq : q ∈ Set.Ioo 0 (1 / 2)) (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    (∃ k₀ : ℕ, ∀ k ≥ k₀, WithLp.toLp 2 (x k, y k) = zStar) ∨
      ((∀ k ≥ 1, WithLp.toLp 2 (x k, y k) ≠ zStar) ∧
        Optimization.ConvergesRSuperlinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) zStar) := by
  obtain ⟨_, _, hΨ_nn, _, hΨ_anti, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨_, K₀, _, _, _, _, _, htail⟩ :=
    proximalAM_two_step_kl_and_tail_bound hH hH1 hy₀ hseq hlim hplk
  by_cases hhit : ∃ k₁ ≥ 1, proximalAMValueGap f Q g zStar x y k₁ = 0
  · rcases hhit with ⟨k₁, hk₁1, hk₁0⟩
    refine Or.inl ⟨max K₀ (k₁ + 1), fun k hk ↦ ?_⟩
    have hkK₀ : K₀ ≤ k := (le_max_left _ _).trans hk
    have hk₁_le : k₁ + 1 ≤ k := (le_max_right _ _).trans hk
    have h0_prev : proximalAMValueGap f Q g zStar x y (k - 1) = 0 :=
      le_antisymm ((hΨ_anti hk₁1 (by omega)).trans_eq hk₁0) (hΨ_nn (k - 1) (by omega))
    have h0_cur : proximalAMValueGap f Q g zStar x y k = 0 :=
      le_antisymm ((hΨ_anti hk₁1 (by omega)).trans_eq hk₁0) (hΨ_nn k (by omega))
    have hle := htail k hkK₀
    rw [h0_prev, h0_cur, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.zero_rpow (by linarith [hq.2] : 1 - q ≠ 0), mul_zero, mul_zero, add_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  · push Not at hhit
    refine Or.inr ⟨fun k hk heq ↦ hhit k hk (by simp [proximalAMValueGap, heq]),
      proximalAM_iterate_convergesRSuperlinearlyTo_of_lt_half hH hH1 hy₀ hseq hlim hq hplk⟩
/-- **R-linear convergence of iterates for `q = 1 / 2`**. -/
theorem proximalAM_iterate_rLinear_of_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar (1 / 2)) :
    Optimization.ConvergesRLinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) zStar := by
  obtain ⟨_, _, hΨ_nn, _, hΨ_anti, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨_, K₀, hK₀, C₁, hC₁, C₂, hC₂, htail⟩ :=
    proximalAM_two_step_kl_and_tail_bound hH hH1 hy₀ hseq hlim hplk
  obtain ⟨_, _, hqlin⟩ := proximalAM_value_qLinear_of_half hH hH1 hy₀ hseq hlim hplk
  obtain ⟨μ, ⟨hμ0, hμ1⟩, M₀, hM₀, N₁, hN₁⟩ :=
    Optimization.convergesRLinearlyTo_iff.1 hqlin.convergesRLinearlyTo
  let ρ : ℝ := Real.sqrt μ; have hρ0 : 0 < ρ := Real.sqrt_pos.2 hμ0
  have hρ1 : ρ < 1 := by dsimp [ρ]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hμ0.le hμ1
  let C : ℝ := (C₁ + C₂) * Real.sqrt M₀ / ρ
  refine Optimization.convergesRLinearlyTo_of_eventually_le hρ0 hρ1 (C := C) ?_
  filter_upwards [eventually_ge_atTop (max K₀ (N₁ + 1))] with k hk
  have hkK₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hkN₁ : N₁ + 1 ≤ k := (le_max_right _ _).trans hk
  have hk2 : 2 ≤ k := hK₀.trans hkK₀
  let Ψ := proximalAMValueGap f Q g zStar x y
  have hΨk1_nn : 0 ≤ Ψ (k - 1) := hΨ_nn (k - 1) (by omega)
  have hΨk_nn : 0 ≤ Ψ k := hΨ_nn k (by omega)
  have hval : Ψ (k - 1) ≤ M₀ * μ ^ (k - 1) := by
    have h := hN₁ (k - 1) (by omega)
    rwa [Real.dist_eq, show (structuredCost f Q g (WithLp.toLp 2 (x (k - 1), y (k - 1)))).toReal -
      (structuredCost f Q g zStar).toReal = Ψ (k - 1) from rfl, abs_of_nonneg hΨk1_nn] at h
  have hsqrt_pow : ∀ n : ℕ, Real.sqrt (μ ^ n) = ρ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hμ0.le n), ih, pow_succ]
  have hsqrt_val : (Ψ (k - 1)) ^ (1 / 2 : ℝ) ≤ Real.sqrt M₀ * ρ ^ (k - 1) := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (Ψ (k - 1)) ≤ Real.sqrt (M₀ * μ ^ (k - 1)) := Real.sqrt_le_sqrt hval
      _ = Real.sqrt M₀ * Real.sqrt (μ ^ (k - 1)) := Real.sqrt_mul hM₀.le _
      _ = Real.sqrt M₀ * ρ ^ (k - 1) := by rw [hsqrt_pow]
  have hmon : (Ψ k) ^ (1 - (1 / 2 : ℝ)) ≤ (Ψ (k - 1)) ^ (1 / 2 : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    exact Real.rpow_le_rpow hΨk_nn (hΨ_anti (by omega) (Nat.sub_le k 1)) (by norm_num)
  have hpow_k : ρ ^ k = ρ * ρ ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [dist_eq_norm]
  calc ‖WithLp.toLp 2 (x k, y k) - zStar‖
      ≤ C₁ * (Ψ (k - 1)) ^ (1 / 2 : ℝ) + C₂ * (Ψ k) ^ (1 - (1 / 2 : ℝ)) := htail k hkK₀
    _ ≤ (C₁ + C₂) * (Ψ (k - 1)) ^ (1 / 2 : ℝ) := by nlinarith
    _ ≤ (C₁ + C₂) * (Real.sqrt M₀ * ρ ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_val (by positivity)
    _ = C * ρ ^ k := by dsimp [C]; rw [hpow_k]; field_simp [hρ0.ne']
/-- **Sublinear `O(k ^ (-(1 - q) / (2q - 1)))` iterate convergence rate for `q ∈ (1 / 2, 1)`**. -/
theorem proximalAM_iterate_sublinear_of_gt_half (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hq : q ∈ Set.Ioo (1 / 2) 1) (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      ‖WithLp.toLp 2 (x k, y k) - zStar‖ ≤ C * (k : ℝ) ^ (-((1 - q) / (2 * q - 1))) := by
  obtain ⟨_, hΨ_lim, hΨ_nn, _, hΨ_anti, _⟩ := proximalAMValueGap_basic hH hH1 hy₀ hseq hlim
  obtain ⟨_, K₀, hK₀, C₁, hC₁, C₂, hC₂, htail⟩ :=
    proximalAM_two_step_kl_and_tail_bound hH hH1 hy₀ hseq hlim hplk
  obtain ⟨γ₀, hγ₀_pos, hval_sub⟩ :=
    proximalAM_value_sublinear_of_gt_half hH hH1 hy₀ hseq hlim hq hplk
  let Ψ := proximalAMValueGap f Q g zStar x y
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hΨ_lim.eventually (Iic_mem_nhds zero_lt_one))
  let M₁ : ℕ := max K₀ (N₁ + 1)
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q1_pos : 0 < 2 * q - 1 := by linarith [hq.1]
  let c_tail : ℝ := (C₁ + C₂) * (γ₀ * (2 : ℝ) ^ (1 / (2 * q - 1))) ^ (1 - q)
  have hc_tail_pos : 0 < c_tail := mul_pos (add_pos hC₁ hC₂)
    (Real.rpow_pos_of_pos (mul_pos hγ₀_pos (Real.rpow_pos_of_pos two_pos _)) _)
  refine extend_poly_bound_to_pos hc_tail_pos (by omega : 1 ≤ M₁) fun k hk ↦ ?_
  have hkK₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hkN₁ : N₁ + 1 ≤ k := (le_max_right _ _).trans hk
  have hk2 : 2 ≤ k := hK₀.trans hkK₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hΨk1_nn : 0 ≤ Ψ (k - 1) := hΨ_nn (k - 1) (by omega)
  have hΨk_nn : 0 ≤ Ψ k := hΨ_nn k (by omega)
  have hhalf_le : (Ψ (k - 1)) ^ (1 / 2 : ℝ) ≤ (Ψ (k - 1)) ^ (1 - q) := by
    rcases eq_or_lt_of_le hΨk1_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.zero_rpow h1q_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos (hN₁ (k - 1) (by omega)) (by linarith [hq.1])
  have hk_le : (Ψ k) ^ (1 - q) ≤ (Ψ (k - 1)) ^ (1 - q) :=
    Real.rpow_le_rpow hΨk_nn (hΨ_anti (by omega) (Nat.sub_le k 1)) h1q_pos.le
  have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk1_rpow : ((k - 1 : ℕ) : ℝ) ^ (-(1 / (2 * q - 1))) ≤
      (2 : ℝ) ^ (1 / (2 * q - 1)) * (k : ℝ) ^ (-(1 / (2 * q - 1))) := by
    let p : ℝ := 1 / (2 * q - 1)
    have h := Real.rpow_le_rpow_of_nonpos (half_pos hk_pos) hk_half
      (neg_nonpos.2 (div_pos one_pos h2q1_pos).le)
    change ((k - 1 : ℕ) : ℝ) ^ (-p) ≤ ((k : ℝ) / 2) ^ (-p) at h
    rw [Real.div_rpow hk_pos.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm] at h
    exact h
  have hΨk1_bound : Ψ (k - 1) ≤
      (γ₀ * (2 : ℝ) ^ (1 / (2 * q - 1))) * (k : ℝ) ^ (-(1 / (2 * q - 1))) :=
    (hval_sub (k - 1) (by omega)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk1_rpow hγ₀_pos.le)
  have hrpow_bound : (Ψ (k - 1)) ^ (1 - q) ≤
      (γ₀ * (2 : ℝ) ^ (1 / (2 * q - 1))) ^ (1 - q) *
        (k : ℝ) ^ (-((1 - q) / (2 * q - 1))) := by
    have h := Real.rpow_le_rpow hΨk1_nn hΨk1_bound h1q_pos.le
    rw [Real.mul_rpow (mul_pos hγ₀_pos (Real.rpow_pos_of_pos two_pos _)).le
      (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le,
      show -(1 / (2 * q - 1)) * (1 - q) = -((1 - q) / (2 * q - 1)) by ring] at h
    exact h
  calc ‖WithLp.toLp 2 (x k, y k) - zStar‖
      ≤ C₁ * (Ψ (k - 1)) ^ (1 / 2 : ℝ) + C₂ * (Ψ k) ^ (1 - q) := htail k hkK₀
    _ ≤ (C₁ + C₂) * (Ψ (k - 1)) ^ (1 - q) := by nlinarith
    _ ≤ c_tail * (k : ℝ) ^ (-((1 - q) / (2 * q - 1))) := by
        dsimp [c_tail]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hrpow_bound (add_pos hC₁ hC₂).le
/-- **Four-regime iterate-sequence convergence rates for proximal alternating minimization**. -/
theorem proximalAM_iterate_convergence_rates (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    (q = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, WithLp.toLp 2 (x k, y k) = zStar) ∧
    (q ∈ Set.Ioo 0 (1 / 2) →
      (∃ k₀ : ℕ, ∀ k ≥ k₀, WithLp.toLp 2 (x k, y k) = zStar) ∨
        ((∀ k ≥ 1, WithLp.toLp 2 (x k, y k) ≠ zStar) ∧
          Optimization.ConvergesRSuperlinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) zStar)) ∧
    (q = 1 / 2 →
      Optimization.ConvergesRLinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) zStar) ∧
    (q ∈ Set.Ioo (1 / 2) 1 → ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      ‖WithLp.toLp 2 (x k, y k) - zStar‖ ≤ C * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) :=
  ⟨fun hq0 ↦ proximalAM_iterate_finite_termination_of_zero hH hH1 hy₀ hseq hlim (hq0 ▸ hplk),
    fun hq_lt ↦ proximalAM_iterate_superlinear_or_finite_of_lt_half hH hH1 hy₀ hseq hlim hq_lt hplk,
    fun hq_half ↦ proximalAM_iterate_rLinear_of_half hH hH1 hy₀ hseq hlim (hq_half ▸ hplk),
    fun hq_gt ↦ proximalAM_iterate_sublinear_of_gt_half hH hH1 hy₀ hseq hlim hq_gt hplk⟩

end IterateConvergenceRates

section EuclideanSpecializations

/-- **Euclidean specialization of the four-regime value-sequence convergence rates** on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. -/
theorem proximalAM_value_convergence_rates_euclidean {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EReal} {y₀ : EuclideanSpace ℝ (Fin m)}
    {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} {q : ℝ}
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    (q = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      structuredCost f Q g (WithLp.toLp 2 (x k, y k)) = structuredCost f Q g zStar) ∧
    (q ∈ Set.Ioo 0 (1 / 2) →
      (∃ k₀ : ℕ, ∀ k ≥ k₀,
        structuredCost f Q g (WithLp.toLp 2 (x k, y k)) = structuredCost f Q g zStar) ∨
      ((∀ k ≥ 1, (structuredCost f Q g zStar).toReal <
          (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal) ∧
        Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
          (structuredCost f Q g zStar).toReal ∧
        Tendsto (fun k ↦
          ((structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1)))).toReal -
            (structuredCost f Q g zStar).toReal) /
          ((structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
            (structuredCost f Q g zStar).toReal)) atTop (𝓝 0))) ∧
    (q = 1 / 2 → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      Optimization.ConvergesQLinearlyTo
        (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
        (structuredCost f Q g zStar).toReal r) ∧
    (q ∈ Set.Ioo (1 / 2) 1 → ∃ γ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal -
        (structuredCost f Q g zStar).toReal ≤ γ * (k : ℝ) ^ (-(1 / (2 * q - 1)))) :=
  proximalAM_value_convergence_rates hH hH1 hy₀ hseq hlim hplk
/-- **Euclidean specialization of the four-regime iterate-sequence convergence rates** on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. -/
theorem proximalAM_iterate_convergence_rates_euclidean {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EReal} {y₀ : EuclideanSpace ℝ (Fin m)}
    {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin m)}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} {q : ℝ}
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (hy₀ : y 0 = y₀)
    (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar))
    (hplk : HasExponentPLKAt (structuredCost f Q g) zStar q) :
    (q = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, WithLp.toLp 2 (x k, y k) = zStar) ∧
    (q ∈ Set.Ioo 0 (1 / 2) →
      (∃ k₀ : ℕ, ∀ k ≥ k₀, WithLp.toLp 2 (x k, y k) = zStar) ∨
        ((∀ k ≥ 1, WithLp.toLp 2 (x k, y k) ≠ zStar) ∧
          Optimization.ConvergesRSuperlinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) zStar)) ∧
    (q = 1 / 2 →
      Optimization.ConvergesRLinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) zStar) ∧
    (q ∈ Set.Ioo (1 / 2) 1 → ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      ‖WithLp.toLp 2 (x k, y k) - zStar‖ ≤ C * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) :=
  proximalAM_iterate_convergence_rates hH hH1 hy₀ hseq hlim hplk

end EuclideanSpecializations

/-! ### Coupled Non-Quadratic Low-Exponent Joint Non-Vacuity Witness -/

section CoupledLowExponentWitness

private def signedSqrt (t : ℝ) : ℝ := if 0 ≤ t then Real.sqrt t else -Real.sqrt (-t)
private def absPow32 (t : ℝ) : ℝ := |t| ^ (3 / 2 : ℝ)

private lemma signedSqrt_sq (t : ℝ) : (signedSqrt t) ^ 2 = |t| := by
  dsimp [signedSqrt]; split_ifs with h
  · rw [Real.sq_sqrt h, abs_of_nonneg h]
  · rw [neg_sq, Real.sq_sqrt (by linarith), abs_of_neg (by linarith)]

private lemma mul_sub_signedSqrt_nonneg (a b : ℝ) :
    0 ≤ (a - b) * (signedSqrt a - signedSqrt b) := by
  have hmono : Monotone signedSqrt := fun u v huv ↦ by
    dsimp [signedSqrt]; split_ifs with hu hv hv
    · exact Real.sqrt_le_sqrt huv
    · linarith
    · linarith [Real.sqrt_nonneg (-u), Real.sqrt_nonneg v]
    · linarith [Real.sqrt_le_sqrt (show -v ≤ -u by linarith)]
  rcases le_total b a with h | h
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hmono h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hmono h))

private lemma hasDerivAt_absPow32 (t : ℝ) :
    HasDerivAt absPow32 ((3 / 2 : ℝ) * signedSqrt t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : absPow32 =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ (3 / 2 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ by dsimp [absPow32]; rw [abs_of_neg hs]
    have hd := ((Real.hasDerivAt_rpow_const (x := -t) (p := 3 / 2)
      (Or.inl (neg_pos.2 ht).ne')).comp t (hasDerivAt_neg t)).congr_of_eventuallyEq heq
    convert hd using 1; dsimp [signedSqrt]; split_ifs with h
    · linarith
    · rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, Real.sqrt_eq_rpow]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : absPow32 0 = 0 := by dsimp [absPow32]; rw [abs_zero, Real.zero_rpow (by norm_num)]
    have hs0 : signedSqrt 0 = 0 := by simp [signedSqrt]
    rw [h0, hs0, mul_zero]
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ Real.sqrt |h|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hp : 0 < |h| := abs_pos.2 hh
      dsimp [absPow32]
      rw [zero_add, sub_zero, abs_mul, abs_inv,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hp, Real.rpow_one,
        abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hp _)), ← mul_assoc,
        inv_mul_cancel₀ hp.ne', one_mul, Real.sqrt_eq_rpow]
    · have hc : Continuous (fun h : ℝ ↦ Real.sqrt |h|) := Real.continuous_sqrt.comp continuous_abs
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · have heq : absPow32 =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (3 / 2 : ℝ) :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by dsimp [absPow32]; rw [abs_of_pos hs]
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := 3 / 2)
      (Or.inl ht.ne')).congr_of_eventuallyEq heq
    convert hd using 1; dsimp [signedSqrt]; split_ifs with h
    · rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, Real.sqrt_eq_rpow]
    · linarith

private lemma contDiff_absPow32 : ContDiff ℝ 1 absPow32 := by
  rw [← contDiffOn_univ, show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_univ]
  refine ⟨fun t _ ↦ (hasDerivAt_absPow32 t).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero,
    show deriv absPow32 = fun t ↦ (3 / 2 : ℝ) * signedSqrt t from
      funext fun t ↦ (hasDerivAt_absPow32 t).deriv]
  refine (continuous_const.mul (Continuous.if_le Real.continuous_sqrt
    (Real.continuous_sqrt.comp continuous_neg).neg continuous_const continuous_id
    fun x hx ↦ ?_)).continuousOn
  subst hx; simp
/-- **Coupled non-quadratic low-exponent joint non-vacuity theorem**: the genuinely non-separable
coupled `C¹` objective `L(x, y) = |x| ^ (3 / 2) + (x - y) ^ 2 + |y| ^ (3 / 2)` on
`WithLp 2 (ℝ × ℝ)` initialized at `(1, 0)` satisfies `(ℋ)`, `(ℋ₁)`, boundedness, unique
`M`-stationarity at `0`, `HasLowerExponentPLKAt` with exponent `q = 1 / 3 ∈ (0, 1 / 2)`, global
finite-length convergence to `0`, Q-superlinear value convergence, and R-superlinear iterate
convergence. -/
theorem exists_coupled_lowExponent_superlinear_proximalAM :
    ∃ (f : ℝ → EReal) (Q : WithLp 2 (ℝ × ℝ) → ℝ) (g : ℝ → EReal)
      (r_minus r_plus : ℝ) (lam mu : ℕ → ℝ) (x y : ℕ → ℝ),
      HasStandingAssumptions f Q g ∧ HasInitialStepAssumptions f Q g 0 r_minus r_plus lam mu ∧
      (∃ u₁ u₂ v₁ v₂ : ℝ, Q (WithLp.toLp 2 (u₁, v₁)) + Q (WithLp.toLp 2 (u₂, v₂)) ≠
        Q (WithLp.toLp 2 (u₁, v₂)) + Q (WithLp.toLp 2 (u₂, v₁))) ∧
      x 0 = 1 ∧ y 0 = 0 ∧
      structuredCost f Q g (WithLp.toLp 2 (x 0, y 0)) ≠ structuredCost f Q g 0 ∧
      IsProximalAMSeq f Q g lam mu x y ∧
      Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k, y k)) ∧
      HasLowerExponentPLKAt (structuredCost f Q g) 0 (1 / 3) ∧
      (∀ z : WithLp 2 (ℝ × ℝ), (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (structuredCost f Q g) z ↔ z = 0) ∧
      Summable (fun k ↦ ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖) ∧
      Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 0) ∧
      Optimization.ConvergesQSuperlinearlyTo
        (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
        (structuredCost f Q g 0).toReal ∧
      Optimization.ConvergesRSuperlinearlyTo (fun k ↦ WithLp.toLp 2 (x k, y k)) 0 := by
  let E := WithLp 2 (ℝ × ℝ)
  let e₁ : E →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (1, 0))
  let e₂ : E →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (0, 1))
  let ℓ : E →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (1, -1))
  have he₁ : ∀ z : E, e₁ z = z.fst := fun z ↦ by dsimp [e₁]; rw [WithLp.prod_inner_apply]; simp
  have he₂ : ∀ z : E, e₂ z = z.snd := fun z ↦ by dsimp [e₂]; rw [WithLp.prod_inner_apply]; simp
  have hℓ : ∀ z : E, ℓ z = z.fst - z.snd := fun z ↦ by
    dsimp [ℓ]; rw [WithLp.prod_inner_apply]; simp; ring
  let f : ℝ → EReal := fun u ↦ (absPow32 u : EReal)
  let Q : E → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  let Lr : E → ℝ := fun z ↦ absPow32 z.fst + (z.fst - z.snd) ^ 2 + absPow32 z.snd
  have hL_eq : structuredCost f Q f = fun z ↦ (Lr z : EReal) := by funext z; simp [f, Q, Lr]
  have hf_nn : ∀ u, 0 ≤ absPow32 u := fun u ↦ Real.rpow_nonneg (abs_nonneg u) _
  have hQ_eq : Q = fun z ↦ (ℓ z) ^ 2 := by ext z; simp [Q, hℓ]
  have hQ_fderiv : fderiv ℝ Q =
      (2 : ℝ) • (ContinuousLinearMap.smulRightL ℝ E ℝ ℓ).comp ℓ := by
    ext z v; rw [hQ_eq, (ℓ.hasFDerivAt.pow 2).fderiv]; simp; ring
  have hf_lsc : LowerSemicontinuous f :=
    (EReal.continuous_coe_iff.2 contDiff_absPow32.continuous).lowerSemicontinuous
  have hH : HasStandingAssumptions f Q f :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, hf_lsc,
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, hf_lsc,
      hQ_eq ▸ (contDiff_id.pow 2).comp ℓ.contDiff, fun _ ↦
        ⟨‖(2 : ℝ) • (ContinuousLinearMap.smulRightL ℝ E ℝ ℓ).comp ℓ‖₊,
          hQ_fderiv ▸ ((2 : ℝ) • (ContinuousLinearMap.smulRightL ℝ E ℝ ℓ).comp ℓ
            ).lipschitzWith.lipschitzOnWith⟩⟩
  have hH1 : HasInitialStepAssumptions f Q f 0 (1 / 2) 2 (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨⟨0, fun z ↦ ?_⟩, ⟨fun u ↦ ?_, 0, ?_⟩, by norm_num, by norm_num,
      fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    · rw [hL_eq]; change ((0 : ℝ) : EReal) ≤ (Lr z : EReal)
      rw [EReal.coe_le_coe_iff]; exact add_nonneg (add_nonneg (hf_nn _) (sq_nonneg _)) (hf_nn _)
    · rw [hL_eq]; exact EReal.coe_ne_bot _
    · rw [hL_eq]; exact EReal.coe_ne_top _
  obtain ⟨x, y, hx0, hy0, hseq⟩ := exists_isProximalAMSeq hH hH1 1
  have hLr_cd : ContDiff ℝ 1 Lr := by
    have heq : Lr = fun z ↦ absPow32 (e₁ z) + (ℓ z) ^ 2 + absPow32 (e₂ z) := by
      ext z; simp [Lr, he₁, he₂, hℓ]
    exact heq ▸ ((contDiff_absPow32.comp e₁.contDiff).add
      ((contDiff_id.pow 2).comp ℓ.contDiff)).add (contDiff_absPow32.comp e₂.contDiff)
  have hLr_grad : ∀ z : E, fderiv ℝ Lr z = InnerProductSpace.toDual ℝ E
      (WithLp.toLp 2 ((3 / 2 : ℝ) * signedSqrt z.fst + 2 * (z.fst - z.snd),
        (3 / 2 : ℝ) * signedSqrt z.snd - 2 * (z.fst - z.snd))) := fun z ↦ by
    have heq : Lr = (absPow32 ∘ ⇑e₁) + (fun w ↦ ℓ w ^ 2) + (absPow32 ∘ ⇑e₂) := by
      ext w; simp [Lr, he₁, he₂, hℓ]
    have hfd := (((hasDerivAt_absPow32 (e₁ z)).comp_hasFDerivAt z e₁.hasFDerivAt).add
      (ℓ.hasFDerivAt.pow 2)).add ((hasDerivAt_absPow32 (e₂ z)).comp_hasFDerivAt z e₂.hasFDerivAt)
    rw [heq, hfd.fderiv]; ext v
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, he₁, he₂, hℓ,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [WithLp.prod_inner_apply]; simp; ring
  have hnorm_sq_z : ∀ z : E, ‖z‖ ^ 2 = z.fst ^ 2 + z.snd ^ 2 := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp [sq]
  have hgrad_lb : ∀ z : E, |z.fst| + |z.snd| ≤ ‖fderiv ℝ Lr z‖ ^ 2 := fun z ↦ by
    rw [hLr_grad z, LinearIsometryEquiv.norm_map, hnorm_sq_z]
    dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [signedSqrt_sq z.fst, signedSqrt_sq z.snd, mul_sub_signedSqrt_nonneg z.fst z.snd,
      sq_nonneg (z.fst - z.snd), abs_nonneg z.fst, abs_nonneg z.snd]
  have hcrit : ∀ z : E,
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (structuredCost f Q f) z ↔ z = 0 := by
    intro z
    rw [hL_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hLr_cd.contDiffAt,
      Set.mem_singleton_iff, eq_comm]
    refine ⟨fun h0 ↦ ?_, fun hz ↦ ?_⟩
    · have h := hgrad_lb z; rw [h0, norm_zero] at h
      have hu : z.fst = 0 := abs_eq_zero.1 (by linarith [abs_nonneg z.fst, abs_nonneg z.snd])
      have hv : z.snd = 0 := abs_eq_zero.1 (by linarith [abs_nonneg z.fst, abs_nonneg z.snd])
      exact (WithLp.ofLp_injective 2) (Prod.ext hu hv)
    · subst hz; rw [hLr_grad]; ext v
      have h0_lp : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
      simp [signedSqrt, h0_lp]
  have hLr0 : Lr 0 = 0 := by
    dsimp [Lr, absPow32]; simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hplk_low : HasLowerExponentPLKAt (structuredCost f Q f) 0 (1 / 3) := by
    refine ⟨⟨by norm_num, by norm_num⟩, hasExponentPLKAt_iff_exists_rpow_le_norm.2
      ⟨⟨by norm_num, by norm_num⟩, by rw [hL_eq]; exact EReal.coe_ne_bot _,
        by rw [hL_eq]; exact EReal.coe_ne_top _, Metric.ball 0 (1 / 2),
        Metric.ball_mem_nhds 0 (by norm_num), 1, zero_lt_one, 1 / 2, by norm_num,
        fun z hz _ _ _ ξ hξ ↦ ?_⟩⟩
    rw [hL_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hLr_cd.contDiffAt,
      Set.mem_singleton_iff] at hξ
    subst hξ; rw [hL_eq, EReal.toReal_coe, EReal.toReal_coe, hLr0, sub_zero]
    have hz_lt : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hns := hnorm_sq_z z
    have hfst_le : |z.fst| ≤ ‖z‖ := by
      nlinarith [sq_abs z.fst, sq_nonneg z.snd, abs_nonneg z.fst, norm_nonneg z]
    have hsnd_le : |z.snd| ≤ ‖z‖ := by
      nlinarith [sq_abs z.snd, sq_nonneg z.fst, abs_nonneg z.snd, norm_nonneg z]
    let S : ℝ := |z.fst| + |z.snd|
    have hS_nn : 0 ≤ S := by positivity
    have hS_le1 : S ≤ 1 := by dsimp [S]; linarith
    have hdiff_sq : (z.fst - z.snd) ^ 2 ≤ S ^ (3 / 2 : ℝ) := by
      have hsq : (z.fst - z.snd) ^ 2 ≤ S ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub z.fst z.snd) 2
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · rw [← hS0] at hsq ⊢; rw [Real.zero_rpow (by norm_num)]; linarith
      · exact hsq.trans ((Real.rpow_natCast S 2).symm ▸
          Real.rpow_le_rpow_of_exponent_ge hS_pos hS_le1 (by norm_num))
    have hLr_le : Lr z ≤ (2 * ‖fderiv ℝ Lr z‖) ^ 3 := by
      have h1 : absPow32 z.fst ≤ S ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) (by dsimp [S]; linarith [abs_nonneg z.snd]) (by norm_num)
      have h2 : absPow32 z.snd ≤ S ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) (by dsimp [S]; linarith [abs_nonneg z.fst]) (by norm_num)
      have hS_rpow : S ^ (3 / 2 : ℝ) ≤ ‖fderiv ℝ Lr z‖ ^ 3 := by
        calc S ^ (3 / 2 : ℝ) ≤ (‖fderiv ℝ Lr z‖ ^ 2) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow hS_nn (hgrad_lb z) (by norm_num)
          _ = ‖fderiv ℝ Lr z‖ ^ 3 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
                show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [Lr]; nlinarith [pow_nonneg (norm_nonneg (fderiv ℝ Lr z)) 3]
    have hLr_nn : 0 ≤ Lr z := add_nonneg (add_nonneg (hf_nn _) (sq_nonneg _)) (hf_nn _)
    have hrpow3 := Real.rpow_le_rpow hLr_nn hLr_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrpow3
    linarith
  let z : ℕ → E := fun k ↦ WithLp.toLp 2 (x k, y k)
  have hbdd : Bornology.IsBounded (Set.range z) := by
    let B₀ : ℝ := max 1 (Lr (z 1))
    have hB₀_ge1 : 1 ≤ B₀ := le_max_left _ _
    have hanti := antitone_structuredCost_toReal_succ hH hH1 hy0 hseq
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 2 * B₀ ^ (2 / 3 : ℝ))).subset ?_
    rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hsq : ‖z 0‖ ^ 2 = 1 := by rw [hnorm_sq_z]; dsimp [z]; rw [hx0, hy0]; ring
      have h0 : ‖z 0‖ = 1 := by nlinarith [norm_nonneg (z 0)]
      linarith [Real.one_le_rpow hB₀_ge1 (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    · have hLr_k : Lr (z k) ≤ B₀ := by
        have hle := hanti (Nat.zero_le (k - 1))
        dsimp only at hle
        rw [show k - 1 + 1 = k by omega, zero_add, hL_eq, EReal.toReal_coe, EReal.toReal_coe] at hle
        exact hle.trans (le_max_right _ _)
      have hcoord : ∀ t : ℝ, absPow32 t ≤ B₀ → |t| ≤ B₀ ^ (2 / 3 : ℝ) := fun t ht ↦ by
        have h := Real.rpow_le_rpow (hf_nn t) ht (by norm_num : (0 : ℝ) ≤ 2 / 3)
        dsimp only [absPow32] at h
        rwa [← Real.rpow_mul (abs_nonneg t), show (3 / 2 : ℝ) * (2 / 3) = 1 by ring,
          Real.rpow_one] at h
      have hx_le := hcoord (x k)
        (by dsimp [Lr, z] at hLr_k; linarith [sq_nonneg (x k - y k), hf_nn (y k)])
      have hy_le := hcoord (y k)
        (by dsimp [Lr, z] at hLr_k; linarith [sq_nonneg (x k - y k), hf_nn (x k)])
      have hsq : ‖z k‖ ^ 2 ≤ (2 * B₀ ^ (2 / 3 : ℝ)) ^ 2 := by
        rw [hnorm_sq_z]; dsimp [z]
        nlinarith [sq_abs (x k), sq_abs (y k), abs_nonneg (x k), abs_nonneg (y k)]
      nlinarith [norm_nonneg (z k), Real.rpow_nonneg (zero_le_one.trans hB₀_ge1) (2 / 3 : ℝ)]
  have hΩ_plk :
      ∀ w ∈ PaperLib.Optimization.omegaLimitSet z,
        HasBasicPLKAt (structuredCost f Q f) w := by
    intro w hw
    obtain ⟨σ, hσ_mono, hσ_lim⟩ :=
      PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hw
    obtain ⟨_, hw0, _, _⟩ := proximalAM_clusterPt_stationarity_and_tendsto_toReal
      hH hH1 hy0 hseq hσ_mono.tendsto_atTop hσ_lim
    exact (hcrit w).1 hw0 ▸ hplk_low.2.hasBasicPLKAt
  obtain ⟨hsumm, zStar, hz_lim, hz0⟩ :=
    summable_and_tendsto_proximalAM_of_hasBasicPLKAt hH hH1 hy0 hseq hbdd hΩ_plk
  rw [(hcrit zStar).1 hz0] at hz_lim
  refine ⟨f, Q, f, 1 / 2, 2, fun _ ↦ 1, fun _ ↦ 1, x, y, hH, hH1,
    ⟨0, 1, 0, 1, by dsimp [Q]; norm_num⟩, hx0, hy0, ?_, hseq, hbdd, hplk_low, hcrit, hsumm,
    hz_lim, proximalAM_value_convergesQSuperlinearlyTo_of_lt_half hH hH1 hy0 hseq hz_lim
      hplk_low.1 hplk_low.2,
    proximalAM_iterate_convergesRSuperlinearlyTo_of_lt_half hH hH1 hy0 hseq hz_lim
      hplk_low.1 hplk_low.2⟩
  rw [hL_eq, ne_eq, EReal.coe_eq_coe_iff, hLr0, hx0, hy0]
  dsimp [Lr, absPow32]; rw [abs_one, abs_zero, Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

end CoupledLowExponentWitness

end Papers.arxiv_2601_22850
end
