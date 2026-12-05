module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Zhengyi Wang, Leila Zerrouki,
   Daniel Delahaye, "Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework
   to Counter Regulation Cascading in Pre-tactical Air Traffic Flow Management",
   arXiv:2604.19641v1, https://arxiv.org/abs/2604.19641v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19641.RegularizedPolicy
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Sample Concentration and Anytime Sample Complexity for Regulation Zero 2

Formalizes the finite-sample $L^\infty$ policy estimation analysis for the hierarchical
Kullback–Leibler regularized Monte Carlo tree search policy in Hoang, Wang, Zerrouki, and
Delahaye, *Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework to Counter
Regulation Cascading in Pre-tactical Air Traffic Flow Management* (`arXiv:2604.19641v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_19641.abs_factoredPolicy_sub_le`,
  `Papers.arxiv_2604_19641.norm_factoredPolicy_sub_le`: pointwise and supremum-norm decomposition
  of the joint hotspot-proposal policy estimation error into outer hotspot error plus worst-case
  inner conditional proposal error.
- `Papers.arxiv_2604_19641.revKLTrackScore`, `Papers.arxiv_2604_19641.IsRevKLTrackingRun`,
  `Papers.arxiv_2604_19641.revKLTrackCounts`,
  `Papers.arxiv_2604_19641.isRevKLTrackingRun_revKLTrackCounts`,
  `Papers.arxiv_2604_19641.sum_isRevKLTrackingRun`,
  `Papers.arxiv_2604_19641.isRevKLTrackingRun_count_le`,
  `Papers.arxiv_2604_19641.inner_revKL_tracking_bound`: deterministic reversed-KL coordinate
  tracking dynamics, canonical trajectory witness, visit-count upper-bound invariant, and the
  $(|R| - 1) / (|R| + n)$ supremum-norm convergence bound for the Laplace-smoothed visit policy.
- `Papers.arxiv_2604_19641.rootGateCount`, `Papers.arxiv_2604_19641.sum_rootGateCount`,
  `Papers.arxiv_2604_19641.empiricalHotspotPMF`,
  `Papers.arxiv_2604_19641.outer_hotspot_hoeffding_bound`: root hotspot visit counts, empirical
  root hotspot distribution, and high-probability $L^\infty$ concentration via Hoeffding's
  sub-Gaussian inequality and a finite union bound.
- `Papers.arxiv_2604_19641.anytime_sample_complexity_bound`,
  `Papers.arxiv_2604_19641.exists_anytime_sample_complexity_model`: anytime high-probability
  $L^\infty$ sample complexity bound for the joint empirical Regulation Zero policy relative to the
  closed-form regularized target policy, together with an explicit product-measure instantiation
  matching the Regulation Zero hyperparameter regime.

## Source correspondence

- Appendix A.2: `abs_factoredPolicy_sub_le`,
  `norm_factoredPolicy_sub_le`.
- Appendix A.2: `revKLTrackScore`, `IsRevKLTrackingRun`,
  `revKLTrackCounts`, `isRevKLTrackingRun_revKLTrackCounts`, `sum_isRevKLTrackingRun`,
  `isRevKLTrackingRun_count_le`, `inner_revKL_tracking_bound`.
- Appendix A.2: `rootGateCount`, `sum_rootGateCount`,
  `empiricalHotspotPMF`, `outer_hotspot_hoeffding_bound`.
- Appendix A.2 and Section IV-A:
  `anytime_sample_complexity_bound`, `exists_anytime_sample_complexity_model`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_19641

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Joint Factored Policy $L^\infty$ Reduction -/

/-- Pointwise triangle-inequality reduction bounding the joint factored policy discrepancy
$|\hat{\pi}(h, r) - \bar{\pi}(h, r)|$ by the sum of the outer hotspot discrepancy
$|\hat{\pi}_H(h) - \bar{\pi}_H(h)|$ and the inner proposal discrepancy
$|\hat{\pi}_R(r \mid h) - \bar{\pi}_R(r \mid h)|$. -/
theorem abs_factoredPolicy_sub_le {H R : Type*} (πH_hat πH_bar : PMF H)
    (πR_hat πR_bar : H → PMF R) (h : H) (r : R) :
    |(factoredPolicy πH_hat πR_hat (h, r)).toReal -
        (factoredPolicy πH_bar πR_bar (h, r)).toReal| ≤
      |(πH_hat h).toReal - (πH_bar h).toReal| +
        |(πR_hat h r).toReal - (πR_bar h r).toReal| := by
  rw [toReal_factoredPolicy_apply, toReal_factoredPolicy_apply]
  have hb₁_nn : 0 ≤ (πR_hat h r).toReal := ENNReal.toReal_nonneg
  have hb₁_le : (πR_hat h r).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((πR_hat h).coe_le_one r)
  have ha₂_nn : 0 ≤ (πH_bar h).toReal := ENNReal.toReal_nonneg
  have ha₂_le : (πH_bar h).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (πH_bar.coe_le_one h)
  have hsplit :
      (πH_hat h).toReal * (πR_hat h r).toReal - (πH_bar h).toReal * (πR_bar h r).toReal =
        ((πH_hat h).toReal - (πH_bar h).toReal) * (πR_hat h r).toReal +
          (πH_bar h).toReal * ((πR_hat h r).toReal - (πR_bar h r).toReal) := by ring
  rw [hsplit]
  calc
    |((πH_hat h).toReal - (πH_bar h).toReal) * (πR_hat h r).toReal +
        (πH_bar h).toReal * ((πR_hat h r).toReal - (πR_bar h r).toReal)|
      ≤ |((πH_hat h).toReal - (πH_bar h).toReal) * (πR_hat h r).toReal| +
          |(πH_bar h).toReal * ((πR_hat h r).toReal - (πR_bar h r).toReal)| :=
      abs_add_le _ _
    _ = |(πH_hat h).toReal - (πH_bar h).toReal| * (πR_hat h r).toReal +
          (πH_bar h).toReal * |(πR_hat h r).toReal - (πR_bar h r).toReal| := by
      rw [abs_mul, abs_of_nonneg hb₁_nn, abs_mul, abs_of_nonneg ha₂_nn]
    _ ≤ |(πH_hat h).toReal - (πH_bar h).toReal| * 1 +
          1 * |(πR_hat h r).toReal - (πR_bar h r).toReal| :=
      add_le_add (mul_le_mul_of_nonneg_left hb₁_le (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha₂_le (abs_nonneg _))
    _ = |(πH_hat h).toReal - (πH_bar h).toReal| +
          |(πR_hat h r).toReal - (πR_bar h r).toReal| := by ring

/-- Supremum-norm ($L^\infty$) reduction bounding $\|\hat{\pi} - \bar{\pi}\|_\infty$ on `H × R` by
$\|\hat{\pi}_H - \bar{\pi}_H\|_\infty + \max_{h \in H} \|\hat{\pi}_R(\cdot \mid h) -
\bar{\pi}_R(\cdot \mid h)\|_\infty$. -/
theorem norm_factoredPolicy_sub_le {H R : Type*} [Fintype H] [Nonempty H] [Fintype R]
    (πH_hat πH_bar : PMF H) (πR_hat πR_bar : H → PMF R) :
    ‖(fun p : H × R ↦
        (factoredPolicy πH_hat πR_hat p).toReal - (factoredPolicy πH_bar πR_bar p).toReal)‖ ≤
      ‖(fun h : H ↦ (πH_hat h).toReal - (πH_bar h).toReal)‖ +
        Finset.univ.sup' Finset.univ_nonempty
          (fun h : H ↦ ‖(fun r : R ↦ (πR_hat h r).toReal - (πR_bar h r).toReal)‖) := by
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun h : H ↦ ‖(fun r : R ↦ (πR_hat h r).toReal - (πR_bar h r).toReal)‖) := by
    obtain ⟨h₀⟩ := ‹Nonempty H›
    exact (norm_nonneg _).trans (Finset.le_sup'
      (fun h : H ↦ ‖(fun r : R ↦ (πR_hat h r).toReal - (πR_bar h r).toReal)‖)
      (Finset.mem_univ h₀))
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hsup_nn)).mpr fun ⟨h, r⟩ ↦ ?_
  rw [Real.norm_eq_abs]
  refine (abs_factoredPolicy_sub_le πH_hat πH_bar πR_hat πR_bar h r).trans (add_le_add ?_ ?_)
  · simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (fun h' : H ↦ (πH_hat h').toReal - (πH_bar h').toReal) h
  · have hnr : |(πR_hat h r).toReal - (πR_bar h r).toReal| ≤
        ‖(fun r' : R ↦ (πR_hat h r').toReal - (πR_bar h r').toReal)‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (fun r' : R ↦ (πR_hat h r').toReal - (πR_bar h r').toReal) r
    exact hnr.trans (Finset.le_sup'
      (fun h' : H ↦ ‖(fun r' : R ↦ (πR_hat h' r').toReal - (πR_bar h' r').toReal)‖)
      (Finset.mem_univ h))

/-! ### Inner Reversed-KL Tracking Dynamics and $L^\infty$ Convergence Bound -/

section InnerTracking

variable {R : Type*} [Fintype R]

/-- Fixed-target reversed-KL coordinate selection score
$q_H(r) + \lambda_H P_R(r)\,\frac{|R| + \sum_{b \in R} n(b)}{1 + n(r)}$ at visit-count vector
`cnt`. -/
def revKLTrackScore (qH : R → ℝ) (lamH : ℝ) (PR : PMF R) (cnt : R → ℕ) (r : R) : ℝ :=
  qH r + lamH * (PR r).toReal * (((Fintype.card R : ℝ) + ∑ b : R, (cnt b : ℝ)) / (1 + (cnt r : ℝ)))

/-- Definitional unfolding of `revKLTrackScore`. -/
lemma revKLTrackScore_def (qH : R → ℝ) (lamH : ℝ) (PR : PMF R) (cnt : R → ℕ) (r : R) :
    revKLTrackScore qH lamH PR cnt r =
      qH r + lamH * (PR r).toReal *
        (((Fintype.card R : ℝ) + ∑ b : R, (cnt b : ℝ)) / (1 + (cnt r : ℝ))) := (rfl)

/-- Predicate characterizing a deterministic visit-count trajectory `N : ℕ → R → ℕ` that starts at
zero counts and at each step increments a proposal maximizing `revKLTrackScore`. -/
def IsRevKLTrackingRun (qH : R → ℝ) (lamH : ℝ) (PR : PMF R) (N : ℕ → R → ℕ) : Prop :=
  N 0 = 0 ∧ ∀ k : ℕ, ∃ rStar : R,
    (∀ r : R, revKLTrackScore qH lamH PR (N k) r ≤ revKLTrackScore qH lamH PR (N k) rStar) ∧
    N (k + 1) rStar = N k rStar + 1 ∧
    ∀ r : R, r ≠ rStar → N (k + 1) r = N k r

/-- Definitional unfolding of `IsRevKLTrackingRun`. -/
lemma isRevKLTrackingRun_def (qH : R → ℝ) (lamH : ℝ) (PR : PMF R) (N : ℕ → R → ℕ) :
    IsRevKLTrackingRun qH lamH PR N ↔
      N 0 = 0 ∧ ∀ k : ℕ, ∃ rStar : R,
        (∀ r : R, revKLTrackScore qH lamH PR (N k) r ≤ revKLTrackScore qH lamH PR (N k) rStar) ∧
        N (k + 1) rStar = N k rStar + 1 ∧
        ∀ r : R, r ≠ rStar → N (k + 1) r = N k r := Iff.rfl

/-- Canonical reversed-KL tracking visit-count trajectory choosing at each step an action maximizing
`revKLTrackScore`. -/
def revKLTrackCounts [Nonempty R] (qH : R → ℝ) (lamH : ℝ) (PR : PMF R) : ℕ → R → ℕ
  | 0 => 0
  | k + 1 =>
    let cnt := revKLTrackCounts qH lamH PR k
    let rStar :=
      (Finset.exists_max_image Finset.univ (revKLTrackScore qH lamH PR cnt)
        Finset.univ_nonempty).choose
    @Function.update R (fun _ ↦ ℕ) (Classical.decEq R) cnt rStar (cnt rStar + 1)

/-- The canonical trajectory `revKLTrackCounts` satisfies `IsRevKLTrackingRun`. -/
theorem isRevKLTrackingRun_revKLTrackCounts [Nonempty R] (qH : R → ℝ) (lamH : ℝ) (PR : PMF R) :
    IsRevKLTrackingRun qH lamH PR (revKLTrackCounts qH lamH PR) := by
  let _ : DecidableEq R := Classical.decEq R
  refine ⟨rfl, fun k ↦ ?_⟩
  set cnt := revKLTrackCounts qH lamH PR k
  set hmax :=
    Finset.exists_max_image Finset.univ (revKLTrackScore qH lamH PR cnt) Finset.univ_nonempty
  refine ⟨hmax.choose, fun r ↦ hmax.choose_spec.2 r (Finset.mem_univ r), ?_, ?_⟩
  · exact Function.update_self hmax.choose (cnt hmax.choose + 1) cnt
  · intro r hr
    exact Function.update_of_ne hr (cnt hmax.choose + 1) cnt

/-- After `k` tracking steps, the total proposal visit count across `R` equals `k`. -/
theorem sum_isRevKLTrackingRun {qH : R → ℝ} {lamH : ℝ} {PR : PMF R} {N : ℕ → R → ℕ}
    (hN : IsRevKLTrackingRun qH lamH PR N) (k : ℕ) :
    ∑ r : R, N k r = k := by
  classical
  induction k with
  | zero => simp [hN.1]
  | succ k ih =>
    obtain ⟨rStar, _, hself, hne⟩ := hN.2 k
    have h1 := Finset.add_sum_erase Finset.univ (N (k + 1)) (Finset.mem_univ rStar)
    have h2 := Finset.add_sum_erase Finset.univ (N k) (Finset.mem_univ rStar)
    have her : ∑ r ∈ Finset.univ.erase rStar, N (k + 1) r =
        ∑ r ∈ Finset.univ.erase rStar, N k r :=
      Finset.sum_congr rfl fun r hr ↦ hne r (Finset.ne_of_mem_erase hr)
    omega

private lemma sum_cast_isRevKLTrackingRun {qH : R → ℝ} {lamH : ℝ} {PR : PMF R} {N : ℕ → R → ℕ}
    (hN : IsRevKLTrackingRun qH lamH PR N) (k : ℕ) :
    (∑ r : R, (N k r : ℝ)) = (k : ℝ) := by
  exact_mod_cast sum_isRevKLTrackingRun hN k

/-- Key visit-count upper-bound invariant for reversed-KL tracking: at every step `k` and proposal
`r`, $N_k(r) \le (|R| + k)\,\bar{\pi}_R(r)$. -/
theorem isRevKLTrackingRun_count_le [Nonempty R] (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH)
    (PR : PMF R) (hPR : ∀ r, PR r ≠ 0) {N : ℕ → R → ℕ} (hN : IsRevKLTrackingRun qH lamH PR N)
    (k : ℕ) (r : R) :
    (N k r : ℝ) ≤ ((Fintype.card R : ℝ) + (k : ℝ)) * (optProposalPMF qH hlam PR hPR r).toReal := by
  set πBar := optProposalPMF qH hlam PR hPR
  set α := innerMultiplier qH hlam PR hPR
  have hscore_eq : ∀ (m : ℕ) (b : R),
      revKLTrackScore qH lamH PR (N m) b =
        α + (α - qH b) *
          ((((Fintype.card R : ℝ) + (m : ℝ)) * (πBar b).toReal) / (1 + (N m b : ℝ)) - 1) := by
    intro m b
    have hsub_pos : 0 < α - qH b := sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR b)
    have hprod : lamH * (PR b).toReal = (α - qH b) * (πBar b).toReal := by
      dsimp [πBar, α] at hsub_pos ⊢
      rw [toReal_optProposalPMF_apply, optProposalWeight_def, mul_div_cancel₀ _ hsub_pos.ne']
    rw [revKLTrackScore_def, sum_cast_isRevKLTrackingRun hN m, hprod]
    have hden_ne : (1 + (N m b : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  induction k generalizing r with
  | zero =>
    rw [hN.1]
    simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  | succ k ih =>
    obtain ⟨rStar, hmax, hself, hne⟩ := hN.2 k
    set Dk : ℝ := (Fintype.card R : ℝ) + (k : ℝ)
    have hexists : ∃ r' : R, 1 + (N k r' : ℝ) ≤ Dk * (πBar r').toReal := by
      by_contra hall
      push Not at hall
      have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hall b
      have hsum_lhs : (∑ b : R, Dk * (πBar b).toReal) = Dk := by
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      have hsum_rhs : (∑ b : R, (1 + (N k b : ℝ))) = Dk := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          sum_cast_isRevKLTrackingRun hN k]
      linarith
    obtain ⟨r', hr'⟩ := hexists
    have hscore_ge_r' : α ≤ revKLTrackScore qH lamH PR (N k) r' := by
      rw [hscore_eq k r']
      have hsub_pos : 0 < α - qH r' := sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR r')
      have hden_pos : (0 : ℝ) < 1 + (N k r' : ℝ) := by positivity
      have hdiv : 1 ≤ (Dk * (πBar r').toReal) / (1 + (N k r' : ℝ)) :=
        (one_le_div hden_pos).mpr hr'
      linarith [mul_nonneg hsub_pos.le (sub_nonneg.mpr hdiv)]
    have hscore_ge_star : α ≤ revKLTrackScore qH lamH PR (N k) rStar :=
      hscore_ge_r'.trans (hmax r')
    have hstar_le : 1 + (N k rStar : ℝ) ≤ Dk * (πBar rStar).toReal := by
      rw [hscore_eq k rStar] at hscore_ge_star
      have hsub_pos : 0 < α - qH rStar := sub_pos.mpr (innerMultiplier_gt qH hlam PR hPR rStar)
      have hden_pos : (0 : ℝ) < 1 + (N k rStar : ℝ) := by positivity
      have hprod_nn : 0 ≤ (α - qH rStar) *
          ((Dk * (πBar rStar).toReal) / (1 + (N k rStar : ℝ)) - 1) := by linarith
      have hdiv_nn : 0 ≤ (Dk * (πBar rStar).toReal) / (1 + (N k rStar : ℝ)) - 1 :=
        nonneg_of_mul_nonneg_right hprod_nn hsub_pos
      exact (one_le_div hden_pos).mp (by linarith)
    have hmono : Dk * (πBar r).toReal ≤
        ((Fintype.card R : ℝ) + ((k + 1 : ℕ) : ℝ)) * (πBar r).toReal := by
      have hnn : 0 ≤ (πBar r).toReal := ENNReal.toReal_nonneg
      have hle : Dk ≤ (Fintype.card R : ℝ) + ((k + 1 : ℕ) : ℝ) := by dsimp [Dk]; push_cast; linarith
      exact mul_le_mul_of_nonneg_right hle hnn
    by_cases hr : r = rStar
    · subst hr
      have hcast : (N (k + 1) r : ℝ) = 1 + (N k r : ℝ) := by rw [hself]; push_cast; ring
      exact (hcast.le.trans hstar_le).trans hmono
    · rw [hne r hr]
      exact (ih r).trans hmono

/-- Inner reversed-KL tracking bound: after `n` visits under any trajectory `N` satisfying
`IsRevKLTrackingRun`, the Laplace-smoothed empirical proposal distribution approaches
`optProposalPMF` in supremum norm at rate $(|R| - 1) / (|R| + n)$. -/
theorem inner_revKL_tracking_bound [Nonempty R] (qH : R → ℝ) {lamH : ℝ} (hlam : 0 < lamH)
    (PR : PMF R) (hPR : ∀ r, PR r ≠ 0) {N : ℕ → R → ℕ} (hN : IsRevKLTrackingRun qH lamH PR N)
    (n : ℕ) :
    ‖(fun r : R ↦ (empiricalProposalPMF (N n) r).toReal -
        (optProposalPMF qH hlam PR hPR r).toReal)‖ ≤
      ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (n : ℝ)) := by
  classical
  set hat : R → ℝ := fun b ↦ (empiricalProposalPMF (N n) b).toReal
  set bar : R → ℝ := fun b ↦ (optProposalPMF qH hlam PR hPR b).toReal
  set D : ℝ := (Fintype.card R : ℝ) + (n : ℝ)
  have hcard_one : 1 ≤ Fintype.card R := Fintype.card_pos
  have hcard_real : (1 : ℝ) ≤ Fintype.card R := by exact_mod_cast hcard_one
  have hD_pos : 0 < D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrhs_nn : 0 ≤ ((Fintype.card R : ℝ) - 1) / D :=
    div_nonneg (by linarith) hD_pos.le
  have hpt_upper : ∀ b : R, hat b - bar b ≤ 1 / D := by
    intro b
    have hhat : hat b = (1 + (N n b : ℝ)) / D := by
      dsimp [hat, D]
      rw [toReal_empiricalProposalPMF_apply, empiricalProposalWeight_def,
        sum_cast_isRevKLTrackingRun hN n]
    have hcnt := isRevKLTrackingRun_count_le qH hlam PR hPR hN n b
    have hsub : (1 + (N n b : ℝ)) / D - bar b = (1 + (N n b : ℝ) - D * bar b) / D := by
      have hD_ne : D ≠ 0 := hD_pos.ne'
      field_simp
    rw [hhat, hsub]
    exact div_le_div_of_nonneg_right (by dsimp [D, bar] at hcnt ⊢; linarith) hD_pos.le
  have hsum_zero : ∑ b : R, (hat b - bar b) = 0 := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun r ↦ ?_
  rw [Real.norm_eq_abs]
  have herase := Finset.add_sum_erase Finset.univ (fun b ↦ hat b - bar b) (Finset.mem_univ r)
  rw [hsum_zero] at herase
  have hcard_erase : ((Finset.univ.erase r).card : ℝ) = (Fintype.card R : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Nat.cast_sub hcard_one,
      Nat.cast_one]
  have hlower : -(((Fintype.card R : ℝ) - 1) / D) ≤ hat r - bar r := by
    have hbar_sub : bar r - hat r = ∑ b ∈ Finset.univ.erase r, (hat b - bar b) := by linarith
    have hle : ∑ b ∈ Finset.univ.erase r, (hat b - bar b) ≤
        ((Fintype.card R : ℝ) - 1) / D := by
      calc
        ∑ b ∈ Finset.univ.erase r, (hat b - bar b)
          ≤ ∑ _b ∈ Finset.univ.erase r, (1 / D) :=
          Finset.sum_le_sum fun b _ ↦ hpt_upper b
        _ = ((Finset.univ.erase r).card : ℝ) * (1 / D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card R : ℝ) - 1) / D := by rw [hcard_erase, mul_one_div]
    linarith
  have hupper : hat r - bar r ≤ ((Fintype.card R : ℝ) - 1) / D := by
    rcases eq_or_lt_of_le hcard_one with h1 | h2
    · have hempty : Finset.univ.erase r = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, ← h1]
      rw [hempty, Finset.sum_empty, add_zero] at herase
      linarith
    · have h2' : (2 : ℝ) ≤ Fintype.card R := by exact_mod_cast h2
      exact (hpt_upper r).trans (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
  exact abs_le.mpr ⟨hlower, hupper⟩

end InnerTracking

/-! ### Outer Root Gate Counts, Empirical Hotspot Distribution, and Hoeffding Concentration -/

/-- Number of root simulations among `Fin N` in which hotspot `h` is selected at outcome `ω`. -/
def rootGateCount {Ω H : Type*} {N : ℕ} (X : Fin N → Ω → H) (ω : Ω) (h : H) : ℕ :=
  (@Finset.filter (Fin N) (fun i ↦ X i ω = h) (fun i ↦ Classical.propDecidable (X i ω = h))
    Finset.univ).card

/-- Definitional unfolding of `rootGateCount`. -/
lemma rootGateCount_def {Ω H : Type*} {N : ℕ} (X : Fin N → Ω → H) (ω : Ω) (h : H) :
    rootGateCount X ω h =
      (@Finset.filter (Fin N) (fun i ↦ X i ω = h) (fun i ↦ Classical.propDecidable (X i ω = h))
        Finset.univ).card := (rfl)

private lemma cast_rootGateCount_eq_sum_indicator {Ω H : Type*} {N : ℕ} (X : Fin N → Ω → H)
    (ω : Ω) (h : H) :
    (rootGateCount X ω h : ℝ) = ∑ i : Fin N, Set.indicator ({h} : Set H) (1 : H → ℝ) (X i ω) := by
  classical
  have hcard : rootGateCount X ω h = ∑ i : Fin N, if X i ω = h then 1 else 0 := by
    rw [rootGateCount_def]
    convert Finset.card_filter (fun i : Fin N ↦ X i ω = h) Finset.univ
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : X i ω = h <;> simp [Set.indicator, hi]

/-- The root hotspot gate counts across a finite hotspot space `H` sum to the simulation budget
`N`. -/
@[simp, grind =]
theorem sum_rootGateCount {Ω H : Type*} [Fintype H] {N : ℕ} (X : Fin N → Ω → H) (ω : Ω) :
    ∑ h : H, rootGateCount X ω h = N := by
  classical
  have hcard : ∀ h : H, rootGateCount X ω h = ∑ i : Fin N, if X i ω = h then 1 else 0 := by
    intro h
    rw [rootGateCount_def]
    convert Finset.card_filter (fun i : Fin N ↦ X i ω = h) Finset.univ
  simp_rw [hcard]
  rw [Finset.sum_comm]
  simp

/-- Empirical root hotspot probability mass function $\hat{\pi}_H(h) = n_H(h) / N$ induced by `N`
root selections `X`. -/
def empiricalHotspotPMF {Ω H : Type*} [Fintype H] {N : ℕ} (hN : 0 < N) (X : Fin N → Ω → H)
    (ω : Ω) : PMF H :=
  PMF.ofFintype (fun h ↦ ENNReal.ofReal ((rootGateCount X ω h : ℝ) / (N : ℝ))) (by
    have hnn : ∀ h ∈ (Finset.univ : Finset H), 0 ≤ (rootGateCount X ω h : ℝ) / (N : ℝ) :=
      fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsum : (∑ h : H, (rootGateCount X ω h : ℝ)) = (N : ℝ) := by
      exact_mod_cast sum_rootGateCount X ω
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, hsum, div_self hN_ne,
      ENNReal.ofReal_one])

/-- Definitional unfolding of `empiricalHotspotPMF`. -/
lemma empiricalHotspotPMF_def {Ω H : Type*} [Fintype H] {N : ℕ} (hN : 0 < N) (X : Fin N → Ω → H)
    (ω : Ω) :
    empiricalHotspotPMF hN X ω =
      PMF.ofFintype (fun h ↦ ENNReal.ofReal ((rootGateCount X ω h : ℝ) / (N : ℝ))) (by
        have hnn : ∀ h ∈ (Finset.univ : Finset H), 0 ≤ (rootGateCount X ω h : ℝ) / (N : ℝ) :=
          fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hsum : (∑ h : H, (rootGateCount X ω h : ℝ)) = (N : ℝ) := by
          exact_mod_cast sum_rootGateCount X ω
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, hsum, div_self hN_ne,
          ENNReal.ofReal_one]) := (rfl)

/-- Pointwise evaluation of `empiricalHotspotPMF` in `ℝ≥0∞`. -/
lemma empiricalHotspotPMF_apply {Ω H : Type*} [Fintype H] {N : ℕ} (hN : 0 < N)
    (X : Fin N → Ω → H) (ω : Ω) (h : H) :
    empiricalHotspotPMF hN X ω h = ENNReal.ofReal ((rootGateCount X ω h : ℝ) / (N : ℝ)) := (rfl)

/-- Pointwise mass of `empiricalHotspotPMF` in `ℝ` equals `rootGateCount X ω h / N`. -/
@[simp, grind =]
lemma toReal_empiricalHotspotPMF_apply {Ω H : Type*} [Fintype H] {N : ℕ} (hN : 0 < N)
    (X : Fin N → Ω → H) (ω : Ω) (h : H) :
    (empiricalHotspotPMF hN X ω h).toReal = (rootGateCount X ω h : ℝ) / (N : ℝ) :=
  ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Outer root hotspot concentration bound: when `N` independent root hotspot selections `X i` are
drawn from `πH_bar`, the empirical hotspot distribution concentrates around `πH_bar` in supremum
norm within $\sqrt{\frac{1}{2N}\log\frac{2|H|}{\delta}}$ with probability at least $1 - \delta$. -/
theorem outer_hotspot_hoeffding_bound {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype H] [Nonempty H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] (πH_bar : PMF H) {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → H}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, μ.map (X i) = πH_bar.toMeasure) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖(fun h : H ↦
        (empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal)‖ ≤
      Real.sqrt ((1 / (2 * (N : ℝ))) * Real.log (2 * (Fintype.card H : ℝ) / δ))} := by
  set ε : ℝ := Real.sqrt ((1 / (2 * (N : ℝ))) * Real.log (2 * (Fintype.card H : ℝ) / δ))
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_one : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  have hratio_gt_one : 1 ≤ 2 * (Fintype.card H : ℝ) / δ :=
    (one_le_div hδ₀).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * (Fintype.card H : ℝ) / δ) := Real.log_nonneg hratio_gt_one
  have hε_sq : ε ^ 2 = (1 / (2 * (N : ℝ))) * Real.log (2 * (Fintype.card H : ℝ) / δ) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)
  have hmeas_disc : ∀ φ : H → ℝ, Measurable φ :=
    fun _ _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  set ind : H → H → ℝ := fun h ↦ Set.indicator ({h} : Set H) (1 : H → ℝ)
  set Y : H → Fin N → Ω → ℝ := fun h i ω ↦ ind h (X i ω)
  have hY_meas : ∀ (h : H) (i : Fin N), Measurable (Y h i) :=
    fun h i ↦ (hmeas_disc (ind h)).comp (hX_meas i)
  have hY_mean : ∀ (h : H) (i : Fin N), μ[Y h i] = (πH_bar h).toReal := by
    intro h i
    have hind_eq : Y h i = (X i ⁻¹' ({h} : Set H)).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hx : X i ω = h <;> simp [Y, ind, Set.indicator, hx]
    have hset_meas : MeasurableSet ({h} : Set H) :=
      DiscreteMeasurableSpace.forall_measurableSet _
    rw [hind_eq, integral_indicator_one (hX_meas i hset_meas),
      ← map_measureReal_apply (hX_meas i) hset_meas, hX_ident i]
    simp [Measure.real, πH_bar.toMeasure_apply_singleton h hset_meas]
  have hc_eq : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext; push_cast; norm_num
  have hsubG : ∀ (h : H) (i : Fin N),
      HasSubgaussianMGF (fun ω ↦ Y h i ω - (πH_bar h).toReal) (1 / 4 : ℝ≥0) μ := by
    intro h i
    have hmem : ∀ᵐ ω ∂μ, Y h i ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all μ fun ω ↦ by by_cases hx : X i ω = h <;> simp [Y, ind, Set.indicator, hx]
    have hsg := hasSubgaussianMGF_of_mem_Icc (hY_meas h i).aemeasurable hmem
    rwa [hY_mean h i, hc_eq] at hsg
  have hexp_bound :
      Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin N)),
        (1 / 4 : ℝ≥0)))) = δ / (2 * (Fintype.card H : ℝ)) := by
    have hsum_c : (↑(∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 / 4 : ℝ≥0)) : ℝ) =
        (N : ℝ) / 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      push_cast; ring
    have hexp_arg : -((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) / 4)) =
        -Real.log (2 * (Fintype.card H : ℝ) / δ) := by
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      calc
        -((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) / 4))
          = -(2 * (N : ℝ) * ε ^ 2) := by field_simp; ring
        _ = -Real.log (2 * (Fintype.card H : ℝ) / δ) := by
          rw [hε_sq]; field_simp
    have hpos : 0 < 2 * (Fintype.card H : ℝ) / δ := by positivity
    rw [hsum_c, hexp_arg, Real.exp_neg, Real.exp_log hpos, inv_div]
  have htail_upper : ∀ h : H,
      μ.real {ω | ε ≤ (empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal} ≤
        δ / (2 * (Fintype.card H : ℝ)) := by
    intro h
    let φ : H → ℝ := fun x ↦ ind h x - (πH_bar h).toReal
    have hind : iIndepFun (fun i ω ↦ φ (X i ω)) μ :=
      hX_indep.comp (fun _ ↦ φ) (fun _ ↦ hmeas_disc φ)
    have hset : {ω | ε ≤ (empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal} =
        {ω | (N : ℝ) * ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), φ (X i ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, toReal_empiricalHotspotPMF_apply,
        cast_rootGateCount_eq_sum_indicator, φ, ind, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv := le_div_iff₀ hN_pos (a := (πH_bar h).toReal + ε)
        (b := ∑ i : Fin N, ({h} : Set H).indicator (1 : H → ℝ) (X i ω))
      exact ⟨fun hle ↦ by linarith [hdiv.mp (by linarith)],
        fun hle ↦ by linarith [hdiv.mpr (by linarith)]⟩
    rw [hset]
    exact (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
      (c := fun _ ↦ (1 / 4 : ℝ≥0)) (fun i _ ↦ hsubG h i) (mul_nonneg hN_pos.le hε_nn)).trans_eq
      hexp_bound
  have htail_lower : ∀ h : H,
      μ.real {ω | ε ≤ (πH_bar h).toReal - (empiricalHotspotPMF hN X ω h).toReal} ≤
        δ / (2 * (Fintype.card H : ℝ)) := by
    intro h
    let ψ : H → ℝ := fun x ↦ -(ind h x - (πH_bar h).toReal)
    have hind : iIndepFun (fun i ω ↦ ψ (X i ω)) μ :=
      hX_indep.comp (fun _ ↦ ψ) (fun _ ↦ hmeas_disc ψ)
    have hset : {ω | ε ≤ (πH_bar h).toReal - (empiricalHotspotPMF hN X ω h).toReal} =
        {ω | (N : ℝ) * ε ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), ψ (X i ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, toReal_empiricalHotspotPMF_apply,
        cast_rootGateCount_eq_sum_indicator, ψ, ind, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv : (∑ i : Fin N, ({h} : Set H).indicator (1 : H → ℝ) (X i ω)) / (N : ℝ) ≤
          (πH_bar h).toReal - ε ↔ _ := div_le_iff₀ hN_pos
      exact ⟨fun hle ↦ by linarith [hdiv.mp (by linarith)],
        fun hle ↦ by linarith [hdiv.mpr (by linarith)]⟩
    rw [hset]
    exact (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
      (c := fun _ ↦ (1 / 4 : ℝ≥0)) (fun i _ ↦ (hsubG h i).neg)
      (mul_nonneg hN_pos.le hε_nn)).trans_eq hexp_bound
  set Good : Set Ω :=
    {ω | ‖(fun h : H ↦ (empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal)‖ ≤ ε}
  have hGood_eq : Good =
      ⋂ h : H, {ω | |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal| ≤ ε} := by
    ext ω
    simp only [Good, Set.mem_ofPred_eq, Set.mem_iInter, pi_norm_le_iff_of_nonneg hε_nn,
      Real.norm_eq_abs]
  have hGood_meas : MeasurableSet Good := by
    rw [hGood_eq]
    refine MeasurableSet.iInter fun h ↦ ?_
    have hdiff_meas : Measurable (fun ω : Ω ↦
        |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal|) := by
      have heq : (fun ω : Ω ↦ |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal|) =
          fun ω ↦ |(∑ i : Fin N, Y h i ω) / (N : ℝ) - (πH_bar h).toReal| := by
        ext ω
        simp [toReal_empiricalHotspotPMF_apply, cast_rootGateCount_eq_sum_indicator, Y, ind]
      rw [heq]
      exact continuous_abs.measurable.comp
        (((Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas h i).div_const _).sub
          measurable_const)
    exact measurableSet_le hdiff_meas measurable_const
  have hcompl_le : μ.real Goodᶜ ≤ δ := by
    have hcompl_eq : Goodᶜ =
        ⋃ h : H, {ω | ε < |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal|} := by
      rw [hGood_eq, Set.compl_iInter]
      ext ω; simp [not_le]
    rw [hcompl_eq]
    calc
      μ.real (⋃ h : H, {ω | ε < |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal|})
        ≤ ∑ h : H,
            μ.real {ω | ε < |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal|} :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ h : H, (δ / (Fintype.card H : ℝ)) := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hsub : {ω | ε < |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal|} ⊆
            {ω | ε ≤ (empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal} ∪
              {ω | ε ≤ (πH_bar h).toReal - (empiricalHotspotPMF hN X ω h).toReal} := by
          intro ω hω
          rw [Set.mem_ofPred_eq] at hω
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          rcases lt_abs.mp hω with hlt | hlt
          · exact Or.inl hlt.le
          · exact Or.inr (by linarith)
        calc
          μ.real {ω | ε < |(empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal|}
            ≤ μ.real ({ω | ε ≤ (empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal} ∪
                {ω | ε ≤ (πH_bar h).toReal - (empiricalHotspotPMF hN X ω h).toReal}) :=
            measureReal_mono hsub
          _ ≤ μ.real {ω | ε ≤ (empiricalHotspotPMF hN X ω h).toReal - (πH_bar h).toReal} +
                μ.real {ω | ε ≤ (πH_bar h).toReal - (empiricalHotspotPMF hN X ω h).toReal} :=
            measureReal_union_le _ _
          _ ≤ δ / (2 * (Fintype.card H : ℝ)) + δ / (2 * (Fintype.card H : ℝ)) :=
            add_le_add (htail_upper h) (htail_lower h)
          _ = δ / (Fintype.card H : ℝ) := by ring
      _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hcard_pos.ne']
  have hprob_sum : μ.real Good + μ.real Goodᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl hGood_meas (μ := μ)
  linarith

/-! ### Boxed Anytime Sample Complexity Bound and Product-Space Non-Vacuity -/

/-- Anytime high-probability $L^\infty$ sample complexity bound for Regulation Zero: when `N`
independent root hotspot selections `X i` follow the closed-form Boltzmann hotspot policy
$\bar{\pi}_H$ and each hotspot's conditional proposal counts evolve via reversed-KL tracking, the
empirical joint policy $\hat{\pi}$ satisfies
$\|\hat{\pi} - \bar{\pi}\|_\infty \le \sqrt{\frac{1}{2N}\log\frac{2|H|}{\delta}} +
\max_{h \in H} \frac{|R| - 1}{|R| + n_H(h)}$ with probability at least $1 - \delta$. -/
theorem anytime_sample_complexity_bound {Ω H R : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype H] [Nonempty H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] [Fintype R] [Nonempty R]
    (q : H → R → ℝ) (τH : ℝ) {lamR : H → ℝ} (hlam : ∀ h, 0 < lamR h)
    (PH : PMF H) (hPH : ∀ h, PH h ≠ 0) (PR : H → PMF R) (hPR : ∀ h r, PR h r ≠ 0)
    {Ntrack : H → ℕ → R → ℕ} (hTrack : ∀ h, IsRevKLTrackingRun (q h) (lamR h) (PR h) (Ntrack h))
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → H} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hX_ident : ∀ i, μ.map (X i) =
      (optHotspotPMF τH PH hPH (fun h ↦ innerOptValue (q h) (hlam h) (PR h) (hPR h))).toMeasure)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let U : H → ℝ := fun h ↦ innerOptValue (q h) (hlam h) (PR h) (hPR h)
    let πBar : PMF (H × R) :=
      factoredPolicy (optHotspotPMF τH PH hPH U)
        (fun h ↦ optProposalPMF (q h) (hlam h) (PR h) (hPR h))
    let πHat : Ω → PMF (H × R) := fun ω ↦
      factoredPolicy (empiricalHotspotPMF hN X ω)
        (fun h ↦ empiricalProposalPMF (Ntrack h (rootGateCount X ω h)))
    1 - δ ≤ μ.real {ω |
      ‖(fun p : H × R ↦ (πHat ω p).toReal - (πBar p).toReal)‖ ≤
        Real.sqrt ((1 / (2 * (N : ℝ))) * Real.log (2 * (Fintype.card H : ℝ) / δ)) +
          Finset.univ.sup' Finset.univ_nonempty (fun h : H ↦
            ((Fintype.card R : ℝ) - 1) /
              ((Fintype.card R : ℝ) + (rootGateCount X ω h : ℝ)))} := by
  intro U πBar πHat
  set πH_bar := optHotspotPMF τH PH hPH U
  have houter :=
    outer_hotspot_hoeffding_bound πH_bar hN hX_meas hX_indep hX_ident hδ₀ hδ₁
  refine houter.trans (measureReal_mono fun ω hω ↦ ?_)
  have hred := norm_factoredPolicy_sub_le (empiricalHotspotPMF hN X ω) πH_bar
    (fun h ↦ empiricalProposalPMF (Ntrack h (rootGateCount X ω h)))
    (fun h ↦ optProposalPMF (q h) (hlam h) (PR h) (hPR h))
  have hinner_sup :
      Finset.univ.sup' Finset.univ_nonempty
        (fun h : H ↦ ‖(fun r : R ↦
          (empiricalProposalPMF (Ntrack h (rootGateCount X ω h)) r).toReal -
            (optProposalPMF (q h) (hlam h) (PR h) (hPR h) r).toReal)‖) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun h : H ↦ ((Fintype.card R : ℝ) - 1) /
          ((Fintype.card R : ℝ) + (rootGateCount X ω h : ℝ))) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun h _ ↦ ?_
    exact (inner_revKL_tracking_bound (q h) (hlam h) (PR h) (hPR h) (hTrack h)
      (rootGateCount X ω h)).trans (Finset.le_sup'
        (fun h' : H ↦ ((Fintype.card R : ℝ) - 1) /
          ((Fintype.card R : ℝ) + (rootGateCount X ω h' : ℝ)))
        (Finset.mem_univ h))
  exact hred.trans (add_le_add hω hinner_sup)

/-- Intended-domain joint non-vacuity witness on the concrete product sample space
`Fin 128 → Fin 2` with simulation budget `N = 128`, outer temperature `τH = 6`, inner softmax
regularization `λR = 24`, six proposals per hotspot `R = Fin 6`, non-constant action values `q`,
strictly positive priors `PH, PR`, canonical tracking trajectories `revKLTrackCounts`, and
confidence parameter `δ = 1 / 20`, establishing event probability at least `19 / 20`. -/
theorem exists_anytime_sample_complexity_model :
    ∃ (μ : Measure (Fin 128 → Fin 2)) (_ : IsProbabilityMeasure μ)
      (q : Fin 2 → Fin 6 → ℝ) (PH : PMF (Fin 2)) (hPH : ∀ h, PH h ≠ 0)
      (PR : Fin 2 → PMF (Fin 6)) (hPR : ∀ h r, PR h r ≠ 0)
      (Ntrack : Fin 2 → ℕ → Fin 6 → ℕ)
      (X : Fin 128 → (Fin 128 → Fin 2) → Fin 2),
      let hlam : ∀ _ : Fin 2, (0 : ℝ) < 24 := fun _ ↦ by norm_num
      let U : Fin 2 → ℝ := fun h ↦ innerOptValue (q h) (hlam h) (PR h) (hPR h)
      let πBar : PMF (Fin 2 × Fin 6) :=
        factoredPolicy (optHotspotPMF 6 PH hPH U)
          (fun h ↦ optProposalPMF (q h) (hlam h) (PR h) (hPR h))
      let hN : 0 < 128 := by decide
      let πHat : (Fin 128 → Fin 2) → PMF (Fin 2 × Fin 6) := fun ω ↦
        factoredPolicy (empiricalHotspotPMF hN X ω)
          (fun h ↦ empiricalProposalPMF (Ntrack h (rootGateCount X ω h)))
      q 0 0 ≠ q 0 1 ∧
      q 0 0 ≠ q 1 0 ∧
      (∀ h, IsRevKLTrackingRun (q h) 24 (PR h) (Ntrack h)) ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X μ ∧
      (∀ i, μ.map (X i) = (optHotspotPMF 6 PH hPH U).toMeasure) ∧
      (19 / 20 : ℝ) ≤ μ.real {ω |
        ‖(fun p : Fin 2 × Fin 6 ↦ (πHat ω p).toReal - (πBar p).toReal)‖ ≤
          Real.sqrt ((1 / (2 * (128 : ℝ))) * Real.log (2 * (Fintype.card (Fin 2) : ℝ) / (1 / 20))) +
            Finset.univ.sup' Finset.univ_nonempty (fun h : Fin 2 ↦
              ((Fintype.card (Fin 6) : ℝ) - 1) /
                ((Fintype.card (Fin 6) : ℝ) + (rootGateCount X ω h : ℝ)))} := by
  let q : Fin 2 → Fin 6 → ℝ := fun h r ↦ ((h.1 + 1 : ℕ) : ℝ) * ((r.1 + 1 : ℕ) : ℝ)
  let PH : PMF (Fin 2) := empiricalProposalPMF (fun _ ↦ 0)
  have hPH : ∀ h : Fin 2, PH h ≠ 0 := empiricalProposalPMF_ne_zero (fun _ ↦ 0)
  let unif6 : PMF (Fin 6) := empiricalProposalPMF (fun _ ↦ 0)
  have hunif6 : ∀ r : Fin 6, unif6 r ≠ 0 := empiricalProposalPMF_ne_zero (fun _ ↦ 0)
  let PR : Fin 2 → PMF (Fin 6) := fun h ↦ optHotspotPMF 24 unif6 hunif6 (q h)
  have hPR : ∀ (h : Fin 2) (r : Fin 6), PR h r ≠ 0 :=
    fun h r ↦ optHotspotPMF_ne_zero 24 unif6 hunif6 (q h) r
  have hlam : ∀ _ : Fin 2, (0 : ℝ) < 24 := fun _ ↦ by norm_num
  let U : Fin 2 → ℝ := fun h ↦ innerOptValue (q h) (hlam h) (PR h) (hPR h)
  let πH_bar : PMF (Fin 2) := optHotspotPMF 6 PH hPH U
  let μ : Measure (Fin 128 → Fin 2) := Measure.pi (fun _ : Fin 128 ↦ πH_bar.toMeasure)
  let X : Fin 128 → (Fin 128 → Fin 2) → Fin 2 := fun i ω ↦ ω i
  let Ntrack : Fin 2 → ℕ → Fin 6 → ℕ := fun h ↦ revKLTrackCounts (q h) 24 (PR h)
  have hX_meas : ∀ i : Fin 128, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ : Fin 128 ↦ (id : Fin 2 → Fin 2))
      (fun _ ↦ measurable_id.aemeasurable)
  have hX_ident : ∀ i : Fin 128, μ.map (X i) = πH_bar.toMeasure :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 128 ↦ πH_bar.toMeasure) i).map_eq
  have hTrack : ∀ h : Fin 2, IsRevKLTrackingRun (q h) 24 (PR h) (Ntrack h) :=
    fun h ↦ isRevKLTrackingRun_revKLTrackCounts (q h) 24 (PR h)
  have hN : 0 < 128 := by decide
  have hbound := anytime_sample_complexity_bound (μ := μ) q 6 hlam PH hPH PR hPR hTrack hN
    hX_meas hX_indep hX_ident (δ := 1 / 20) (by norm_num) (by norm_num)
  refine ⟨μ, inferInstance, q, PH, hPH, PR, hPR, Ntrack, X, ?_, ?_, hTrack, hX_meas, hX_indep,
    hX_ident, ?_⟩
  · dsimp [q]; norm_num
  · dsimp [q]; norm_num
  · convert hbound using 1
    norm_num

end Papers.arxiv_2604_19641

end
end
