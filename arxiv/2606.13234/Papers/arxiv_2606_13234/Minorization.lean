module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.SplittingSchemes

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2606_13234.Integrators
import Papers.arxiv_2606_13234.MinorizationMaps
import Papers.arxiv_2606_13234.MinorizationTrajectories
import Papers.arxiv_2606_13234.StationaryFokkerPlanck
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Uniform Small-Set Doeblin Minorization for `[SEBES]`

This module formalizes Lemma 4.2 (`lemma_uniform_minor_sebes`) of A. Sharma, *Switching
Hamiltonian Monte Carlo for sampling from mixture distributions* (`arXiv:2606.13234v1`), under
standard Lean axioms, building on `MinorizationTrajectories`:

1. **Trajectory radius, switching weight, and Gaussian CoV bounds**:
   `norm_halfStepIter_fst_le_local`, `norm_ebeIter_fst_le_local`, `switchTrajWeight_eq_ge`,
   `switchTrajWeight_ne_ge`, `card_filter_halfStep_ge`, and `stdGaussian_prod_inter_preimage_ge`.
2. **Uniform small-set minorization**: `lemma_uniform_minor_sebes` combining
   `minorization_preimage_ball`, `sebesKernel_pow_two_jump_bound`, and half-step index counting
   to conclude `IsSmallSetDoeblinMinorized`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 4 (lines 486–500) and Section 5 (lines 676–979): Lemma `lemma_uniform_minor_sebes`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_13234

private abbrev γ₁ (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) := phaseGauss₁ d

private abbrev γ₂ (d : ℕ) : Measure (PhaseSpace d) := phaseGauss₂ d

/-! ### 1. Trajectory Radius, Switching Trajectory Weight, Gaussian CoV, and Index Counting -/

section TrajectoryRadiusAndGaussian

private lemma norm_halfStepIter_fst_le_local {d : ℕ} {φ h s₁ s₂ ε R_C C₀ : ℝ}
    {K a₁ a₂ m : ℕ} (hh : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha₁₂ : a₁ < a₂)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ 2 * ε) (hm : m ≤ 2 * K) (hC₀ : 0 ≤ C₀)
    {p₀ Z : PhaseSpace d} (hp₀ : ‖p₀‖ ≤ R_C) (hZ : ‖Z‖ ≤ 2 * C₀ / ε) :
    ‖(halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ m).1‖ ≤ 3 * R_C + 16 * C₀ := by
  have hseg (s : ℝ) (hs : s ∈ Set.Icc 0 (h / 2)) : |s + Real.cos φ * (h / 2 - s)| ≤ h / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hs.1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    nlinarith [Real.abs_cos_le_one φ, sub_nonneg.mpr hs.2]
  have hsx (s : ℝ) (hs : s ∈ Set.Icc 0 (h / 2)) : |Real.sin φ * (h / 2 - s)| ≤ h / 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    nlinarith [Real.abs_sin_le_one φ, hs.1, sub_nonneg.mpr hs.2]
  have hrec : ∀ n : ℕ,
      ‖(halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ n).2‖ ≤
        ‖p₀.2‖ + (if a₁ < n then ‖Z.1‖ else 0) + (if a₂ < n then ‖Z.2‖ else 0) ∧
      ‖(halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ n).1‖ ≤
        ‖p₀.1‖ + (n : ℝ) * (h / 2) * (‖p₀.2‖ + ‖Z.1‖ + ‖Z.2‖) +
          (if a₁ < n then (h / 2) * ‖Z.1‖ else 0) + (if a₂ < n then (h / 2) * ‖Z.2‖ else 0) := by
    intro n; induction n with
    | zero => simp [halfStepIter_zero]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℝ) * (h / 2) = (n : ℝ) * (h / 2) + h / 2 := by push_cast; ring
      have hv_ub : ‖(halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ n).2‖ ≤ ‖p₀.2‖ + ‖Z.1‖ + ‖Z.2‖ :=
        ih.1.trans (by split_ifs <;> linarith [norm_nonneg Z.1, norm_nonneg Z.2])
      have hjump (s : ℝ) (hs : s ∈ Set.Icc 0 (h / 2)) (z : EuclideanSpace ℝ (Fin d)) :
          ‖(eJumpStep φ (h / 2) ![s] (halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ n) ![z]).2‖ ≤
            ‖(halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ n).2‖ + ‖z‖ ∧
          ‖(eJumpStep φ (h / 2) ![s] (halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ n) ![z]).1‖ ≤
            ‖(halfStepIter φ h a₁ a₂ s₁ s₂ Z p₀ n).1‖ +
              (h / 2) * (‖p₀.2‖ + ‖Z.1‖ + ‖Z.2‖) + (h / 2) * ‖z‖ := by
        rw [eJumpStep_one_apply]; refine ⟨?_, ?_⟩
        · refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
        · refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 := mul_le_mul (hseg s hs) hv_ub (norm_nonneg _) (div_nonneg hh zero_le_two)
          have h2 := mul_le_mul_of_nonneg_right (hsx s hs) (norm_nonneg z)
          linarith
      rw [halfStepIter_succ, eHalfStep_def]
      by_cases h1 : n = a₁
      · have ha2_1 : ¬ a₂ < a₁ + 1 := by omega
        have ha2_0 : ¬ a₂ < a₁ := by omega
        rw [h1, ite_eq_left (rfl : a₁ = a₁)]
        simp only [h1, Nat.lt_irrefl, Nat.lt_succ_self, ha2_1, ha2_0, ↓reduceIte] at ih ⊢
        obtain ⟨hv, hx⟩ := hjump s₁ hs₁ Z.1
        rw [h1] at hv hx hcast
        refine ⟨by linarith only [ih.1, hv], ?_⟩; rw [hcast]; linarith only [ih.2, hx]
      · by_cases h2 : n = a₂
        · have ha1_1 : a₁ < a₂ + 1 := by omega
          rw [h2, ite_eq_right ha₁₂.ne', ite_eq_left (rfl : a₂ = a₂)]
          simp only [h2, Nat.lt_irrefl, Nat.lt_succ_self, ha₁₂, ha1_1, ↓reduceIte] at ih ⊢
          obtain ⟨hv, hx⟩ := hjump s₂ hs₂ Z.2
          rw [h2] at hv hx hcast
          refine ⟨by linarith only [ih.1, hv], ?_⟩; rw [hcast]; linarith only [ih.2, hx]
        · simp only [h1, h2, ↓reduceIte]
          have hite1 : ∀ c : ℝ, (if a₁ < n + 1 then c else 0) = if a₁ < n then c else 0 :=
            fun c ↦ by split_ifs <;> first | rfl | omega
          have hite2 : ∀ c : ℝ, (if a₂ < n + 1 then c else 0) = if a₂ < n then c else 0 :=
            fun c ↦ by split_ifs <;> first | rfl | omega
          rw [hite1 ‖Z.1‖, hite2 ‖Z.2‖, hite1 ((h / 2) * ‖Z.1‖), hite2 ((h / 2) * ‖Z.2‖)]
          refine ⟨ih.1, (norm_add_le _ _).trans ?_⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hh zero_le_two), hcast]
          linarith [ih.2, mul_le_mul_of_nonneg_left hv_ub (div_nonneg hh zero_le_two)]
  have hm_bd := (hrec m).2
  have hp1 := (norm_fst_le_phase p₀).trans hp₀; have hp2 := (norm_snd_le_phase p₀).trans hp₀
  have hZ1 := (norm_fst_le_phase Z).trans hZ; have hZ2 := (norm_snd_le_phase Z).trans hZ
  have hR_C : 0 ≤ R_C := (norm_nonneg p₀).trans hp₀
  have hm_le : (m : ℝ) * (h / 2) ≤ 2 * ε := by
    have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m : ℝ) ≤ (2 * K : ℕ))
      (div_nonneg hh zero_le_two)
    linarith [show ((2 * K : ℕ) : ℝ) * (h / 2) = (K : ℝ) * h by push_cast; ring]
  by_cases hm0 : m = 0
  · subst hm0; simp only [Nat.cast_zero, zero_mul, Nat.not_lt_zero, ↓reduceIte, add_zero] at hm_bd
    linarith
  · have hK1 : 1 ≤ 2 * K := by omega
    have hh2_le : h / 2 ≤ 2 * ε := by
      have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hK1 : (1 : ℝ) ≤ (2 * K : ℕ))
        (div_nonneg hh zero_le_two)
      linarith [show ((2 * K : ℕ) : ℝ) * (h / 2) = (K : ℝ) * h by push_cast; ring]
    have hZmul : (2 * ε) * (2 * C₀ / ε) = 4 * C₀ := by field_simp [hε.ne']; ring
    have hif1 : (if a₁ < m then (h / 2) * ‖Z.1‖ else 0) ≤ 4 * C₀ := by
      split_ifs <;>
        [exact (mul_le_mul hh2_le hZ1 (norm_nonneg _) (by positivity)).trans_eq hZmul; positivity]
    have hif2 : (if a₂ < m then (h / 2) * ‖Z.2‖ else 0) ≤ 4 * C₀ := by
      split_ifs <;>
        [exact (mul_le_mul hh2_le hZ2 (norm_nonneg _) (by positivity)).trans_eq hZmul; positivity]
    have hZ_sum : (m : ℝ) * (h / 2) * (‖Z.1‖ + ‖Z.2‖) ≤ 8 * C₀ := by
      calc (m : ℝ) * (h / 2) * (‖Z.1‖ + ‖Z.2‖)
          ≤ (2 * ε) * (2 * C₀ / ε + 2 * C₀ / ε) := by gcongr
        _ = 8 * C₀ := by field_simp [hε.ne']; ring
    have hp_term : (m : ℝ) * (h / 2) * ‖p₀.2‖ ≤ 2 * R_C := by
      nlinarith [norm_nonneg p₀.2, show (m : ℝ) * (h / 2) ≤ 2 by linarith]
    have hsplit_m : (m : ℝ) * (h / 2) * (‖p₀.2‖ + ‖Z.1‖ + ‖Z.2‖) =
        (m : ℝ) * (h / 2) * ‖p₀.2‖ + (m : ℝ) * (h / 2) * (‖Z.1‖ + ‖Z.2‖) := by ring
    linarith

private lemma norm_ebeIter_fst_le_local {d K a₁ a₂ : ℕ}
    {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ h s₁ s₂ ε R_C R L G₀ : ℝ}
    (hh : 0 ≤ h) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha₁₂ : a₁ < a₂)
    (hs₁ : s₁ ∈ Set.Icc 0 (h / 2)) (hs₂ : s₂ ∈ Set.Icc 0 (h / 2))
    (hKh : (K : ℝ) * h ≤ 2 * ε) (hR_C : 0 ≤ R_C) (hR : 0 ≤ R) (hL : 0 ≤ L) (hG₀ : 0 ≤ G₀)
    (hU_lip : ∀ k x y, ‖gradient (U_seq k) x - gradient (U_seq k) y‖ ≤ L * ‖x - y‖)
    (hU_zero : ∀ k, ‖gradient (U_seq k) 0‖ ≤ G₀)
    {p₀ Z : PhaseSpace d} (hp₀ : ‖p₀‖ ≤ R_C) (hZ : Z ∈ Metric.closedBall 0 R)
    {r : ℕ} (hr : r ≤ K) :
    let C₀ := ε * R / 2
    ‖(ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ r).1‖ ≤ (3 * R_C + 16 * C₀) +
      6 * (L * ((3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)) + G₀) := by
  intro C₀
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hZ_norm : ‖Z‖ ≤ 2 * C₀ / ε := by
    rw [Metric.mem_closedBall, dist_zero_right] at hZ
    exact hZ.trans_eq (by dsimp only [C₀]; field_simp [hε.ne'])
  have h0 : ‖(ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ r).1‖ ≤ 3 * R_C + 16 * C₀ := by
    rw [ebeIter_zero_eq_halfStepIter K _ _ _ _ _ _ _ _ hr]
    exact norm_halfStepIter_fst_le_local hh hε hε1 ha₁₂ hs₁ hs₂ hKh (by omega) hC₀ hp₀ hZ_norm
  have hsub := norm_ebeIter_sub_zero_le (U_seq := U_seq) (φ := φ) hh hε hε1 ha₁₂ hs₁ hs₂ hKh
    hR_C hC₀ hL hG₀ hU_lip hU_zero hp₀ hZ_norm hr
  have hrh : 3 * ((r : ℝ) * h) ≤ 6 := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r : ℝ) ≤ K) hh; linarith
  have htri : ‖(ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ r).1‖ ≤
      ‖(ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ r).1‖ +
        ‖ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ r -
          ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ r‖ := by
    have h1 := norm_add_le (ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ r).1
      (ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ r -
        ebeIter (K := K) (zeroPot K d) φ h a₁ a₂ s₁ s₂ Z p₀ r).1
    rw [← Prod.fst_add, add_sub_cancel] at h1
    exact h1.trans (add_le_add le_rfl (norm_fst_le_phase _))
  have hgrad_nn : 0 ≤ L * ((3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)) + G₀ := by positivity
  nlinarith

private lemma switchTrajWeight_eq_ge {d m K : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsMarkovSwitchingMatrix Q) {qStar h T_bd : ℝ} (hqStar : 0 < qStar)
    (hbound : ∀ x j, Matrix.departureRate (Q x) j ≤ qStar)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ T_bd) (traj : ℕ → PhaseSpace d) (k_hat : Fin m) :
    Real.exp (-qStar * T_bd) ≤
      switchTrajWeight Q h traj k_hat (fun _ ↦ k_hat : Fin K → Fin m)
        (fun _ ↦ k_hat : Fin K → Fin m) := by
  have hh2 : 0 ≤ h / 2 := div_nonneg hh zero_le_two
  have hnn (x a b) : 0 ≤ NormedSpace.exp ((h / 2) • Q x) a b :=
    (Matrix.isStochasticMatrix_exp_smul (hQ x) hh2).nonneg a b
  have hhalf (x : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-qStar * (h / 2)) ≤ NormedSpace.exp ((h / 2) • Q x) k_hat k_hat :=
    exp_smul_diag_ge (hQ x) hqStar (hbound x) hh2 k_hat
  have hstep (r : Fin K) : Real.exp (-qStar * h) ≤ switchStepFactor Q h (traj r.1).1
      (traj (r.1 + 1)).1 (prevRegime k_hat (fun _ ↦ k_hat) r) k_hat k_hat := by
    have hpr : prevRegime k_hat (fun _ ↦ k_hat) r = k_hat := by
      rw [prevRegime_def]; split_ifs <;> rfl
    rw [hpr, switchStepFactor_def]
    have hm := mul_le_mul (hhalf (traj r.1).1) (hhalf (traj (r.1 + 1)).1)
      (Real.exp_pos _).le (hnn _ _ _)
    rwa [← Real.exp_add, show -qStar * (h / 2) + -qStar * (h / 2) = -qStar * h by ring] at hm
  have hprod : (Real.exp (-qStar * h)) ^ K ≤
      switchTrajWeight Q h traj k_hat (fun _ ↦ k_hat : Fin K → Fin m)
        (fun _ ↦ k_hat : Fin K → Fin m) := by
    rw [switchTrajWeight_def]
    calc (Real.exp (-qStar * h)) ^ K = ∏ _r : Fin K, Real.exp (-qStar * h) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun r _ ↦ hstep r
  rw [← Real.exp_nat_mul] at hprod; exact (Real.exp_le_exp.mpr (by nlinarith)).trans hprod

private lemma switchTrajWeight_ne_ge {d m K : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsMarkovSwitchingMatrix Q) {qStar q_min R_pos h T_bd : ℝ}
    (hqStar : 0 < qStar) (hqmin : 0 < q_min)
    (hbound : ∀ x j, Matrix.departureRate (Q x) j ≤ qStar)
    (hq_pos : ∀ (i k : Fin m), i ≠ k →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_pos, q_min ≤ Q x i k)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ T_bd) (traj : ℕ → PhaseSpace d)
    (htraj : ∀ r ≤ K, (traj r).1 ∈ Metric.closedBall 0 R_pos)
    {i₀ k_hat : Fin m} (hne : i₀ ≠ k_hat) (r₀ : Fin K) :
    let seq : Fin K → Fin m := fun r ↦ if r.1 < r₀.1 then i₀ else k_hat
    (h / 2) * q_min * Real.exp (-qStar * T_bd) ≤ switchTrajWeight Q h traj i₀ seq seq := by
  intro seq
  have hh2 : 0 ≤ h / 2 := div_nonneg hh zero_le_two
  have hnn (x a b) : 0 ≤ NormedSpace.exp ((h / 2) • Q x) a b :=
    (Matrix.isStochasticMatrix_exp_smul (hQ x) hh2).nonneg a b
  have hdiag (x a) : Real.exp (-qStar * (h / 2)) ≤ NormedSpace.exp ((h / 2) • Q x) a a :=
    exp_smul_diag_ge (hQ x) hqStar (hbound x) hh2 a
  have hr₀_step : (h / 2) * q_min * Real.exp (-qStar * h) ≤
      switchStepFactor Q h (traj r₀.1).1 (traj (r₀.1 + 1)).1 (prevRegime i₀ seq r₀)
        (seq r₀) (seq r₀) := by
    have hpr : prevRegime i₀ seq r₀ = i₀ := by
      rw [prevRegime_def]; dsimp only [seq]; split_ifs with h0 h1
      · rfl
      · rfl
      · exact False.elim (h1 (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one))
    have hsq : seq r₀ = k_hat := by dsimp only [seq]; exact ite_eq_right (Nat.lt_irrefl _)
    rw [hpr, hsq, switchStepFactor_def]
    have hoff := exp_smul_offDiag_ge (hQ (traj r₀.1).1) hqStar (hbound _) hh2 hne
    have hq_r : q_min ≤ Q (traj r₀.1).1 i₀ k_hat :=
      hq_pos i₀ k_hat hne _ (htraj r₀.1 r₀.isLt.le)
    have hoff2 : Real.exp (-qStar * (h / 2)) * ((h / 2) * q_min) ≤
        NormedSpace.exp ((h / 2) • Q (traj r₀.1).1) i₀ k_hat := by
      calc Real.exp (-qStar * (h / 2)) * ((h / 2) * q_min)
          = Real.exp (-qStar * (h / 2)) * (h / 2) * q_min := by ring
        _ ≤ Real.exp (-qStar * (h / 2)) * (h / 2) * Q (traj r₀.1).1 i₀ k_hat :=
            mul_le_mul_of_nonneg_left hq_r (by positivity)
        _ ≤ NormedSpace.exp ((h / 2) • Q (traj r₀.1).1) i₀ k_hat := hoff
    have hmul := mul_le_mul hoff2 (hdiag (traj (r₀.1 + 1)).1 k_hat) (Real.exp_pos _).le (hnn _ _ _)
    refine le_trans (le_of_eq ?_) hmul
    have hexp : Real.exp (-qStar * h) =
        Real.exp (-qStar * (h / 2)) * Real.exp (-qStar * (h / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hother (r : Fin K) (hr : r ≠ r₀) :
      Real.exp (-qStar * h) ≤ switchStepFactor Q h (traj r.1).1 (traj (r.1 + 1)).1
        (prevRegime i₀ seq r) (seq r) (seq r) := by
    have hpr_eq : prevRegime i₀ seq r = seq r := by
      rw [prevRegime_def]; dsimp only [seq]; have : r.1 ≠ r₀.1 := fun c ↦ hr (Fin.ext c)
      split_ifs <;> first | rfl | omega
    rw [hpr_eq, switchStepFactor_def]
    have hm := mul_le_mul (hdiag (traj r.1).1 (seq r)) (hdiag (traj (r.1 + 1)).1 (seq r))
      (Real.exp_pos _).le (hnn _ _ _)
    rwa [← Real.exp_add, show -qStar * (h / 2) + -qStar * (h / 2) = -qStar * h by ring] at hm
  have hprod_split : (∏ r : Fin K, switchStepFactor Q h (traj r.1).1 (traj (r.1 + 1)).1
      (prevRegime i₀ seq r) (seq r) (seq r)) =
      switchStepFactor Q h (traj r₀.1).1 (traj (r₀.1 + 1)).1 (prevRegime i₀ seq r₀)
        (seq r₀) (seq r₀) *
      ∏ r ∈ Finset.univ.erase r₀, switchStepFactor Q h (traj r.1).1 (traj (r.1 + 1)).1
        (prevRegime i₀ seq r) (seq r) (seq r) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)).symm
  have hrest : (Real.exp (-qStar * h)) ^ (K - 1) ≤
      ∏ r ∈ Finset.univ.erase r₀, switchStepFactor Q h (traj r.1).1 (traj (r.1 + 1)).1
        (prevRegime i₀ seq r) (seq r) (seq r) := by
    calc (Real.exp (-qStar * h)) ^ (K - 1)
        = ∏ _r ∈ Finset.univ.erase r₀, Real.exp (-qStar * h) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
            Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun r hr ↦
          hother r (Finset.ne_of_mem_erase hr)
  rw [switchTrajWeight_def, hprod_split]
  have hr₀_nn : 0 ≤ switchStepFactor Q h (traj r₀.1).1 (traj (r₀.1 + 1)).1
      (prevRegime i₀ seq r₀) (seq r₀) (seq r₀) := mul_nonneg (hnn _ _ _) (hnn _ _ _)
  have hcomb := mul_le_mul hr₀_step hrest (pow_nonneg (Real.exp_pos _).le _) hr₀_nn
  have hpow : (Real.exp (-qStar * h)) ^ K ≤
      Real.exp (-qStar * h) * (Real.exp (-qStar * h)) ^ (K - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero fun c ↦ by subst c; exact Fin.elim0 r₀)]
  have hexp : Real.exp (-qStar * T_bd) ≤ (Real.exp (-qStar * h)) ^ K := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc (h / 2) * q_min * Real.exp (-qStar * T_bd)
      ≤ (h / 2) * q_min * (Real.exp (-qStar * h) * (Real.exp (-qStar * h)) ^ (K - 1)) :=
        mul_le_mul_of_nonneg_left (hexp.trans hpow) (by positivity)
    _ = ((h / 2) * q_min * Real.exp (-qStar * h)) * (Real.exp (-qStar * h)) ^ (K - 1) := by ring
    _ ≤ _ := hcomb

private lemma card_filter_halfStep_ge {ε h lo hi : ℝ} {M : ℕ}
    (hh : 0 < h) (hh_le : h ≤ ε / 12) (hlo : 0 ≤ lo) (hgap : ε / 6 ≤ hi - lo)
    (hM : hi ≤ (M : ℝ) * (h / 2)) :
    ε / 12 ≤ (((Finset.range M).filter
      (fun a : ℕ ↦ lo ≤ (a : ℝ) * (h / 2) ∧ ((a + 1 : ℕ) : ℝ) * (h / 2) ≤ hi)).card : ℝ) *
        (h / 2) := by
  let u := h / 2; have hu : 0 < u := half_pos hh; have hε : 0 < ε := by linarith
  let k_lo := Nat.ceil (lo / u); let k_hi := Nat.floor (hi / u)
  have hk_lo : (k_lo : ℝ) < lo / u + 1 := Nat.ceil_lt_add_one (div_nonneg hlo hu.le)
  have hk_hi_gt : hi / u - 1 < (k_hi : ℝ) := by linarith [Nat.lt_floor_add_one (hi / u)]
  have hk_hi_le : (k_hi : ℝ) ≤ hi / u := Nat.floor_le (div_nonneg (by linarith) hu.le)
  have hk_diff_mul : ε / 12 ≤ ((k_hi : ℝ) - (k_lo : ℝ)) * u := by
    have h2u : 2 * u ≤ ε / 12 := by dsimp only [u]; linarith
    have hdiff : hi / u - lo / u - 2 < (k_hi : ℝ) - (k_lo : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_right hdiff hu
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hu.ne'] at hmul; linarith
  have hk_le : k_lo ≤ k_hi := by
    have hpos : (0 : ℝ) < (k_hi : ℝ) - (k_lo : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (k_lo : ℝ) ≤ k_hi)
  have hsub : Finset.Ico k_lo k_hi ⊆ (Finset.range M).filter
      (fun a : ℕ ↦ lo ≤ (a : ℝ) * u ∧ ((a + 1 : ℕ) : ℝ) * u ≤ hi) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have ha1 : lo ≤ (a : ℝ) * u := (div_le_iff₀ hu).mp (Nat.ceil_le.mp ha.1)
    have ha2 : ((a + 1 : ℕ) : ℝ) * u ≤ hi :=
      (le_div_iff₀ hu).mp ((by exact_mod_cast ha.2 : ((a + 1 : ℕ) : ℝ) ≤ k_hi).trans hk_hi_le)
    have haM : a < M := by
      have : ((a + 1 : ℕ) : ℝ) ≤ M := (mul_le_mul_iff_of_pos_right hu).mp (ha2.trans hM)
      exact Nat.lt_of_succ_le (by exact_mod_cast this)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haM, ha1, ha2⟩
  have hcard : (Finset.Ico k_lo k_hi).card ≤ _ := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hcast : ((k_hi - k_lo : ℕ) : ℝ) = (k_hi : ℝ) - (k_lo : ℝ) := Nat.cast_sub hk_le
  exact hk_diff_mul.trans (by
    rw [← hcast]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hu.le)

private lemma stdGaussian_prod_inter_preimage_ge {d : ℕ}
    {Φ : PhaseSpace d → PhaseSpace d} {DΦ : PhaseSpace d → PhaseSpace d →L[ℝ] PhaseSpace d}
    {s D O : Set (PhaseSpace d)} {R C_det : ℝ}
    (hs : MeasurableSet s) (hsR : s ⊆ Metric.closedBall 0 R)
    (hD : MeasurableSet D) (hO : MeasurableSet O) (hD_img : D ⊆ Φ '' s)
    (hinj : Set.InjOn Φ s) (hΦ : ∀ z ∈ s, HasFDerivAt Φ (DΦ z) z)
    (hC : 0 < C_det) (hdet : ∀ z ∈ s, |(DΦ z).det| ≤ C_det) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2) / C_det) * volume (D ∩ O) ≤
      γ₂ d (s ∩ Φ ⁻¹' O) := by
  classical
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have hstd : γ₁ d = volume.withDensity g := by
    simpa [γ₁, g, Fintype.card_fin] using
      (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d))
  have hγ₂ : γ₂ d = (volume : Measure (PhaseSpace d)).withDensity fun z ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) *
        Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)) := by
    rw [show γ₂ d = (γ₁ d).prod (γ₁ d) from rfl, hstd, prod_withDensity (by fun_prop) (by fun_prop),
      ← Measure.volume_eq_prod]
    refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [g]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hπ : 0 < 2 * Real.pi := by positivity
    rw [mul_mul_mul_comm, ← Real.rpow_add hπ, ← Real.exp_add]; congr 2 <;> ring
  let s' : Set (PhaseSpace d) := s ∩ Φ ⁻¹' (D ∩ O)
  let ψ : PhaseSpace d → PhaseSpace d := s.piecewise Φ 0
  have hψ : Measurable ψ := ContinuousOn.measurable_piecewise
    (fun z hz ↦ (hΦ z hz).continuousAt.continuousWithinAt) continuous_zero.continuousOn hs
  have hs' : MeasurableSet s' := by
    have heq : s' = s ∩ ψ ⁻¹' (D ∩ O) := by
      ext z; simp only [s', mem_inter_iff, Set.mem_preimage]; constructor <;> rintro ⟨hz, h⟩
      · exact ⟨hz, by dsimp only [ψ]; rwa [Set.piecewise_eq_of_mem _ _ _ hz]⟩
      · exact ⟨hz, by dsimp only [ψ] at h; rwa [Set.piecewise_eq_of_mem _ _ _ hz] at h⟩
    rw [heq]; exact hs.inter (hψ (hD.inter hO))
  have himg : Φ '' s' = D ∩ O := by
    rw [image_inter_preimage, inter_eq_right.mpr (Set.inter_subset_left.trans hD_img)]
  let μvol : Measure (PhaseSpace d) := volume.prod volume
  have hcov : ∫⁻ z in s', ENNReal.ofReal |(DΦ z).det| ∂(volume : Measure (PhaseSpace d)) =
      volume (D ∩ O) := by
    have hc := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image μvol hs'
      (fun z hz ↦ (hΦ z hz.1).hasFDerivWithinAt) (hinj.mono inter_subset_left)
    rwa [show μvol = volume from (Measure.volume_eq_prod _ _).symm, himg] at hc
  let c := ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2) / C_det)
  calc c * volume (D ∩ O)
      = ∫⁻ z in s', c * ENNReal.ofReal |(DΦ z).det| ∂volume := by
          rw [← hcov, lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ z in s', ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) *
          Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)) ∂volume := by
        refine setLIntegral_mono' hs' fun z hz ↦ ?_
        have hzR := hsR hz.1; rw [Metric.mem_closedBall, dist_zero_right] at hzR
        have hz1 : ‖z.1‖ ^ 2 ≤ R ^ 2 := by
          have := (le_max_left ‖z.1‖ ‖z.2‖).trans hzR; nlinarith [norm_nonneg z.1]
        have hz2 : ‖z.2‖ ^ 2 ≤ R ^ 2 := by
          have := (le_max_right ‖z.1‖ ‖z.2‖).trans hzR; nlinarith [norm_nonneg z.2]
        have hcC : c * ENNReal.ofReal C_det =
            ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hC.ne']
        refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hdet z hz.1)) c).trans ?_
        rw [hcC]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    _ = γ₂ d s' := by rw [hγ₂, withDensity_apply _ hs']
    _ ≤ γ₂ d (s ∩ Φ ⁻¹' O) := measure_mono fun z hz ↦ ⟨hz.1, hz.2.2⟩

end TrajectoryRadiusAndGaussian

/-! ### 5. Uniform Small-Set Doeblin Minorization (`lemma_uniform_minor_sebes`) -/

section UniformMinorization

private lemma measurable_phiMap {d K : ℕ} (U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ∀ k, ContDiff ℝ 2 (U_seq k)) (φ h : ℝ) (a₁ a₂ : ℕ) (s₁ s₂ : ℝ)
    (p₀ : PhaseSpace d) :
    Measurable (phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀) := by
  have heq : phiMap U_seq φ h a₁ a₂ s₁ s₂ p₀ =
      fun Z ↦ ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ K := by
    funext Z; exact phiMap_apply U_seq φ h a₁ a₂ s₁ s₂ p₀ Z
  rw [heq]
  exact ((continuous_ebeIter_joint_le hU φ h p₀ K le_rfl).comp
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)).measurable

private lemma twoJump_pair_lower_bound {d m K₁ K₂ : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {L Lq qBound φ h ε h₀ R R_pos q_min qStar q_sw c_gauss : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (hK₂ : 0 < K₂) (hh : 0 ≤ h)
    (hq_min : 0 < q_min) (hqStar : 0 < qStar)
    (hq_pos : ∀ i k, i ≠ k → ∀ x ∈ Metric.closedBall 0 R_pos, q_min ≤ Q x i k)
    (hq_bound : ∀ x j, (Q x).departureRate j ≤ qStar)
    (hKh_hi : ((K₁ + K₂ : ℕ) : ℝ) * h ≤ ε + h₀)
    (hq_sw_eq : q_sw = min 1 ((ε / 2) * q_min) * Real.exp (-qStar * (ε + h₀)))
    (hkh2 : ε / 2 ≤ ((K₁ + K₂ : ℕ) : ℝ) * (h / 2))
    {D O : Set (PhaseSpace d)} (hO : MeasurableSet O)
    (p₀ : PhaseSpace d) (i₀ k_hat : Fin m) {a₁ a₂' : ℕ} (s₁ s₂ : ℝ)
    (G : RegimeState d m → ℝ≥0∞)
    (hG_eq : G = (O ×ˢ ({k_hat} : Set (Fin m))).indicator 1)
    (htraj_bd : ∀ (j₁ : Fin K₁ → Fin m) (j₂ : Fin K₂ → Fin m) (Z : PhaseSpace d),
      Z ∈ Metric.closedBall 0 R → ∀ r ≤ K₁ + K₂,
      (ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀ r).1 ∈
        Metric.closedBall 0 R_pos)
    (hball_use : ∀ (j₁ : Fin K₁ → Fin m) (j₂ : Fin K₂ → Fin m),
      let Φ := phiMap (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ p₀
      ∃ s : Set (PhaseSpace d), MeasurableSet s ∧ s ⊆ Metric.closedBall 0 R ∧
        ENNReal.ofReal c_gauss * volume (D ∩ O) ≤ γ₂ d (s ∩ Φ ⁻¹' O)) :
    ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O)) ≤
      ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
      ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
        ∫⁻ Z : PhaseSpace d,
          twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z ∂γ₂ d := by
  have hQ := h1.isMarkovSwitchingMatrix
  by_cases hik : i₀ = k_hat
  · subst hik
    let j₁ : Fin K₁ → Fin m := fun _ ↦ i₀; let j₂ : Fin K₂ → Fin m := fun _ ↦ i₀
    let i_tail₁ : Fin K₁ → Fin m := fun _ ↦ i₀; let i_tail₂ : Fin K₂ → Fin m := fun _ ↦ i₀
    obtain ⟨s, hs_m, _, hgauss⟩ := hball_use j₁ j₂
    have hsingle : ∫⁻ Z, twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z
          ∂γ₂ d ≤
        ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
        ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
          ∫⁻ Z, twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z ∂γ₂ d := by
      have s1 : ∫⁻ Z, twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z ∂γ₂ d ≤
          ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ it2 G s₁ s₂ Z ∂γ₂ d :=
        Finset.single_le_sum (f := fun it2 ↦ ∫⁻ Z,
          twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ it2 G s₁ s₂ Z ∂γ₂ d)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i_tail₂)
      have s2 : (∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ it2 G s₁ s₂ Z ∂γ₂ d) ≤
          ∑ it1 : Fin K₁ → Fin m, ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ it1 j₂ it2 G s₁ s₂ Z ∂γ₂ d :=
        Finset.single_le_sum (f := fun it1 ↦ ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
          twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ it1 j₂ it2 G s₁ s₂ Z ∂γ₂ d)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i_tail₁)
      have s3 : (∑ it1 : Fin K₁ → Fin m, ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ it1 j₂ it2 G s₁ s₂ Z ∂γ₂ d) ≤
          ∑ jj2 : Fin K₂ → Fin m, ∑ it1 : Fin K₁ → Fin m, ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ it1 jj2 it2 G s₁ s₂ Z ∂γ₂ d :=
        Finset.single_le_sum (f := fun jj2 ↦ ∑ it1 : Fin K₁ → Fin m, ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
          twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ it1 jj2 it2 G s₁ s₂ Z ∂γ₂ d)
          (fun _ _ ↦ zero_le) (Finset.mem_univ j₂)
      have s4 : (∑ jj2 : Fin K₂ → Fin m, ∑ it1 : Fin K₁ → Fin m, ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ it1 jj2 it2 G s₁ s₂ Z ∂γ₂ d) ≤
          ∑ jj1 : Fin K₁ → Fin m, ∑ jj2 : Fin K₂ → Fin m,
          ∑ it1 : Fin K₁ → Fin m, ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' jj1 it1 jj2 it2 G s₁ s₂ Z ∂γ₂ d :=
        Finset.single_le_sum (f := fun jj1 ↦ ∑ jj2 : Fin K₂ → Fin m,
          ∑ it1 : Fin K₁ → Fin m, ∑ it2 : Fin K₂ → Fin m, ∫⁻ Z,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' jj1 it1 jj2 it2 G s₁ s₂ Z ∂γ₂ d)
          (fun _ _ ↦ zero_le) (Finset.mem_univ j₁)
      exact s1.trans (s2.trans (s3.trans s4))
    refine le_trans ?_ hsingle
    have hlast : lastRegime i₀ (Fin.addCases i_tail₁ i_tail₂) = i₀ := by
      rw [lastRegime_append hK₂, lastRegime_def, dite_eq_right hK₂.ne']
    have hsw_ge (Z : PhaseSpace d) : ENNReal.ofReal q_sw ≤ ENNReal.ofReal (switchTrajWeight Q h
        (ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀) i₀
        (Fin.addCases j₁ j₂) (Fin.addCases i_tail₁ i_tail₂)) := by
      rw [hq_sw_eq]
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (Real.exp_pos _).le) ?_)
      rw [one_mul, show (Fin.addCases j₁ j₂ : Fin (K₁ + K₂) → Fin m) = fun _ ↦ i₀ by
          funext r; cases r using Fin.addCases <;> simp [j₁, j₂]]
      exact switchTrajWeight_eq_ge hQ hqStar hq_bound hh hKh_hi _ i₀
    let Φ := phiMap (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ p₀
    have hΦm : Measurable Φ :=
      measurable_phiMap (U ∘ Fin.addCases j₁ j₂) (fun k ↦ h1.contDiff _) φ h a₁ (2 * K₁ + a₂') s₁
        s₂ p₀
    have hrestr : ENNReal.ofReal q_sw * γ₂ d (s ∩ Φ ⁻¹' O) ≤
        ∫⁻ Z, twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z ∂γ₂ d := by
      rw [← setLIntegral_const (s ∩ Φ ⁻¹' O) (ENNReal.ofReal q_sw)]
      refine (setLIntegral_mono' (hs_m.inter (hΦm hO)) fun Z hZ ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [twoJumpDensity_def]
      have hG1 : G (Φ Z, lastRegime i₀ (Fin.addCases i_tail₁ i_tail₂)) = 1 := by
        rw [hlast, hG_eq]; exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨hZ.2, rfl⟩) _
      rw [hG1, mul_one]; exact hsw_ge Z
    exact (mul_le_mul_right hgauss _).trans hrestr
  · let trajSeq (r₀ : Fin (K₁ + K₂)) : Fin (K₁ + K₂) → Fin m :=
      fun r ↦ if r.1 < r₀.1 then i₀ else k_hat
    let mkTuple (r₀ : Fin (K₁ + K₂)) : (Fin K₁ → Fin m) × (Fin K₂ → Fin m) ×
        (Fin K₁ → Fin m) × (Fin K₂ → Fin m) :=
      (fun a ↦ trajSeq r₀ (Fin.castAdd K₂ a), fun b ↦ trajSeq r₀ (Fin.natAdd K₁ b),
       fun a ↦ trajSeq r₀ (Fin.castAdd K₂ a), fun b ↦ trajSeq r₀ (Fin.natAdd K₁ b))
    have hinj_tup : Function.Injective mkTuple := by
      intro r₀ r₁ hmk
      have h0 : ∀ r : Fin (K₁ + K₂), trajSeq r₀ r = trajSeq r₁ r := fun r ↦ by
        cases r using Fin.addCases with
        | left a => exact congrFun (congrArg Prod.fst hmk) a
        | right b => exact congrFun (congrArg Prod.fst (congrArg Prod.snd hmk)) b
      by_contra hne_r; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_r) with hlt | hgt
      · have hev := h0 r₀; dsimp only [trajSeq] at hev
        rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left hlt] at hev; exact hik hev.symm
      · have hev := h0 r₁; dsimp only [trajSeq] at hev
        rw [ite_eq_left hgt, ite_eq_right (Nat.lt_irrefl _)] at hev; exact hik hev
    have hsum_le_tup : ∑ r₀ : Fin (K₁ + K₂), ∫⁻ Z, twoJumpDensity U Q φ h p₀ i₀ a₁ a₂'
          (mkTuple r₀).1 (mkTuple r₀).2.2.1 (mkTuple r₀).2.1 (mkTuple r₀).2.2.2 G s₁ s₂ Z
          ∂γ₂ d ≤
        ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
        ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m, ∫⁻ Z,
          twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z ∂γ₂ d := by
      have hs_img := Finset.sum_le_sum_of_subset (f := fun t : (Fin K₁ → Fin m) ×
          (Fin K₂ → Fin m) × (Fin K₁ → Fin m) × (Fin K₂ → Fin m) ↦ ∫⁻ Z,
          twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' t.1 t.2.2.1 t.2.1 t.2.2.2 G s₁ s₂ Z ∂γ₂ d)
        (Finset.subset_univ (Finset.univ.image mkTuple))
      rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj_tup hxy)] at hs_img
      simpa only [Fintype.sum_prod_type] using hs_img
    refine le_trans ?_ hsum_le_tup
    have hterm_ge (r₀ : Fin (K₁ + K₂)) :
        ENNReal.ofReal ((h / 2) * q_min * Real.exp (-qStar * (ε + h₀))) *
          (ENNReal.ofReal c_gauss * volume (D ∩ O)) ≤
        ∫⁻ Z, twoJumpDensity U Q φ h p₀ i₀ a₁ a₂'
          (mkTuple r₀).1 (mkTuple r₀).2.2.1 (mkTuple r₀).2.1 (mkTuple r₀).2.2.2 G s₁ s₂ Z
          ∂γ₂ d := by
      obtain ⟨s, hs_m, hs_sub, hgauss⟩ := hball_use (mkTuple r₀).1 (mkTuple r₀).2.1
      let Φ := phiMap (U ∘ Fin.addCases (mkTuple r₀).1 (mkTuple r₀).2.1) φ h
        a₁ (2 * K₁ + a₂') s₁ s₂ p₀
      have hΦm : Measurable Φ :=
        measurable_phiMap (U ∘ Fin.addCases (mkTuple r₀).1 (mkTuple r₀).2.1)
          (fun k ↦ h1.contDiff _) φ h a₁ (2 * K₁ + a₂') s₁ s₂ p₀
      have hlast : lastRegime i₀ (Fin.addCases (mkTuple r₀).2.2.1 (mkTuple r₀).2.2.2) =
          k_hat := by
        rw [lastRegime_append hK₂, lastRegime_def, dite_eq_right hK₂.ne']
        dsimp only [mkTuple, trajSeq]
        exact ite_eq_right (by have := r₀.isLt; simp; omega)
      have hrestr : ENNReal.ofReal ((h / 2) * q_min * Real.exp (-qStar * (ε + h₀))) *
          γ₂ d (s ∩ Φ ⁻¹' O) ≤
          ∫⁻ Z, twoJumpDensity U Q φ h p₀ i₀ a₁ a₂'
            (mkTuple r₀).1 (mkTuple r₀).2.2.1 (mkTuple r₀).2.1 (mkTuple r₀).2.2.2 G s₁ s₂ Z
            ∂γ₂ d := by
        rw [← setLIntegral_const (s ∩ Φ ⁻¹' O) _]
        refine (setLIntegral_mono' (hs_m.inter (hΦm hO)) fun Z hZ ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)
        rw [twoJumpDensity_def]
        have hG1 : G (Φ Z,
            lastRegime i₀ (Fin.addCases (mkTuple r₀).2.2.1 (mkTuple r₀).2.2.2)) = 1 := by
          rw [hlast, hG_eq]; exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨hZ.2, rfl⟩) _
        rw [hG1, mul_one]; refine ENNReal.ofReal_le_ofReal ?_
        have hadd1 : Fin.addCases (mkTuple r₀).1 (mkTuple r₀).2.1 = trajSeq r₀ := by
          funext r; cases r using Fin.addCases <;> simp [mkTuple]
        rw [hadd1]
        exact switchTrajWeight_ne_ge hQ hqStar hq_min hq_bound hq_pos hh hKh_hi _
          (fun r hr ↦ hadd1 ▸ htraj_bd (mkTuple r₀).1 (mkTuple r₀).2.1 Z (hs_sub hZ.1) r hr) hik r₀
      exact (mul_le_mul_right hgauss _).trans hrestr
    have hsum_const := Finset.sum_le_sum fun r₀ (_ : r₀ ∈ Finset.univ) ↦ hterm_ge r₀
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      at hsum_const
    refine le_trans ?_ hsum_const; refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hq_sw_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_sw : min 1 ((ε / 2) * q_min) * Real.exp (-qStar * (ε + h₀)) ≤
        (ε / 2) * q_min * Real.exp (-qStar * (ε + h₀)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
    calc min 1 ((ε / 2) * q_min) * Real.exp (-qStar * (ε + h₀))
        ≤ (ε / 2) * q_min * Real.exp (-qStar * (ε + h₀)) := hle_sw
      _ ≤ ((K₁ + K₂ : ℕ) : ℝ) * (h / 2) * q_min * Real.exp (-qStar * (ε + h₀)) := by gcongr
      _ = ((K₁ + K₂ : ℕ) : ℝ) * ((h / 2) * q_min * Real.exp (-qStar * (ε + h₀))) := by ring

/-- **Uniform small-set Doeblin minorization for `[SEBES]`** (Lemma 4.2,
`lemma_uniform_minor_sebes`, `main.tex:486-500`): under `IsAssumption1`, `IsAssumption2`, `0 < lam`,
`0 < φ ≤ π/2`, and for every compact set `C : Set (PhaseSpace d)`, there exist `h`-independent
constants `ε ∈ (0, 1]`, `h₀ ∈ (0, ε / 12]`, `α > 0`, and a probability measure `ν` on
`RegimeState d m` such that for all `0 < h ≤ h₀` and `K_ε = ⌈ε / h⌉`, both the slice minorization
`α * ν (O ×ˢ {k}) ≤ (sebesKernel ... ^ K_ε) (p, i) (O ×ˢ {k})` and full small-set Doeblin
minorization `IsSmallSetDoeblinMinorized (sebesKernel ... ^ K_ε) (C ×ˢ Set.univ) α ν` hold. -/
theorem lemma_uniform_minor_sebes {d m : ℕ} [NeZero m]
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {L Lq qBound κ ℓ lam φ : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hlam : 0 < lam) (hφ0 : 0 < φ) (hφ_le : φ ≤ Real.pi / 2)
    {C : Set (PhaseSpace d)} (hC : IsCompact C) :
    ∃ ε h₀ α : ℝ, ∃ ν : Measure (RegimeState d m),
      0 < ε ∧ ε ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ ε / 12 ∧ 0 < α ∧ IsProbabilityMeasure ν ∧
      (∀ {h : ℝ}, 0 < h → h ≤ h₀ → ∀ p ∈ C, ∀ (i k : Fin m)
        ⦃O : Set (PhaseSpace d)⦄, MeasurableSet O →
        ENNReal.ofReal α * ν (O ×ˢ {k}) ≤
          (sebesKernel U Q (fun a b ↦ (h1.continuous_Q a b).measurable) lam φ h ^
            Nat.ceil (ε / h)) (p, i) (O ×ˢ {k})) ∧
      (∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        IsSmallSetDoeblinMinorized
          (sebesKernel U Q (fun a b ↦ (h1.continuous_Q a b).measurable) lam φ h ^
            Nat.ceil (ε / h)) (C ×ˢ Set.univ) α ν) := by
  classical
  let hQm : ∀ a b, Measurable (fun x ↦ Q x a b) := fun a b ↦ (h1.continuous_Q a b).measurable
  let G₀ : ℝ := ∑ k : Fin m, ‖gradient (U k) 0‖
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨R_raw, hC_sub_raw⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp hC.isBounded
  let R_C : ℝ := max R_raw 0; have hR_C : 0 ≤ R_C := le_max_right _ _
  have hC_sub : ∀ p ∈ C, ‖p‖ ≤ R_C := fun p hp ↦ by
    have := hC_sub_raw hp; rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨ε, h₀, r₀, R, C_det, _, hε, hε1, hh₀, hh₀_le, hr₀, hR, hCdet, _, hball⟩ :=
    minorization_preimage_ball d hφ0 hφ_le h1.L_pos hG₀ hR_C (0 : PhaseSpace d)
  let C₀ := ε * R / 2
  let R_pos := (3 * R_C + 16 * C₀) +
    6 * (L * ((3 * R_C + 8 * C₀ + 6 * G₀) * Real.exp (6 * L)) + G₀)
  obtain ⟨q_min, hq_min, hq_pos⟩ := exists_offDiag_min_pos h1 h2 R_pos
  let qStar : ℝ := max 1 ((m : ℝ) * qBound)
  have hqStar : 0 < qStar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let q_sw : ℝ := min 1 ((ε / 2) * q_min) * Real.exp (-qStar * (ε + h₀))
  have hq_sw : 0 < q_sw := mul_pos (lt_min zero_lt_one (by positivity)) (Real.exp_pos _)
  let c_gauss : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2) / C_det
  have hc_gauss : 0 < c_gauss := by dsimp only [c_gauss]; positivity
  let D : Set (PhaseSpace d) := Metric.closedBall (0 : PhaseSpace d) (r₀ / 2)
  have hD_meas : MeasurableSet D := measurableSet_closedBall
  have hD_pos : 0 < volume D := Metric.measure_closedBall_pos volume 0 (half_pos hr₀)
  have hD_lt_top : volume D < ⊤ := measure_closedBall_lt_top
  let ν_phase : Measure (PhaseSpace d) := (volume D)⁻¹ • volume.restrict D
  have hν_phase_prob : IsProbabilityMeasure ν_phase := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hD_pos.ne' hD_lt_top.ne⟩
  let ν : Measure (RegimeState d m) := switchingMixtureMeasure (fun _ : Fin m ↦ ν_phase)
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_switchingMixtureMeasure _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let α_slice : ℝ := Real.exp (-lam * (ε + h₀)) * lam ^ 2 * q_sw * (ε / 12) ^ 2 * c_gauss *
    (volume D).toReal
  have hvolD_toReal : 0 < (volume D).toReal := ENNReal.toReal_pos hD_pos.ne' hD_lt_top.ne
  have hα_slice : 0 < α_slice := by dsimp only [α_slice]; positivity
  let α : ℝ := (m : ℝ) * α_slice; have hα : 0 < α := mul_pos hm_pos hα_slice
  have hslice_all : ∀ {h : ℝ}, 0 < h → h ≤ h₀ → ∀ p ∈ C, ∀ (i k : Fin m)
      ⦃O : Set (PhaseSpace d)⦄, MeasurableSet O →
      ENNReal.ofReal α * ν (O ×ˢ {k}) ≤
        (sebesKernel U Q hQm lam φ h ^ Nat.ceil (ε / h)) (p, i) (O ×ˢ {k}) := by
    intro h hh hh_le p₀ hp₀ i₀ k_hat O hO
    have hh_eps12 : h ≤ ε / 12 := hh_le.trans hh₀_le
    let K := Nat.ceil (ε / h)
    have hKh_lo : ε ≤ (K : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil (ε / h))
    have hKh_hi : (K : ℝ) * h ≤ ε + h₀ := by
      have h1_c := Nat.ceil_lt_add_one (div_pos hε hh).le
      have h2_c : (K : ℝ) * h < (ε / h + 1) * h := mul_lt_mul_of_pos_right h1_c hh
      rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2_c; linarith only [h2_c, hh_le]
    let K₁ := Nat.ceil (ε / (3 * h))
    have hK₁_hi : (K₁ : ℝ) * h < 2 * ε / 3 := by
      have h1_c := Nat.ceil_lt_add_one (div_pos hε (by positivity : 0 < 3 * h)).le
      have h2_c : (K₁ : ℝ) * h < (ε / (3 * h) + 1) * h := mul_lt_mul_of_pos_right h1_c hh
      rw [add_mul, show ε / (3 * h) * h = ε / 3 by field_simp [hh.ne'], one_mul] at h2_c
      linarith only [h2_c, hh_eps12, hε]
    have hK₁_lt : K₁ < K := by
      have : (K₁ : ℝ) * h < (K : ℝ) * h := by linarith only [hK₁_hi, hKh_lo, hε]
      exact_mod_cast (mul_lt_mul_iff_of_pos_right hh).mp this
    let K₂ := K - K₁; have hK₂ : 0 < K₂ := Nat.sub_pos_of_lt hK₁_lt
    have hK_eq : K₁ + K₂ = K := Nat.add_sub_cancel' hK₁_lt.le
    let A₁ := (Finset.range (2 * K₁)).filter
      (fun a : ℕ ↦ ε / 6 ≤ (a : ℝ) * (h / 2) ∧ ((a + 1 : ℕ) : ℝ) * (h / 2) ≤ 2 * ε / 6)
    let A₂ := (Finset.range (2 * K)).filter
      (fun a : ℕ ↦ 4 * ε / 6 ≤ (a : ℝ) * (h / 2) ∧ ((a + 1 : ℕ) : ℝ) * (h / 2) ≤ 5 * ε / 6)
    have hA₂_ge : ∀ a ∈ A₂, 2 * K₁ ≤ a := fun a ha ↦ by
      have ha1 := (Finset.mem_filter.mp ha).2.1
      have h1_a : ((2 * K₁ : ℕ) : ℝ) * (h / 2) < (a : ℝ) * (h / 2) := by
        rw [show ((2 * K₁ : ℕ) : ℝ) * (h / 2) = (K₁ : ℝ) * h by push_cast; ring]
        linarith only [hK₁_hi, ha1]
      exact_mod_cast ((mul_lt_mul_iff_of_pos_right (half_pos hh)).mp h1_a).le
    let A₂_shift := A₂.image (fun a ↦ a - 2 * K₁)
    have hA₁_lt : ∀ a₁ ∈ A₁, a₁ < 2 * K₁ := fun a₁ ha₁ ↦
      Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have hA₂_lt : ∀ a₂' ∈ A₂_shift, a₂' < 2 * K₂ := fun a₂' ha₂' ↦ by
      rcases Finset.mem_image.mp ha₂' with ⟨a, ha, rfl⟩
      have haK := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have ha_ge := hA₂_ge a ha; dsimp only [K₂]; omega
    have hA₁_card : ε / 12 ≤ (A₁.card : ℝ) * (h / 2) := by
      refine card_filter_halfStep_ge hh hh_eps12 (by positivity) (by linarith only [hε]) ?_
      have h1_eq : 2 * ε / 6 = ε / 3 := by ring
      have h2_c := (div_le_iff₀ (by positivity : 0 < 3 * h)).mp (Nat.le_ceil (ε / (3 * h)))
      rw [h1_eq, show ((2 * K₁ : ℕ) : ℝ) * (h / 2) = (K₁ : ℝ) * h by push_cast; ring]
      linarith only [h2_c, show (K₁ : ℝ) * (3 * h) = 3 * ((K₁ : ℝ) * h) by ring]
    have hA₂_card : ε / 12 ≤ (A₂_shift.card : ℝ) * (h / 2) := by
      have hinj : Set.InjOn (fun a ↦ a - 2 * K₁) (A₂ : Set ℕ) := fun x hx y hy hxy ↦ by
        dsimp only at hxy; have h1_x := hA₂_ge x hx; have h2_y := hA₂_ge y hy; omega
      rw [Finset.card_image_of_injOn hinj]
      refine card_filter_halfStep_ge hh hh_eps12 (by positivity) (by linarith only [hε]) ?_
      rw [show ((2 * K : ℕ) : ℝ) * (h / 2) = (K : ℝ) * h by push_cast; ring]
      linarith only [hKh_lo, hε]
    let G : RegimeState d m → ℝ≥0∞ := (O ×ˢ ({k_hat} : Set (Fin m))).indicator 1
    have hG : Measurable G := measurable_one.indicator (hO.prod (measurableSet_singleton k_hat))
    have htwo := sebesKernel_pow_two_jump_bound (U := U) (Q := Q) (φ := φ) h1.contDiff hQm
      h1.isMarkovSwitchingMatrix hlam hh hK₂ A₁ A₂_shift hA₁_lt hA₂_lt p₀ i₀ hG
    rw [hK_eq] at htwo
    have hG_eval : (sebesKernel U Q hQm lam φ h ^ K) (p₀, i₀) (O ×ˢ {k_hat}) =
        ∫⁻ z', G z' ∂((sebesKernel U Q hQm lam φ h ^ K) (p₀, i₀)) :=
      (lintegral_indicator_one (hO.prod (measurableSet_singleton k_hat))).symm
    rw [← hG_eval] at htwo
    have hpair_ge : ∀ a₁ ∈ A₁, ∀ a₂' ∈ A₂_shift, ∀ s₁ ∈ Set.Ioo 0 (h / 2),
        ∀ s₂ ∈ Set.Ioo 0 (h / 2),
        ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O)) ≤
          ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
          ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
            ∫⁻ Z : PhaseSpace d,
              twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z ∂γ₂ d := by
      intro a₁ ha₁ a₂' ha₂' s₁ hs₁ s₂ hs₂
      rcases Finset.mem_image.mp ha₂' with ⟨a₂, ha₂_mem, ha₂'_eq⟩
      have ha₂_eq : 2 * K₁ + a₂' = a₂ := by
        rw [← ha₂'_eq]; exact Nat.add_sub_cancel' (hA₂_ge a₂ ha₂_mem)
      have ha₁_bds := (Finset.mem_filter.mp ha₁).2
      have ha₂_bds := (Finset.mem_filter.mp ha₂_mem).2
      let τ₁ : ℝ := (a₁ : ℝ) * (h / 2) + s₁; let τ₂ : ℝ := (a₂ : ℝ) * (h / 2) + s₂
      have hτ₁ : τ₁ ∈ Set.Icc (ε / 6) (2 * ε / 6) :=
        ⟨by dsimp only [τ₁]; linarith only [ha₁_bds.1, hs₁.1], by
          have : ((a₁ + 1 : ℕ) : ℝ) * (h / 2) = (a₁ : ℝ) * (h / 2) + h / 2 := by push_cast; ring
          dsimp only [τ₁]; linarith only [ha₁_bds.2, hs₁.2, this]⟩
      have hτ₂ : τ₂ ∈ Set.Icc (4 * ε / 6) (5 * ε / 6) :=
        ⟨by dsimp only [τ₂]; linarith only [ha₂_bds.1, hs₂.1], by
          have : ((a₂ + 1 : ℕ) : ℝ) * (h / 2) = (a₂ : ℝ) * (h / 2) + h / 2 := by push_cast; ring
          dsimp only [τ₂]; linarith only [ha₂_bds.2, hs₂.2, this]⟩
      have hfl₁ : Nat.floor (τ₁ / (h / 2)) = a₁ := by
        rw [Nat.floor_eq_iff (div_nonneg (by linarith only [hτ₁.1, hε]) (half_pos hh).le),
          le_div_iff₀ (half_pos hh), div_lt_iff₀ (half_pos hh)]
        refine ⟨by dsimp only [τ₁]; linarith only [hs₁.1], ?_⟩
        dsimp only [τ₁]; linarith only [hs₁.2]
      have hfl₂ : Nat.floor (τ₂ / (h / 2)) = 2 * K₁ + a₂' := by
        rw [ha₂_eq, Nat.floor_eq_iff (div_nonneg (by linarith only [hτ₂.1, hε]) (half_pos hh).le),
          le_div_iff₀ (half_pos hh), div_lt_iff₀ (half_pos hh)]
        refine ⟨by dsimp only [τ₂]; linarith only [hs₂.1], ?_⟩
        dsimp only [τ₂]; linarith only [hs₂.2]
      have hs₁_eq : τ₁ - (a₁ : ℝ) * (h / 2) = s₁ := by dsimp only [τ₁]; ring
      have hs₂_eq : τ₂ - ((2 * K₁ + a₂' : ℕ) : ℝ) * (h / 2) = s₂ := by
        rw [ha₂_eq]; dsimp only [τ₂]; ring
      have hG₀_bd : ∀ k : Fin m, ‖gradient (U k) 0‖ ≤ G₀ := fun k ↦
        Finset.single_le_sum (f := fun j ↦ ‖gradient (U j) 0‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
      have htraj_bd : ∀ (j₁ : Fin K₁ → Fin m) (j₂ : Fin K₂ → Fin m) (Z : PhaseSpace d),
          Z ∈ Metric.closedBall 0 R → ∀ r ≤ K₁ + K₂,
          (ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀ r).1 ∈
            Metric.closedBall 0 R_pos := fun j₁ j₂ Z hZ r hr ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_ebeIter_fst_le_local hh.le hε hε1 (by have := hA₁_lt a₁ ha₁; omega)
          (Set.Ioo_subset_Icc_self hs₁) (Set.Ioo_subset_Icc_self hs₂)
          (show ((K₁ + K₂ : ℕ) : ℝ) * h ≤ 2 * ε by
            rw [hK_eq]; linarith only [hKh_hi, hh₀_le, hε])
          hR_C hR.le h1.L_pos.le hG₀ (fun k x y ↦ h1.grad_lipschitz _ x y)
          (fun k ↦ hG₀_bd _) (hC_sub p₀ hp₀) hZ hr
      have hball_use (j₁ : Fin K₁ → Fin m) (j₂ : Fin K₂ → Fin m) :
          let Φ := phiMap (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ p₀
          ∃ s : Set (PhaseSpace d), MeasurableSet s ∧ s ⊆ Metric.closedBall 0 R ∧
            ENNReal.ofReal c_gauss * volume (D ∩ O) ≤ γ₂ d (s ∩ Φ ⁻¹' O) := by
        have hU_seq := hball (K := K) (h := h) (τ₁ := τ₁) (τ₂ := τ₂)
          (U ∘ Fin.addCases j₁ j₂ ∘ Fin.cast hK_eq.symm) p₀ hh hh_le hKh_lo hKh_hi hτ₁ hτ₂
          (fun k ↦ h1.contDiff _) (fun k x ↦ norm_hessian_le_of_isAssumption1 h1 _ x)
          (fun k ↦ by simpa only [Function.comp_apply] using hG₀_bd _) (hC_sub p₀ hp₀)
        simp only [hfl₁, hs₁_eq, hfl₂, hs₂_eq] at hU_seq
        obtain ⟨Z₀, hs_sub, hinj, hsurj, hderiv, hdet_le, _⟩ := hU_seq
        have hphi_eq : phiMap (U ∘ Fin.addCases j₁ j₂ ∘ Fin.cast hK_eq.symm) φ h a₁
            (2 * K₁ + a₂') s₁ s₂ p₀ =
            phiMap (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ p₀ := by
          funext Z; simp only [phiMap_apply]
          have heq_r : ∀ r ≤ K₁ + K₂, ebeIter (U ∘ Fin.addCases j₁ j₂ ∘ Fin.cast hK_eq.symm) φ h
              a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀ r =
              ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀ r := by
            intro r hr; induction r with
            | zero => rw [ebeIter_zero, ebeIter_zero]
            | succ r ih =>
              rw [ebeIter_succ_lt (hk := hK_eq ▸ hr), ebeIter_succ_lt (hk := hr), ih (by omega)]
              rfl
          exact (congrArg (ebeIter (U ∘ Fin.addCases j₁ j₂ ∘ Fin.cast hK_eq.symm) φ h a₁
            (2 * K₁ + a₂') s₁ s₂ Z p₀) hK_eq.symm).trans (heq_r (K₁ + K₂) le_rfl)
        rw [hphi_eq] at hinj hsurj hderiv
        refine ⟨Metric.closedBall Z₀ (R / 2), measurableSet_closedBall, hs_sub,
          stdGaussian_prod_inter_preimage_ge measurableSet_closedBall hs_sub hD_meas hO
            hsurj hinj hderiv hCdet hdet_le⟩
      exact twoJump_pair_lower_bound h1 hK₂ hh.le hq_min hqStar hq_pos
        (fun x j ↦ departureRate_le_max_mul_qBound h1 x j)
        (hK_eq.symm ▸ hKh_hi) rfl (by rw [hK_eq]; linarith only [hKh_lo])
        hO p₀ i₀ k_hat s₁ s₂ G rfl htraj_bd hball_use
    have hIoo_eval (c : ℝ≥0∞) :
        ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2), c ∂volume ∂volume =
          c * ENNReal.ofReal (h / 2) * ENNReal.ofReal (h / 2) := by
      rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo, sub_zero]
    have hterm_a (a₁ : ℕ) (ha₁ : a₁ ∈ A₁) (a₂' : ℕ) (ha₂' : a₂' ∈ A₂_shift) :
        (ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O))) *
          ENNReal.ofReal (h / 2) * ENNReal.ofReal (h / 2) ≤
        ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
          ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
          ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ Z : PhaseSpace d,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z
              ∂γ₂ d ∂volume ∂volume := by
      let ι := (Fin K₁ → Fin m) × (Fin K₂ → Fin m) × (Fin K₁ → Fin m) × (Fin K₂ → Fin m)
      let F_idx (k : ι) (s₁ s₂ : ℝ) : ℝ≥0∞ := ∫⁻ Z : PhaseSpace d,
        twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' k.1 k.2.2.1 k.2.1 k.2.2.2 G s₁ s₂ Z ∂γ₂ d
      have hm_F (k : ι) : Measurable (fun q : ℝ × ℝ ↦ F_idx k q.1 q.2) :=
        (measurable_twoJumpDensity h1.contDiff hQm φ h p₀ i₀ a₁ a₂' k.1 k.2.2.1 k.2.1 k.2.2.2
          hG).lintegral_prod_right'
      have hswap : (∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
          ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
          ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2),
            F_idx (j₁, j₂, i_tail₁, i_tail₂) s₁ s₂ ∂volume ∂volume) =
          ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2),
            ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
            ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
              F_idx (j₁, j₂, i_tail₁, i_tail₂) s₁ s₂ ∂volume ∂volume := by
        have hs1 := lintegral_Ioo_Ioo_fintype_sum (h / 2) hm_F
        simpa only [ι, Fintype.sum_prod_type] using hs1
      rw [hswap, ← hIoo_eval]
      refine setLIntegral_mono' measurableSet_Ioo fun s₁ hs₁ ↦ ?_
      refine setLIntegral_mono' measurableSet_Ioo fun s₂ hs₂ ↦ ?_
      exact hpair_ge a₁ ha₁ a₂' ha₂' s₁ hs₁ s₂ hs₂
    have hsum_a : ENNReal.ofReal ((ε / 12) ^ 2) *
          (ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O))) ≤
        ∑ a₁ ∈ A₁, ∑ a₂' ∈ A₂_shift, ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
          ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
          ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ Z : PhaseSpace d,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z
              ∂γ₂ d ∂volume ∂volume := by
      have hs := Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.sum_le_sum fun a₂' ha₂' ↦
        hterm_a a₁ ha₁ a₂' ha₂'
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hs
      refine le_trans ?_ hs
      have hcard_mul : ENNReal.ofReal ((ε / 12) ^ 2) ≤
          (A₁.card : ℝ≥0∞) * ((A₂_shift.card : ℝ≥0∞) *
            (ENNReal.ofReal (h / 2) * ENNReal.ofReal (h / 2))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (half_pos hh).le, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (ε / 12) ^ 2 = (ε / 12) * (ε / 12) := sq _
          _ ≤ ((A₁.card : ℝ) * (h / 2)) * ((A₂_shift.card : ℝ) * (h / 2)) :=
              mul_le_mul hA₁_card hA₂_card (by positivity) (by positivity)
          _ = (A₁.card : ℝ) * ((A₂_shift.card : ℝ) * (h / 2 * (h / 2))) := by ring
      calc ENNReal.ofReal ((ε / 12) ^ 2) *
            (ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O)))
          ≤ ((A₁.card : ℝ≥0∞) * ((A₂_shift.card : ℝ≥0∞) *
              (ENNReal.ofReal (h / 2) * ENNReal.ofReal (h / 2)))) *
              (ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O))) :=
              mul_le_mul' hcard_mul le_rfl
        _ = (A₁.card : ℝ≥0∞) * ((A₂_shift.card : ℝ≥0∞) *
              ((ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O))) *
                ENNReal.ofReal (h / 2) * ENNReal.ofReal (h / 2))) := by ring
    have hexp_le : ENNReal.ofReal (Real.exp (-lam * (ε + h₀)) * lam ^ 2) ≤
        ENNReal.ofReal (Real.exp (-lam * (K : ℝ) * h) * lam ^ 2) := by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ?_) (sq_nonneg lam))
      calc -lam * (ε + h₀) ≤ -lam * ((K : ℝ) * h) := by nlinarith only [hlam.le, hKh_hi]
        _ = -lam * (K : ℝ) * h := by ring
    have hν_eval : ν (O ×ˢ {k_hat}) = (m : ℝ≥0∞)⁻¹ * ((volume D)⁻¹ * volume (D ∩ O)) := by
      dsimp only [ν]
      rw [switchingMixtureMeasure_apply _ (hO.prod (measurableSet_singleton k_hat)),
        Finset.sum_eq_single k_hat (fun l _ hne ↦ by simp [hne])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
      have hpre : {x : PhaseSpace d | (x, k_hat) ∈ O ×ˢ ({k_hat} : Set (Fin m))} = O := by
        ext x; simp
      rw [hpre]; dsimp only [ν_phase]
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hO, Set.inter_comm]
    have hα_eq : ENNReal.ofReal α * ν (O ×ˢ {k_hat}) =
        ENNReal.ofReal (Real.exp (-lam * (ε + h₀)) * lam ^ 2) *
          (ENNReal.ofReal ((ε / 12) ^ 2) *
            (ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O)))) := by
      rw [hν_eval]
      have hm_cancel : ENNReal.ofReal (m : ℝ) * (m : ℝ≥0∞)⁻¹ = 1 := by
        rw [ENNReal.ofReal_natCast]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)
      have hD_cancel : ENNReal.ofReal (volume D).toReal * (volume D)⁻¹ = 1 := by
        rw [ENNReal.ofReal_toReal hD_lt_top.ne]
        exact ENNReal.mul_inv_cancel hD_pos.ne' hD_lt_top.ne
      dsimp only [α, α_slice]
      rw [ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      calc _ = (ENNReal.ofReal (m : ℝ) * (m : ℝ≥0∞)⁻¹) *
            (ENNReal.ofReal (volume D).toReal * (volume D)⁻¹) *
            (ENNReal.ofReal (Real.exp (-lam * (ε + h₀)) * lam ^ 2) *
              (ENNReal.ofReal ((ε / 12) ^ 2) *
                (ENNReal.ofReal q_sw * (ENNReal.ofReal c_gauss * volume (D ∩ O))))) := by ring
        _ = _ := by rw [hm_cancel, hD_cancel, one_mul, one_mul]
    rw [hα_eq]
    exact ((mul_le_mul hexp_le hsum_a (zero_le) (zero_le))).trans htwo
  refine ⟨ε, h₀, α, ν, hε, hε1, hh₀, hh₀_le, hα, hν_prob, hslice_all, fun hh hh_le ↦ ?_⟩
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨hα.le, hν_prob, fun ⟨p, i⟩ hp A hA ↦ ?_⟩
  let A_s : Fin m → Set (PhaseSpace d) := fun k ↦ {x : PhaseSpace d | (x, k) ∈ A}
  have hAm : ∀ k, MeasurableSet (A_s k) :=
    fun k ↦ hA.preimage (measurable_id.prodMk measurable_const)
  have hUnion : A = ⋃ k : Fin m, (A_s k ×ˢ ({k} : Set (Fin m))) := by ext ⟨_, _⟩; simp [A_s]
  have hDisj : Pairwise (fun a b : Fin m ↦ Disjoint (A_s a ×ˢ ({a} : Set (Fin m)))
      (A_s b ×ˢ ({b} : Set (Fin m)))) :=
    fun _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
  have hmeas_slice : ∀ k : Fin m, MeasurableSet (A_s k ×ˢ ({k} : Set (Fin m))) :=
    fun k ↦ (hAm k).prod (measurableSet_singleton k)
  rw [hUnion, measure_iUnion hDisj hmeas_slice, tsum_fintype,
    measure_iUnion hDisj hmeas_slice, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hslice_all hh hh_le p hp.1 i k (hAm k)

end UniformMinorization

end Papers.arxiv_2606_13234
