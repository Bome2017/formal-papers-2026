module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2601_04444.RademacherLevels
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Papers.arxiv_2601_04444.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Rademacher Norm Estimation: Full Estimator and Theorem `thm:rademacher-norm`

Formalizes the second half of Section 5.1 of `arXiv:2601.04444`:
- Corollary `lem:expectation-qhat_j` (`expect_rHatLevel_approx`) and Lemma
  `lem:concentration-qhat_j` (`concentration_rHatLevel`).
- Algorithms `alg:choose-indices` (`chooseIndicesPMF`) and `alg:build-estimator`
  (`rawBuildEstimator`), packaged as `rawRademacherScheme`.
- Repaired Theorem `thm:rademacher-norm` (`rademacherNorm_estimation`) achieving additive error `α`
  with probability at least `2 / 3` using `M ≤ C * (log (2 / α))⁶ / α² = Õ(1 / α²)` nonadaptive
  queries (the literal `O(1 / α²)` statement in L990 is refuted in `RademacherLowerBound.lean`).
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

section LevelEstimator

/-- True level contribution `r_j = E_{k ← [N]}[v_k² * 1_{L(v_k) = j}]` (Section 5.1). -/
noncomputable def levelMass {N : ℕ} (α : ℝ) (j : ℕ) (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, v k ^ 2 * levelProb (radJ α) (radN0 α) j (v k)

theorem levelMass_nonneg {N : ℕ} (α : ℝ) (j : ℕ) (v : Fin N → ℝ) : 0 ≤ levelMass α j v := by
  unfold levelMass
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ ↦ ?_))
  exact mul_nonneg (sq_nonneg _) (levelProb_nonneg _ _ _ _)

/-- Exact decomposition `r = ∑_{j=0}^J r_j + r_{J+1}` (L1298 in `arXiv:2601.04444`). -/
theorem sum_levelMass_eq_rmsNorm_sq {N : ℕ} (α : ℝ) (v : Fin N → ℝ) :
    (∑ j ∈ Finset.range (radJ α + 1), levelMass α j v) + levelMass α (radJ α + 1) v =
      rmsNorm v ^ 2 := by
  rw [← Finset.sum_range_succ, rmsNorm_sq]
  unfold levelMass
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [← Finset.mul_sum, sum_levelProb_eq_one, mul_one]

/-- Tail mass bound `r_{J+1} ≤ 21 * α²` (L1302 in `arXiv:2601.04444`). -/
theorem tail_levelMass_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    {v : Fin N → ℝ} (hv : ∀ k, v k ∈ Set.Icc (-1 : ℝ) 1) :
    levelMass α (radJ α + 1) v ≤ 21 * α ^ 2 := by
  set J := radJ α
  set n₀ := radN0 α
  rcases radJ_bounds hα0 hα16 with ⟨_, hinv_lt, _⟩
  have h2J_le : (2 : ℝ)⁻¹ ^ J ≤ 2 * α := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    rw [inv_pow]
    rw [inv_le_comm₀ hpow_pos (by positivity)]
    have : (2 * α)⁻¹ = (1 / α) / 2 := by field_simp [hα0.ne']
    rw [this]
    have hpow1 : (2 : ℝ) ^ (J + 1) = (2 : ℝ) ^ J * 2 := pow_succ _ _
    linarith
  have h_each : ∀ k : Fin N, v k ^ 2 * levelProb J n₀ (J + 1) (v k) ≤ 21 * α ^ 2 := by
    intro k
    set x := v k
    have hx := hv k
    by_cases hsmall : |x| ≤ (22 / 10 : ℝ) * (2 : ℝ)⁻¹ ^ J
    · have hx2 : x ^ 2 ≤ 20 * α ^ 2 := by
        have h1 : |x| ≤ (44 / 10 : ℝ) * α := by linarith
        have h2 : x ^ 2 ≤ ((44 / 10 : ℝ) * α) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg x) h1 2
        nlinarith [sq_nonneg α]
      have hp1 : levelProb J n₀ (J + 1) x ≤ 1 := levelProb_le_one J n₀ (J + 1) x
      nlinarith [sq_nonneg x, levelProb_nonneg J n₀ (J + 1) x, sq_nonneg α]
    · have hp_le : levelProb J n₀ (J + 1) x ≤ α ^ 2 :=
        levelProb_top_le_of_gt hα0 hα16 hx hsmall
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [levelProb_nonneg J n₀ (J + 1) x, sq_nonneg α]
  unfold levelMass
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc (1 / (N : ℝ)) * ∑ k : Fin N, v k ^ 2 * levelProb J n₀ (J + 1) (v k)
      ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, (21 * α ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ ↦ h_each k)) (by positivity)
    _ = 21 * α ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- Joint distribution of one sampled coordinate `k ∈ Fin N` and its trial outcome at level `j`. -/
noncomputable def levelTrialPMF {N : ℕ} (hN : 1 ≤ N) (α : ℝ) (j : ℕ) (v : Fin N → ℝ) :
    PMF (Fin N × TrialSample j (radN0 α)) :=
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin N)).bind fun k ↦
    (trialPMF j (radN0 α) (v k)).map (k, ·)

/-- Level-`j` estimator `r̂_j = (1 / T_j) ∑_{t=1}^{T_j} r̂_{j,t}` (Algorithm 4, L1103). -/
noncomputable def rHatLevel {N : ℕ} (α : ℝ) (j : ℕ)
    (samples : Fin (radT α j) → Fin N × TrialSample j (radN0 α)) : ℝ :=
  (1 / (radT α j : ℝ)) * ∑ t : Fin (radT α j), rHatTrial j (radN0 α) (samples t).2

/-- Expected value of a single random trial `(k, s) ~ levelTrialPMF` at level `j`. -/
noncomputable def levelTrialMean {N : ℕ} (hN : 1 ≤ N) (α : ℝ) (j : ℕ) (v : Fin N → ℝ) : ℝ :=
  ∑ p : Fin N × TrialSample j (radN0 α),
    (levelTrialPMF hN α j v p).toReal * rHatTrial j (radN0 α) p.2

theorem levelTrialMean_nonneg {N : ℕ} (hN : 1 ≤ N) (α : ℝ) (j : ℕ) (v : Fin N → ℝ) :
    0 ≤ levelTrialMean hN α j v := by
  unfold levelTrialMean
  refine Finset.sum_nonneg (fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_)
  exact (rHatTrial_mem_Icc j (radN0 α) p.2).1

/-- Corollary `lem:expectation-qhat_j` (L1226 in `arXiv:2601.04444`):
For `j ≤ J`, `|E[r̂_j] - r_j| ≤ 4 * α²`. -/
theorem expect_rHatLevel_approx {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    {j : ℕ} (hj : j ≤ radJ α) {v : Fin N → ℝ} (hv : ∀ k, v k ∈ Set.Icc (-1 : ℝ) 1) :
    |levelTrialMean hN α j v - levelMass α j v| ≤ 4 * α ^ 2 := by
  classical
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmean_eq :
      levelTrialMean hN α j v =
        (1 / (N : ℝ)) * ∑ k : Fin N, ∑ s : TrialSample j (radN0 α),
          (trialPMF j (radN0 α) (v k) s).toReal * rHatTrial j (radN0 α) s := by
    unfold levelTrialMean levelTrialPMF
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    have hp_apply :
        (((Cslib.Probability.PMF.uniformOfFintype (Fin N)).bind fun k' ↦
          (trialPMF j (radN0 α) (v k')).map (k', ·)) (k, s)).toReal =
        (1 / (N : ℝ)) * (trialPMF j (radN0 α) (v k) s).toReal := by
      simp only [PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fin, tsum_fintype, Prod.mk.injEq]
      have h_in : ∀ k' : Fin N,
          ∑ s' : TrialSample j (radN0 α),
            (if k = k' ∧ s = s' then trialPMF j (radN0 α) (v k') s' else 0) =
          if k = k' then trialPMF j (radN0 α) (v k) s else 0 := by
        intro k'
        by_cases hk : k = k'
        · subst hk; simp
        · simp [hk]
      simp_rw [h_in]
      simp [ENNReal.toReal_mul, ENNReal.toReal_inv, one_div]
    rw [hp_apply, mul_assoc]
  rw [hmean_eq]
  unfold levelMass
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (N : ℝ)) *
        |∑ k : Fin N, ((∑ s : TrialSample j (radN0 α),
          (trialPMF j (radN0 α) (v k) s).toReal * rHatTrial j (radN0 α) s) -
          v k ^ 2 * levelProb (radJ α) (radN0 α) j (v k))|
      ≤ (1 / (N : ℝ)) * ∑ k : Fin N,
          |(∑ s : TrialSample j (radN0 α),
            (trialPMF j (radN0 α) (v k) s).toReal * rHatTrial j (radN0 α) s) -
            v k ^ 2 * levelProb (radJ α) (radN0 α) j (v k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, (4 * α ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun k _ ↦ expect_rHatTrial_approx hα0 hα16 hj (hv k)))
          (by positivity)
    _ = 4 * α ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- Lemma `lem:concentration-qhat_j` (L1239 in `arXiv:2601.04444`):
For `j ≤ J`, with probability at least `1 - 2 * α³`,
`|r̂_j - r_j| ≤ 24 * log(1 / α) * α * √r_j + 168 * log(1 / α) * α²`. -/
theorem concentration_rHatLevel {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16)
    {j : ℕ} (hj : j ≤ radJ α) {v : Fin N → ℝ} (hv : ∀ k, v k ∈ Set.Icc (-1 : ℝ) 1) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin (radT α j) ↦ levelTrialPMF hN α j v)).toOuterMeasure
      {samples | 24 * Real.log (1 / α) * α * Real.sqrt (levelMass α j v) +
          168 * Real.log (1 / α) * α ^ 2 <
        |rHatLevel α j samples - levelMass α j v|}).toReal ≤ 2 * α ^ 3 := by
  set T := radT α j
  set B : ℝ := 16 * (4 : ℝ)⁻¹ ^ j
  set γ : ℝ := 6 * Real.log (1 / α)
  set μj := levelTrialMean hN α j v
  set rj := levelMass α j v
  have hlog_ge := log_inv_ge_two_of_le hα0 hα16
  have hγ_ge : 1 ≤ γ := by dsimp only [γ]; linarith
  have hT_ge_real : 1 / (α ^ 2 * (4 : ℝ) ^ j) ≤ (T : ℝ) := radT_ge α j
  rcases radJ_bounds hα0 hα16 with ⟨h2J_le, _, _⟩
  have h4j_le : (4 : ℝ) ^ j ≤ 1 / α ^ 2 := by
    have h2j : (2 : ℝ) ^ j ≤ 1 / α :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans h2J_le
    have hsq : ((2 : ℝ) ^ j) ^ 2 ≤ (1 / α) ^ 2 := pow_le_pow_left₀ (by positivity) h2j 2
    have h4eq : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    rw [h4eq, one_div, inv_pow] at hsq
    simpa [one_div] using hsq
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ 1 / (α ^ 2 * (4 : ℝ) ^ j) := by
      rw [one_le_div (by positivity)]
      have := (le_div_iff₀ (sq_pos_of_pos hα0)).mp h4j_le
      linarith
    linarith
  have hB_div_T : B / (T : ℝ) ≤ 16 * α ^ 2 := by
    dsimp only [B]
    rw [inv_pow, div_le_iff₀ hT_pos]
    have h1 : 1 / α ^ 2 ≤ (T : ℝ) * (4 : ℝ) ^ j := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < α ^ 2 * (4 : ℝ) ^ j)).mp hT_ge_real
      rw [div_le_iff₀ (sq_pos_of_pos hα0)]
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ j)]
    have h3 := (div_le_iff₀ (sq_pos_of_pos hα0)).mp h1
    nlinarith
  have h_mean_diff : |μj - rj| ≤ 4 * α ^ 2 := expect_rHatLevel_approx hN hα0 hα16 hj hv
  have hμj_nn : 0 ≤ μj := levelTrialMean_nonneg hN α j v
  have hrj_nn : 0 ≤ rj := levelMass_nonneg α j v
  have hsqrt_le : Real.sqrt μj ≤ Real.sqrt rj + 2 * α := by
    have h1 : μj ≤ (Real.sqrt rj + 2 * α) ^ 2 := by
      have h2 : μj ≤ rj + 4 * α ^ 2 := by linarith [(abs_le.mp h_mean_diff).2]
      have h3 : (Real.sqrt rj + 2 * α) ^ 2 = rj + 4 * α * Real.sqrt rj + 4 * α ^ 2 := by
        rw [add_sq, Real.sq_sqrt hrj_nn]; ring
      have h4 : 0 ≤ 4 * α * Real.sqrt rj := by positivity
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have h_sub :
      {samples : Fin T → Fin N × TrialSample j (radN0 α) |
        24 * Real.log (1 / α) * α * Real.sqrt rj + 168 * Real.log (1 / α) * α ^ 2 <
          |rHatLevel α j samples - rj|} ⊆
      {samples : Fin T → Fin N × TrialSample j (radN0 α) |
        γ * (Real.sqrt (B * ∑ _t : Fin T, μj) + B) <
          |(∑ t : Fin T, rHatTrial j (radN0 α) (samples t).2) - ∑ _t : Fin T, μj|} := by
    intro samples hsamples
    simp only [Set.mem_ofPred_eq] at hsamples ⊢
    have h_sum_const : ∑ _t : Fin T, μj = (T : ℝ) * μj := by simp
    have h_diff_eq :
        |(∑ t : Fin T, rHatTrial j (radN0 α) (samples t).2) - (T : ℝ) * μj| =
          (T : ℝ) * |rHatLevel α j samples - μj| := by
      unfold rHatLevel
      have h1 : (∑ t : Fin T, rHatTrial j (radN0 α) (samples t).2) - (T : ℝ) * μj =
          (T : ℝ) * ((1 / (T : ℝ)) * (∑ t : Fin T, rHatTrial j (radN0 α) (samples t).2) - μj) := by
        field_simp [hT_pos.ne']
      rw [h1, abs_mul, abs_of_pos hT_pos]
    rw [h_sum_const, h_diff_eq]
    have h_rhs_le : γ * (Real.sqrt (B * ((T : ℝ) * μj)) + B) ≤
        (T : ℝ) * (24 * Real.log (1 / α) * α * Real.sqrt rj +
          168 * Real.log (1 / α) * α ^ 2 - 4 * α ^ 2) := by
      have h_sqrt_BT : Real.sqrt (B * ((T : ℝ) * μj)) =
          (T : ℝ) * Real.sqrt ((B / (T : ℝ)) * μj) := by
        calc Real.sqrt (B * ((T : ℝ) * μj))
            = Real.sqrt ((T : ℝ) ^ 2 * ((B / (T : ℝ)) * μj)) := by
              congr 1; field_simp [hT_pos.ne']
          _ = (T : ℝ) * Real.sqrt ((B / (T : ℝ)) * μj) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT_pos.le]
      have h_BT_le : Real.sqrt ((B / (T : ℝ)) * μj) ≤ 4 * α * Real.sqrt μj := by
        calc Real.sqrt ((B / (T : ℝ)) * μj)
            ≤ Real.sqrt ((16 * α ^ 2) * μj) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hB_div_T hμj_nn)
          _ = Real.sqrt ((4 * α) ^ 2 * μj) := by congr 1; ring
          _ = 4 * α * Real.sqrt μj := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have h_div : γ * (Real.sqrt ((B / (T : ℝ)) * μj) + B / (T : ℝ)) ≤
          24 * Real.log (1 / α) * α * Real.sqrt rj +
            168 * Real.log (1 / α) * α ^ 2 - 4 * α ^ 2 := by
        have h1 : γ * (Real.sqrt ((B / (T : ℝ)) * μj) + B / (T : ℝ)) ≤
            γ * (4 * α * (Real.sqrt rj + 2 * α) + 16 * α ^ 2) := by
          have h_a : Real.sqrt ((B / (T : ℝ)) * μj) ≤ 4 * α * (Real.sqrt rj + 2 * α) :=
            h_BT_le.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
          exact mul_le_mul_of_nonneg_left (add_le_add h_a hB_div_T) (by linarith)
        have h2 : γ * (4 * α * (Real.sqrt rj + 2 * α) + 16 * α ^ 2) =
            24 * Real.log (1 / α) * α * Real.sqrt rj + 144 * Real.log (1 / α) * α ^ 2 := by
          dsimp only [γ]; ring
        nlinarith [sq_nonneg α]
      calc γ * (Real.sqrt (B * ((T : ℝ) * μj)) + B)
          = (T : ℝ) * (γ * (Real.sqrt ((B / (T : ℝ)) * μj) + B / (T : ℝ))) := by
            rw [h_sqrt_BT]; field_simp [hT_pos.ne']
        _ ≤ (T : ℝ) * (24 * Real.log (1 / α) * α * Real.sqrt rj +
              168 * Real.log (1 / α) * α ^ 2 - 4 * α ^ 2) :=
            mul_le_mul_of_nonneg_left h_div hT_pos.le
    have htri : |rHatLevel α j samples - rj| ≤ |rHatLevel α j samples - μj| + |μj - rj| := by
      have : rHatLevel α j samples - rj = (rHatLevel α j samples - μj) + (μj - rj) := by ring
      rw [this]; exact abs_add_le _ _
    have hgt : 24 * Real.log (1 / α) * α * Real.sqrt rj +
        168 * Real.log (1 / α) * α ^ 2 - 4 * α ^ 2 < |rHatLevel α j samples - μj| := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hgt hT_pos
    linarith
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
    (toOuterMeasure_ne_top _ _)).mpr
    ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ levelTrialPMF hN α j v)).toOuterMeasure.mono h_sub)
  have hbern := pmf_pi_bernstein_abs_sum_sub_mean_gt_le
    (fun _ : Fin T ↦ levelTrialPMF hN α j v) (fun _ p ↦ rHatTrial j (radN0 α) p.2)
    (B := B) (by positivity) (fun _ p ↦ rHatTrial_mem_Icc j (radN0 α) p.2) hγ_ge
  have hexp_eq : 2 * Real.exp (-(γ / 2)) = 2 * α ^ 3 := by
    have h1 : α ^ 3 = Real.exp (-(3 * Real.log (1 / α))) := by
      rw [← Real.exp_log (pow_pos hα0 3), Real.log_pow, one_div, Real.log_inv]
      congr 1; ring
    rw [h1]
    dsimp only [γ]
    congr 2; ring
  rw [hexp_eq] at hbern
  exact hmono.trans hbern

end LevelEstimator

section MainRademacherTheorem

/-- Elementary square-root stability lemma: if `x, y, a ≥ 0` and `|x² - y²| ≤ a * y + a²`, then
`|x - y| ≤ 2 * a`. -/
theorem abs_sub_le_two_mul_of_abs_sq_sub_le {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : |x ^ 2 - y ^ 2| ≤ a * y + a ^ 2) : |x - y| ≤ 2 * a := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, sq, add_zero, abs_nonpos_iff, sub_eq_zero] at h
    have hxy : x = y := by nlinarith
    simp [hxy]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  by_cases hya : a ≤ y
  · have hxy_pos : 0 < x + y := by linarith
    have hfac : |x ^ 2 - y ^ 2| = |x - y| * (x + y) := by
      rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul, abs_of_pos hxy_pos]
    rw [hfac] at h
    have h1 : |x - y| * y ≤ |x - y| * (x + y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : a * y + a ^ 2 ≤ (2 * a) * y := by nlinarith
    have hy_pos : 0 < y := by linarith
    have h3 : |x - y| * y ≤ (2 * a) * y := le_trans (le_trans h1 h) h2
    exact le_of_mul_le_mul_right h3 hy_pos
  · push Not at hya
    have hx2 : x ^ 2 ≤ 4 * a ^ 2 := by
      have h1 : x ^ 2 - y ^ 2 ≤ a * y + a ^ 2 := (abs_le.mp h).2
      nlinarith [sq_nonneg y]
    have hx_le : x ≤ 2 * a := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Total number of queries `M_raw(α) = ∑_{j=0}^J T_j * (3 * 4^j * n₀)` used by the raw
level-based estimator (Algorithms 3 & 4). -/
noncomputable def rawQueryCount (α : ℝ) : ℕ :=
  ∑ j : Fin (radJ α + 1), radT α j * (3 * (4 ^ (j : ℕ) * radN0 α))

/-- Slot type indexing all queries of Algorithms 3 & 4 across levels `j ≤ J`, trials `t < T_j`,
block index `part ∈ Fin 3` (`μ⁽¹⁾`, `μ⁽²⁾`, `Level-Check`), and sample index `a < 4^j * n₀`. -/
abbrev RawSlot (α : ℝ) :=
  Σ j : Fin (radJ α + 1), Fin (radT α j) × Fin 3 × Fin (4 ^ (j : ℕ) * radN0 α)

private lemma card_rawSlot (α : ℝ) : Fintype.card (RawSlot α) = rawQueryCount α := by
  unfold RawSlot rawQueryCount
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Bijection between flat query indices `Fin (rawQueryCount α)` and structured slots
`RawSlot α`. -/
noncomputable def rawSlotEquiv (α : ℝ) : Fin (rawQueryCount α) ≃ RawSlot α :=
  (finCongr (card_rawSlot α).symm).trans (Fintype.equivFin (RawSlot α)).symm

/-- Reconstruct structured level-`j` trial outcomes from flat Rademacher query outcomes. -/
noncomputable def decodeLevelTrials (α : ℝ) (out : Fin (rawQueryCount α) → Bool)
    (j : Fin (radJ α + 1)) : Fin (radT α j) → TrialSample j (radN0 α) :=
  fun t ↦
    let e := (rawSlotEquiv α).symm
    (fun a ↦ out (e ⟨j, t, 0, a⟩),
     fun a ↦ out (e ⟨j, t, 1, a⟩),
     fun a ↦ out (e ⟨j, t, 2, a⟩))

/-- Algorithm 4 (`alg:build-estimator`) output `q̂ = √(∑_{j=0}^J r̂_j)` computed from the flat
Rademacher query outcomes. -/
noncomputable def rawBuildEstimator (α : ℝ) (out : Fin (rawQueryCount α) → Bool) : ℝ :=
  Real.sqrt (∑ j : Fin (radJ α + 1),
    (1 / (radT α j : ℝ)) * ∑ t : Fin (radT α j),
      rHatTrial j (radN0 α) (decodeLevelTrials α out j t))

/-- Algorithm 3 (`alg:choose-indices`) query distribution: samples independent uniform indices
`k_{j,t} ∈ Fin N` for each `j ≤ J` and `t < T_j`, and assigns `k_{j,t}` to all `3 * 4^j * n₀`
query slots of trial `(j, t)`. -/
noncomputable def chooseIndicesPMF {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    PMF (Unit × (Fin (rawQueryCount α) → Fin N)) :=
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let idxPMF : PMF (∀ j : Fin (radJ α + 1), Fin (radT α j) → Fin N) :=
    Cslib.Probability.PMF.pi (fun j ↦
      Cslib.Probability.PMF.pi
        (fun _ : Fin (radT α j) ↦ Cslib.Probability.PMF.uniformOfFintype (Fin N)))
  idxPMF.map fun ks ↦
    ((), fun slot ↦
      let s := rawSlotEquiv α slot
      ks s.1 s.2.1)

/-- The raw level-based Rademacher norm estimation scheme combining Algorithms 3 and 4
(`alg:choose-indices` and `alg:build-estimator`). -/
noncomputable def rawRademacherScheme {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    NonadaptiveRademacherScheme N (rawQueryCount α) where
  Seed := Unit
  queryDist := chooseIndicesPMF hN α
  estimate := fun _ _ out ↦ rawBuildEstimator α out

/-- Exact marginal distribution of the level-`j` trial outcomes under `rawRademacherScheme`. -/
private lemma rawScheme_map_decodeLevelTrials {N : ℕ} (hN : 1 ≤ N) (α : ℝ) (v : Fin N → ℝ)
    (j₀ : Fin (radJ α + 1)) :
    ((rawRademacherScheme hN α).outcomeDist v).map
      (fun p ↦ decodeLevelTrials α p.2 j₀) =
    Cslib.Probability.PMF.pi
      (fun _ : Fin (radT α j₀) ↦ (levelTrialPMF hN α j₀ v).map Prod.snd) := by
  classical
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let levelCoordPMF : (j : Fin (radJ α + 1)) → PMF (Fin (radT α j) → Fin N) :=
    fun j ↦ Cslib.Probability.PMF.pi
      (fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Fin N))
  let trialOutPMF : (j : Fin (radJ α + 1)) → (Fin (radT α j) → Fin N) →
      PMF (Fin (radT α j) → TrialSample j (radN0 α)) :=
    fun j ks ↦ Cslib.Probability.PMF.pi (fun t ↦ trialPMF j (radN0 α) (v (ks t)))
  have h_flat_to_struct :
      ∀ (ks : ∀ j : Fin (radJ α + 1), Fin (radT α j) → Fin N),
        (Cslib.Probability.PMF.pi (fun slot : Fin (rawQueryCount α) ↦
          rademacherPMF (v (ks (rawSlotEquiv α slot).1 (rawSlotEquiv α slot).2.1)))).map
            (fun out ↦ decodeLevelTrials α out j₀) =
        trialOutPMF j₀ (ks j₀) := by
    intro ks
    let qSlot : RawSlot α → PMF Bool := fun s ↦ rademacherPMF (v (ks s.1 s.2.1))
    let qFlat : Fin (rawQueryCount α) → PMF Bool := fun slot ↦ qSlot (rawSlotEquiv α slot)
    have h_equiv_pi :
        (Cslib.Probability.PMF.pi qFlat).map
          (fun (out : Fin (rawQueryCount α) → Bool) (s : RawSlot α) ↦
            out ((rawSlotEquiv α).symm s)) =
        Cslib.Probability.PMF.pi qSlot := by
      ext y
      rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
      let eFun : (Fin (rawQueryCount α) → Bool) ≃ (RawSlot α → Bool) :=
        Equiv.arrowCongr (rawSlotEquiv α) (Equiv.refl Bool)
      refine (Fintype.sum_equiv eFun _
        (fun z ↦ if y = z then Cslib.Probability.PMF.pi qSlot z else 0)
        (fun out ↦ ?_)).trans (by simp [Cslib.Probability.PMF.pi_apply])
      have he : eFun out = fun s ↦ out ((rawSlotEquiv α).symm s) := rfl
      rw [he]
      by_cases hy : y = fun s ↦ out ((rawSlotEquiv α).symm s)
      · simp only [hy, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
        exact Fintype.prod_equiv (rawSlotEquiv α) _ _ (fun slot ↦ by simp [qFlat, qSlot])
      · simp [hy]
    have h_slice :
        (Cslib.Probability.PMF.pi qSlot).map
          (fun (f : RawSlot α → Bool) (t : Fin (radT α j₀)) ↦
            (fun a ↦ f ⟨j₀, t, 0, a⟩, fun a ↦ f ⟨j₀, t, 1, a⟩, fun a ↦ f ⟨j₀, t, 2, a⟩)) =
        trialOutPMF j₀ (ks j₀) := by
      ext target
      rw [PMF.map_apply, tsum_fintype]
      let eSplit : RawSlot α ≃
          (Fin (radT α j₀) × Fin 3 × Fin (4 ^ (j₀ : ℕ) * radN0 α)) ⊕
          {s : RawSlot α // s.1 ≠ j₀} :=
        { toFun := fun s ↦
            if h : s.1 = j₀ then Sum.inl (h ▸ s.2) else Sum.inr ⟨s, h⟩
          invFun := fun
            | Sum.inl p => ⟨j₀, p⟩
            | Sum.inr s => s.1
          left_inv := fun s ↦ by
            by_cases h : s.1 = j₀
            · rcases s with ⟨j, p⟩
              dsimp only at h
              subst h
              simp
            · simp [h]
          right_inv := fun
            | Sum.inl p => by simp
            | Sum.inr ⟨s, h⟩ => by simp [h] }
      let eTrial : (Fin (radT α j₀) × Fin 3 × Fin (4 ^ (j₀ : ℕ) * radN0 α) → Bool) ≃
          (Fin (radT α j₀) → TrialSample j₀ (radN0 α)) :=
        { toFun := fun g t ↦
            (fun a ↦ g (t, 0, a), fun a ↦ g (t, 1, a), fun a ↦ g (t, 2, a))
          invFun := fun h p ↦
            match p.2.1 with
            | ⟨0, _⟩ => (h p.1).1 p.2.2
            | ⟨1, _⟩ => (h p.1).2.1 p.2.2
            | ⟨2, _⟩ => (h p.1).2.2 p.2.2
          left_inv := fun g ↦ by
            ext ⟨t, b, a⟩
            fin_cases b <;> rfl
          right_inv := fun h ↦ by
            ext t a <;> rfl }
      let eAll : (RawSlot α → Bool) ≃
          (Fin (radT α j₀) → TrialSample j₀ (radN0 α)) ×
          ({s : RawSlot α // s.1 ≠ j₀} → Bool) :=
        ((Equiv.arrowCongr eSplit (Equiv.refl Bool)).trans
          (Equiv.sumArrowEquivProdArrow _ _ _)).trans
          (Equiv.prodCongr eTrial (Equiv.refl _))
      have h_fst : ∀ f : RawSlot α → Bool,
          (eAll f).1 = fun t : Fin (radT α j₀) ↦
            (fun a ↦ f ⟨j₀, t, 0, a⟩, fun a ↦ f ⟨j₀, t, 1, a⟩, fun a ↦ f ⟨j₀, t, 2, a⟩) := by
        intro f; ext t a <;> rfl
      have h_wt : ∀ f : RawSlot α → Bool,
          Cslib.Probability.PMF.pi qSlot f =
            trialOutPMF j₀ (ks j₀) (eAll f).1 *
              Cslib.Probability.PMF.pi (fun s : {s : RawSlot α // s.1 ≠ j₀} ↦ qSlot s.1)
                (eAll f).2 := by
        intro f
        rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
        have hprod := Fintype.prod_equiv eSplit (fun s ↦ qSlot s (f s))
          (fun u ↦ qSlot (eSplit.symm u) (f (eSplit.symm u))) (fun s ↦ by simp)
        rw [hprod, Fintype.prod_sum_type]
        congr 1
        change (∏ p : Fin (radT α j₀) × Fin 3 × Fin (4 ^ (j₀ : ℕ) * radN0 α),
          qSlot ⟨j₀, p⟩ (f ⟨j₀, p⟩)) =
          Cslib.Probability.PMF.pi (fun t ↦ trialPMF j₀ (radN0 α) (v (ks j₀ t))) (eAll f).1
        rw [Cslib.Probability.PMF.pi_apply, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl (fun t _ ↦ ?_)
        rw [trialPMF_apply, Fintype.prod_prod_type, Fin.prod_univ_three]
        simp only [Cslib.Probability.PMF.pi_apply, h_fst, mul_assoc]
        rfl
      refine (Fintype.sum_equiv eAll _
        (fun p ↦ if target = p.1 then
          trialOutPMF j₀ (ks j₀) p.1 *
            Cslib.Probability.PMF.pi (fun s : {s : RawSlot α // s.1 ≠ j₀} ↦ qSlot s.1) p.2
          else 0)
        (fun f ↦ by
          rw [h_wt f, h_fst f]
          congr 1)).trans ?_
      rw [Fintype.sum_prod_type]
      have h_in : ∀ x : Fin (radT α j₀) → TrialSample j₀ (radN0 α),
          ∑ y : {s : RawSlot α // s.1 ≠ j₀} → Bool,
            (if target = x then
              trialOutPMF j₀ (ks j₀) x *
                Cslib.Probability.PMF.pi (fun s : {s : RawSlot α // s.1 ≠ j₀} ↦ qSlot s.1) y
              else 0) =
          if target = x then trialOutPMF j₀ (ks j₀) x else 0 := by
        intro x
        split_ifs with htx
        · rw [← Finset.mul_sum]
          have h1 := (Cslib.Probability.PMF.pi
            (fun s : {s : RawSlot α // s.1 ≠ j₀} ↦ qSlot s.1)).tsum_coe
          rw [tsum_fintype] at h1
          rw [h1, mul_one]
        · simp
      simp_rw [h_in]
      simp
    have hcomp :
        (fun out : Fin (rawQueryCount α) → Bool ↦ decodeLevelTrials α out j₀) =
        (fun (f : RawSlot α → Bool) (t : Fin (radT α j₀)) ↦
          (fun a ↦ f ⟨j₀, t, 0, a⟩, fun a ↦ f ⟨j₀, t, 1, a⟩, fun a ↦ f ⟨j₀, t, 2, a⟩)) ∘
        (fun (out : Fin (rawQueryCount α) → Bool) (s : RawSlot α) ↦
          out ((rawSlotEquiv α).symm s)) := rfl
    rw [hcomp, ← PMF.map_comp, h_equiv_pi, h_slice]
  rw [NonadaptiveRademacherScheme.outcomeDist_eq_bind]
  unfold rawRademacherScheme chooseIndicesPMF
  dsimp only
  rw [PMF.bind_map, PMF.map_bind]
  dsimp only [Function.comp_def]
  have h_step :
      (Cslib.Probability.PMF.pi levelCoordPMF).bind (fun ks ↦
        ((Cslib.Probability.PMF.pi (fun i : Fin (rawQueryCount α) ↦
          rademacherPMF (v (ks (rawSlotEquiv α i).1 (rawSlotEquiv α i).2.1)))).map
            (((), fun slot ↦ ks (rawSlotEquiv α slot).1 (rawSlotEquiv α slot).2.1), ·)).map
              (fun p ↦ decodeLevelTrials α p.2 j₀)) =
      (Cslib.Probability.PMF.pi levelCoordPMF).bind (fun ks ↦ trialOutPMF j₀ (ks j₀)) := by
    congr 1
    funext ks
    rw [PMF.map_comp]
    exact h_flat_to_struct ks
  change (Cslib.Probability.PMF.pi levelCoordPMF).bind _ = _
  rw [h_step]
  have h_proj :
      (Cslib.Probability.PMF.pi levelCoordPMF).bind (fun ks ↦ trialOutPMF j₀ (ks j₀)) =
      (levelCoordPMF j₀).bind (fun ks0 ↦ trialOutPMF j₀ ks0) := by
    rw [← Cslib.Probability.PMF.pi_map_eval levelCoordPMF j₀, PMF.bind_map]
    rfl
  rw [h_proj]
  dsimp only [levelCoordPMF, trialOutPMF]
  refine (Cslib.Probability.PMF.pi_bind
    (fun _ : Fin (radT α j₀) ↦ Cslib.Probability.PMF.uniformOfFintype (Fin N))
    (fun _ k ↦ trialPMF j₀ (radN0 α) (v k))).symm.trans ?_
  congr 1
  funext t
  unfold levelTrialPMF
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_pure]

/-- Query count upper bound for `rawRademacherScheme`:
`rawQueryCount α ≤ 300000 * (log (1 / α))² / α²` for all `α ∈ (0, 1/16]`. -/
theorem rawQueryCount_le {α : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) :
    (rawQueryCount α : ℝ) ≤ 300000 * (Real.log (1 / α)) ^ 2 / α ^ 2 := by
  set J := radJ α
  set n₀ := radN0 α
  have hlog_ge := log_inv_ge_two_of_le hα0 hα16
  rcases radJ_bounds hα0 hα16 with ⟨h2J_le, _, hJ_ub⟩
  have hn0_le : (n₀ : ℝ) ≤ 16001 * Real.log (1 / α) := by
    have h1 : (n₀ : ℝ) < 16000 * Real.log (1 / α) + 1 := radN0_lt_add_one hα0 hα16
    linarith
  have h_each : ∀ j : Fin (J + 1),
      ((radT α j * (3 * (4 ^ (j : ℕ) * n₀)) : ℕ) : ℝ) ≤
        6 * (n₀ : ℝ) / α ^ 2 := by
    intro j
    have hj : (j : ℕ) ≤ J := Nat.le_of_lt_succ j.2
    have h4j_le : (4 : ℝ) ^ (j : ℕ) ≤ 1 / α ^ 2 := by
      have h2j : (2 : ℝ) ^ (j : ℕ) ≤ 1 / α :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans h2J_le
      have hsq : ((2 : ℝ) ^ (j : ℕ)) ^ 2 ≤ (1 / α) ^ 2 := pow_le_pow_left₀ (by positivity) h2j 2
      have h4eq : ((2 : ℝ) ^ (j : ℕ)) ^ 2 = (4 : ℝ) ^ (j : ℕ) := by
        rw [← pow_mul, mul_comm (j : ℕ) 2, pow_mul]; norm_num
      rw [h4eq, one_div, inv_pow] at hsq
      simpa [one_div] using hsq
    have h1_le : (1 : ℝ) ≤ 1 / (α ^ 2 * (4 : ℝ) ^ (j : ℕ)) := by
      rw [one_le_div (by positivity)]
      have := (le_div_iff₀ (sq_pos_of_pos hα0)).mp h4j_le
      linarith
    have hT_le : (radT α j : ℝ) ≤ 2 / (α ^ 2 * (4 : ℝ) ^ (j : ℕ)) := by
      have hlt : (radT α j : ℝ) < 1 / (α ^ 2 * (4 : ℝ) ^ (j : ℕ)) + 1 :=
        radT_lt_add_one hα0 j
      have h2eq : 1 / (α ^ 2 * (4 : ℝ) ^ (j : ℕ)) + 1 / (α ^ 2 * (4 : ℝ) ^ (j : ℕ)) =
          2 / (α ^ 2 * (4 : ℝ) ^ (j : ℕ)) := by ring
      linarith
    push_cast
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (j : ℕ) := by positivity
    calc (radT α j : ℝ) * (3 * ((4 : ℝ) ^ (j : ℕ) * (n₀ : ℝ)))
        ≤ (2 / (α ^ 2 * (4 : ℝ) ^ (j : ℕ))) * (3 * ((4 : ℝ) ^ (j : ℕ) * (n₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hT_le (by positivity)
      _ = 6 * (n₀ : ℝ) / α ^ 2 := by field_simp [hα0.ne', h4pos.ne']; ring
  unfold rawQueryCount
  push_cast
  calc ∑ j : Fin (J + 1), ((radT α j : ℝ) * (3 * ((4 : ℝ) ^ (j : ℕ) * (n₀ : ℝ))))
      ≤ ∑ _j : Fin (J + 1), (6 * (n₀ : ℝ) / α ^ 2) :=
        Finset.sum_le_sum (fun j _ ↦ by simpa using h_each j)
    _ = ((J + 1 : ℕ) : ℝ) * (6 * (n₀ : ℝ) / α ^ 2) := by simp
    _ ≤ (2 * Real.log (1 / α)) * (6 * (16001 * Real.log (1 / α)) / α ^ 2) := by
        gcongr
    _ = 192012 * (Real.log (1 / α)) ^ 2 / α ^ 2 := by ring
    _ ≤ 300000 * (Real.log (1 / α)) ^ 2 / α ^ 2 := by
        gcongr; norm_num

/-- Accuracy guarantee for the raw estimator `rawRademacherScheme`:
For any `α ∈ (0, 1/16]` and `N ≥ 1`, with probability at least `2 / 3`,
`|q̂ - √r| ≤ 720 * (log (1 / α))² * α`. -/
theorem rawRademacherScheme_accurate {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α)
    (hα16 : α ≤ 1 / 16) :
    (rawRademacherScheme hN α).ApproximatesNorm (720 * (Real.log (1 / α)) ^ 2 * α) (2 / 3) := by
  intro v hv
  set J := radJ α
  set L := Real.log (1 / α)
  have hlog_ge : 2 ≤ L := log_inv_ge_two_of_le hα0 hα16
  rcases radJ_bounds hα0 hα16 with ⟨_, _, hJ_ub⟩
  set p := (rawRademacherScheme hN α).outcomeDist v
  let rHatOf : (((rawRademacherScheme hN α).Seed × (Fin (rawQueryCount α) → Fin N)) ×
      (Fin (rawQueryCount α) → Bool)) → Fin (J + 1) → ℝ :=
    fun x j ↦ (1 / (radT α j : ℝ)) * ∑ t : Fin (radT α j),
      rHatTrial j (radN0 α) (decodeLevelTrials α x.2 j t)
  let badLevel : Fin (J + 1) →
      Set (((rawRademacherScheme hN α).Seed × (Fin (rawQueryCount α) → Fin N)) ×
        (Fin (rawQueryCount α) → Bool)) :=
    fun j ↦ {x | 24 * L * α * Real.sqrt (levelMass α j v) + 168 * L * α ^ 2 <
      |rHatOf x j - levelMass α j v|}
  have h_sub :
      {x | 720 * L ^ 2 * α < |(rawRademacherScheme hN α).estimate x.1.1 x.1.2 x.2 - rmsNorm v|} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin (J + 1))), badLevel j := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_iUnion, badLevel, Set.mem_ofPred_eq, not_exists, not_lt,
      Finset.mem_univ, exists_true_left] at hnot
    simp only [Set.mem_ofPred_eq] at hx
    have hrhat_nn : ∀ j : Fin (J + 1), 0 ≤ rHatOf x j := by
      intro j
      dsimp only [rHatOf]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun t _ ↦ ?_))
      exact (rHatTrial_mem_Icc j (radN0 α) _).1
    have hsum_rhat_nn : 0 ≤ ∑ j : Fin (J + 1), rHatOf x j :=
      Finset.sum_nonneg (fun j _ ↦ hrhat_nn j)
    have hq_eq : (rawRademacherScheme hN α).estimate x.1.1 x.1.2 x.2 =
        Real.sqrt (∑ j : Fin (J + 1), rHatOf x j) := rfl
    have hq_nn : 0 ≤ Real.sqrt (∑ j : Fin (J + 1), rHatOf x j) := Real.sqrt_nonneg _
    have hq_sq : (Real.sqrt (∑ j : Fin (J + 1), rHatOf x j)) ^ 2 =
        ∑ j : Fin (J + 1), rHatOf x j := Real.sq_sqrt hsum_rhat_nn
    have h_decomp : rmsNorm v ^ 2 =
        (∑ j : Fin (J + 1), levelMass α j v) + levelMass α (J + 1) v := by
      rw [← sum_levelMass_eq_rmsNorm_sq α v, Fin.sum_univ_eq_sum_range (fun j ↦ levelMass α j v)]
    have htail : levelMass α (J + 1) v ≤ 21 * α ^ 2 := tail_levelMass_le hN hα0 hα16 hv
    have htail_nn : 0 ≤ levelMass α (J + 1) v := levelMass_nonneg α (J + 1) v
    have h_cs : ∑ j : Fin (J + 1), Real.sqrt (levelMass α j v) ≤
        Real.sqrt ((J + 1 : ℕ) : ℝ) * rmsNorm v := by
      have hsq : (∑ j : Fin (J + 1), Real.sqrt (levelMass α j v)) ^ 2 ≤
          ((J + 1 : ℕ) : ℝ) * rmsNorm v ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (J + 1)))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ Real.sqrt (levelMass α j v))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        have h2 : ∑ j : Fin (J + 1), Real.sqrt (levelMass α j v) ^ 2 =
            ∑ j : Fin (J + 1), levelMass α j v :=
          Finset.sum_congr rfl (fun j _ ↦ Real.sq_sqrt (levelMass_nonneg α j v))
        rw [h2] at h1
        have h3 : ∑ j : Fin (J + 1), levelMass α j v ≤ rmsNorm v ^ 2 := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have h_rhs_sq : (Real.sqrt ((J + 1 : ℕ) : ℝ) * rmsNorm v) ^ 2 =
          ((J + 1 : ℕ) : ℝ) * rmsNorm v ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [← h_rhs_sq] at hsq
      have h_lhs_nn : 0 ≤ ∑ j : Fin (J + 1), Real.sqrt (levelMass α j v) :=
        Finset.sum_nonneg (fun j _ ↦ Real.sqrt_nonneg _)
      have h_rhs_nn : 0 ≤ Real.sqrt ((J + 1 : ℕ) : ℝ) * rmsNorm v :=
        mul_nonneg (Real.sqrt_nonneg _) (rmsNorm_nonneg v)
      nlinarith [sq_nonneg ((∑ j : Fin (J + 1), Real.sqrt (levelMass α j v)) -
        Real.sqrt ((J + 1 : ℕ) : ℝ) * rmsNorm v)]
    have h_sqrtJ_le : Real.sqrt ((J + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos J
      have h2 : ((J + 1 : ℕ) : ℝ) ≤ (((J + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
    have h_sq_diff :
        |(Real.sqrt (∑ j : Fin (J + 1), rHatOf x j)) ^ 2 - rmsNorm v ^ 2| ≤
          (360 * L ^ 2 * α) * rmsNorm v + (360 * L ^ 2 * α) ^ 2 := by
      rw [hq_sq, h_decomp]
      have h_rew : (∑ j : Fin (J + 1), rHatOf x j) -
          ((∑ j : Fin (J + 1), levelMass α j v) + levelMass α (J + 1) v) =
          (∑ j : Fin (J + 1), (rHatOf x j - levelMass α j v)) - levelMass α (J + 1) v := by
        rw [Finset.sum_sub_distrib]; ring
      rw [h_rew]
      have h_tri :
          |(∑ j : Fin (J + 1), (rHatOf x j - levelMass α j v)) - levelMass α (J + 1) v| ≤
            (∑ j : Fin (J + 1), |rHatOf x j - levelMass α j v|) + levelMass α (J + 1) v := by
        calc |(∑ j : Fin (J + 1), (rHatOf x j - levelMass α j v)) - levelMass α (J + 1) v|
            ≤ |∑ j : Fin (J + 1), (rHatOf x j - levelMass α j v)| + |levelMass α (J + 1) v| :=
              abs_sub _ _
          _ ≤ (∑ j : Fin (J + 1), |rHatOf x j - levelMass α j v|) + levelMass α (J + 1) v := by
              rw [abs_of_nonneg htail_nn]
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
      have h_sum_le :
          ∑ j : Fin (J + 1), |rHatOf x j - levelMass α j v| ≤
            24 * L * α * (∑ j : Fin (J + 1), Real.sqrt (levelMass α j v)) +
            ((J + 1 : ℕ) : ℝ) * (168 * L * α ^ 2) := by
        calc ∑ j : Fin (J + 1), |rHatOf x j - levelMass α j v|
            ≤ ∑ j : Fin (J + 1), (24 * L * α * Real.sqrt (levelMass α j v) + 168 * L * α ^ 2) :=
              Finset.sum_le_sum (fun j _ ↦ hnot j)
          _ = (∑ j : Fin (J + 1), 24 * L * α * Real.sqrt (levelMass α j v)) +
              ∑ _j : Fin (J + 1), (168 * L * α ^ 2) := Finset.sum_add_distrib
          _ = 24 * L * α * (∑ j : Fin (J + 1), Real.sqrt (levelMass α j v)) +
              ((J + 1 : ℕ) : ℝ) * (168 * L * α ^ 2) := by
              rw [← Finset.mul_sum]; simp
      have h_term1 :
          24 * L * α * (∑ j : Fin (J + 1), Real.sqrt (levelMass α j v)) ≤
            (360 * L ^ 2 * α) * rmsNorm v := by
        have h1 : 24 * L * α * (∑ j : Fin (J + 1), Real.sqrt (levelMass α j v)) ≤
            24 * L * α * (Real.sqrt ((J + 1 : ℕ) : ℝ) * rmsNorm v) :=
          mul_le_mul_of_nonneg_left h_cs (by positivity)
        have h2 : 24 * L * α * (Real.sqrt ((J + 1 : ℕ) : ℝ) * rmsNorm v) ≤
            24 * L * α * ((2 * L) * rmsNorm v) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h_sqrtJ_le.trans hJ_ub) (rmsNorm_nonneg v))
            (by positivity)
        have h3 : 24 * L * α * ((2 * L) * rmsNorm v) = 48 * L ^ 2 * α * rmsNorm v := by ring
        have h4 : 48 * L ^ 2 * α * rmsNorm v ≤ (360 * L ^ 2 * α) * rmsNorm v := by
          have hnn : 0 ≤ L ^ 2 * α * rmsNorm v := mul_nonneg (by positivity) (rmsNorm_nonneg v)
          linarith
        linarith
      have h_term2 :
          ((J + 1 : ℕ) : ℝ) * (168 * L * α ^ 2) + levelMass α (J + 1) v ≤
            (360 * L ^ 2 * α) ^ 2 := by
        have h1 : ((J + 1 : ℕ) : ℝ) * (168 * L * α ^ 2) ≤ (2 * L) * (168 * L * α ^ 2) :=
          mul_le_mul_of_nonneg_right hJ_ub (by positivity)
        have h2 : (2 * L) * (168 * L * α ^ 2) + 21 * α ^ 2 ≤ (360 * L ^ 2 * α) ^ 2 := by
          have hL2 : 1 ≤ L ^ 2 := by nlinarith
          have hL4 : L ^ 2 ≤ L ^ 4 := by
            have h1 : L ^ 2 * 1 ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hL2 (sq_nonneg L)
            nlinarith
          have h1L : 1 ≤ L ^ 4 := hL2.trans hL4
          have hsq : (360 * L ^ 2 * α) ^ 2 = 129600 * L ^ 4 * α ^ 2 := by ring
          rw [hsq]
          have hcomb : 336 * L ^ 2 + 21 ≤ 129600 * L ^ 4 := by linarith
          nlinarith [sq_nonneg α]
        linarith
      linarith
    have h_close := abs_sub_le_two_mul_of_abs_sq_sub_le hq_nn (rmsNorm_nonneg v)
      (by positivity) h_sq_diff
    rw [hq_eq] at hx
    linarith
  have h_each_bad : ∀ j : Fin (J + 1), (p.toOuterMeasure (badLevel j)).toReal ≤ 2 * α ^ 3 := by
    intro j
    have h_map_eq :
        (p.toOuterMeasure (badLevel j)).toReal =
        ((Cslib.Probability.PMF.pi (fun _ : Fin (radT α j) ↦ levelTrialPMF hN α j v)).toOuterMeasure
          {samples | 24 * L * α * Real.sqrt (levelMass α j v) + 168 * L * α ^ 2 <
            |rHatLevel α j samples - levelMass α j v|}).toReal := by
      have h1 :
          (Cslib.Probability.PMF.pi (fun _ : Fin (radT α j) ↦ levelTrialPMF hN α j v)).map
            (fun samples t ↦ (samples t).2) =
          Cslib.Probability.PMF.pi
            (fun _ : Fin (radT α j) ↦ (levelTrialPMF hN α j v).map Prod.snd) := by
        rw [Cslib.Probability.PMF.pi_map]
      have h2 := rawScheme_map_decodeLevelTrials hN α v j
      rw [← h1] at h2
      have h_ev1 : (p.toOuterMeasure (badLevel j)).toReal =
          ((p.map (fun x ↦ decodeLevelTrials α x.2 j)).toOuterMeasure
            {ts | 24 * L * α * Real.sqrt (levelMass α j v) + 168 * L * α ^ 2 <
              |(1 / (radT α j : ℝ)) * ∑ t : Fin (radT α j), rHatTrial j (radN0 α) (ts t) -
                levelMass α j v|}).toReal := by
        rw [PMF.toOuterMeasure_map_apply]; rfl
      rw [h_ev1, h2, PMF.toOuterMeasure_map_apply]
      rfl
    rw [h_map_eq]
    exact concentration_rHatLevel hN hα0 hα16 (Nat.le_of_lt_succ j.2) hv
  have h_union :
      (rawRademacherScheme hN α).failureProb v (720 * L ^ 2 * α) ≤
        ∑ j : Fin (J + 1), (p.toOuterMeasure (badLevel j)).toReal := by
    rw [NonadaptiveRademacherScheme.failureProb_eq_toReal]
    have h1 := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top p _)
      (toOuterMeasure_ne_top p _)).mpr (p.toOuterMeasure.mono h_sub)
    have h2 := toOuterMeasure_toReal_biUnion_finset_le p
      (Finset.univ : Finset (Fin (J + 1))) badLevel
    exact h1.trans h2
  have h_sum_bad : ∑ j : Fin (J + 1), (p.toOuterMeasure (badLevel j)).toReal ≤ 1 / 3 := by
    have hlog_le_inv : L ≤ 1 / α := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / α)
      linarith
    have hJ_inv : ((J + 1 : ℕ) : ℝ) ≤ 2 / α := by
      have : 2 * L ≤ 2 / α := by
        calc 2 * L ≤ 2 * (1 / α) := by linarith
          _ = 2 / α := by ring
      exact hJ_ub.trans this
    calc ∑ j : Fin (J + 1), (p.toOuterMeasure (badLevel j)).toReal
        ≤ ∑ _j : Fin (J + 1), (2 * α ^ 3) := Finset.sum_le_sum (fun j _ ↦ h_each_bad j)
      _ = ((J + 1 : ℕ) : ℝ) * (2 * α ^ 3) := by simp
      _ ≤ (2 / α) * (2 * α ^ 3) := mul_le_mul_of_nonneg_right hJ_inv (by positivity)
      _ = 4 * α ^ 2 := by field_simp [hα0.ne']; ring
      _ ≤ 4 * (1 / 16 : ℝ) ^ 2 := by nlinarith
      _ ≤ 1 / 3 := by norm_num
  linarith

/-- Rescaled internal accuracy parameter `α'(α) = α / (500000 * (log (2 / α))²)` used to convert
the `Õ(α)` error of `rawRademacherScheme` into exact additive error `α`. -/
noncomputable def rescaledAlpha (α : ℝ) : ℝ :=
  α / (500000 * (Real.log (2 / α)) ^ 2)

private lemma rescaledAlpha_props {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < rescaledAlpha α ∧ rescaledAlpha α ≤ 1 / 16 ∧
      Real.log (1 / rescaledAlpha α) ≤ 21 * Real.log (2 / α) ∧
      720 * (Real.log (1 / rescaledAlpha α)) ^ 2 * rescaledAlpha α ≤ α := by
  set L := Real.log (2 / α)
  have h2_le : (2 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hα0]; linarith
  have hlog2_le : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2_le
  have hL_ge : (1 / 2 : ℝ) ≤ L := by linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hpos : 0 < rescaledAlpha α := by
    unfold rescaledAlpha; positivity
  have hle16 : rescaledAlpha α ≤ 1 / 16 := by
    unfold rescaledAlpha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg L]
  have hlog_ub : Real.log (1 / rescaledAlpha α) ≤ 21 * L := by
    have h_inv : 1 / rescaledAlpha α = (250000 : ℝ) * L ^ 2 * (2 / α) := by
      unfold rescaledAlpha
      field_simp [hα0.ne', hL_pos.ne']
      ring
    rw [h_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog250 : Real.log (250000 : ℝ) ≤ 18 * L := by
      have h250_le : (250000 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
      have h1 : Real.log (250000 : ℝ) ≤ Real.log ((2 : ℝ) ^ (18 : ℕ)) :=
        Real.log_le_log (by norm_num) h250_le
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlogL : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos hL_pos
      linarith
    push_cast
    linarith
  have herr : 720 * (Real.log (1 / rescaledAlpha α)) ^ 2 * rescaledAlpha α ≤ α := by
    have hlog_nn : 0 ≤ Real.log (1 / rescaledAlpha α) :=
      Real.log_nonneg (by rw [one_le_div hpos]; linarith)
    have hsq : (Real.log (1 / rescaledAlpha α)) ^ 2 ≤ (21 * L) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_ub 2
    calc 720 * (Real.log (1 / rescaledAlpha α)) ^ 2 * rescaledAlpha α
        ≤ 720 * (21 * L) ^ 2 * rescaledAlpha α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hpos.le
      _ = 720 * (21 * L) ^ 2 * (α / (500000 * L ^ 2)) := rfl
      _ = (317520 / 500000 : ℝ) * α := by field_simp [hL_pos.ne']; ring
      _ ≤ α := by linarith
  exact ⟨hpos, hle16, hlog_ub, herr⟩

/-- Theorem `thm:rademacher-norm` (Repaired Classical Rademacher Norm Estimation, Section 5 of
`arXiv:2601.04444`):
There exists an absolute constant `C > 0` such that for every `N ≥ 1` and every `α ∈ (0, 1]`,
there exists a nonadaptive Rademacher query scheme making
`M ≤ C * (log (2 / α))⁶ / α²` (`= Õ(1 / α²)`) queries that estimates `√(E_{k ← [N]}[v_k²])`
within additive error `α` with probability at least `2 / 3` for all `v ∈ [-1, 1]^N`.
(The literal `O(1 / α²)` bound in L990 without polylogarithmic factors is refuted in
`RademacherLowerBound.lean`.) -/
theorem rademacherNorm_estimation :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (α : ℝ), 0 < α → α ≤ 1 →
        ∃ (M : ℕ) (S : NonadaptiveRademacherScheme N M),
          (M : ℝ) ≤ C * (Real.log (2 / α)) ^ 6 / α ^ 2 ∧
          S.ApproximatesNorm α (2 / 3) := by
  refine ⟨(4 * 10 ^ 19 : ℝ), by positivity, fun N hN α hα0 hα1 ↦ ?_⟩
  set α' := rescaledAlpha α
  rcases rescaledAlpha_props hα0 hα1 with ⟨hα'0, hα'16, hlog_ub, herr⟩
  refine ⟨rawQueryCount α', rawRademacherScheme hN α', ?_, ?_⟩
  · have hq := rawQueryCount_le hα'0 hα'16
    set L := Real.log (2 / α)
    have hL_pos : 0 < L := by
      have h2_le : (2 : ℝ) ≤ 2 / α := by rw [le_div_iff₀ hα0]; linarith
      have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2_le
      linarith [Real.log_two_gt_d9]
    have hlog_nn : 0 ≤ Real.log (1 / α') :=
      Real.log_nonneg (by rw [one_le_div hα'0]; linarith)
    have hconst : (300000 : ℝ) * 441 * 500000 ^ 2 ≤ 4 * 10 ^ 19 := by norm_num
    calc (rawQueryCount α' : ℝ)
        ≤ 300000 * (Real.log (1 / α')) ^ 2 / α' ^ 2 := hq
      _ ≤ 300000 * (21 * L) ^ 2 / α' ^ 2 := by gcongr
      _ = (300000 * 441 * 500000 ^ 2) * (L ^ 6 / α ^ 2) := by
          dsimp only [α', rescaledAlpha]
          field_simp [hα0.ne', hL_pos.ne']
          ring
      _ ≤ (4 * 10 ^ 19 : ℝ) * (L ^ 6 / α ^ 2) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (4 * 10 ^ 19 : ℝ) * L ^ 6 / α ^ 2 := by ring
  · intro v hv
    have hacc := rawRademacherScheme_accurate hN hα'0 hα'16 v hv
    have h_sub :
        {p : (Unit × (Fin (rawQueryCount α') → Fin N)) × (Fin (rawQueryCount α') → Bool) |
          α < |(rawRademacherScheme hN α').estimate p.1.1 p.1.2 p.2 - rmsNorm v|} ⊆
        {p : (Unit × (Fin (rawQueryCount α') → Fin N)) × (Fin (rawQueryCount α') → Bool) |
          720 * (Real.log (1 / α')) ^ 2 * α' <
            |(rawRademacherScheme hN α').estimate p.1.1 p.1.2 p.2 - rmsNorm v|} := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp ⊢
      linarith
    have hmono : (rawRademacherScheme hN α').failureProb v α ≤
        (rawRademacherScheme hN α').failureProb v (720 * (Real.log (1 / α')) ^ 2 * α') := by
      rw [NonadaptiveRademacherScheme.failureProb_eq_toReal,
        NonadaptiveRademacherScheme.failureProb_eq_toReal]
      exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
        (toOuterMeasure_ne_top _ _)).mpr
        (((rawRademacherScheme hN α').outcomeDist v).toOuterMeasure.mono h_sub)
    exact hmono.trans hacc

end MainRademacherTheorem

end Papers.arxiv_2601_04444
