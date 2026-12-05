module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Principal Budget Adjoint Map `h_2` and A Priori Bounds

Formalization of the a priori bounds (`barB`, `barChi`, `barU`) and the terminal budget adjoint
component `h_2` (`budgetAdjoint`) from Section `Main Theoretical Results` of *Epidemic Control using
Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`) in Lean with standard
axioms.

## Main declarations

- `barB`, `barB_def`, `barB_pos`: uniform a priori bound on the budget trajectory `|B_t|`.
- `barChi`, `barChi_def`, `barChi_pos`: uniform a priori bound on `|χ_T|`.
- `barU`, `barU_def`, `barU_pos`: uniform a priori bound on the minor-agent value function `u_t(e)`.
- `budgetAdjoint`, `budgetAdjoint_def`, `budgetAdjoint_nonpos`, `abs_budgetAdjoint_le`,
  `budgetAdjoint_eq_zero_of_isBudgetSurplusHorizon`: budget adjoint map `h_2`, sign, uniform
  boundedness, and vanishing in the budget-surplus regime.
- `intervalIntegrable_budgetDrift`, `abs_budgetDrift_sub_le`, `abs_budgetTraj_sub_le`,
  `abs_budgetAdjoint_sub_le`: integrability and uniform Lipschitz perturbation estimates for `B_t`
  and `h_2`.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results` (`h_2` budget adjoint component, `B_bar`, `χ_bar`, `U_bar`):
    all declarations in this module.

## Formalization Notes

None for the budget bounds and `h_2` map.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_19641

section BudgetAndBounds

/-- Uniform a priori bound `B_bar = b_0 + (m^S + m^I + m^R + m^v V) T` on `|B_t|`. -/
def barB (prm : ModelParams) : ℝ :=
  prm.b0 + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * prm.T

/-- Definitional expansion of `barB`. -/
theorem barB_def (prm : ModelParams) :
    barB prm = prm.b0 + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * prm.T := rfl

/-- Positivity of the uniform budget bound `barB`. -/
theorem barB_pos (prm : ModelParams) : 0 < barB prm := by
  rw [barB_def]; have hm := prm.hmS.le; have hmI := prm.hmI.le; have hmR := prm.hmR.le
  have hmv := prm.hmv.le; have hV := prm.hV.le; have hT := prm.hT.le; have hb0 := prm.hb0
  positivity

/-- Uniform a priori bound `χ_bar = 2 K^b B_bar` on `|χ_t|`. -/
def barChi (prm : ModelParams) : ℝ := 2 * prm.Kb * barB prm

/-- Definitional expansion of `barChi`. -/
theorem barChi_def (prm : ModelParams) : barChi prm = 2 * prm.Kb * barB prm := rfl

/-- Positivity of the uniform budget-adjoint bound `barChi`. -/
theorem barChi_pos (prm : ModelParams) : 0 < barChi prm :=
  mul_pos (mul_pos zero_lt_two prm.hKb) (barB_pos prm)

/-- Uniform a priori bound `U_bar = c_I T` on the minor-agent value function `u_t(e)`. -/
def barU (prm : ModelParams) : ℝ := prm.cI * prm.T

/-- Definitional expansion of `barU`. -/
theorem barU_def (prm : ModelParams) : barU prm = prm.cI * prm.T := rfl

/-- Positivity of the uniform minor-value bound `barU`. -/
theorem barU_pos (prm : ModelParams) : 0 < barU prm := mul_pos prm.hcI prm.hT

/-- Terminal budget adjoint scalar `χ_T = 2 K^b min {0, B_T}` (`h_2` budget adjoint component). -/
noncomputable def budgetAdjoint (prm : ModelParams) (θ : PrincipalPolicy)
    (p : ℝ → StateDist) : ℝ := 2 * prm.Kb * min 0 (budgetTraj prm θ p prm.T)

/-- Definitional expansion of `budgetAdjoint`. -/
theorem budgetAdjoint_def (prm : ModelParams) (θ : PrincipalPolicy) (p : ℝ → StateDist) :
    budgetAdjoint prm θ p = 2 * prm.Kb * min 0 (budgetTraj prm θ p prm.T) := rfl

/-- Nonpositivity of `budgetAdjoint`. -/
theorem budgetAdjoint_nonpos (prm : ModelParams) (θ : PrincipalPolicy) (p : ℝ → StateDist) :
    budgetAdjoint prm θ p ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two prm.hKb.le) (min_le_left _ _)

/-- Uniform a priori bound `|budgetAdjoint prm θ p| ≤ barChi prm`. -/
theorem abs_budgetAdjoint_le {prm : ModelParams} {θ : PrincipalPolicy} {p : ℝ → StateDist}
    (hθ : IsAdmissiblePolicy prm θ) (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hint : IntervalIntegrable (fun s => budgetDrift prm θ (p s) s) volume 0 prm.T) :
    |budgetAdjoint prm θ p| ≤ barChi prm := by
  rw [budgetAdjoint_def, barChi_def, barB_def, abs_mul, abs_of_pos (mul_pos zero_lt_two prm.hKb)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two prm.hKb.le)
  have hB := abs_budgetTraj_le hθ hp hint ⟨prm.hT.le, le_rfl⟩
  have hmin : |min 0 (budgetTraj prm θ p prm.T)| ≤ |budgetTraj prm θ p prm.T| := by
    rcases le_total 0 (budgetTraj prm θ p prm.T) with h0 | h0
    · rw [min_eq_left h0, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right h0]
  exact hmin.trans hB

/-- Under `IsBudgetSurplusHorizon prm`, `budgetAdjoint prm θ p = 0`. -/
theorem budgetAdjoint_eq_zero_of_isBudgetSurplusHorizon {prm : ModelParams} {θ : PrincipalPolicy}
    {p : ℝ → StateDist} (hSur : IsBudgetSurplusHorizon prm) (hθ : IsAdmissiblePolicy prm θ)
    (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet)
    (hint : IntervalIntegrable (fun s => budgetDrift prm θ (p s) s) volume 0 prm.T) :
    budgetAdjoint prm θ p = 0 := by
  rw [budgetAdjoint_def, min_eq_left (budgetTraj_pos_of_isBudgetSurplusHorizon hSur hθ hp hint).le,
    mul_zero]

private lemma aesm_coord {p : ℝ → StateDist} {s : Set ℝ}
    (hp : AEStronglyMeasurable p (volume.restrict s)) (e : HealthState) :
    AEStronglyMeasurable (fun t => p t e) (volume.restrict s) :=
  (EuclideanSpace.proj e).continuous.comp_aestronglyMeasurable hp

private lemma abs_coord_le_norm (x : StateDist) (e : HealthState) : |x e| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x e

/-- Integrability of `s ↦ budgetDrift prm θ (p s) s` on `0..prm.T` for any admissible policy `θ`
and a.e. strongly measurable simplex-valued trajectory `p`. -/
theorem intervalIntegrable_budgetDrift {prm : ModelParams} {θ : PrincipalPolicy}
    {p : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (hp_meas : AEStronglyMeasurable p (volume.restrict (Icc 0 prm.T)))
    (hp : ∀ s ∈ Icc 0 prm.T, p s ∈ simplexSet) :
    IntervalIntegrable (fun s => budgetDrift prm θ (p s) s) volume 0 prm.T := by
  rw [isAdmissiblePolicy_def] at hθ
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le prm.hT.le]
  have hC : AEStronglyMeasurable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc 0 prm.T)) :=
    measurable_const.aestronglyMeasurable
  have hlS := hθ.1.aestronglyMeasurable (μ := volume.restrict (Icc 0 prm.T))
  have hlI := hθ.2.1.aestronglyMeasurable (μ := volume.restrict (Icc 0 prm.T))
  have hlR := hθ.2.2.1.aestronglyMeasurable (μ := volume.restrict (Icc 0 prm.T))
  have hv := hθ.2.2.2.1.aestronglyMeasurable (μ := volume.restrict (Icc 0 prm.T))
  have h_aesm : AEStronglyMeasurable (fun s => budgetDrift prm θ (p s) s)
      (volume.restrict (Icc 0 prm.T)) := by
    have hfun : (fun s => budgetDrift prm θ (p s) s) = fun s =>
        -prm.mS * (1 - θ.lS s) * p s .S - prm.mI * (1 - θ.lI s) * p s .I -
          prm.mR * (1 - θ.lR s) * p s .R - prm.mv * θ.v s * p s .S := by
      ext s; exact budgetDrift_def prm θ (p s) s
    rw [hfun]
    exact ((((((hC.sub hlS).const_mul (-prm.mS)).mul (aesm_coord hp_meas .S)).sub
      (((hC.sub hlI).const_mul prm.mI).mul (aesm_coord hp_meas .I))).sub
      (((hC.sub hlR).const_mul prm.mR).mul (aesm_coord hp_meas .R))).sub
      ((hv.const_mul prm.mv).mul (aesm_coord hp_meas .S)))
  refine IntegrableOn.of_bound measure_Icc_lt_top h_aesm
    (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨budgetDrift_ge hs ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2⟩ (hp s hs),
    (budgetDrift_nonpos hs ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2⟩ (hp s hs)).trans
      (by linarith [prm.hmS, prm.hmI, prm.hmR, mul_nonneg prm.hmv.le prm.hV.le])⟩

/-- Pointwise perturbation bound on `budgetDrift` for admissible policies and simplex vectors. -/
theorem abs_budgetDrift_sub_le {prm : ModelParams} {θ₁ θ₂ : PrincipalPolicy}
    {p₁ p₂ : StateDist} {s : ℝ} (hs : s ∈ Icc 0 prm.T)
    (hθ₁ : IsAdmissiblePolicy prm θ₁) (_hθ₂ : IsAdmissiblePolicy prm θ₂) (hp₂ : p₂ ∈ simplexSet) :
    |budgetDrift prm θ₁ p₁ s - budgetDrift prm θ₂ p₂ s| ≤
      (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * ‖p₁ - p₂‖ +
        prm.mS * |θ₁.lS s - θ₂.lS s| + prm.mI * |θ₁.lI s - θ₂.lI s| +
        prm.mR * |θ₁.lR s - θ₂.lR s| + prm.mv * |θ₁.v s - θ₂.v s| := by
  rw [isAdmissiblePolicy_def] at hθ₁; rw [mem_simplexSet_iff] at hp₂
  have hb₁ := hθ₁.2.2.2.2 s hs
  have hp2_le (e : HealthState) : |p₂ e| ≤ 1 := by
    rw [abs_of_nonneg (hp₂.1 e)]; exact ODE.coord_le_of_mem_massSimplex (simplexSet_def ▸ hp₂) e
  have hdp (e : HealthState) : |p₁ e - p₂ e| ≤ ‖p₁ - p₂‖ := abs_coord_le_norm (p₁ - p₂) e
  have hterm (m l₁ l₂ q₁ q₂ : ℝ) (hm : 0 ≤ m) (hl₁ : l₁ ∈ Icc 0 1) (hq₂ : |q₂| ≤ 1)
      (hdq : |q₁ - q₂| ≤ ‖p₁ - p₂‖) :
      |-m * (1 - l₁) * q₁ - (-m * (1 - l₂) * q₂)| ≤ m * ‖p₁ - p₂‖ + m * |l₁ - l₂| := by
    rw [show -m * (1 - l₁) * q₁ - (-m * (1 - l₂) * q₂) =
        m * ((1 - l₁) * (q₂ - q₁) + (l₁ - l₂) * q₂) by ring, abs_mul, abs_of_nonneg hm]
    have h1l : |1 - l₁| ≤ 1 := abs_le.mpr ⟨by linarith [hl₁.2], by linarith [hl₁.1]⟩
    have hadd : |(1 - l₁) * (q₂ - q₁) + (l₁ - l₂) * q₂| ≤ ‖p₁ - p₂‖ + |l₁ - l₂| := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_sub_comm q₂ q₁]
      nlinarith [mul_le_mul h1l hdq (abs_nonneg _) zero_le_one,
        mul_le_mul_of_nonneg_left hq₂ (abs_nonneg (l₁ - l₂))]
    exact (mul_le_mul_of_nonneg_left hadd hm).trans_eq (by ring)
  have hS := hterm prm.mS (θ₁.lS s) (θ₂.lS s) (p₁ .S) (p₂ .S) prm.hmS.le hb₁.1 (hp2_le .S)
    (hdp .S)
  have hI := hterm prm.mI (θ₁.lI s) (θ₂.lI s) (p₁ .I) (p₂ .I) prm.hmI.le hb₁.2.1 (hp2_le .I)
    (hdp .I)
  have hR := hterm prm.mR (θ₁.lR s) (θ₂.lR s) (p₁ .R) (p₂ .R) prm.hmR.le hb₁.2.2.1 (hp2_le .R)
    (hdp .R)
  have hv : |-prm.mv * θ₁.v s * p₁ .S - (-prm.mv * θ₂.v s * p₂ .S)| ≤
      prm.mv * prm.V * ‖p₁ - p₂‖ + prm.mv * |θ₁.v s - θ₂.v s| := by
    rw [show -prm.mv * θ₁.v s * p₁ .S - (-prm.mv * θ₂.v s * p₂ .S) =
        -(prm.mv * (θ₁.v s * (p₁ .S - p₂ .S) + (θ₁.v s - θ₂.v s) * p₂ .S)) by ring,
      abs_neg, abs_mul, abs_of_pos prm.hmv]
    have hv₁ : |θ₁.v s| ≤ prm.V := by rw [abs_of_nonneg hb₁.2.2.2.1]; exact hb₁.2.2.2.2
    have hadd : |θ₁.v s * (p₁ .S - p₂ .S) + (θ₁.v s - θ₂.v s) * p₂ .S| ≤
        prm.V * ‖p₁ - p₂‖ + |θ₁.v s - θ₂.v s| := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul hv₁ (hdp .S) (abs_nonneg _) prm.hV.le,
        mul_le_mul_of_nonneg_left (hp2_le .S) (abs_nonneg (θ₁.v s - θ₂.v s))]
    exact (mul_le_mul_of_nonneg_left hadd prm.hmv.le).trans_eq (by ring)
  have hsplit : budgetDrift prm θ₁ p₁ s - budgetDrift prm θ₂ p₂ s =
      (-prm.mS * (1 - θ₁.lS s) * p₁ .S - -prm.mS * (1 - θ₂.lS s) * p₂ .S) +
      ((-prm.mI * (1 - θ₁.lI s) * p₁ .I - -prm.mI * (1 - θ₂.lI s) * p₂ .I) +
      ((-prm.mR * (1 - θ₁.lR s) * p₁ .R - -prm.mR * (1 - θ₂.lR s) * p₂ .R) +
      (-prm.mv * θ₁.v s * p₁ .S - -prm.mv * θ₂.v s * p₂ .S))) := by
    simp only [budgetDrift_def]; ring
  rw [hsplit]
  have ha := abs_add_le (-prm.mS * (1 - θ₁.lS s) * p₁ .S - -prm.mS * (1 - θ₂.lS s) * p₂ .S)
    ((-prm.mI * (1 - θ₁.lI s) * p₁ .I - -prm.mI * (1 - θ₂.lI s) * p₂ .I) +
     ((-prm.mR * (1 - θ₁.lR s) * p₁ .R - -prm.mR * (1 - θ₂.lR s) * p₂ .R) +
      (-prm.mv * θ₁.v s * p₁ .S - -prm.mv * θ₂.v s * p₂ .S)))
  have hb := abs_add_le (-prm.mI * (1 - θ₁.lI s) * p₁ .I - -prm.mI * (1 - θ₂.lI s) * p₂ .I)
    ((-prm.mR * (1 - θ₁.lR s) * p₁ .R - -prm.mR * (1 - θ₂.lR s) * p₂ .R) +
     (-prm.mv * θ₁.v s * p₁ .S - -prm.mv * θ₂.v s * p₂ .S))
  have hc := abs_add_le (-prm.mR * (1 - θ₁.lR s) * p₁ .R - -prm.mR * (1 - θ₂.lR s) * p₂ .R)
    (-prm.mv * θ₁.v s * p₁ .S - -prm.mv * θ₂.v s * p₂ .S)
  linarith

/-- Uniform sup-norm perturbation bound on `budgetTraj`. -/
theorem abs_budgetTraj_sub_le {prm : ModelParams} {θ₁ θ₂ : PrincipalPolicy}
    {p₁ p₂ : ℝ → StateDist} {dp dθ t : ℝ} (ht : t ∈ Icc 0 prm.T)
    (hθ₁ : IsAdmissiblePolicy prm θ₁) (hθ₂ : IsAdmissiblePolicy prm θ₂)
    (hp₁_cont : ContinuousOn p₁ (Icc 0 prm.T)) (hp₂_cont : ContinuousOn p₂ (Icc 0 prm.T))
    (hp₁ : ∀ s ∈ Icc 0 prm.T, p₁ s ∈ simplexSet) (hp₂ : ∀ s ∈ Icc 0 prm.T, p₂ s ∈ simplexSet)
    (hdp : ∀ s ∈ Icc 0 prm.T, ‖p₁ s - p₂ s‖ ≤ dp)
    (hdθ : ∀ s ∈ Icc 0 prm.T, |θ₁.lS s - θ₂.lS s| ≤ dθ ∧ |θ₁.lI s - θ₂.lI s| ≤ dθ ∧
      |θ₁.lR s - θ₂.lR s| ≤ dθ ∧ |θ₁.v s - θ₂.v s| ≤ dθ) :
    |budgetTraj prm θ₁ p₁ t - budgetTraj prm θ₂ p₂ t| ≤
      prm.T * ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * dp +
        (prm.mS + prm.mI + prm.mR + prm.mv) * dθ) := by
  have hi₁ := (intervalIntegrable_budgetDrift hθ₁
    (hp₁_cont.aestronglyMeasurable measurableSet_Icc) hp₁).mono_set
    (uIcc_subset_uIcc_left (uIcc_of_le prm.hT.le ▸ ht))
  have hi₂ := (intervalIntegrable_budgetDrift hθ₂
    (hp₂_cont.aestronglyMeasurable measurableSet_Icc) hp₂).mono_set
    (uIcc_subset_uIcc_left (uIcc_of_le prm.hT.le ▸ ht))
  let C : ℝ := (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * dp +
    (prm.mS + prm.mI + prm.mR + prm.mv) * dθ
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg (p₁ 0 - p₂ 0)).trans (hdp 0 ⟨le_rfl, prm.hT.le⟩)
    have h1 := (abs_nonneg _).trans (hdθ 0 ⟨le_rfl, prm.hT.le⟩).1
    have hmS := prm.hmS.le; have hmI := prm.hmI.le; have hmR := prm.hmR.le
    have hmv := prm.hmv.le; have hV := prm.hV.le; dsimp only [C]; positivity
  rw [budgetTraj_def, budgetTraj_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hi₁ hi₂]
  have hnorm : ‖∫ s in (0 : ℝ)..t, (budgetDrift prm θ₁ (p₁ s) s - budgetDrift prm θ₂ (p₂ s) s)‖ ≤
      ∫ _ in (0 : ℝ)..t, C := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs => ?_)
      intervalIntegrable_const
    have hsb : s ∈ Icc 0 prm.T := ⟨hs.1.le, hs.2.trans ht.2⟩; rw [Real.norm_eq_abs]
    refine (abs_budgetDrift_sub_le hsb hθ₁ hθ₂ (hp₂ s hsb)).trans ?_
    obtain ⟨hdS, hdI, hdR, hdv⟩ := hdθ s hsb
    have hmS := prm.hmS.le; have hmI := prm.hmI.le; have hmR := prm.hmR.le
    have hmv := prm.hmv.le; have hV := prm.hV.le
    have hm0 : 0 ≤ prm.mS + prm.mI + prm.mR + prm.mv * prm.V := by positivity
    dsimp only [C]
    linarith [mul_le_mul_of_nonneg_left (hdp s hsb) hm0, mul_le_mul_of_nonneg_left hdS hmS,
      mul_le_mul_of_nonneg_left hdI hmI, mul_le_mul_of_nonneg_left hdR hmR,
      mul_le_mul_of_nonneg_left hdv hmv]
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnorm
  exact hnorm.trans ((mul_le_mul_of_nonneg_right ht.2 hC0).trans_eq (by ring))

/-- Uniform sup-norm perturbation bound on `budgetAdjoint`. -/
theorem abs_budgetAdjoint_sub_le {prm : ModelParams} {θ₁ θ₂ : PrincipalPolicy}
    {p₁ p₂ : ℝ → StateDist} {dp dθ : ℝ}
    (hθ₁ : IsAdmissiblePolicy prm θ₁) (hθ₂ : IsAdmissiblePolicy prm θ₂)
    (hp₁_cont : ContinuousOn p₁ (Icc 0 prm.T)) (hp₂_cont : ContinuousOn p₂ (Icc 0 prm.T))
    (hp₁ : ∀ s ∈ Icc 0 prm.T, p₁ s ∈ simplexSet) (hp₂ : ∀ s ∈ Icc 0 prm.T, p₂ s ∈ simplexSet)
    (hdp : ∀ s ∈ Icc 0 prm.T, ‖p₁ s - p₂ s‖ ≤ dp)
    (hdθ : ∀ s ∈ Icc 0 prm.T, |θ₁.lS s - θ₂.lS s| ≤ dθ ∧ |θ₁.lI s - θ₂.lI s| ≤ dθ ∧
      |θ₁.lR s - θ₂.lR s| ≤ dθ ∧ |θ₁.v s - θ₂.v s| ≤ dθ) :
    |budgetAdjoint prm θ₁ p₁ - budgetAdjoint prm θ₂ p₂| ≤
      2 * prm.Kb * prm.T * ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * dp +
        (prm.mS + prm.mI + prm.mR + prm.mv) * dθ) := by
  rw [budgetAdjoint_def, budgetAdjoint_def, ← mul_sub, abs_mul,
    abs_of_pos (mul_pos zero_lt_two prm.hKb)]
  have hmin : |min 0 (budgetTraj prm θ₁ p₁ prm.T) - min 0 (budgetTraj prm θ₂ p₂ prm.T)| ≤
      |budgetTraj prm θ₁ p₁ prm.T - budgetTraj prm θ₂ p₂ prm.T| := by
    have hle1 := le_abs_self (budgetTraj prm θ₁ p₁ prm.T - budgetTraj prm θ₂ p₂ prm.T)
    have hle2 := neg_le_abs (budgetTraj prm θ₁ p₁ prm.T - budgetTraj prm θ₂ p₂ prm.T)
    rcases le_total 0 (budgetTraj prm θ₁ p₁ prm.T) with h1 | h1 <;>
      rcases le_total 0 (budgetTraj prm θ₂ p₂ prm.T) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h1, min_eq_right h2, zero_sub, abs_neg, abs_of_nonpos h2]; linarith
    · rw [min_eq_right h1, min_eq_left h2, sub_zero, abs_of_nonpos h1]; linarith
    · rw [min_eq_right h1, min_eq_right h2]
  have hT := abs_budgetTraj_sub_le ⟨prm.hT.le, le_rfl⟩ hθ₁ hθ₂ hp₁_cont hp₂_cont hp₁ hp₂ hdp hdθ
  exact (mul_le_mul_of_nonneg_left hmin (mul_nonneg zero_le_two prm.hKb.le)).trans
    ((mul_le_mul_of_nonneg_left hT (mul_nonneg zero_le_two prm.hKb.le)).trans_eq (by ring))

end BudgetAndBounds

end Papers.arxiv_2609_19641
