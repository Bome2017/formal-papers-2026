module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_20739.CyclicRepetitionConvergence
public import Papers.arxiv_2607_20739.FractionalRepetitionTrajectories
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding: Genuine Trajectory Counterexamples and 2D Non-Vacuity

Provides concrete `EuclideanSpace ℝ (Fin 1)` witnesses on genuine `Measure.infinitePi`
probability spaces for the source discrepancies documented in `Papers/arxiv_2607_20739/README.md`
(`## Formalization Notes`), together with a joint `EuclideanSpace ℝ (Fin 2)` intended-domain
non-vacuity instantiation of `theorem_fr_iIndepFun_c2` and `theorem_cr_real_decoded_c2` using
non-trivial symmetric Rademacher gradient noise.

## Main declarations

* `Papers.arxiv_2607_20739.theorem_fr_strict_smaller_lr_counterexample`: genuine `iIndepFun`
  `pgcFrTraj` witness (`n = 2, c = 2, ξ = 0, γ = 1 / 8, η = 1 / 16 < 1 / 4`) satisfying every
  hypothesis of `theorem_fr_iIndepFun_c2_general_lr` while strictly violating the threshold
  `η_max = 1 / 4` contraction bound at `t = 1` (`225 / 512 > 200 / 512`).
* `Papers.arxiv_2607_20739.theorem_cr_strict_smaller_lr_counterexample`: genuine `iIndepFun`
  decoded `pgcCrTraj` witness (`n = 2, s = 1, c = 2, ξ = 0, γ = 1 / 8, η = 1 / 16 < 1 / 4`)
  satisfying every hypothesis of `theorem_cr_real_decoded_c2_general_lr` while strictly violating
  the threshold `η_max = 1 / 4` contraction bound at `t = 1` (`225 / 512 > 200 / 512`).
* `Papers.arxiv_2607_20739.theorem_cr_canceling_staleness_counterexample`: genuine
  `Measure.infinitePi` Rademacher witness (`n = 2, c = 2, ξ = 1 / 2, γ = 1 / 2, η = 2 / 9`) with
  `∇F(β_t) = 0` and `¯∇^(t) = 0`, directly refuting the un-repaired
  `preprint.tex:255-263, 439-449` Theorem 2 / Appendix F averaged-staleness inequality
  (`𝔼[F(β_{t+1})] = 1 / 648 > 0`); adding an unstated `hbar_lb` lower bound (`0 < 1 / 4`) would
  be false here, so Theorem 2 is proved unconditionally via per-evaluation staleness
  (`theorem_cr_of_per_eval_staleness` and `theorem_cr_real_decoded_*`).
* `Papers.arxiv_2607_20739.joint_intended_domain_nonvacuity_fin2`: simultaneous non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)` (`β₀ = !₂[2, -1]`, `n = 4, s = 1, c = 2, ξ = 1 / 2,
  γ = 1 / 2`) over a shared `Measure.infinitePi` joint noise-and-straggler space with non-trivial
  Rademacher oracle variance, instantiating both `theorem_fr_iIndepFun_c2` and
  `theorem_cr_real_decoded_c2` and verifying `16 / 17 < 35 / 36`.

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section IV-B, Appendix C, Section V-C, Appendix F, and Section VI-C.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

section TrajectoryWitnessHelpers

private lemma half_mul_norm_sq_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrongConvexOn univ (1 : ℝ) (fun β : E ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) := by
  simpa using strongConvexOn_half_mul_norm_sq (E := E) (1 : ℝ)

private lemma half_mul_norm_sq_isMinOn {E : Type*} [NormedAddCommGroup E] :
    IsMinOn (fun β : E ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) univ (0 : E) := by
  intro β _
  simp only [Set.mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero]
  positivity

private lemma frEvalStep_two_eq (t i : ℕ) :
    pgcFrEvalStep 2 t i = t ∨ pgcFrEvalStep 2 t i = t - 1 := by
  rw [pgcFrEvalStep_def, pgcSlot_def]
  have h0 : 0 ≤ ((t : ℤ) - 1 - (i % 2 : ℕ)) % 2 := Int.emod_nonneg _ (by norm_num)
  have h2 : ((t : ℤ) - 1 - (i % 2 : ℕ)) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have hslot : (((t : ℤ) - 1 - (i % 2 : ℕ)) % 2).toNat < 2 := by omega
  have hslot_eq : (((t : ℤ) - 1 - (i % 2 : ℕ)) % 2).toNat = 0 ∨
      (((t : ℤ) - 1 - (i % 2 : ℕ)) % 2).toNat = 1 := by omega
  rcases hslot_eq with h | h
  · left; omega
  · right; omega

private lemma crEvalStep_two_eq (t i r : ℕ) :
    pgcCrEvalStep 2 t i r = t ∨ pgcCrEvalStep 2 t i r = t - 1 := by
  rcases pgcCrEvalStep_two_cases t i r with h | ⟨u, rfl, hu⟩
  · exact Or.inl h
  · exact Or.inr (by simpa using hu)

private lemma scalar_twoStep_trajectory_bounds {η : ℝ} (hη0 : 0 ≤ η) (hη_bd : 3 * η ≤ 1 / 2)
    {a : ℕ → ℝ} (ha0 : a 0 = 1)
    (hstep : ∀ t, ∃ n₀ n₁ : ℝ, 0 ≤ n₀ ∧ 0 ≤ n₁ ∧ n₀ + n₁ ≤ 3 / 2 ∧
      a (t + 1) = a t - η * (n₀ * a t + n₁ * a (t - 1))) :
    ∀ t, 0 < a t ∧ 0 < a (t - 1) ∧ a (t - 1) ≤ 2 * a t ∧
      (1 - 3 * η) * a t ≤ a (t + 1) ∧ a (t + 1) ≤ a t ∧
      (1 - 3 * η) ^ 2 * (a (t + 1) - a t) ^ 2 ≤ (3 * η) ^ 2 * a (t + 1) ^ 2 := by
  have hbase : ∀ t, 0 < a t ∧ 0 < a (t - 1) ∧ a (t - 1) ≤ 2 * a t := by
    intro t
    induction t with
    | zero =>
      simp [ha0]
    | succ t ih =>
      rcases ih with ⟨hat_pos, hat1_pos, hat1_le⟩
      rcases hstep t with ⟨n₀, n₁, hn₀, hn₁, hsum, heq⟩
      have hterm_nn : 0 ≤ η * (n₀ * a t + n₁ * a (t - 1)) := by positivity
      have hat_le2 : a t ≤ 2 * a t := by linarith
      have hterm_le : η * (n₀ * a t + n₁ * a (t - 1)) ≤ 3 * η * a t := by
        have hlin : n₀ * a t + n₁ * a (t - 1) ≤ n₀ * (2 * a t) + n₁ * (2 * a t) := by
          gcongr
        have hlin2 : (n₀ + n₁) * (2 * a t) ≤ (3 / 2 : ℝ) * (2 * a t) := by
          gcongr
        have hlin3 : n₀ * (2 * a t) + n₁ * (2 * a t) ≤ 3 * a t := by linarith
        calc η * (n₀ * a t + n₁ * a (t - 1))
            ≤ η * (3 * a t) := mul_le_mul_of_nonneg_left (hlin.trans hlin3) hη0
          _ = 3 * η * a t := by ring
      have h3η_le : 3 * η * a t ≤ (1 / 2 : ℝ) * a t :=
        mul_le_mul_of_nonneg_right hη_bd hat_pos.le
      have ha_succ_lb : (1 / 2 : ℝ) * a t ≤ a (t + 1) := by linarith
      have ha_succ_pos : 0 < a (t + 1) := by linarith
      refine ⟨ha_succ_pos, ?_, ?_⟩
      · simpa using hat_pos
      · simpa using (by linarith : a t ≤ 2 * a (t + 1))
  intro t
  rcases hbase t with ⟨hat_pos, hat1_pos, hat1_le⟩
  rcases hstep t with ⟨n₀, n₁, hn₀, hn₁, hsum, heq⟩
  have hterm_nn : 0 ≤ η * (n₀ * a t + n₁ * a (t - 1)) := by positivity
  have hat_le2 : a t ≤ 2 * a t := by linarith
  have hterm_le : η * (n₀ * a t + n₁ * a (t - 1)) ≤ 3 * η * a t := by
    have hlin : n₀ * a t + n₁ * a (t - 1) ≤ n₀ * (2 * a t) + n₁ * (2 * a t) := by
      gcongr
    have hlin2 : (n₀ + n₁) * (2 * a t) ≤ (3 / 2 : ℝ) * (2 * a t) := by
      gcongr
    have hlin3 : n₀ * (2 * a t) + n₁ * (2 * a t) ≤ 3 * a t := by linarith
    calc η * (n₀ * a t + n₁ * a (t - 1))
        ≤ η * (3 * a t) := mul_le_mul_of_nonneg_left (hlin.trans hlin3) hη0
      _ = 3 * η * a t := by ring
  have hmul : (1 - 3 * η) * a t = a t - 3 * η * a t := by ring
  have ha_succ_lb : (1 - 3 * η) * a t ≤ a (t + 1) := by linarith
  have ha_succ_ub : a (t + 1) ≤ a t := by linarith
  have h1_3η_nn : 0 ≤ 1 - 3 * η := by linarith
  have hdiff_nn : 0 ≤ a t - a (t + 1) := by linarith
  have hdiff_le : a t - a (t + 1) ≤ 3 * η * a t := by linarith
  have hscaled : (1 - 3 * η) * (a t - a (t + 1)) ≤ 3 * η * a (t + 1) := by
    calc (1 - 3 * η) * (a t - a (t + 1))
        ≤ (1 - 3 * η) * (3 * η * a t) := mul_le_mul_of_nonneg_left hdiff_le h1_3η_nn
      _ = 3 * η * ((1 - 3 * η) * a t) := by ring
      _ ≤ 3 * η * a (t + 1) := mul_le_mul_of_nonneg_left ha_succ_lb (by positivity)
  have hsq : ((1 - 3 * η) * (a t - a (t + 1))) ^ 2 ≤ (3 * η * a (t + 1)) ^ 2 :=
    sq_le_sq' (by nlinarith) hscaled
  have hsq_rew :
      (1 - 3 * η) ^ 2 * (a (t + 1) - a t) ^ 2 ≤ (3 * η) ^ 2 * a (t + 1) ^ 2 := by
    nlinarith
  exact ⟨hat_pos, hat1_pos, hat1_le, ha_succ_lb, ha_succ_ub, hsq_rew⟩

private lemma staleness_bound_of_scalar {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ η : ℝ} (hγ0 : 0 ≤ γ) (hη0 : 0 ≤ η) (hη_bd : 3 * η ≤ 1 / 2)
    (hcoef : (3 * η) ^ 2 ≤ γ * (1 - 3 * η) ^ 2)
    {β₀ : E} {β : ℕ → Ω → E}
    (hβ_L2 : ∀ u, MemLp (β u) 2 P)
    (hβ_scalar : ∀ ω, ∃ a : ℕ → ℝ, (∀ u, β u ω = a u • β₀) ∧ a 0 = 1 ∧
      ∀ u, ∃ n₀ n₁ : ℝ, 0 ≤ n₀ ∧ 0 ≤ n₁ ∧ n₀ + n₁ ≤ 3 / 2 ∧
        a (u + 1) = a u - η * (n₀ * a u + n₁ * a (u - 1)))
    {t st : ℕ} (hst : st = t ∨ st = t - 1) :
    ∫ ω, ‖β t ω - β st ω‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖β t ω‖ ^ 2 ∂P := by
  rcases hst with heq | heq
  · simp only [heq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    exact mul_nonneg hγ0 (integral_nonneg fun _ ↦ sq_nonneg _)
  · cases t with
    | zero =>
      simp only [Nat.zero_sub] at heq
      simp only [heq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      exact mul_nonneg hγ0 (integral_nonneg fun _ ↦ sq_nonneg _)
    | succ u =>
      simp only [Nat.add_sub_cancel] at heq
      rw [heq]
      have hint1 : Integrable (fun ω ↦ ‖β (u + 1) ω - β u ω‖ ^ 2) P :=
        ((hβ_L2 (u + 1)).sub (hβ_L2 u)).integrable_norm_pow (by norm_num)
      have hint2 : Integrable (fun ω ↦ γ * ‖β (u + 1) ω‖ ^ 2) P :=
        ((hβ_L2 (u + 1)).integrable_norm_pow (by norm_num)).const_mul γ
      have hpt : ∀ ω, ‖β (u + 1) ω - β u ω‖ ^ 2 ≤ γ * ‖β (u + 1) ω‖ ^ 2 := by
        intro ω
        rcases hβ_scalar ω with ⟨a, ha_eq, ha0, ha_step⟩
        have hsq := (scalar_twoStep_trajectory_bounds hη0 hη_bd ha0 ha_step u).2.2.2.2.2
        have h13_pos : (0 : ℝ) < (1 - 3 * η) ^ 2 := sq_pos_of_pos (by linarith)
        have hmul : (1 - 3 * η) ^ 2 * (a (u + 1) - a u) ^ 2 ≤
            (1 - 3 * η) ^ 2 * (γ * a (u + 1) ^ 2) :=
          hsq.trans (by
            calc (3 * η) ^ 2 * a (u + 1) ^ 2
                ≤ (γ * (1 - 3 * η) ^ 2) * a (u + 1) ^ 2 :=
                  mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
              _ = (1 - 3 * η) ^ 2 * (γ * a (u + 1) ^ 2) := by ring)
        have hca : (a (u + 1) - a u) ^ 2 ≤ γ * a (u + 1) ^ 2 :=
          (mul_le_mul_iff_right₀ h13_pos).1 hmul
        rw [ha_eq (u + 1), ha_eq u, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        exact (mul_le_mul_of_nonneg_right hca (sq_nonneg _)).trans_eq (by ring)
      simpa [integral_const_mul] using integral_mono hint1 hint2 hpt

private noncomputable def clampSubset (n k : ℕ) (K : Finset ℕ) : Finset ℕ :=
  if K ∈ (range n).powersetCard k then K else range k

private lemma clampSubset_mem {n k : ℕ} (hk : k ≤ n) (K : Finset ℕ) :
    clampSubset n k K ∈ (range n).powersetCard k := by
  dsimp only [clampSubset]
  split_ifs with h
  · exact h
  · rw [mem_powersetCard]
    exact ⟨range_mono hk, card_range k⟩

private lemma map_clampSubset_uniformPowerset (n k : ℕ) :
    (uniformPowersetMeasure n k).map (clampSubset n k) = uniformPowersetMeasure n k := by
  have h_ae_mem : ∀ᵐ K ∂(uniformPowersetMeasure n k), K ∈ (range n).powersetCard k := by
    have hmap := ae_mem_powersetCard_of_map measurable_id (Measure.map_id :
      (uniformPowersetMeasure n k).map id = uniformPowersetMeasure n k)
    exact hmap
  have h_ae : clampSubset n k =ᵐ[uniformPowersetMeasure n k] id := by
    filter_upwards [h_ae_mem] with K hK
    simp [clampSubset, hK]
  rw [Measure.map_congr h_ae, Measure.map_id]

private noncomputable def clampSign (x : ℝ) : ℝ :=
  if x = -1 then -1 else 1

private lemma clampSign_eq_or (x : ℝ) : clampSign x = -1 ∨ clampSign x = 1 := by
  dsimp only [clampSign]
  split_ifs <;> simp

private lemma measurable_clampSign : Measurable clampSign :=
  Measurable.ite (measurableSet_singleton (-1)) measurable_const measurable_const

private lemma map_clampSign_rademacherMeasure :
    TauCeti.Probability.rademacherMeasure.map clampSign =
      TauCeti.Probability.rademacherMeasure := by
  have h_ae_mem : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have h_ae : clampSign =ᵐ[TauCeti.Probability.rademacherMeasure] id := by
    filter_upwards [h_ae_mem] with x hx
    rcases hx with rfl | rfl <;> norm_num [clampSign]
  rw [Measure.map_congr h_ae, Measure.map_id]

private lemma prod_joint_marginal_fst (n k : ℕ) (hk : k ≤ n) :
    (TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure n k)).map Prod.fst =
      TauCeti.Probability.rademacherMeasure := by
  have : IsProbabilityMeasure (uniformPowersetMeasure n k) :=
    isProbabilityMeasure_uniformPowersetMeasure hk
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma prod_joint_marginal_snd (n k : ℕ) :
    (TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure n k)).map Prod.snd =
      uniformPowersetMeasure n k := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma stronglyMeasurable_rademacherScaled {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (c_noise : ℝ) :
    StronglyMeasurable (fun p : E × ℝ ↦ (1 + c_noise * p.2) • p.1) :=
  ((continuous_const.add (continuous_const.mul continuous_snd)).smul
    continuous_fst).stronglyMeasurable

private lemma memLp_rademacherOracle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c_noise : ℝ) (y : E) :
    MemLp (fun z : ℝ ↦ (1 + c_noise * z) • y) 2 TauCeti.Probability.rademacherMeasure := by
  have haes : AEStronglyMeasurable (fun z : ℝ ↦ (1 + c_noise * z) • y)
      TauCeti.Probability.rademacherMeasure :=
    ((continuous_const.add (continuous_const.mul continuous_id)).smul
      continuous_const).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm haes).2
    (TauCeti.Probability.integrable_rademacherMeasure _)

private lemma integral_rademacherOracle_mean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c_noise : ℝ) (y : E) :
    ∫ z, (1 + c_noise * z) • y ∂TauCeti.Probability.rademacherMeasure = y := by
  rw [TauCeti.Probability.integral_rademacherMeasure, smul_smul, smul_smul, ← add_smul]
  have hcoef : (1 / 2 : ℝ) * (1 + c_noise * -1) + (1 / 2 : ℝ) * (1 + c_noise * 1) = 1 := by ring
  rw [hcoef, one_smul]

private lemma integral_rademacherOracle_var {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c_noise : ℝ) (y : E) :
    ∫ z, ‖(1 + c_noise * z) • y - y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure =
      c_noise ^ 2 * ‖y‖ ^ 2 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  have h1 : (1 + c_noise * -1) • y - y = (-c_noise) • y := by module
  have h2 : (1 + c_noise * 1) • y - y = c_noise • y := by module
  rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    mul_pow, sq_abs, smul_eq_mul]
  ring

private noncomputable def frScalarDet (η : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
      frScalarDet η t - η * ((2 : ℝ)⁻¹ * ∑ i ∈ range 2, frScalarDet η (pgcFrEvalStep 2 t i))
termination_by t => t
decreasing_by
  all_goals
    try omega
  rcases frEvalStep_two_eq t i with h | h <;> omega

private noncomputable def crScalarDet (η : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => crScalarDet η t - η * ((2 : ℝ)⁻¹ * (crScalarDet η t + crScalarDet η (t - 1)))
termination_by t => t
decreasing_by all_goals omega

private noncomputable def frScalarStoch (η : ℝ) (Z : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | u + 1 => frScalarStoch η Z u - η * ((4 : ℝ)⁻¹ * ∑ i ∈ range 4,
      (1 + (1 / 2 : ℝ) * Z (pgcFrEvalStep 2 u i) i) *
        frScalarStoch η Z (pgcFrEvalStep 2 u i))
termination_by u => u
decreasing_by
  all_goals
    try omega
  rcases frEvalStep_two_eq u i with h | h <;> omega

private noncomputable def crScalarStoch (η : ℝ) (J : ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℝ) :
    ℕ → ℝ
  | 0 => 1
  | u + 1 => crScalarStoch η J Z u - η * ((6 : ℝ)⁻¹ * ∑ j ∈ J u,
      ((1 + (1 / 2 : ℝ) * Z u ((j + pgcSlot 2 u 0) % 4) (pgcSlot 2 u 0)) *
          crScalarStoch η J Z u +
        (1 + (1 / 2 : ℝ) * Z (u - 1) ((j + pgcSlot 2 u 1) % 4) (pgcSlot 2 u 1)) *
          crScalarStoch η J Z (u - 1)))
termination_by u => u
decreasing_by all_goals omega

private lemma isProbabilityMeasure_infinitePi {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (Measure.infinitePi μ) :=
  inferInstance

end TrajectoryWitnessHelpers

/-! ### Counterexamples for `Papers/arxiv_2607_20739/README.md` (`## Formalization Notes`) -/

section Counterexamples

/-- **Theorem 1 / Appendix C smaller-`η` counterexample:**
on `EuclideanSpace ℝ (Fin 1)` with `n = 2`, `c = 2`, `F(β) = (1 / 2) * ‖β‖ ^ 2` (`lam = L = 1`,
`β^* = 0`), `ξ = 0`, `γ = 1 / 8`, `β₀ = e₀`, and positive learning rate `η = 1 / 16 < 1 / 4`,
all hypotheses of `theorem_fr_iIndepFun_c2_general_lr` hold on the genuine `Measure.infinitePi`
trajectory `pgcFrTraj`, yet at `t = 1` the printed threshold bound `(1 - 7 / 32)^1 * (1 / 2) =
200 / 512` fails strictly since `𝔼[F(β^(1))] - F(β^*) = 225 / 512 > 200 / 512`. -/
theorem theorem_fr_strict_smaller_lr_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let F : E1 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF : E1 → E1 := id
    let β₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let P : Measure (ℕ × ℕ → ℝ) :=
      Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)
    let G : ℕ → E1 → ℝ → E1 := fun _ y _ ↦ y
    let Z : ℕ → ℕ → (ℕ × ℕ → ℝ) → ℝ := fun step i ω ↦ ω (step, i)
    let η : ℝ := 1 / 16
    let ξ : ℝ := 0
    let γ : ℝ := 1 / 8
    let β := pgcFrTraj 2 2 η β₀ G Z
    StrongConvexOn univ (1 : ℝ) F ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) F gradF ∧
      IsMinOn F univ (0 : E1) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (G i))) ∧
      (∀ i y, MemLp (G i y) 2 TauCeti.Probability.rademacherMeasure) ∧
      (∀ i y, ∫ z, G i y z ∂TauCeti.Probability.rademacherMeasure = gradF y) ∧
      (∀ i y, ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        ξ * ‖gradF y‖ ^ 2) ∧
      (∀ step i, Measurable (Z step i)) ∧
      (∀ step i, P.map (Z step i) = TauCeti.Probability.rademacherMeasure) ∧
      iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P ∧
      (∀ t, ∀ i ∈ range 2,
        ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep 2 t i) ω)‖ ^ 2 ∂P ≤
          γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P) ∧
      (0 < η ∧ η < 1 / ((2 : ℝ) * 1 * ((2 : ℝ) + ξ))) ∧
      (∫ ω, F (β 1 ω) ∂P) - F 0 = 225 / 512 ∧
      (1 - (1 : ℝ) * (1 - γ) / ((2 : ℝ) * 1 * ((2 : ℝ) + ξ))) ^ 1 * (F β₀ - F 0) =
        200 / 512 ∧
      (1 - (1 : ℝ) * (1 - γ) / ((2 : ℝ) * 1 * ((2 : ℝ) + ξ))) ^ 1 * (F β₀ - F 0) <
        (∫ ω, F (β 1 ω) ∂P) - F 0 ∧
      ∀ t, (∫ ω, F (β t ω) ∂P) - F 0 ≤ (1 - η * 1 * (1 - γ)) ^ t * (F β₀ - F 0) := by
  intro E1 F gradF β₀ P G Z η ξ γ β
  have hconv : StrongConvexOn univ (1 : ℝ) F := half_mul_norm_sq_strongConvexOn
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) F gradF :=
    hasLipschitzGrad_half_mul_norm_sq_one
  have hmin : IsMinOn F univ (0 : E1) := half_mul_norm_sq_isMinOn
  have hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)) := fun _ ↦
    continuous_fst.stronglyMeasurable
  have hG_memLp : ∀ i y, MemLp (G i y) 2 TauCeti.Probability.rademacherMeasure := fun _ y ↦
    memLp_const y
  have hG_mean : ∀ i y, ∫ z, G i y z ∂TauCeti.Probability.rademacherMeasure = gradF y := by
    intro _ y
    rw [integral_const, probReal_univ, one_smul]
    rfl
  have hG_var : ∀ i y,
      ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        ξ * ‖gradF y‖ ^ 2 := by
    intro _ y
    simp [G, gradF, ξ]
  have hZ_meas : ∀ step i, Measurable (Z step i) := fun _ _ ↦ measurable_pi_apply _
  have hZ_map : ∀ step i, P.map (Z step i) = TauCeti.Probability.rademacherMeasure := fun step i ↦
    Measure.infinitePi_map_eval (fun _ ↦ TauCeti.Probability.rademacherMeasure) (step, i)
  have hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  let aFn : ℕ → ℝ := frScalarDet η
  have ha_zero : aFn 0 = 1 := by simp [aFn, frScalarDet]
  have hβ_eq : ∀ t ω, β t ω = aFn t • β₀ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ω
      cases t with
      | zero =>
        dsimp only [β]
        rw [pgcFrTraj_zero, ha_zero, one_smul]
      | succ t =>
        dsimp only [β]
        rw [pgcFrTraj_succ]
        have hsum :
            ∑ i ∈ range 2, G i (β (pgcFrEvalStep 2 t i) ω) (Z (pgcFrEvalStep 2 t i) i ω) =
              (∑ i ∈ range 2, aFn (pgcFrEvalStep 2 t i)) • β₀ := by
          calc ∑ i ∈ range 2, G i (β (pgcFrEvalStep 2 t i) ω) (Z (pgcFrEvalStep 2 t i) i ω)
              = ∑ i ∈ range 2, aFn (pgcFrEvalStep 2 t i) • β₀ := by
                refine sum_congr rfl fun i _ ↦ ?_
                have hlt : pgcFrEvalStep 2 t i < t + 1 := by
                  rcases frEvalStep_two_eq t i with h | h <;> omega
                exact ih (pgcFrEvalStep 2 t i) hlt ω
            _ = (∑ i ∈ range 2, aFn (pgcFrEvalStep 2 t i)) • β₀ := sum_smul.symm
        have hcur : pgcFrTraj 2 2 η β₀ G Z t ω = aFn t • β₀ := ih t (Nat.lt_succ_self t) ω
        rw [hsum, hcur, smul_smul, smul_smul, ← sub_smul]
        congr 1
        dsimp only [aFn]
        rw [frScalarDet]
        push_cast
        ring
  have ha_step : ∀ t, ∃ n₀ n₁ : ℝ, 0 ≤ n₀ ∧ 0 ≤ n₁ ∧ n₀ + n₁ ≤ 3 / 2 ∧
      aFn (t + 1) = aFn t - η * (n₀ * aFn t + n₁ * aFn (t - 1)) := by
    intro t
    let I₀ := (range 2).filter (fun i ↦ pgcFrEvalStep 2 t i = t)
    let I₁ := (range 2).filter (fun i ↦ pgcFrEvalStep 2 t i ≠ t)
    refine ⟨(2 : ℝ)⁻¹ * (I₀.card : ℝ), (2 : ℝ)⁻¹ * (I₁.card : ℝ), by positivity, by positivity,
      ?_, ?_⟩
    · have hcard : I₀.card + I₁.card = 2 := by
        dsimp only [I₀, I₁]
        rw [card_eq_sum_ones, card_eq_sum_ones,
          sum_filter_add_sum_filter_not (range 2) (fun i ↦ pgcFrEvalStep 2 t i = t),
          ← card_eq_sum_ones, card_range]
      have hcard_r : (I₀.card : ℝ) + (I₁.card : ℝ) = 2 := by exact_mod_cast hcard
      linarith
    · have hsplit :
          ∑ i ∈ range 2, aFn (pgcFrEvalStep 2 t i) =
            (I₀.card : ℝ) * aFn t + (I₁.card : ℝ) * aFn (t - 1) := by
        rw [← sum_filter_add_sum_filter_not (range 2) (fun i ↦ pgcFrEvalStep 2 t i = t)]
        congr 1
        · calc ∑ i ∈ I₀, aFn (pgcFrEvalStep 2 t i)
              = ∑ _i ∈ I₀, aFn t := sum_congr rfl fun i hi ↦ by
                  rw [(mem_filter.1 hi).2]
            _ = (I₀.card : ℝ) * aFn t := by rw [sum_const, nsmul_eq_mul]
        · calc ∑ i ∈ I₁, aFn (pgcFrEvalStep 2 t i)
              = ∑ _i ∈ I₁, aFn (t - 1) := sum_congr rfl fun i hi ↦ by
                  rcases frEvalStep_two_eq t i with h | h
                  · exact absurd h (mem_filter.1 hi).2
                  · rw [h]
            _ = (I₁.card : ℝ) * aFn (t - 1) := by rw [sum_const, nsmul_eq_mul]
      dsimp only [aFn]
      rw [frScalarDet]
      change frScalarDet η t - η * ((2 : ℝ)⁻¹ * ∑ i ∈ range 2, aFn (pgcFrEvalStep 2 t i)) =
        frScalarDet η t - η * ((2 : ℝ)⁻¹ * (I₀.card : ℝ) * frScalarDet η t +
          (2 : ℝ)⁻¹ * (I₁.card : ℝ) * frScalarDet η (t - 1))
      rw [hsplit]
      dsimp only [aFn]
      ring
  have hstale : ∀ t, ∀ i ∈ range 2,
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep 2 t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P := fun t i _ ↦
    staleness_bound_of_scalar (by norm_num [γ]) (by norm_num [η]) (by norm_num [η])
      (by norm_num [η, γ])
      (fun u ↦ (show β u = fun _ ↦ aFn u • β₀ from funext (hβ_eq u)) ▸ memLp_const _)
      (fun ω ↦ ⟨aFn, fun u ↦ hβ_eq u ω, ha_zero, ha_step⟩)
      (frEvalStep_two_eq t i)
  have hnorm_β₀ : ‖β₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [β₀]
  have hF0 : F 0 = 0 := by simp [F]
  have hFβ₀ : F β₀ = 1 / 2 := by
    simp only [F, hnorm_β₀, mul_one]
  have ha1 : aFn 1 = 15 / 16 := by
    dsimp only [aFn]
    rw [frScalarDet]
    have h0 : ∀ i ∈ range 2, pgcFrEvalStep 2 0 i = 0 := fun i _ ↦ by
      rcases frEvalStep_two_eq 0 i with h | h <;> simp [h]
    rw [sum_congr rfl fun i hi ↦ congrArg (frScalarDet η) (h0 i hi), sum_const, card_range,
      nsmul_eq_mul]
    simp only [frScalarDet]
    norm_num [η]
  have hval1 : (∫ ω, F (β 1 ω) ∂P) - F 0 = 225 / 512 := by
    have hpt : (fun ω ↦ F (β 1 ω)) = fun _ ↦ (225 / 512 : ℝ) := by
      ext ω
      rw [hβ_eq 1 ω, ha1]
      simp only [F, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_β₀, mul_one]
      norm_num
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul, hF0, sub_zero]
  have hprinted :
      (1 - (1 : ℝ) * (1 - γ) / ((2 : ℝ) * 1 * ((2 : ℝ) + ξ))) ^ 1 * (F β₀ - F 0) =
        200 / 512 := by
    rw [hFβ₀, hF0]
    norm_num [ξ, γ]
  refine ⟨hconv, hsmooth, hmin, hG_sm, hG_memLp, hG_mean, hG_var, hZ_meas, hZ_map, hZ_indep,
    hstale, ⟨by norm_num [η], by norm_num [η, ξ]⟩, hval1, hprinted, by linarith, ?_⟩
  intro t
  exact theorem_fr_iIndepFun_c2_general_lr (by omega) one_pos one_pos (le_refl ξ)
    (by norm_num [γ]) (by norm_num [γ]) (by norm_num [η]) (by norm_num [η, ξ])
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale t

/-- **Theorem 2 / Appendix F smaller-`η` counterexample:**
on `EuclideanSpace ℝ (Fin 1)` with `n = 2`, `s = 1`, `c = 2`, `F(β) = (1 / 2) * ‖β‖ ^ 2`
(`lam = L = 1, β^* = 0`), `ξ = 0`, `γ = 1 / 8`, `β₀ = e₀`, and positive learning rate
`η = 1 / 16 < 1 / 4`, all hypotheses of `theorem_cr_real_decoded_c2_general_lr` hold on the
genuine decoded `Measure.infinitePi` trajectory `pgcCrTraj`, yet at `t = 1` the printed
threshold bound `200 / 512` fails strictly (`𝔼[F(β^(1))] - F(β^*) = 225 / 512 > 200 / 512`). -/
theorem theorem_cr_strict_smaller_lr_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let F : E1 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF : E1 → E1 := id
    let β₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let μIdx : (ℕ × ℕ × ℕ) ⊕ ℕ → Measure (ℝ × Finset ℕ) :=
      fun _ ↦ TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure 2 1)
    let Ω := ((ℕ × ℕ × ℕ) ⊕ ℕ) → ℝ × Finset ℕ
    let P : Measure Ω := Measure.infinitePi μIdx
    let G : ℕ → E1 → ℝ → E1 := fun _ y _ ↦ y
    let Z : ℕ → ℕ → ℕ → Ω → ℝ := fun step i r ω ↦ (ω (Sum.inl (step, i, r))).1
    let J : ℕ → Ω → Finset ℕ := fun t ω ↦
      if (ω (Sum.inr t)).2 ∈ (range 2).powersetCard 1 then (ω (Sum.inr t)).2 else range 1
    let η : ℝ := 1 / 16
    let ξ : ℝ := 0
    let γ : ℝ := 1 / 8
    let β := pgcCrTraj 2 1 2 η β₀ G Z J
    StrongConvexOn univ (1 : ℝ) F ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) F gradF ∧
      IsMinOn F univ (0 : E1) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (G i))) ∧
      (∀ i y, MemLp (G i y) 2 TauCeti.Probability.rademacherMeasure) ∧
      (∀ i y, ∫ z, G i y z ∂TauCeti.Probability.rademacherMeasure = gradF y) ∧
      (∀ i y, ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        ξ * ‖gradF y‖ ^ 2) ∧
      (∀ step i r, Measurable (Z step i r)) ∧
      (∀ step i r, P.map (Z step i r) = TauCeti.Probability.rademacherMeasure) ∧
      (∀ t, Measurable (J t)) ∧
      (∀ t, P.map (J t) = uniformPowersetMeasure 2 1) ∧
      iIndepFun (pgcCrJointSource Z J) P ∧
      (∀ t, ∀ k ∈ range (2 * 2),
        ∫ ω, ‖gradF (β t ω) - gradF (β (pgcCrEvalStep 2 t (k / 2) (k % 2)) ω)‖ ^ 2 ∂P ≤
          γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P) ∧
      (0 < η ∧ η < 1 / ((1 : ℝ) * (((2 * 2 : ℕ) : ℝ) + ξ))) ∧
      (∫ ω, F (β 1 ω) ∂P) - F 0 = 225 / 512 ∧
      (1 - (1 : ℝ) * (1 - γ) / ((1 : ℝ) * (((2 * 2 : ℕ) : ℝ) + ξ))) ^ 1 * (F β₀ - F 0) =
        200 / 512 ∧
      (1 - (1 : ℝ) * (1 - γ) / ((1 : ℝ) * (((2 * 2 : ℕ) : ℝ) + ξ))) ^ 1 * (F β₀ - F 0) <
        (∫ ω, F (β 1 ω) ∂P) - F 0 ∧
      ∀ t, (∫ ω, F (β t ω) ∂P) - F 0 ≤ (1 - η * 1 * (1 - γ)) ^ t * (F β₀ - F 0) := by
  intro E1 F gradF β₀ μIdx Ω P G Z J η ξ γ β
  have hμIdx : ∀ idx, IsProbabilityMeasure (μIdx idx) := fun _ ↦
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ TauCeti.Probability.rademacherMeasure
      (uniformPowersetMeasure 2 1) _ (isProbabilityMeasure_uniformPowersetMeasure (by norm_num))
  have : IsProbabilityMeasure P := @isProbabilityMeasure_infinitePi _ _ _ μIdx hμIdx
  have hconv : StrongConvexOn univ (1 : ℝ) F := half_mul_norm_sq_strongConvexOn
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) F gradF :=
    hasLipschitzGrad_half_mul_norm_sq_one
  have hmin : IsMinOn F univ (0 : E1) := half_mul_norm_sq_isMinOn
  have hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)) := fun _ ↦
    continuous_fst.stronglyMeasurable
  have hG_memLp : ∀ i y, MemLp (G i y) 2 TauCeti.Probability.rademacherMeasure := fun _ y ↦
    memLp_const y
  have hG_mean : ∀ i y, ∫ z, G i y z ∂TauCeti.Probability.rademacherMeasure = gradF y := by
    intro _ y
    rw [integral_const, probReal_univ, one_smul]
    rfl
  have hG_var : ∀ i y,
      ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        ξ * ‖gradF y‖ ^ 2 := by
    intro _ y
    simp [G, gradF, ξ]
  have hZ_meas : ∀ step i r, Measurable (Z step i r) := fun _ _ _ ↦
    measurable_fst.comp (measurable_pi_apply _)
  have hZ_map : ∀ step i r, P.map (Z step i r) = TauCeti.Probability.rademacherMeasure := by
    intro step i r
    have hcomp : Z step i r = Prod.fst ∘ (fun ω : Ω ↦ ω (Sum.inl (step, i, r))) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply (Sum.inl (step, i, r))),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inl (step, i, r))]
    exact prod_joint_marginal_fst 2 1 (by norm_num)
  have hJ_meas : ∀ t, Measurable (J t) := fun t ↦ by
    have hcomp : J t = clampSubset 2 1 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp]
    exact (Measurable.of_discrete : Measurable (clampSubset 2 1)).comp
      (measurable_snd.comp (measurable_pi_apply (Sum.inr t)))
  have hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure 2 1 := by
    intro t
    have hcomp : J t = clampSubset 2 1 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete : Measurable (clampSubset 2 1))
        (measurable_snd.comp (measurable_pi_apply (Sum.inr t))),
      ← Measure.map_map measurable_snd (measurable_pi_apply (Sum.inr t)),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inr t), prod_joint_marginal_snd]
    exact map_clampSubset_uniformPowerset 2 1
  have hJoint_indep : iIndepFun (pgcCrJointSource Z J) P := by
    let f : ((ℕ × ℕ × ℕ) ⊕ ℕ) → (ℝ × Finset ℕ) → ℝ ⊕ Finset ℕ
      | Sum.inl _, p => Sum.inl p.1
      | Sum.inr _, p => Sum.inr (clampSubset 2 1 p.2)
    have hf : ∀ idx, Measurable (f idx)
      | Sum.inl _ => measurable_inl.comp measurable_fst
      | Sum.inr _ => measurable_inr.comp
          ((Measurable.of_discrete : Measurable (clampSubset 2 1)).comp measurable_snd)
    have hind := @iIndepFun_infinitePi _ _ _ _ _ μIdx hμIdx _ hf
    have heq : (fun idx (ω : Ω) ↦ f idx (ω idx)) = pgcCrJointSource Z J := by
      ext (⟨step, i, r⟩ | t) ω <;>
        simp [f, pgcCrJointSource_inl, pgcCrJointSource_inr, Z, J, clampSubset]
    rwa [← heq]
  let aFn : ℕ → ℝ := crScalarDet η
  have ha_zero : aFn 0 = 1 := by simp [aFn, crScalarDet]
  have hβ_eq : ∀ t ω, β t ω = aFn t • β₀ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ω
      cases t with
      | zero =>
        dsimp only [β]
        rw [pgcCrTraj_zero, ha_zero, one_smul]
      | succ t =>
        have hih : ∀ m < t + 1, pgcCrTraj 2 1 2 η β₀ G Z J m ω = aFn m • β₀ :=
          fun m hm ↦ ih m hm ω
        dsimp only [β]
        rw [pgcCrTraj_succ, pgcCrDecodedGradByHolder_def, pgcCrMu_def]
        have hcard : (J t ω).card = 1 := by
          change (clampSubset 2 1 (ω (Sum.inr t)).2).card = 1
          exact (mem_powersetCard.1 (clampSubset_mem (by norm_num) (ω (Sum.inr t)).2)).2
        have hcoef :
            (1 : ℝ) /
                (((2 : ℕ) : ℝ) * (((2 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) =
              (2 : ℝ)⁻¹ := by
          norm_num
        have hsum_J :
            ∑ j ∈ J t ω, pgcCrWorkerGradByHolder 2 2 t
                (fun step i r ↦ G i (pgcCrTraj 2 1 2 η β₀ G Z J step ω) (Z step i r ω)) j =
              (aFn t + aFn (t - 1)) • β₀ := by
          have hterm : ∀ j ∈ J t ω,
              pgcCrWorkerGradByHolder 2 2 t
                (fun step i r ↦ G i (pgcCrTraj 2 1 2 η β₀ G Z J step ω) (Z step i r ω)) j =
                (aFn t + aFn (t - 1)) • β₀ := by
            intro j _
            rw [pgcCrWorkerGradByHolder_def, sum_range_succ, sum_range_one]
            dsimp only [G]
            rw [hih (t - 0) (by omega), hih (t - 1) (by omega), Nat.sub_zero, ← add_smul]
          rw [sum_congr rfl hterm, sum_const, hcard, one_smul]
        rw [hcoef, hsum_J, hih t (Nat.lt_succ_self t), smul_smul, smul_smul, ← sub_smul]
        congr 1
        dsimp only [aFn]
        rw [crScalarDet]
        ring
  have ha_step : ∀ t, ∃ n₀ n₁ : ℝ, 0 ≤ n₀ ∧ 0 ≤ n₁ ∧ n₀ + n₁ ≤ 3 / 2 ∧
      aFn (t + 1) = aFn t - η * (n₀ * aFn t + n₁ * aFn (t - 1)) := by
    intro t
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only [aFn]
    rw [crScalarDet]
    ring
  have hstale : ∀ t, ∀ k ∈ range (2 * 2),
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcCrEvalStep 2 t (k / 2) (k % 2)) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P := fun t k _ ↦
    staleness_bound_of_scalar (by norm_num [γ]) (by norm_num [η]) (by norm_num [η])
      (by norm_num [η, γ])
      (fun u ↦ (show β u = fun _ ↦ aFn u • β₀ from funext (hβ_eq u)) ▸ memLp_const _)
      (fun ω ↦ ⟨aFn, fun u ↦ hβ_eq u ω, ha_zero, ha_step⟩)
      (crEvalStep_two_eq t (k / 2) (k % 2))
  have hnorm_β₀ : ‖β₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [β₀]
  have hF0 : F 0 = 0 := by simp [F]
  have hFβ₀ : F β₀ = 1 / 2 := by simp only [F, hnorm_β₀, mul_one]
  have ha1 : aFn 1 = 15 / 16 := by
    dsimp only [aFn]
    rw [crScalarDet]
    simp only [Nat.zero_sub, crScalarDet]
    norm_num [η]
  have hval1 : (∫ ω, F (β 1 ω) ∂P) - F 0 = 225 / 512 := by
    have hpt : (fun ω ↦ F (β 1 ω)) = fun _ ↦ (225 / 512 : ℝ) := by
      ext ω
      rw [hβ_eq 1 ω, ha1]
      simp only [F, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_β₀, mul_one]
      norm_num
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul, hF0, sub_zero]
  have hprinted :
      (1 - (1 : ℝ) * (1 - γ) / ((1 : ℝ) * (((2 * 2 : ℕ) : ℝ) + ξ))) ^ 1 * (F β₀ - F 0) =
        200 / 512 := by
    rw [hFβ₀, hF0]
    norm_num [ξ, γ]
  refine ⟨hconv, hsmooth, hmin, hG_sm, hG_memLp, hG_mean, hG_var, hZ_meas, hZ_map, hJ_meas,
    hJ_map, hJoint_indep, hstale, ⟨by norm_num [η], by norm_num [η, ξ]⟩, hval1, hprinted,
    by linarith, ?_⟩
  intro t
  exact theorem_cr_real_decoded_c2_general_lr (by omega) (by omega) one_pos one_pos (le_refl ξ)
    (by norm_num [ξ]) (by norm_num [γ]) (by norm_num [γ]) (by norm_num [η]) (by norm_num [η, ξ])
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
    hstale t

/-- **Theorem 2 / Appendix F canceling-staleness
counterexample:** on `EuclideanSpace ℝ (Fin 1)` with `n = 2`, `c = 2`, `F(β) = (1 / 2) * ‖β‖ ^ 2`
(`lam = L = 1`), `ξ = 1 / 2`, `γ = 1 / 2`, `η = 1 / (L * (n * c + ξ)) = 2 / 9`, and four
independent symmetric Rademacher-perturbed stale gradients around `(e₀, -e₀, e₀, -e₀)` averaging
to `¯∇^(t) = 0` with `β_t = 0`: this refutes the un-repaired `preprint.tex:255-263, 439-449`
Theorem 2 / Appendix F averaged-staleness inequality (averaged staleness holds with `0 ≤ 0`, the
`preprint.tex:439-442` RHS equals `1 / 648 > 0`, the `preprint.tex:445-446` RHS equals `0`, and
`𝔼[F(β_t - η • gBar)] = 1 / 648 > 0`). Adding an unstated `hbar_lb` lower bound would be false
here (`0 < 1 / 4`), which is why the formalization proves Theorem 2 unconditionally via
per-evaluation staleness (`theorem_cr_of_per_eval_staleness` and `theorem_cr_real_decoded_*`). -/
theorem theorem_cr_canceling_staleness_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let F : E1 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF : E1 → E1 := id
    let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let Ω := Fin 2 × Fin 2 → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)
    let ξ : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let η : ℝ := 1 / (1 * (((2 * 2 : ℕ) : ℝ) + ξ))
    let β_t : Ω → E1 := fun _ ↦ 0
    let β_s : ℕ × ℕ → Ω → E1 := fun p _ ↦ if p.2 = 0 then e₀ else -e₀
    let g : ℕ × ℕ → Ω → E1 := fun p ω ↦
      (1 + (1 / 2 : ℝ) * ω (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)) • gradF (β_s p ω)
    let gBar : Ω → E1 := fun ω ↦
      ((2 * 2 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range 2, ∑ j ∈ range 2, g (i, j) ω
    let gradBar : Ω → E1 := fun ω ↦
      ((2 * 2 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range 2, ∑ j ∈ range 2, gradF (β_s (i, j) ω)
    StrongConvexOn univ (1 : ℝ) F ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) F gradF ∧
      (∫ ω, ⟪gradF (β_t ω) - gradBar ω, gBar ω - gradBar ω⟫ ∂P = 0) ∧
      (∫ ω, ⟪gradBar ω, gBar ω - gradBar ω⟫ ∂P = 0) ∧
      (∀ p ∈ range 2 ×ˢ range 2, ∀ q ∈ (range 2 ×ˢ range 2).erase p,
        ∫ ω, ⟪g p ω - gradF (β_s p ω), g q ω - gradF (β_s q ω)⟫ ∂P = 0) ∧
      (∀ p ∈ range 2 ×ˢ range 2,
        ∫ ω, ⟪∑ r ∈ range 2 ×ˢ range 2, gradF (β_s r ω), g p ω - gradF (β_s p ω)⟫ ∂P = 0) ∧
      (∀ p ∈ range 2 ×ˢ range 2,
        ∫ ω, ‖g p ω - gradF (β_s p ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (β_s p ω)‖ ^ 2 ∂P) ∧
      (∫ ω, ‖gradF (β_t ω) - gradBar ω‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) ∧
      (∫ ω, ‖gradBar ω‖ ^ 2 ∂P = 0 ∧
        (((2 * 2 : ℕ) : ℝ) ^ 2)⁻¹ *
          (∑ i ∈ range 2, ∑ j ∈ range 2, ∫ ω, ‖gradF (β_s (i, j) ω)‖ ^ 2 ∂P) = 1 / 4) ∧
      (∫ ω, F (β_t ω) ∂P) - (η * (1 - γ) / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        (η / 2) * (∫ ω, ‖gradBar ω‖ ^ 2 ∂P) + (1 * η ^ 2 / 2) * (∫ ω, ‖gBar ω‖ ^ 2 ∂P) =
        1 / 648 ∧
      (∫ ω, F (β_t ω) ∂P) - (η * (1 - γ) / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        (η / (2 * ((2 * 2 : ℕ) : ℝ) ^ 2)) * (1 - 1 * η * (((2 * 2 : ℕ) : ℝ) + ξ)) *
          (∑ i ∈ range 2, ∑ j ∈ range 2, ∫ ω, ‖gradF (β_s (i, j) ω)‖ ^ 2 ∂P) = 0 ∧
      ∫ ω, F (β_t ω - η • gBar ω) ∂P = 1 / 648 := by
  intro E1 F gradF e₀ Ω P ξ γ η β_t β_s g gBar gradBar
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e₀]
  have hgradBar_zero : ∀ ω, gradBar ω = 0 := by
    intro ω
    dsimp only [gradBar, gradF, β_s]
    simp [sum_range_succ]
  have hsum_m_zero : ∀ ω, ∑ r ∈ range 2 ×ˢ range 2, gradF (β_s r ω) = 0 := by
    intro ω
    rw [sum_product]
    dsimp only [gradF, β_s]
    simp [sum_range_succ]
  have hcoord_map : ∀ c : Fin 2 × Fin 2,
      P.map (fun ω : Ω ↦ ω c) = TauCeti.Probability.rademacherMeasure := fun c ↦
    Measure.infinitePi_map_eval (fun _ ↦ TauCeti.Probability.rademacherMeasure) c
  have h_indep : iIndepFun (fun c (ω : Ω) ↦ ω c) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  let δ : ℕ × ℕ → Ω → E1 := fun p ω ↦ g p ω - gradF (β_s p ω)
  have hδ_eq : ∀ p ω, δ p ω =
      ((1 / 2 : ℝ) * ω (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)) • gradF (β_s p ω) := by
    intro p ω
    dsimp only [δ, g]
    module
  let fδ : ℕ × ℕ → ℝ → E1 := fun p z ↦ ((1 / 2 : ℝ) * z) • gradF (β_s p (fun _ ↦ 0))
  have hfδ_cont : ∀ p, Continuous (fδ p) := fun _ ↦
    (continuous_const.mul continuous_id).smul continuous_const
  have hδ_comp : ∀ p, δ p = fδ p ∘ (fun ω : Ω ↦ ω (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)) := by
    intro p
    funext ω
    exact hδ_eq p ω
  have hδ_memLp : ∀ p, MemLp (δ p) 2 P := by
    intro p
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)) P
        TauCeti.Probability.rademacherMeasure :=
      ⟨measurable_pi_apply _, hcoord_map _⟩
    have hf_L2 : MemLp (fδ p) 2 TauCeti.Probability.rademacherMeasure :=
      (memLp_two_iff_integrable_sq_norm (hfδ_cont p).aestronglyMeasurable).2
        (TauCeti.Probability.integrable_rademacherMeasure _)
    rw [hδ_comp p]
    exact hf_L2.comp_measurePreserving hmp
  have hδ_mean : ∀ p, ∫ ω, δ p ω ∂P = 0 := by
    intro p
    rw [hδ_comp p]
    change ∫ ω, fδ p (ω (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)) ∂P = 0
    rw [← integral_map (measurable_pi_apply (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)).aemeasurable
      (hfδ_cont p).aestronglyMeasurable, hcoord_map]
    dsimp only [fδ]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    module
  have hδ_sq_int : ∀ p ∈ range 2 ×ˢ range 2, ∫ ω, ‖δ p ω‖ ^ 2 ∂P = 1 / 4 := by
    intro p _
    let c₀ : Fin 2 × Fin 2 := (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)
    have hnorm_βs : ‖gradF (β_s p (fun _ ↦ 0))‖ ^ 2 = 1 := by
      dsimp only [gradF, β_s]
      split_ifs <;> simp [hnorm_e₀]
    let f : ℝ → ℝ := fun z ↦ (1 / 4 : ℝ) * z ^ 2
    have hf_cont : Continuous f := continuous_const.mul (continuous_id.pow 2)
    have hcomp : (fun ω : Ω ↦ ‖δ p ω‖ ^ 2) = fun ω ↦ f (ω c₀) := by
      ext ω
      rw [hδ_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hβ_norm : ‖gradF (β_s p ω)‖ ^ 2 = 1 := hnorm_βs
      rw [hβ_norm, mul_one]
      dsimp only [f]
      ring
    rw [hcomp, ← integral_map (measurable_pi_apply c₀).aemeasurable hf_cont.aestronglyMeasurable,
      hcoord_map]
    dsimp only [f]
    rw [integral_const_mul, TauCeti.Probability.integral_pow_rademacherMeasure]
    norm_num
  have hcross_δ : ∀ p ∈ range 2 ×ˢ range 2, ∀ q ∈ (range 2 ×ˢ range 2).erase p,
      ∫ ω, ⟪δ p ω, δ q ω⟫ ∂P = 0 := by
    intro p hp q hq
    have hpq : p ≠ q := (mem_erase.1 hq).1.symm
    rcases mem_product.1 hp with ⟨hp1, hp2⟩
    rcases mem_product.1 (mem_of_mem_erase hq) with ⟨hq1, hq2⟩
    rw [Finset.mem_range] at hp1 hp2 hq1 hq2
    let cp : Fin 2 × Fin 2 := (Fin.ofNat 2 p.1, Fin.ofNat 2 p.2)
    let cq : Fin 2 × Fin 2 := (Fin.ofNat 2 q.1, Fin.ofNat 2 q.2)
    have hcpq : cp ≠ cq := by
      intro h
      apply hpq
      have h1 : p.1 = q.1 := by
        simpa [cp, cq, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using
          congrArg (fun x : Fin 2 × Fin 2 ↦ x.1.val) h
      have h2 : p.2 = q.2 := by
        simpa [cp, cq, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using
          congrArg (fun x : Fin 2 × Fin 2 ↦ x.2.val) h
      exact Prod.ext h1 h2
    have hind_coord : IndepFun (fun ω : Ω ↦ ω cp) (fun ω : Ω ↦ ω cq) P :=
      h_indep.indepFun hcpq
    have hind_δ : IndepFun (δ p) (δ q) P := by
      rw [hδ_comp p, hδ_comp q]
      exact hind_coord.comp (hfδ_cont p).measurable (hfδ_cont q).measurable
    exact integral_inner_zero_of_indepFun hind_δ (hδ_memLp p) (hδ_memLp q) (hδ_mean q)
  have hgBar_sq_eq : ∫ ω, ‖gBar ω‖ ^ 2 ∂P = 1 / 16 := by
    have hgBar_eq_δ : ∀ ω, gBar ω = ((2 * 2 : ℕ) : ℝ)⁻¹ • ∑ p ∈ range 2 ×ˢ range 2, δ p ω := by
      intro ω
      have hsum_g : ∑ i ∈ range 2, ∑ j ∈ range 2, g (i, j) ω =
          ∑ p ∈ range 2 ×ˢ range 2, (gradF (β_s p ω) + δ p ω) := by
        rw [← sum_product']
        refine sum_congr rfl fun p _ ↦ ?_
        dsimp only [δ]
        abel
      dsimp only [gBar]
      rw [hsum_g, sum_add_distrib, hsum_m_zero ω, zero_add]
    have hnorm_eq : ∀ ω, ‖gBar ω‖ ^ 2 =
        (1 / 16 : ℝ) * ‖∑ p ∈ range 2 ×ˢ range 2, δ p ω‖ ^ 2 := by
      intro ω
      rw [hgBar_eq_δ ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      norm_num
    have hdecomp :
        ∫ ω, ‖∑ p ∈ range 2 ×ˢ range 2, δ p ω‖ ^ 2 ∂P =
          (∑ p ∈ range 2 ×ˢ range 2, ∫ ω, ‖δ p ω‖ ^ 2 ∂P) +
            ∑ p ∈ range 2 ×ˢ range 2, ∑ q ∈ (range 2 ×ˢ range 2).erase p,
              ∫ ω, ⟪δ p ω, δ q ω⟫ ∂P := by
      have hpt : (fun ω ↦ ‖∑ p ∈ range 2 ×ˢ range 2, δ p ω‖ ^ 2) =
          fun ω ↦ (∑ p ∈ range 2 ×ˢ range 2, ‖δ p ω‖ ^ 2) +
            ∑ p ∈ range 2 ×ˢ range 2, ∑ q ∈ (range 2 ×ˢ range 2).erase p, ⟪δ p ω, δ q ω⟫ := by
        ext ω
        exact (norm_sum_sq_add_cross_decomp (range 2 ×ˢ range 2) (δ · ω)
          (fun _ ↦ 0)).trans (by simp)
      have hδ_sq_intble : ∀ p, Integrable (fun ω ↦ ‖δ p ω‖ ^ 2) P := fun p ↦
        (hδ_memLp p).integrable_norm_pow (by norm_num)
      have hδ_inn_intble : ∀ p q, Integrable (fun ω ↦ ⟪δ p ω, δ q ω⟫) P := fun p q ↦
        integrable_inner_of_memLp (hδ_memLp p) (hδ_memLp q)
      have hsum_sq_intble : Integrable (fun ω ↦ ∑ p ∈ range 2 ×ˢ range 2, ‖δ p ω‖ ^ 2) P :=
        integrable_sum_finset _ fun p _ ↦ hδ_sq_intble p
      have hsum_inn_intble :
          Integrable (fun ω ↦ ∑ p ∈ range 2 ×ˢ range 2,
            ∑ q ∈ (range 2 ×ˢ range 2).erase p, ⟪δ p ω, δ q ω⟫) P :=
        integrable_sum_finset _ fun p _ ↦
          integrable_sum_finset _ fun q _ ↦ hδ_inn_intble p q
      rw [hpt, integral_add hsum_sq_intble hsum_inn_intble,
        integral_sum_finset _ fun p _ ↦ hδ_sq_intble p,
        integral_sum_finset _ fun p _ ↦ integrable_sum_finset _ fun q _ ↦ hδ_inn_intble p q]
      congr 1
      refine sum_congr rfl fun p _ ↦ ?_
      exact integral_sum_finset _ fun q _ ↦ hδ_inn_intble p q
    have hcross_sum0 :
        ∑ p ∈ range 2 ×ˢ range 2, ∑ q ∈ (range 2 ×ˢ range 2).erase p,
          ∫ ω, ⟪δ p ω, δ q ω⟫ ∂P = 0 :=
      sum_eq_zero fun p hp ↦ sum_eq_zero fun q hq ↦ hcross_δ p hp q hq
    have hdiag_sum : ∑ p ∈ range 2 ×ˢ range 2, ∫ ω, ‖δ p ω‖ ^ 2 ∂P = 1 := by
      rw [sum_congr rfl hδ_sq_int, sum_const, card_product, card_range, nsmul_eq_mul]
      norm_num
    have hsum_norm : ∫ ω, ‖∑ p ∈ range 2 ×ˢ range 2, δ p ω‖ ^ 2 ∂P = 1 := by
      rw [hdecomp, hcross_sum0, hdiag_sum, add_zero]
    simp_rw [hnorm_eq]
    rw [integral_const_mul, hsum_norm, mul_one]
  have hm_sq : ∀ p, ∫ ω, ‖gradF (β_s p ω)‖ ^ 2 ∂P = 1 := by
    intro p
    have hpt : (fun ω ↦ ‖gradF (β_s p ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      dsimp only [gradF, β_s]
      split_ifs <;> simp [hnorm_e₀]
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hsum_m_sq : ∑ i ∈ range 2, ∑ j ∈ range 2, ∫ ω, ‖gradF (β_s (i, j) ω)‖ ^ 2 ∂P = 4 := by
    simp only [hm_sq, sum_const, card_range, nsmul_eq_mul]
    norm_num
  have hF_t0 : ∫ ω, F (β_t ω) ∂P = 0 := by simp [F, β_t]
  have hgrad_t0 : ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P = 0 := by simp [gradF, β_t]
  have hgradBar_sq : ∫ ω, ‖gradBar ω‖ ^ 2 ∂P = 0 := by simp [hgradBar_zero]
  have hnext : ∫ ω, F (β_t ω - η • gBar ω) ∂P = 1 / 648 := by
    have hpt : (fun ω ↦ F (β_t ω - η • gBar ω)) =
        fun ω ↦ ((1 / 2 : ℝ) * η ^ 2) * ‖gBar ω‖ ^ 2 := by
      ext ω
      dsimp only [F, β_t]
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hpt, integral_const_mul, hgBar_sq_eq]
    norm_num [η, ξ]
  refine ⟨half_mul_norm_sq_strongConvexOn, hasLipschitzGrad_half_mul_norm_sq_one, ?_, ?_,
    hcross_δ, ?_, ?_, ?_, ⟨hgradBar_sq, ?_⟩, ?_, ?_, hnext⟩
  · simp [β_t, gradF, hgradBar_zero]
  · simp [hgradBar_zero]
  · intro p _
    simp [hsum_m_zero]
  · intro p hp
    rw [hδ_sq_int p hp, hm_sq p]
    norm_num [ξ]
  · simp [β_t, gradF, hgradBar_zero]
  · rw [hsum_m_sq]
    norm_num
  · rw [hF_t0, hgrad_t0, hgradBar_sq, hgBar_sq_eq]
    norm_num [η, ξ]
  · rw [hF_t0, hgrad_t0, hsum_m_sq]
    norm_num [η, ξ]

private lemma integral_rademacher_poly3_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 3 → Ω → ℝ} (hX_m : ∀ k, Measurable (X k))
    (hX_map : ∀ k, P.map (X k) = TauCeti.Probability.rademacherMeasure) (hX_ind : iIndepFun X P)
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    ∫ ω, (c₀ + c₁ * X 0 ω + c₂ * X 1 ω + c₃ * X 2 ω + c₄ * (X 0 ω * X 2 ω) +
        c₅ * (X 1 ω * X 2 ω)) ^ 2 ∂P = c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2 + c₅ ^ 2 := by
  have hae : ∀ j, ∀ᵐ ω ∂P, X j ω = 1 ∨ X j ω = -1 := fun j ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hX_map j)
  have hstep : ∀ {S : Set (Fin 3)} {k : Fin 3}, Disjoint S {k} →
      ∀ (A B : Ω → ℝ) (CA CB : ℝ), Measurable[TauCeti.Probability.blockSigma X S] A →
      Measurable[TauCeti.Probability.blockSigma X S] B →
      (∀ᵐ ω ∂P, ‖A ω‖ ≤ CA) → (∀ᵐ ω ∂P, ‖B ω‖ ≤ CB) →
      ∫ ω, (A ω + B ω * X k ω) ^ 2 ∂P = ∫ ω, A ω ^ 2 ∂P + ∫ ω, B ω ^ 2 ∂P := by
    intro S k hSk A B CA CB hAm hBm hAb hBb
    have hS := TauCeti.Probability.blockSigma_le S (fun i _ ↦ hX_m i)
    have hL2 : ∀ (f : Ω → ℝ) (C : ℝ), Measurable[TauCeti.Probability.blockSigma X S] f →
        (∀ᵐ ω ∂P, ‖f ω‖ ≤ C) → MemLp f 2 P := fun f C hm hb ↦
      (memLp_const C).mono' (hm.mono hS le_rfl).aestronglyMeasurable hb
    have hsq (f : Ω → ℝ) (h : MemLp f 2 P) : Integrable (fun ω ↦ f ω ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using h.integrable_norm_pow (by norm_num)
    have hAB := hL2 (fun ω ↦ 2 * (A ω * B ω)) (2 * (CA * CB)) (measurable_const.mul (hAm.mul hBm))
      (by filter_upwards [hAb, hBb] with ω ha hb
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num)]
          nlinarith [norm_nonneg (A ω), norm_nonneg (B ω)])
    have hXk : MemLp (X k) 2 P := (memLp_const 1).mono' (hX_m k).aestronglyMeasurable
      (by filter_upwards [hae k] with ω hω; rcases hω with h | h <;> simp [h])
    have hXk0 : ∫ ω, X k ω ∂P = 0 :=
      (integral_map (hX_m k).aemeasurable (f := id) continuous_id.aestronglyMeasurable).symm.trans
        (by rw [hX_map k]; simp)
    have hcz : ∫ ω, 2 * (A ω * B ω) * X k ω ∂P = 0 := by
      simpa [RCLike.inner_apply, mul_comm] using integral_inner_zero_of_blockSigma hX_ind hX_m hSk
        (measurable_const.mul (hAm.mul hBm)) (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := X) (S := {k}) (i := k) rfl) hAB hXk hXk0
    have hci : Integrable (fun ω ↦ 2 * (A ω * B ω) * X k ω) P := by
      simpa [RCLike.inner_apply, mul_comm] using integrable_inner_of_memLp hAB hXk
    have heq : (fun ω ↦ (A ω + B ω * X k ω) ^ 2) =ᵐ[P]
        fun ω ↦ (A ω ^ 2 + B ω ^ 2) + 2 * (A ω * B ω) * X k ω := by
      filter_upwards [hae k] with ω hω; rcases hω with h | h <;> rw [h] <;> ring
    rw [integral_congr_ae heq, integral_add (show Integrable (fun ω ↦ A ω ^ 2 + B ω ^ 2) P from
        (hsq _ (hL2 A CA hAm hAb)).add (hsq _ (hL2 B CB hBm hBb))) hci,
      integral_add (hsq _ (hL2 A CA hAm hAb)) (hsq _ (hL2 B CB hBm hBb)), hcz, add_zero]
  have hbd : ∀ a b c : ℝ, ∀ᵐ ω ∂P, ‖a + b * X 0 ω + c * X 1 ω‖ ≤ |a| + |b| + |c| := fun a b c ↦ by
    filter_upwards [hae 0, hae 1] with ω h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1, Real.norm_eq_abs] <;>
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans_eq (by simp))
  have h1 : ∀ a b : ℝ, ∫ ω, (a + b * X 0 ω) ^ 2 ∂P = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [hstep (S := ∅) (k := 0) (by simp) (fun _ ↦ a) (fun _ ↦ b) |a| |b| measurable_const
      measurable_const (.of_forall fun _ ↦ by simp) (.of_forall fun _ ↦ by simp),
      integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  have h2 : ∀ d₀ d₁ d₂ : ℝ,
      ∫ ω, (d₀ + d₁ * X 0 ω + d₂ * X 1 ω) ^ 2 ∂P = d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 := fun d₀ d₁ d₂ ↦ by
    rw [hstep (S := {0}) (k := 1) (by simp) (fun ω ↦ d₀ + d₁ * X 0 ω) (fun _ ↦ d₂)
        (|d₀| + |d₁|) |d₂| (measurable_const.add (measurable_const.mul
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := {0}) (i := 0) rfl)))
        measurable_const (by simpa using hbd d₀ d₁ 0) (Filter.Eventually.of_forall fun _ ↦ by simp),
      h1 d₀ d₁, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hm01 : ∀ a b c : ℝ, Measurable[TauCeti.Probability.blockSigma X {0, 1}]
      (fun ω ↦ a + b * X 0 ω + c * X 1 ω) := fun a b c ↦
    (measurable_const.add (measurable_const.mul (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := X) (S := {0, 1}) (i := 0) (by simp)))).add (measurable_const.mul
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := {0, 1}) (i := 1) (by simp)))
  rw [show (fun ω ↦ (c₀ + c₁ * X 0 ω + c₂ * X 1 ω + c₃ * X 2 ω + c₄ * (X 0 ω * X 2 ω) +
        c₅ * (X 1 ω * X 2 ω)) ^ 2) = fun ω ↦ ((c₀ + c₁ * X 0 ω + c₂ * X 1 ω) +
        (c₃ + c₄ * X 0 ω + c₅ * X 1 ω) * X 2 ω) ^ 2 from funext fun _ ↦ by ring,
    hstep (S := {0, 1}) (k := 2) (by simp) _ _ (|c₀| + |c₁| + |c₂|) (|c₃| + |c₄| + |c₅|)
      (hm01 c₀ c₁ c₂) (hm01 c₃ c₄ c₅) (hbd c₀ c₁ c₂) (hbd c₃ c₄ c₅), h2 c₀ c₁ c₂, h2 c₃ c₄ c₅]
  ring

/-- **Lemma 2 / Appendix B counterexamples:**
on `EuclideanSpace ℝ (Fin 1)` over `infinitePi (fun _ ↦ rademacherMeasure)` (`n = c = 2`,
`ξ = 1/4`, `t = 1`), refuting Appendix B on `F₁(β) = ‖β‖^2 / 2` and Lemma 2 on `F₂`. -/
theorem lemma_fr2_app_b_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let P : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let Z : ℕ → ℕ → (ℕ × ℕ → ℝ) → ℝ := fun step i ω ↦ ω (step, i)
    let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let s : ℕ → ℕ := pgcFrEvalStep 2 1
    let F₁ : E1 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF₁ : E1 → E1 := id
    let G₁ : ℕ → E1 → ℝ → E1 := fun _ y z ↦ (1 + (1 / 2 : ℝ) * z) • gradF₁ y
    let β₁ := pgcFrTraj 2 2 (1 / 2 : ℝ) e₀ G₁ Z
    let g₁ : ℕ → (ℕ × ℕ → ℝ) → E1 := fun i ω ↦ G₁ i (β₁ (s i) ω) (Z (s i) i ω)
    let m₁ : ℕ → (ℕ × ℕ → ℝ) → E1 := fun i ω ↦ gradF₁ (β₁ (s i) ω)
    let F₂ : E1 → ℝ := fun β ↦ ⟪e₀, β⟫ - (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF₂ : E1 → E1 := fun β ↦ e₀ - β
    let G₂ : ℕ → E1 → ℝ → E1 := fun _ y z ↦ (1 + (1 / 2 : ℝ) * z) • gradF₂ y
    let β₂ := pgcFrTraj 2 2 (1 / 10 : ℝ) 0 G₂ Z
    StrongConvexOn univ (1 : ℝ) F₁ ∧ TauCeti.HasLipschitzGrad (1 : ℝ) F₁ gradF₁ ∧
      (∀ i y, ∫ z, G₁ i y z ∂TauCeti.Probability.rademacherMeasure = gradF₁ y) ∧
      (∀ i y, ∫ z, ‖G₁ i y z - gradF₁ y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        (1 / 4 : ℝ) * ‖gradF₁ y‖ ^ 2) ∧
      iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P ∧
      ∫ ω, ‖∑ i ∈ range 2, (g₁ i ω - m₁ i ω)‖ ^ 2 ∂P = 41 / 128 ∧
      ∫ ω, ‖∑ i ∈ range 2, g₁ i ω‖ ^ 2 ∂P - ∫ ω, ‖∑ i ∈ range 2, m₁ i ω‖ ^ 2 ∂P = 25 / 128 ∧
      ∫ ω, ‖∑ i ∈ range 2, (g₁ i ω - m₁ i ω)‖ ^ 2 ∂P ≠
        ∫ ω, ‖∑ i ∈ range 2, g₁ i ω‖ ^ 2 ∂P - ∫ ω, ‖∑ i ∈ range 2, m₁ i ω‖ ^ 2 ∂P ∧
      (∀ x y, ‖gradF₂ x - gradF₂ y‖ = ‖x - y‖) ∧ TauCeti.HasLipschitzGrad (1 : ℝ) F₂ gradF₂ ∧
      ¬ ConvexOn ℝ univ F₂ ∧
      (∀ i y, ∫ z, G₂ i y z ∂TauCeti.Probability.rademacherMeasure = gradF₂ y) ∧
      (∀ i y, ∫ z, ‖G₂ i y z - gradF₂ y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        (1 / 4 : ℝ) * ‖gradF₂ y‖ ^ 2) ∧
      ∫ ω, ‖∑ i ∈ range 2, G₂ i (β₂ (s i) ω) (Z (s i) i ω)‖ ^ 2 ∂P = 15965 / 3200 ∧
      ((2 : ℝ) + (1 / 4 : ℝ)) * ∑ i ∈ range 2, ∫ ω, ‖gradF₂ (β₂ (s i) ω)‖ ^ 2 ∂P = 15921 / 3200 ∧
      ((2 : ℝ) + (1 / 4 : ℝ)) * ∑ i ∈ range 2, ∫ ω, ‖gradF₂ (β₂ (s i) ω)‖ ^ 2 ∂P <
        ∫ ω, ‖∑ i ∈ range 2, G₂ i (β₂ (s i) ω) (Z (s i) i ω)‖ ^ 2 ∂P := by
  intro E1 P Z e₀ s F₁ gradF₁ G₁ β₁ g₁ m₁ F₂ gradF₂ G₂ β₂
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e₀]
  have hsmul_sq (r : ℝ) : ‖r • e₀‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_e₀, mul_one]
  have hZ_ind : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  let coord : Fin 3 → ℕ × ℕ := ![(0, 0), (0, 1), (1, 0)]
  have hpoly := integral_rademacher_poly3_sq (P := P) (X := fun k ω ↦ Z (coord k).1 (coord k).2 ω)
    (fun _ ↦ measurable_pi_apply _) (fun k ↦ Measure.infinitePi_map_eval _ (coord k))
    (hZ_ind.precomp fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [coord])
  dsimp only [coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpoly
  have hs01 : s 0 = 1 ∧ s 1 = 0 := by simp [s, pgcFrEvalStep_def, pgcSlot_def]
  have hβ₁_1 (ω) : β₁ 1 ω = (1 / 2 - (1 / 8 : ℝ) * Z 0 0 ω - (1 / 8 : ℝ) * Z 0 1 ω) • e₀ := by
    dsimp only [β₁]; rw [pgcFrTraj_succ, sum_range_succ, sum_range_one]
    simp only [pgcFrEvalStep_zero, pgcFrTraj_zero, G₁, gradF₁, id_eq, Nat.cast_ofNat]
    rw [← add_smul, smul_smul, smul_smul]; nth_rw 1 [← one_smul ℝ e₀]; rw [← sub_smul]
    congr 1; ring
  have hβ₁_0 (ω) : β₁ 0 ω = e₀ := by simp [β₁]
  have hg₁_sum (ω) : (∑ i ∈ range 2, g₁ i ω) = (3 / 2 + (-1 / 8 : ℝ) * Z 0 0 ω +
      (3 / 8 : ℝ) * Z 0 1 ω + (1 / 4 : ℝ) * Z 1 0 ω + (-1 / 16 : ℝ) * (Z 0 0 ω * Z 1 0 ω) +
      (-1 / 16 : ℝ) * (Z 0 1 ω * Z 1 0 ω)) • e₀ := by
    rw [sum_range_succ, sum_range_one]; dsimp only [g₁, G₁, gradF₁, id_eq]
    rw [hs01.1, hs01.2, hβ₁_1, hβ₁_0, smul_smul, ← add_smul]; congr 1; ring
  have hm₁_sum (ω) : (∑ i ∈ range 2, m₁ i ω) =
      (3 / 2 + (-1 / 8 : ℝ) * Z 0 0 ω + (-1 / 8 : ℝ) * Z 0 1 ω) • e₀ := by
    rw [sum_range_succ, sum_range_one]; dsimp only [m₁, gradF₁, id_eq]
    rw [hs01.1, hs01.2, hβ₁_1, hβ₁_0]; nth_rw 2 [← one_smul ℝ e₀]
    rw [← add_smul]; congr 1; ring
  have hδ₁_sq : ∫ ω, ‖∑ i ∈ range 2, (g₁ i ω - m₁ i ω)‖ ^ 2 ∂P = 41 / 128 := by
    have hδ (ω) : ‖∑ i ∈ range 2, (g₁ i ω - m₁ i ω)‖ ^ 2 = ((1 / 2 : ℝ) * Z 0 1 ω +
        (1 / 4 : ℝ) * Z 1 0 ω + (-1 / 16 : ℝ) * (Z 0 0 ω * Z 1 0 ω) +
        (-1 / 16 : ℝ) * (Z 0 1 ω * Z 1 0 ω)) ^ 2 := by
      rw [sum_sub_distrib, hg₁_sum, hm₁_sum, ← sub_smul, hsmul_sq]; ring
    simp_rw [hδ]; simpa using (hpoly 0 0 (1 / 2) (1 / 4) (-1 / 16) (-1 / 16)).trans (by norm_num)
  have hg₁_sq : ∫ ω, ‖∑ i ∈ range 2, g₁ i ω‖ ^ 2 ∂P = 317 / 128 := by
    simp_rw [hg₁_sum, hsmul_sq, hpoly]; norm_num
  have hm₁_sq : ∫ ω, ‖∑ i ∈ range 2, m₁ i ω‖ ^ 2 ∂P = 292 / 128 := by
    simp_rw [hm₁_sum, hsmul_sq]
    simpa using (hpoly (3 / 2) (-1 / 8) (-1 / 8) 0 0 0).trans (by norm_num)
  have hlip₂ : ∀ x y : E1, ‖gradF₂ x - gradF₂ y‖ = ‖x - y‖ := fun x y ↦ by
    dsimp only [gradF₂]; rw [show (e₀ - x) - (e₀ - y) = y - x by abel, norm_sub_rev]
  have hsmooth₂ : TauCeti.HasLipschitzGrad (1 : ℝ) F₂ gradF₂ := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ (hlip₂ x y).le.trans_eq (one_mul _).symm⟩
    have hd : HasFDerivAt F₂ (innerSL ℝ e₀ - innerSL ℝ x) x :=
      (innerSL ℝ e₀).hasFDerivAt.sub (hasLipschitzGrad_half_mul_norm_sq_one.hasFDerivAt x)
    rwa [← map_sub (innerSL ℝ) e₀ x] at hd
  have hnonconv₂ : ¬ ConvexOn ℝ univ F₂ := fun hc ↦ by
    have hle := hc.2 (mem_univ e₀) (mem_univ (-e₀)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 by module] at hle
    simp [F₂, hnorm_e₀] at hle; norm_num at hle
  have hgrad₂_1 (ω) :
      gradF₂ (β₂ 1 ω) = (11 / 10 + (1 / 40 : ℝ) * Z 0 0 ω + (1 / 40 : ℝ) * Z 0 1 ω) • e₀ := by
    dsimp only [gradF₂, β₂]; rw [pgcFrTraj_succ, sum_range_succ, sum_range_one]
    simp only [pgcFrEvalStep_zero, pgcFrTraj_zero, G₂, gradF₂, sub_zero, zero_sub,
      sub_neg_eq_add, Nat.cast_ofNat]
    rw [← add_smul, smul_smul, smul_smul]; nth_rw 1 [← one_smul ℝ e₀]; rw [← add_smul]
    congr 1; ring
  have hg₂_sum (ω) : (∑ i ∈ range 2, G₂ i (β₂ (s i) ω) (Z (s i) i ω)) =
      (21 / 10 + (1 / 40 : ℝ) * Z 0 0 ω + (21 / 40 : ℝ) * Z 0 1 ω + (11 / 20 : ℝ) * Z 1 0 ω +
        (1 / 80 : ℝ) * (Z 0 0 ω * Z 1 0 ω) + (1 / 80 : ℝ) * (Z 0 1 ω * Z 1 0 ω)) • e₀ := by
    rw [sum_range_succ, sum_range_one, hs01.1, hs01.2]; dsimp only [G₂]
    rw [hgrad₂_1, show gradF₂ (β₂ 0 ω) = e₀ by simp [gradF₂, β₂], smul_smul, ← add_smul]
    congr 1; ring
  have hg₂_sq : ∫ ω, ‖∑ i ∈ range 2, G₂ i (β₂ (s i) ω) (Z (s i) i ω)‖ ^ 2 ∂P = 15965 / 3200 := by
    simp_rw [hg₂_sum, hsmul_sq, hpoly]; norm_num
  have hm₂_sum : ((2 : ℝ) + (1 / 4 : ℝ)) *
      ∑ i ∈ range 2, ∫ ω, ‖gradF₂ (β₂ (s i) ω)‖ ^ 2 ∂P = 15921 / 3200 := by
    have hi0 : ∫ ω, ‖gradF₂ (β₂ 1 ω)‖ ^ 2 ∂P = 969 / 800 := by
      simp_rw [hgrad₂_1, hsmul_sq]
      simpa using (hpoly (11 / 10) (1 / 40) (1 / 40) 0 0 0).trans (by norm_num)
    rw [sum_range_succ, sum_range_one, hs01.1, hs01.2, hi0,
      show ∫ ω, ‖gradF₂ (β₂ 0 ω)‖ ^ 2 ∂P = 1 by simp [gradF₂, β₂, hnorm_e₀]]; norm_num
  refine ⟨half_mul_norm_sq_strongConvexOn, hasLipschitzGrad_half_mul_norm_sq_one,
    fun _ y ↦ integral_rademacherOracle_mean (1 / 2 : ℝ) (gradF₁ y),
    fun _ y ↦ by rw [integral_rademacherOracle_var]; norm_num, hZ_ind, hδ₁_sq,
    by rw [hg₁_sq, hm₁_sq]; norm_num, by rw [hδ₁_sq, hg₁_sq, hm₁_sq]; norm_num,
    hlip₂, hsmooth₂, hnonconv₂, fun _ y ↦ integral_rademacherOracle_mean (1 / 2 : ℝ) (gradF₂ y),
    fun _ y ↦ by rw [integral_rademacherOracle_var]; norm_num, hg₂_sq, hm₂_sum,
    by rw [hg₂_sq, hm₂_sum]; norm_num⟩

end Counterexamples

/-! ### Joint 2D Intended-Domain Non-Vacuity (`EuclideanSpace ℝ (Fin 2)`) -/

section NonVacuity

/-- **Joint intended-domain non-vacuity on `EuclideanSpace ℝ (Fin 2)`:** for `n = 4, s = 1, c = 2`,
`F(β) = (1 / 2) * ‖β‖ ^ 2` (`lam = L = 1`), `ξ = 1 / 2`, `γ = 1 / 2`, initial vector
`β₀ = 2 e₀ - e₁` (`F(β₀) - F(0) = 5 / 2`), and non-trivial zero-mean symmetric Rademacher oracle
noise `G _ y z = (1 + (1 / 2) * z) • y` (`Var = (1 / 4) ‖y‖^2 > 0`) on a single joint
`Measure.infinitePi` probability space `Ω`, both `theorem_fr_iIndepFun_c2` (`pgcFrTraj 4 2 (1/18)`)
and `theorem_cr_real_decoded_c2` (`pgcCrTraj 4 1 2 (2/17)`) hold simultaneously for all `t : ℕ`,
with strict contraction improvement `16 / 17 < 35 / 36` (`pgcCr_contraction_lt_pgcFr`). -/
theorem joint_intended_domain_nonvacuity_fin2 :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let F : E2 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF : E2 → E2 := id
    let β₀ : E2 := (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 -
      EuclideanSpace.single (1 : Fin 2) 1
    let μIdx : (ℕ × ℕ × ℕ) ⊕ ℕ → Measure (ℝ × Finset ℕ) :=
      fun _ ↦ TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure 4 3)
    let Ω := ((ℕ × ℕ × ℕ) ⊕ ℕ) → ℝ × Finset ℕ
    let P : Measure Ω := Measure.infinitePi μIdx
    let G : ℕ → E2 → ℝ → E2 := fun _ y z ↦ (1 + (1 / 2 : ℝ) * z) • y
    let Z_cr : ℕ → ℕ → ℕ → Ω → ℝ :=
      fun step i r ω ↦ if (ω (Sum.inl (step, i, r))).1 = -1 then -1 else 1
    let J_cr : ℕ → Ω → Finset ℕ := fun t ω ↦
      if (ω (Sum.inr t)).2 ∈ (range 4).powersetCard 3 then (ω (Sum.inr t)).2 else range 3
    let Z_fr : ℕ → ℕ → Ω → ℝ := fun step i ω ↦ Z_cr step i 0 ω
    let ξ : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let η_fr : ℝ := 1 / ((4 : ℝ) * 1 * ((4 : ℝ) + ξ))
    let η_cr : ℝ := 1 / ((1 : ℝ) * (((4 * 2 : ℕ) : ℝ) + ξ))
    let β_fr := pgcFrTraj 4 2 η_fr β₀ G Z_fr
    let β_cr := pgcCrTraj 4 1 2 η_cr β₀ G Z_cr J_cr
    F β₀ - F 0 = 5 / 2 ∧
      (∀ y : E2, y ≠ 0 →
        0 < ∫ z, ‖G 0 y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure) ∧
      (∀ t, (∫ ω, F (β_fr t ω) ∂P) - F 0 ≤
        (1 - (1 : ℝ) * (1 - γ) / ((4 : ℝ) * 1 * ((4 : ℝ) + ξ))) ^ t * (F β₀ - F 0)) ∧
      (∀ t, (∫ ω, F (β_cr t ω) ∂P) - F 0 ≤
        (1 - (1 : ℝ) * (1 - γ) / ((1 : ℝ) * (((4 * 2 : ℕ) : ℝ) + ξ))) ^ t * (F β₀ - F 0)) ∧
      1 - (1 : ℝ) * (1 - γ) / ((1 : ℝ) * (((4 * 2 : ℕ) : ℝ) + ξ)) <
        1 - (1 : ℝ) * (1 - γ) / ((4 : ℝ) * 1 * ((4 : ℝ) + ξ)) := by
  intro E2 F gradF β₀ μIdx Ω P G Z_cr J_cr Z_fr ξ γ η_fr η_cr β_fr β_cr
  have hμIdx : ∀ idx, IsProbabilityMeasure (μIdx idx) := fun _ ↦
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ TauCeti.Probability.rademacherMeasure
      (uniformPowersetMeasure 4 3) _ (isProbabilityMeasure_uniformPowersetMeasure (by norm_num))
  have : IsProbabilityMeasure P := @isProbabilityMeasure_infinitePi _ _ _ μIdx hμIdx
  have hconv : StrongConvexOn univ (1 : ℝ) F := half_mul_norm_sq_strongConvexOn
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) F gradF :=
    hasLipschitzGrad_half_mul_norm_sq_one
  have hmin : IsMinOn F univ (0 : E2) := half_mul_norm_sq_isMinOn
  have hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)) := fun _ ↦
    stronglyMeasurable_rademacherScaled (1 / 2 : ℝ)
  have hG_memLp : ∀ i y, MemLp (G i y) 2 TauCeti.Probability.rademacherMeasure := fun _ y ↦
    memLp_rademacherOracle (1 / 2 : ℝ) y
  have hG_mean : ∀ i y, ∫ z, G i y z ∂TauCeti.Probability.rademacherMeasure = gradF y :=
    fun _ y ↦ integral_rademacherOracle_mean (1 / 2 : ℝ) y
  have hG_var_eq : ∀ i y,
      ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure =
        (1 / 4 : ℝ) * ‖gradF y‖ ^ 2 := by
    intro _ y
    have h := integral_rademacherOracle_var (E := E2) (1 / 2 : ℝ) y
    norm_num at h
    exact h
  have hG_var : ∀ i y,
      ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        ξ * ‖gradF y‖ ^ 2 := by
    intro i y
    rw [hG_var_eq i y]
    exact mul_le_mul_of_nonneg_right (by norm_num [ξ]) (sq_nonneg _)
  have hZcr_meas : ∀ step i r, Measurable (Z_cr step i r) := fun _ _ _ ↦
    measurable_clampSign.comp (measurable_fst.comp (measurable_pi_apply _))
  have hZcr_map : ∀ step i r,
      P.map (Z_cr step i r) = TauCeti.Probability.rademacherMeasure := by
    intro step i r
    have hcomp : Z_cr step i r =
        clampSign ∘ (Prod.fst ∘ fun ω : Ω ↦ ω (Sum.inl (step, i, r))) := rfl
    rw [hcomp, ← Measure.map_map measurable_clampSign
        (measurable_fst.comp (measurable_pi_apply (Sum.inl (step, i, r)))),
      ← Measure.map_map measurable_fst (measurable_pi_apply (Sum.inl (step, i, r))),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inl (step, i, r)),
      prod_joint_marginal_fst 4 3 (by norm_num)]
    exact map_clampSign_rademacherMeasure
  have hZfr_meas : ∀ step i, Measurable (Z_fr step i) := fun step i ↦ hZcr_meas step i 0
  have hZfr_map : ∀ step i, P.map (Z_fr step i) = TauCeti.Probability.rademacherMeasure :=
    fun step i ↦ hZcr_map step i 0
  have hJ_meas : ∀ t, Measurable (J_cr t) := fun t ↦ by
    have hcomp : J_cr t = clampSubset 4 3 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp]
    exact (Measurable.of_discrete : Measurable (clampSubset 4 3)).comp
      (measurable_snd.comp (measurable_pi_apply (Sum.inr t)))
  have hJ_map : ∀ t, P.map (J_cr t) = uniformPowersetMeasure 4 3 := by
    intro t
    have hcomp : J_cr t = clampSubset 4 3 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete : Measurable (clampSubset 4 3))
        (measurable_snd.comp (measurable_pi_apply (Sum.inr t))),
      ← Measure.map_map measurable_snd (measurable_pi_apply (Sum.inr t)),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inr t), prod_joint_marginal_snd]
    exact map_clampSubset_uniformPowerset 4 3
  have hJoint_indep : iIndepFun (pgcCrJointSource Z_cr J_cr) P := by
    let f : ((ℕ × ℕ × ℕ) ⊕ ℕ) → (ℝ × Finset ℕ) → ℝ ⊕ Finset ℕ
      | Sum.inl _, p => Sum.inl (clampSign p.1)
      | Sum.inr _, p => Sum.inr (clampSubset 4 3 p.2)
    have hf : ∀ idx, Measurable (f idx)
      | Sum.inl _ => measurable_inl.comp (measurable_clampSign.comp measurable_fst)
      | Sum.inr _ => measurable_inr.comp
          ((Measurable.of_discrete : Measurable (clampSubset 4 3)).comp measurable_snd)
    have hind := @iIndepFun_infinitePi _ _ _ _ _ μIdx hμIdx _ hf
    have heq : (fun idx (ω : Ω) ↦ f idx (ω idx)) = pgcCrJointSource Z_cr J_cr := by
      ext (⟨step, i, r⟩ | t) ω <;>
        simp [f, pgcCrJointSource_inl, pgcCrJointSource_inr, Z_cr, J_cr, clampSign, clampSubset]
    rwa [← heq]
  have hZfr_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z_fr p.1 p.2) P := by
    have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (Sum.inl (p.1, p.2, 0) :
        (ℕ × ℕ × ℕ) ⊕ ℕ)) := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      cases h
      rfl
    have hind : iIndepFun (fun idx (ω : Ω) ↦ clampSign (ω idx).1) P :=
      @iIndepFun_infinitePi _ _ _ _ _ μIdx hμIdx _
        (fun _ ↦ measurable_clampSign.comp measurable_fst)
    exact hind.precomp hinj
  have hm_bounds : ∀ x : ℝ, 0 ≤ 1 + (1 / 2 : ℝ) * clampSign x ∧
      1 + (1 / 2 : ℝ) * clampSign x ≤ 3 / 2 := fun x ↦ by
    rcases clampSign_eq_or x with h | h <;> rw [h] <;> norm_num
  have hβ_fr_scalar : ∀ ω, ∃ a : ℕ → ℝ, (∀ u, β_fr u ω = a u • β₀) ∧ a 0 = 1 ∧
      ∀ u, ∃ n₀ n₁ : ℝ, 0 ≤ n₀ ∧ 0 ≤ n₁ ∧ n₀ + n₁ ≤ 3 / 2 ∧
        a (u + 1) = a u - η_fr * (n₀ * a u + n₁ * a (u - 1)) := by
    intro ω
    let aFr : ℕ → ℝ := frScalarStoch η_fr (fun step i ↦ Z_fr step i ω)
    have hβ_a : ∀ u, β_fr u ω = aFr u • β₀ := by
      intro u
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        cases u with
        | zero =>
          dsimp only [β_fr]
          rw [pgcFrTraj_zero]
          simp only [aFr, frScalarStoch, one_smul]
        | succ u =>
          have hih : ∀ m < u + 1, pgcFrTraj 4 2 η_fr β₀ G Z_fr m ω = aFr m • β₀ := ih
          dsimp only [β_fr]
          rw [pgcFrTraj_succ]
          have hsum : ∑ i ∈ range 4,
              G i (pgcFrTraj 4 2 η_fr β₀ G Z_fr (pgcFrEvalStep 2 u i) ω)
                (Z_fr (pgcFrEvalStep 2 u i) i ω) =
              (∑ i ∈ range 4,
                (1 + (1 / 2 : ℝ) * Z_fr (pgcFrEvalStep 2 u i) i ω) *
                  aFr (pgcFrEvalStep 2 u i)) • β₀ := by
            calc ∑ i ∈ range 4,
                  G i (pgcFrTraj 4 2 η_fr β₀ G Z_fr (pgcFrEvalStep 2 u i) ω)
                    (Z_fr (pgcFrEvalStep 2 u i) i ω)
                = ∑ i ∈ range 4,
                    ((1 + (1 / 2 : ℝ) * Z_fr (pgcFrEvalStep 2 u i) i ω) *
                      aFr (pgcFrEvalStep 2 u i)) • β₀ := by
                    refine sum_congr rfl fun i _ ↦ ?_
                    dsimp only [G]
                    have hlt : pgcFrEvalStep 2 u i < u + 1 := by
                      rcases frEvalStep_two_eq u i with h | h <;> omega
                    rw [hih (pgcFrEvalStep 2 u i) hlt, smul_smul]
              _ = _ := sum_smul.symm
          rw [hsum, hih u (Nat.lt_succ_self u), smul_smul, smul_smul, ← sub_smul]
          congr 1
          dsimp only [aFr]
          rw [frScalarStoch]
          push_cast
          ring
    refine ⟨aFr, hβ_a, by simp [aFr, frScalarStoch], fun u ↦ ?_⟩
    let I₀ := (range 4).filter (fun i ↦ pgcFrEvalStep 2 u i = u)
    let I₁ := (range 4).filter (fun i ↦ pgcFrEvalStep 2 u i ≠ u)
    let mFr : ℕ → ℝ := fun i ↦ 1 + (1 / 2 : ℝ) * Z_fr (pgcFrEvalStep 2 u i) i ω
    have hmFr_bd : ∀ i, 0 ≤ mFr i ∧ mFr i ≤ 3 / 2 := fun i ↦
      hm_bounds (ω (Sum.inl (pgcFrEvalStep 2 u i, i, 0))).1
    refine ⟨(4 : ℝ)⁻¹ * ∑ i ∈ I₀, mFr i, (4 : ℝ)⁻¹ * ∑ i ∈ I₁, mFr i, ?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (hmFr_bd i).1)
    · exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (hmFr_bd i).1)
    · have hsum_le : ∑ i ∈ I₀, mFr i + ∑ i ∈ I₁, mFr i ≤ 6 := by
        rw [sum_filter_add_sum_filter_not (range 4) (fun i ↦ pgcFrEvalStep 2 u i = u)]
        calc ∑ i ∈ range 4, mFr i
            ≤ ∑ _i ∈ range 4, (3 / 2 : ℝ) := sum_le_sum fun i _ ↦ (hmFr_bd i).2
          _ = 6 := by simp; norm_num
      linarith
    · have hsplit : ∑ i ∈ range 4, mFr i * aFr (pgcFrEvalStep 2 u i) =
          (∑ i ∈ I₀, mFr i) * aFr u + (∑ i ∈ I₁, mFr i) * aFr (u - 1) := by
        rw [← sum_filter_add_sum_filter_not (range 4) (fun i ↦ pgcFrEvalStep 2 u i = u),
          sum_mul, sum_mul]
        congr 1
        · exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
        · exact sum_congr rfl fun i hi ↦ by
            rcases frEvalStep_two_eq u i with h | h
            · exact absurd h (mem_filter.1 hi).2
            · rw [h]
      dsimp only [aFr]
      rw [frScalarStoch]
      change frScalarStoch η_fr _ u -
          η_fr * ((4 : ℝ)⁻¹ * ∑ i ∈ range 4, mFr i * aFr (pgcFrEvalStep 2 u i)) =
        frScalarStoch η_fr _ u - η_fr * ((4 : ℝ)⁻¹ * (∑ i ∈ I₀, mFr i) * frScalarStoch η_fr _ u +
          (4 : ℝ)⁻¹ * (∑ i ∈ I₁, mFr i) * frScalarStoch η_fr _ (u - 1))
      rw [hsplit]
      dsimp only [aFr]
      ring
  have hβ_cr_scalar : ∀ ω, ∃ a : ℕ → ℝ, (∀ u, β_cr u ω = a u • β₀) ∧ a 0 = 1 ∧
      ∀ u, ∃ n₀ n₁ : ℝ, 0 ≤ n₀ ∧ 0 ≤ n₁ ∧ n₀ + n₁ ≤ 3 / 2 ∧
        a (u + 1) = a u - η_cr * (n₀ * a u + n₁ * a (u - 1)) := by
    intro ω
    let aCr : ℕ → ℝ := crScalarStoch η_cr (fun u ↦ J_cr u ω) (fun step i r ↦ Z_cr step i r ω)
    have hβ_a : ∀ u, β_cr u ω = aCr u • β₀ := by
      intro u
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        cases u with
        | zero =>
          dsimp only [β_cr]
          rw [pgcCrTraj_zero]
          simp only [aCr, crScalarStoch, one_smul]
        | succ u =>
          have hih : ∀ m < u + 1, pgcCrTraj 4 1 2 η_cr β₀ G Z_cr J_cr m ω = aCr m • β₀ := ih
          dsimp only [β_cr]
          rw [pgcCrTraj_succ, pgcCrDecodedGradByHolder_def, pgcCrMu_def]
          have hcoef :
              (1 : ℝ) /
                  (((4 : ℕ) : ℝ) * (((4 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) =
                (6 : ℝ)⁻¹ := by
            norm_num
          have hsum :
              ∑ j ∈ J_cr u ω, pgcCrWorkerGradByHolder 4 2 u
                  (fun step i r ↦
                    G i (pgcCrTraj 4 1 2 η_cr β₀ G Z_cr J_cr step ω) (Z_cr step i r ω)) j =
                (∑ j ∈ J_cr u ω,
                  ((1 + (1 / 2 : ℝ) *
                      Z_cr u ((j + pgcSlot 2 u 0) % 4) (pgcSlot 2 u 0) ω) * aCr u +
                    (1 + (1 / 2 : ℝ) *
                      Z_cr (u - 1) ((j + pgcSlot 2 u 1) % 4) (pgcSlot 2 u 1) ω) *
                      aCr (u - 1))) • β₀ := by
            calc ∑ j ∈ J_cr u ω, pgcCrWorkerGradByHolder 4 2 u
                    (fun step i r ↦
                      G i (pgcCrTraj 4 1 2 η_cr β₀ G Z_cr J_cr step ω) (Z_cr step i r ω)) j
                = ∑ j ∈ J_cr u ω,
                    (((1 + (1 / 2 : ℝ) *
                        Z_cr u ((j + pgcSlot 2 u 0) % 4) (pgcSlot 2 u 0) ω) * aCr u +
                      (1 + (1 / 2 : ℝ) *
                        Z_cr (u - 1) ((j + pgcSlot 2 u 1) % 4) (pgcSlot 2 u 1) ω) *
                        aCr (u - 1)) • β₀) := by
                    refine sum_congr rfl fun j _ ↦ ?_
                    rw [pgcCrWorkerGradByHolder_def, sum_range_succ, sum_range_one, Nat.sub_zero]
                    dsimp only [G]
                    rw [hih u (Nat.lt_succ_self u), hih (u - 1) (by omega), smul_smul, smul_smul,
                      ← add_smul]
              _ = _ := by
                    simp_rw [← sum_smul]
          rw [hcoef, hsum, hih u (Nat.lt_succ_self u), smul_smul, smul_smul, ← sub_smul]
          congr 1
          dsimp only [aCr]
          rw [crScalarStoch]
          ring
    refine ⟨aCr, hβ_a, by simp [aCr, crScalarStoch], fun u ↦ ?_⟩
    let c₀ : ℕ → ℝ := fun j ↦
      1 + (1 / 2 : ℝ) * Z_cr u ((j + pgcSlot 2 u 0) % 4) (pgcSlot 2 u 0) ω
    let c₁ : ℕ → ℝ := fun j ↦
      1 + (1 / 2 : ℝ) * Z_cr (u - 1) ((j + pgcSlot 2 u 1) % 4) (pgcSlot 2 u 1) ω
    have hc₀_bd : ∀ j, 0 ≤ c₀ j ∧ c₀ j ≤ 3 / 2 := fun j ↦
      hm_bounds (ω (Sum.inl (u, (j + pgcSlot 2 u 0) % 4, pgcSlot 2 u 0))).1
    have hc₁_bd : ∀ j, 0 ≤ c₁ j ∧ c₁ j ≤ 3 / 2 := fun j ↦
      hm_bounds (ω (Sum.inl (u - 1, (j + pgcSlot 2 u 1) % 4, pgcSlot 2 u 1))).1
    have hcard : (J_cr u ω).card = 3 := by
      change (clampSubset 4 3 (ω (Sum.inr u)).2).card = 3
      exact (mem_powersetCard.1 (clampSubset_mem (by norm_num) (ω (Sum.inr u)).2)).2
    refine ⟨(6 : ℝ)⁻¹ * ∑ j ∈ J_cr u ω, c₀ j, (6 : ℝ)⁻¹ * ∑ j ∈ J_cr u ω, c₁ j, ?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ (hc₀_bd j).1)
    · exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ (hc₁_bd j).1)
    · have h0 : ∑ j ∈ J_cr u ω, c₀ j ≤ 9 / 2 := by
        calc ∑ j ∈ J_cr u ω, c₀ j
            ≤ ∑ _j ∈ J_cr u ω, (3 / 2 : ℝ) := sum_le_sum fun j _ ↦ (hc₀_bd j).2
          _ = 9 / 2 := by rw [sum_const, hcard, nsmul_eq_mul]; norm_num
      have h1 : ∑ j ∈ J_cr u ω, c₁ j ≤ 9 / 2 := by
        calc ∑ j ∈ J_cr u ω, c₁ j
            ≤ ∑ _j ∈ J_cr u ω, (3 / 2 : ℝ) := sum_le_sum fun j _ ↦ (hc₁_bd j).2
          _ = 9 / 2 := by rw [sum_const, hcard, nsmul_eq_mul]; norm_num
      linarith
    · dsimp only [aCr]
      rw [crScalarStoch]
      have hsplit :
          ∑ j ∈ J_cr u ω, (c₀ j * aCr u + c₁ j * aCr (u - 1)) =
            (∑ j ∈ J_cr u ω, c₀ j) * aCr u + (∑ j ∈ J_cr u ω, c₁ j) * aCr (u - 1) := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      dsimp only [c₀, c₁, aCr] at hsplit ⊢
      rw [hsplit]
      ring
  have hstale_fr : ∀ t, ∀ i ∈ range 4,
      ∫ ω, ‖gradF (β_fr t ω) - gradF (β_fr (pgcFrEvalStep 2 t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β_fr t ω)‖ ^ 2 ∂P := fun t i _ ↦
    staleness_bound_of_scalar (by norm_num [γ]) (by norm_num [η_fr, ξ]) (by norm_num [η_fr, ξ])
      (by norm_num [η_fr, ξ, γ])
      (fun k ↦ pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZfr_meas hZfr_map hZfr_indep
        η_fr β₀ k)
      hβ_fr_scalar (frEvalStep_two_eq t i)
  have hstale_cr : ∀ t, ∀ k ∈ range (4 * 2),
      ∫ ω, ‖gradF (β_cr t ω) - gradF (β_cr (pgcCrEvalStep 2 t (k / 2) (k % 2)) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β_cr t ω)‖ ^ 2 ∂P := fun t k _ ↦
    staleness_bound_of_scalar (by norm_num [γ]) (by norm_num [η_cr, ξ]) (by norm_num [η_cr, ξ])
      (by norm_num [η_cr, ξ, γ])
      (fun m ↦ pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZcr_meas hZcr_map
        hJ_meas hJ_map hJoint_indep η_cr β₀ m)
      hβ_cr_scalar (crEvalStep_two_eq t (k / 2) (k % 2))
  have hnorm_β₀ : ‖β₀‖ ^ 2 = 5 := by
    dsimp only [β₀]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single,
      PiLp.norm_single, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
    norm_num
  have hFgap : F β₀ - F 0 = 5 / 2 := by
    simp only [F, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, hnorm_β₀]
    norm_num
  refine ⟨hFgap, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hG_var_eq 0 y]
    have hy_pos : 0 < ‖gradF y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hy)
    positivity
  · intro t
    exact theorem_fr_iIndepFun_c2 (by norm_num) one_pos one_pos (by norm_num [ξ])
      (by norm_num [γ]) (by norm_num [γ]) rfl hconv hsmooth hmin hG_sm hG_memLp
      hG_mean hG_var hZfr_meas hZfr_map hZfr_indep hstale_fr t
  · intro t
    exact theorem_cr_real_decoded_c2 (by norm_num) (by norm_num) one_pos one_pos (by norm_num [ξ])
      (by norm_num [ξ]) (by norm_num [γ]) (by norm_num [γ]) rfl hconv hsmooth hmin hG_sm hG_memLp
      hG_mean hG_var hZcr_meas hZcr_map hJ_meas hJ_map hJoint_indep hstale_cr t
  · exact pgcCr_contraction_lt_pgcFr (by norm_num) (by norm_num) one_pos one_pos (by norm_num [ξ])
      (by norm_num [γ])

end NonVacuity

end Papers.arxiv_2607_20739
