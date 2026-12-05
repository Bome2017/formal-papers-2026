module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.Defs
public import Papers.arxiv_2610_00902.OptimalStopping
public import Papers.arxiv_2610_00902.ForwardSystem
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Base Model Analytical Results (`arXiv:2610.00902`)

Formalization of the main analytical theorems of the base mean field game model in
`arXiv:2610.00902` (`sec:results`, `sec:numerics`, `sec:limits`, `app:proofs`), verified under
standard Lean axioms:

* Rule-independence (`everAttacksOptimal`, `everAttacksFirstPassage`, `IsEquilibriumOptimal`,
  `IsEquilibriumFirstPassage`, `isEquilibriumOptimal_iff_isEquilibriumFirstPassage_of_noAttack`).
* Gain representation, upper bound, zero-attack/zero-rate identities, local `t ↑ τ` asymptotics,
  and instantaneous worthwhileness (`lem_rep_exact`, `lem_rep_bound`, `lem_rep_zero_att`,
  `lem_rep_asymptotics_isLittleO`, `lem_rep_asymptotics_isBigO`, `bracket_pos_iff_worth`).
* Complete intervention at `π = 0` (`thm_pi`, `thm_pi_unique_eq`, `thm_pi_discounted`).
* Exact collective threshold `π^{**}` (`thm_pistar_guarantee`, `thm_pistar_unique_eq`,
  `thm_pistar_converse`, `thm_pistar_converse_unconditional`, `cor_pistar`).
* Unreachable-record intervention (`cor_tamper`, `cor_tamper_unique_eq`,
  `cor_tamper_sharpness_eta_zero`, `tendsto_piStarStar_one`).
* Regimes (`prop_regimes_regime1`, `prop_regimes_regime2`, `prop_regimes_regime3_witness`,
  `piStar_div_piStarStar`).
* Reversal (`attackGain_const_M_zero_att`, `exists_reversal_witness_zero_att`) and strategic
  substitutes (`hasDerivAt_attackGain_const_att`, `strategic_substitutes_leading_term`,
  `piStarStar_ge_half_piStar_iff`).
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal NNReal intervalIntegral Topology

/-! ### Private Integration and Elementary Exponential Helpers -/

private lemma iiSub' {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable f volume c d := hf.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc hc hd)

private lemma integral_exp_linear' (k c u v : ℝ) :
    ∫ s in u..v, k * Real.exp (-(k * (s - c))) =
      Real.exp (-(k * (u - c))) - Real.exp (-(k * (v - c))) := by
  have hF : ∀ s ∈ uIcc u v, HasDerivAt (fun x ↦ (-1 : ℝ) * Real.exp ((-k) * (x - c)))
      (k * Real.exp (-(k * (s - c)))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x ↦ (-k) * (x - c)) (-k) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const c).const_mul (-k)
    exact ((hlin.exp).const_mul (-1)).congr_deriv (by simp only [neg_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((continuous_const.mul
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_id.sub continuous_const)).neg))).intervalIntegrable u v)]
  simp only [neg_mul]; ring

private lemma integral_exp_linear_div {k : ℝ} (hk : k ≠ 0) (c u v : ℝ) :
    ∫ s in u..v, Real.exp (-(k * (s - c))) =
      (Real.exp (-(k * (u - c))) - Real.exp (-(k * (v - c)))) / k := by
  have h := integral_exp_linear' k c u v
  rw [intervalIntegral.integral_const_mul] at h; exact (eq_div_iff hk).mpr (by linarith)

private lemma integral_total_hazard_mul_exp {Att : ℝ → ℝ} {k a t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) :
    ∫ s in t..τ, (k + a * Att s) * Real.exp (-(k * (s - t) + phiInterval Att a t s)) =
      1 - Real.exp (-(k * (τ - t) + phiInterval Att a t τ)) := by
  have hg_int : IntervalIntegrable (fun u ↦ k + a * Att u) volume t τ :=
    intervalIntegrable_const.add (hAtt.const_mul a)
  have hprim : ∀ r ∈ uIcc t τ,
      (∫ u in t..r, k + a * Att u) = k * (r - t) + phiInterval Att a t r := fun r hr ↦ by
    have hr_sub := hAtt.mono_set (uIcc_subset_uIcc left_mem_uIcc hr)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hr_sub.const_mul a),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm, phiInterval_apply]
  let g : ℝ → ℝ := fun r ↦ -(∫ u in t..r, k + a * Att u)
  have hg_ac : AbsolutelyContinuousOnInterval g t τ :=
    (hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  obtain ⟨C, hC⟩ := hg_ac.exists_bound
  have hexp_lip : LipschitzOnWith ⟨Real.exp C, (Real.exp_pos C).le⟩
      (fun y : ℝ ↦ -Real.exp y) (Icc (-C) C) :=
    (convex_Icc (-C) C).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun y ↦ -Real.exp y)
      (fun y _ ↦ (Real.hasDerivAt_exp y).fun_neg.hasDerivWithinAt) fun y hy ↦ by
        change ‖-Real.exp y‖ ≤ Real.exp C
        rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos y).le]; exact Real.exp_le_exp.mpr hy.2
  have hF_ac : AbsolutelyContinuousOnInterval (fun r ↦ -Real.exp (g r)) t τ :=
    hexp_lip.comp_absolutelyContinuousOnInterval
      (fun r hr ↦ abs_le.mp (by simpa only [Real.norm_eq_abs] using hC r hr)) hg_ac
  have hF_ae : ∀ᵐ r, r ∈ uIoc t τ →
      deriv (fun x ↦ -Real.exp (g x)) r =
        (k + a * Att r) * Real.exp (-(k * (r - t) + phiInterval Att a t r)) := by
    filter_upwards [hg_int.ae_hasDerivAt_integral] with r hr hm
    have hd := hr (uIoc_subset_uIcc hm) t left_mem_uIcc
    have hder : deriv (fun x ↦ -Real.exp (g x)) r = (k + a * Att r) * Real.exp (g r) :=
      ((hd.fun_neg.exp.fun_neg).congr_deriv (by ring)).deriv
    rw [hder]; simp only [g, hprim r (uIoc_subset_uIcc hm)]
  rw [intervalIntegral.integral_congr_ae (hF_ae.mono fun r hr h ↦ (hr h).symm),
    hF_ac.integral_deriv_eq_sub]
  simp only [g, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
    hprim τ right_mem_uIcc]; ring

private lemma continuousOn_exp_neg_totalHazard {Att : ℝ → ℝ} {k a t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) :
    ContinuousOn (fun s ↦ Real.exp (-(k * (s - t) + phiInterval Att a t s))) (uIcc t τ) := by
  have hphi : ContinuousOn (fun s ↦ phiInterval Att a t s) (uIcc t τ) := by
    simpa only [phiInterval_apply] using
      intervalIntegral.continuousOn_primitive_interval' (hAtt.const_mul a) left_mem_uIcc
  exact Real.continuous_exp.comp_continuousOn
    (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add hphi).neg)

private lemma integral_exp_neg_totalHazard_pos {Att : ℝ → ℝ} {k a t τ : ℝ} (htτ : t < τ)
    (hAtt : IntervalIntegrable Att volume t τ) :
    0 < ∫ s in t..τ, Real.exp (-(k * (s - t) + phiInterval Att a t s)) :=
  intervalIntegral.integral_pos htτ (uIcc_of_le htτ.le ▸ continuousOn_exp_neg_totalHazard hAtt)
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨t, left_mem_Icc.mpr htτ.le, Real.exp_pos _⟩

private lemma intervalIntegrable_exp_mul_soc_sub {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    IntervalIntegrable
      (fun s ↦ Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
        (ε * a * socialValue π h M s - η * h)) volume t τ := by
  have hsoc : IntervalIntegrable (fun s ↦ ε * a * socialValue π h M s) volume t τ := by
    simpa only [socialValue_apply, mul_assoc] using hM.const_mul (ε * a * (π * h))
  exact (hsoc.sub intervalIntegrable_const).continuousOn_mul (continuousOn_exp_neg_totalHazard hAtt)

private lemma intervalIntegrable_exp_mul_bracket_total {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    IntervalIntegrable
      (fun s ↦ Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
        bracket π ψ η a ε h M s) volume t τ := by
  have hB : IntervalIntegrable (fun s ↦ bracket π ψ η a ε h M s) volume t τ := by
    rw [show (fun s ↦ bracket π ψ η a ε h M s) =
        fun s ↦ (π * h * ψ - (1 - π) * η * h) + (π * h * (ε * a)) * M s by
      ext s; rw [bracket_apply]; ring]
    exact intervalIntegrable_const.add (hM.const_mul _)
  exact hB.continuousOn_mul (continuousOn_exp_neg_totalHazard hAtt)

private lemma abs_exp_sub_one_le {x B : ℝ} (hx : |x| ≤ B) :
    |Real.exp x - 1| ≤ Real.exp B * |x| := by
  have hlip : LipschitzOnWith ⟨Real.exp B, (Real.exp_pos B).le⟩ Real.exp (Icc (-B) B) :=
    (convex_Icc (-B) B).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := Real.exp) (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) fun y hy ↦ by
        change ‖Real.exp y‖ ≤ Real.exp B
        rw [Real.norm_of_nonneg (Real.exp_pos y).le]; exact Real.exp_le_exp.mpr hy.2
  have hdist : |Real.exp x - Real.exp 0| ≤ Real.exp B * |x - 0| :=
    hlip.dist_le_mul x (abs_le.mp hx) 0 ⟨by linarith [abs_nonneg x], (abs_nonneg x).trans hx⟩
  simpa only [Real.exp_zero, sub_zero] using hdist

private lemma abs_one_sub_exp_neg_sub_le {x B : ℝ} (hx : |x| ≤ B) :
    |(1 - Real.exp (-x)) - x| ≤ Real.exp B * x ^ 2 := by
  have hmvt := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ (1 - Real.exp (-u)) - u) (f' := fun u ↦ Real.exp (-u) - 1) (C := Real.exp B * |x|)
    (fun u _ ↦ (((((hasDerivAt_id u).fun_neg.exp).const_sub 1).sub (hasDerivAt_id u)).congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun u hu ↦ by
      have h1 := abs_exp_sub_one_le (x := -u) (B := B)
        (by rw [abs_neg]; exact (abs_le.mpr hu).trans hx)
      rw [abs_neg] at h1; rw [Real.norm_eq_abs]
      exact h1.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (Real.exp_pos B).le))
    ⟨by linarith [abs_nonneg x], abs_nonneg x⟩ (abs_le.mp le_rfl)
  simp only [neg_zero, Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs] at hmvt
  simpa only [mul_assoc, ← sq, sq_abs] using hmvt

private lemma abs_exp_neg_mul_one_sub_exp_sub_le {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |Real.exp (-y) * (1 - Real.exp (-x)) - x| ≤
      Real.exp B * |y| * (Real.exp B * |x|) + Real.exp B * x ^ 2 := by
  have h1 := abs_exp_sub_one_le (x := -y) (B := B) (by rw [abs_neg]; exact hy)
  have h2 := abs_exp_sub_one_le (x := -x) (B := B) (by rw [abs_neg]; exact hx)
  have h3 := abs_one_sub_exp_neg_sub_le hx
  rw [abs_neg] at h1; rw [abs_neg, abs_sub_comm] at h2
  rw [show Real.exp (-y) * (1 - Real.exp (-x)) - x =
    (Real.exp (-y) - 1) * (1 - Real.exp (-x)) + ((1 - Real.exp (-x)) - x) by ring]
  have htri := abs_add_le ((Real.exp (-y) - 1) * (1 - Real.exp (-x))) ((1 - Real.exp (-x)) - x)
  rw [abs_mul] at htri; linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]

private lemma abs_one_add_mul_exp_neg_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    |(1 + x) * Real.exp (-x) - 1 + x ^ 2 / 2| ≤ Real.exp 1 * |x| ^ 3 := by
  have hmvt := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ (1 + u) * Real.exp (-u) - 1 + u ^ 2 / 2)
    (f' := fun u ↦ u * (1 - Real.exp (-u))) (C := Real.exp 1 * |x| ^ 2)
    (fun u _ ↦ by
      have h1 := ((hasDerivAt_id u).const_add 1).mul ((hasDerivAt_id u).fun_neg.exp)
      have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      exact (((h1.sub_const 1).add h2).congr_deriv (by simp; ring)).hasDerivWithinAt)
    (fun u hu ↦ by
      have hu_abs : |u| ≤ |x| := abs_le.mpr hu
      have h1 := abs_exp_sub_one_le (x := -u) (B := 1) (by rw [abs_neg]; exact hu_abs.trans hx)
      rw [abs_neg] at h1; rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (1 : ℝ)]
      have hm := mul_le_mul hu_abs (h1.trans
        (mul_le_mul_of_nonneg_left hu_abs (Real.exp_pos 1).le)) (abs_nonneg _) (abs_nonneg _)
      linarith [show |x| * (Real.exp 1 * |x|) = Real.exp 1 * |x| ^ 2 by ring])
    ⟨by linarith [abs_nonneg x], abs_nonneg x⟩ (abs_le.mp le_rfl)
  simp only [add_zero, neg_zero, Real.exp_zero, mul_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero, Real.norm_eq_abs] at hmvt
  simpa only [pow_succ, mul_assoc] using hmvt

/-! ### 1. Equilibrium Predicates and Rule Independence -/

section EquilibriumRules

/-- Participation predicate under the optimal stopping rule: `V(t₀, τ) > W_0(t₀, τ)`. -/
def everAttacksOptimal (π ψ η a ε h : ℝ) (Att M : ℝ → ℝ) (t₀ τ : ℝ) : Prop :=
  nonAttackerValue Att π a h t₀ τ < optimalValue Att M π ψ η a ε h t₀ τ
theorem everAttacksOptimal_iff (π ψ η a ε h : ℝ) (Att M : ℝ → ℝ) (t₀ τ : ℝ) :
    everAttacksOptimal π ψ η a ε h Att M t₀ τ ↔
      nonAttackerValue Att π a h t₀ τ < optimalValue Att M π ψ η a ε h t₀ τ := Iff.rfl

/-- Participation predicate under the first-passage rule: `∃ s ∈ [t₀, τ), G(s, τ) > 0`. -/
def everAttacksFirstPassage (π ψ η a ε h : ℝ) (Att M : ℝ → ℝ) (t₀ τ : ℝ) : Prop :=
  ∃ s ∈ Set.Ico t₀ τ, 0 < attackGain Att M π ψ η a ε h s τ
theorem everAttacksFirstPassage_iff (π ψ η a ε h : ℝ) (Att M : ℝ → ℝ) (t₀ τ : ℝ) :
    everAttacksFirstPassage π ψ η a ε h Att M t₀ τ ↔
      ∃ s ∈ Set.Ico t₀ τ, 0 < attackGain Att M π ψ η a ε h s τ := Iff.rfl

/-- Mean field equilibrium under the optimal stopping rule (Eq. (3.7), Eq. (3.8)):
participation consistency (`IsRuleConsistent` with `everAttacksOptimal`) together with a.e.
optimal stopping-time selection (`V(t_0, \tau) = J(t_0, \tau; r)`) and obstacle contact
(`V(r, \tau) = X_0(r, \tau)`) whenever an agent attacks at finite time `r`. -/
def IsEquilibriumOptimal (μ : Measure (ℝ × ℝ)) (π ψ η a ε h ηr : ℝ)
    (σ : ℝ × ℝ → WithTop ℝ) : Prop :=
  let A := attackerStock μ σ ηr; let M := boardMass μ σ ηr
  IsRuleConsistent (everAttacksOptimal π ψ η a ε h) μ ηr σ ∧
    ∀ᵐ p ∂μ, ∀ r : ℝ, σ p = (r : WithTop ℝ) →
      optimalValue A M π ψ η a ε h p.1 p.2 = stoppingPayoff A M π ψ η a ε h p.1 p.2 r ∧
      optimalValue A M π ψ η a ε h r p.2 = attackerValue A M π ψ η a ε h r p.2
theorem isEquilibriumOptimal_iff (μ : Measure (ℝ × ℝ)) (π ψ η a ε h ηr : ℝ)
    (σ : ℝ × ℝ → WithTop ℝ) : IsEquilibriumOptimal μ π ψ η a ε h ηr σ ↔
      let A := attackerStock μ σ ηr; let M := boardMass μ σ ηr
      IsRuleConsistent (everAttacksOptimal π ψ η a ε h) μ ηr σ ∧
        ∀ᵐ p ∂μ, ∀ r : ℝ, σ p = (r : WithTop ℝ) →
          optimalValue A M π ψ η a ε h p.1 p.2 = stoppingPayoff A M π ψ η a ε h p.1 p.2 r ∧
          optimalValue A M π ψ η a ε h r p.2 = attackerValue A M π ψ η a ε h r p.2 := Iff.rfl

/-- Mean field equilibrium under the first-passage rule (Eq. (3.9)): participation
consistency (`IsRuleConsistent` with `everAttacksFirstPassage`) together with a.e. first-passage
timing into `{s \in [t_0, \tau) \mid G(s, \tau) > 0}` whenever an agent attacks at finite `r`. -/
def IsEquilibriumFirstPassage (μ : Measure (ℝ × ℝ)) (π ψ η a ε h ηr : ℝ)
    (σ : ℝ × ℝ → WithTop ℝ) : Prop :=
  let A := attackerStock μ σ ηr; let M := boardMass μ σ ηr
  IsRuleConsistent (everAttacksFirstPassage π ψ η a ε h) μ ηr σ ∧
    ∀ᵐ p ∂μ, ∀ r : ℝ, σ p = (r : WithTop ℝ) →
      (∀ s ∈ Set.Ico p.1 r, attackGain A M π ψ η a ε h s p.2 ≤ 0) ∧
      r = sInf {s ∈ Set.Ico p.1 p.2 | 0 < attackGain A M π ψ η a ε h s p.2}
theorem isEquilibriumFirstPassage_iff (μ : Measure (ℝ × ℝ)) (π ψ η a ε h ηr : ℝ)
    (σ : ℝ × ℝ → WithTop ℝ) : IsEquilibriumFirstPassage μ π ψ η a ε h ηr σ ↔
      let A := attackerStock μ σ ηr; let M := boardMass μ σ ηr
      IsRuleConsistent (everAttacksFirstPassage π ψ η a ε h) μ ηr σ ∧
        ∀ᵐ p ∂μ, ∀ r : ℝ, σ p = (r : WithTop ℝ) →
          (∀ s ∈ Set.Ico p.1 r, attackGain A M π ψ η a ε h s p.2 ≤ 0) ∧
          r = sInf {s ∈ Set.Ico p.1 p.2 | 0 < attackGain A M π ψ η a ε h s p.2} := Iff.rfl

/-- Pointwise equivalence of optimal-stopping and first-passage participation (`lem:ruleinv`). -/
theorem everAttacksOptimal_iff_everAttacksFirstPassage {Att M : ℝ → ℝ}
    {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : IntervalIntegrable Att volume t₀ τ) (hM : IntervalIntegrable M volume t₀ τ) :
    everAttacksOptimal π ψ η a ε h Att M t₀ τ ↔
      everAttacksFirstPassage π ψ η a ε h Att M t₀ τ := lem_ruleinv ht₀τ hAtt hM

/-- Rule-independence of participation consistency (`lem:ruleinv`): against any admissible profile
`σ`, the ever-attacking participation sets under the optimal and first-passage rules coincide. -/
theorem isRuleConsistent_optimal_iff_firstPassage {μ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, p.1 ≤ p.2) {π ψ η a ε h ηr : ℝ} (hηr : 0 ≤ ηr)
    {σ : ℝ × ℝ → WithTop ℝ} :
    IsRuleConsistent (everAttacksOptimal π ψ η a ε h) μ ηr σ ↔
      IsRuleConsistent (everAttacksFirstPassage π ψ η a ε h) μ ηr σ := by
  rw [isRuleConsistent_iff, isRuleConsistent_iff]
  refine and_congr_right fun hadm ↦ ?_
  have hσ := ((isAdmissiblePolicy_iff μ σ).mp hadm).1
  have hiff : ∀ᵐ p ∂μ,
      everAttacksOptimal π ψ η a ε h (attackerStock μ σ ηr) (boardMass μ σ ηr) p.1 p.2 ↔
        everAttacksFirstPassage π ψ η a ε h (attackerStock μ σ ηr) (boardMass μ σ ηr) p.1 p.2 := by
    filter_upwards [hμ] with p hp
    exact everAttacksOptimal_iff_everAttacksFirstPassage hp
      (intervalIntegrable_attackerStock hσ hηr p.1 p.2)
      (intervalIntegrable_boardMass hσ hηr p.1 p.2)
  exact ⟨fun h ↦ by filter_upwards [h, hiff] with p hp hi; exact hp.trans hi,
    fun h ↦ by filter_upwards [h, hiff] with p hp hi; exact hp.trans hi.symm⟩

/-- Rule-independence of the no-attack equilibrium (`lem:ruleinv`): any no-attack profile `σ`
(in particular `σ ≡ ⊤`) is an equilibrium under the optimal rule iff it is under first-passage. -/
theorem isEquilibriumOptimal_iff_isEquilibriumFirstPassage_of_noAttack {μ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, p.1 ≤ p.2) {π ψ η a ε h ηr : ℝ} (hηr : 0 ≤ ηr)
    {σ : ℝ × ℝ → WithTop ℝ} (hno : IsNoAttackProfile μ σ) :
    IsEquilibriumOptimal μ π ψ η a ε h ηr σ ↔
      IsEquilibriumFirstPassage μ π ψ η a ε h ηr σ := by
  have hvac : ∀ {P : ℝ × ℝ → ℝ → Prop}, ∀ᵐ p ∂μ, ∀ r : ℝ, σ p = (r : WithTop ℝ) → P p r :=
    ((isNoAttackProfile_iff μ σ).mp hno).mono fun _ hp _ hr ↦
      absurd (hp.symm.trans hr) WithTop.top_ne_coe
  rw [isEquilibriumOptimal_iff, isEquilibriumFirstPassage_iff]
  exact ⟨fun ⟨hC, _⟩ ↦ ⟨(isRuleConsistent_optimal_iff_firstPassage hμ hηr).mp hC, hvac⟩,
    fun ⟨hC, _⟩ ↦ ⟨(isRuleConsistent_optimal_iff_firstPassage hμ hηr).mpr hC, hvac⟩⟩

private lemma unique_noAttack_eq_of_attackGain_nonpos {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {π ψ η a ε h ηr : ℝ} (hηr : 0 ≤ ηr)
    (hG : ∀ {σ : ℝ × ℝ → WithTop ℝ}, Measurable σ → ∀ s τ, s < τ →
      attackGain (attackerStock μ σ ηr) (boardMass μ σ ηr) π ψ η a ε h s τ ≤ 0) :
    IsEquilibriumOptimal μ π ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      IsEquilibriumFirstPassage μ π ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      ∀ σ, (IsEquilibriumOptimal μ π ψ η a ε h ηr σ ∨
          IsEquilibriumFirstPassage μ π ψ η a ε h ηr σ) →
        IsNoAttackProfile μ σ ∧ attackFraction μ σ = 0 ∧ ∀ t, attackerStock μ σ ηr t = 0 := by
  have hμ_le : ∀ᵐ p ∂μ, p.1 ≤ p.2 := hμ.mono fun _ h ↦ h.le
  have hFP_top : IsEquilibriumFirstPassage μ π ψ η a ε h ηr (fun _ ↦ ⊤) := by
    rw [isEquilibriumFirstPassage_iff, isRuleConsistent_neverAttack_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun _ r hr ↦ absurd hr WithTop.top_ne_coe⟩
    filter_upwards [hμ] with p _; rintro ⟨s, hs, hpos⟩
    have hle := hG (σ := fun _ ↦ ⊤) measurable_const s p.2 hs.2
    rw [(neverAttack_flow μ ηr).2.1, (neverAttack_flow μ ηr).2.2.1] at hle
    exact not_le_of_gt hpos hle
  refine ⟨(isEquilibriumOptimal_iff_isEquilibriumFirstPassage_of_noAttack hμ_le hηr
      (isNoAttackProfile_neverAttack μ)).mpr hFP_top, hFP_top, fun σ hEq ↦ ?_⟩
  have hFP : IsRuleConsistent (everAttacksFirstPassage π ψ η a ε h) μ ηr σ :=
    hEq.elim (fun h ↦ (isRuleConsistent_optimal_iff_firstPassage hμ_le hηr).mp h.1) (fun h ↦ h.1)
  have hσ := ((isAdmissiblePolicy_iff μ σ).mp ((isRuleConsistent_iff _ _ _ _).mp hFP).1).1
  have hno : IsNoAttackProfile μ σ := isNoAttackProfile_of_isRuleConsistent hFP (by
    filter_upwards [hμ] with p _; rintro ⟨s, hs, hpos⟩; exact not_le_of_gt hpos (hG hσ s p.2 hs.2))
  exact ⟨hno, attackFraction_eq_zero_of_ae_never ((isNoAttackProfile_iff μ σ).mp hno) ηr⟩

end EquilibriumRules

/-! ### 2. Representation Lemma `lem:rep` and Local Asymptotics -/

section RepresentationLemma

/-- Exact representation of `attackGain` (`lem:rep`, Eq. (4.2)): for arbitrary
interval-integrable paths `Att` and `M` on `[t, τ]`,
`G(t, τ) = π h exp(-Φ(t, τ)) (1 - exp(-(ψ + η)(τ - t))) +`
`∫ s in t..τ, exp(-((ψ + η)(s - t) + Φ(t, s))) (ε a Π_s - η h)`. -/
theorem lem_rep_exact {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    attackGain Att M π ψ η a ε h t τ =
      π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-((ψ + η) * (τ - t)))) +
        ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
          (ε * a * socialValue π h M s - η * h) := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s))
  have h1_int : IntervalIntegrable (fun s ↦ E s * (((ψ + η) + a * Att s) * h)) volume t τ :=
    ((intervalIntegrable_const.add (hAtt.const_mul a)).mul_const h).continuousOn_mul
      (continuousOn_exp_neg_totalHazard hAtt)
  have hsplit : (∫ s in t..τ, E s * ((ψ + a * Att s) * h + ε * a * socialValue π h M s)) =
      (∫ s in t..τ, E s * (((ψ + η) + a * Att s) * h)) +
      ∫ s in t..τ, E s * (ε * a * socialValue π h M s - η * h) := by
    rw [← intervalIntegral.integral_add h1_int (intervalIntegrable_exp_mul_soc_sub hAtt hM)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h1_val : (∫ s in t..τ, E s * (((ψ + η) + a * Att s) * h)) =
      h * (1 - Real.exp (-((ψ + η) * (τ - t) + phiInterval Att a t τ))) := by
    rw [show (∫ s in t..τ, E s * (((ψ + η) + a * Att s) * h)) =
        ∫ s in t..τ, h * (((ψ + η) + a * Att s) * E s) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_total_hazard_mul_exp hAtt]
  rw [attackGain_apply, attackerValue_apply, nonAttackerValue_apply, hsplit, h1_val,
    show Real.exp (-((ψ + η) * (τ - t) + phiInterval Att a t τ)) =
      Real.exp (-phiInterval Att a t τ) * Real.exp (-((ψ + η) * (τ - t))) by
        rw [← Real.exp_add]; congr 1; ring]; ring

/-- Upper bound for `attackGain` in terms of `bracket` (`lem:rep`, Eq. (4.3)). -/
theorem lem_rep_bound {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hπ : 0 ≤ π) (hh : 0 ≤ h) (hk : 0 ≤ ψ + η) (ha : 0 ≤ a)
    (hAtt_nn : ∀ u ∈ Icc t τ, 0 ≤ Att u)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    attackGain Att M π ψ η a ε h t τ ≤
      ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
        bracket π ψ η a ε h M s := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s))
  let Eτ : ℝ → ℝ := fun s ↦ Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t τ))
  have h1_eq : π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-((ψ + η) * (τ - t)))) =
      ∫ s in t..τ, Eτ s * (π * h * (ψ + η)) := by
    rw [show (∫ s in t..τ, Eτ s * (π * h * (ψ + η))) =
        ∫ s in t..τ, (π * h * Real.exp (-phiInterval Att a t τ)) *
          ((ψ + η) * Real.exp (-((ψ + η) * (s - t)))) from
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [Eτ]
        rw [show -((ψ + η) * (s - t) + phiInterval Att a t τ) =
            -((ψ + η) * (s - t)) + -phiInterval Att a t τ by ring, Real.exp_add]; ring,
      intervalIntegral.integral_const_mul, integral_exp_linear']
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  have h1_int : IntervalIntegrable (fun s ↦ Eτ s * (π * h * (ψ + η))) volume t τ :=
    ((Real.continuous_exp.comp
      (((continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const).neg)).mul
      continuous_const).intervalIntegrable t τ
  have h1'_int : IntervalIntegrable (fun s ↦ E s * (π * h * (ψ + η))) volume t τ :=
    ((continuousOn_exp_neg_totalHazard hAtt).mul continuousOn_const).intervalIntegrable
  have h1_le := intervalIntegral.integral_mono_on htτ h1_int h1'_int fun s hs ↦ by
    have hphi := phiInterval_mono ha (iiSub' htτ hAtt (left_mem_Icc.mpr htτ) hs) hAtt
      (fun u hu ↦ hAtt_nn u ⟨hs.1.trans hu.1, hu.2⟩) hs.2
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  rw [lem_rep_exact hAtt hM, h1_eq,
    show (∫ s in t..τ, E s * bracket π ψ η a ε h M s) =
      (∫ s in t..τ, E s * (π * h * (ψ + η))) +
        ∫ s in t..τ, E s * (ε * a * socialValue π h M s - η * h) from by
      rw [← intervalIntegral.integral_add h1'_int (intervalIntegrable_exp_mul_soc_sub hAtt hM)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [bracket_apply, socialValue_apply]; ring]
  linarith

/-- Exact bracket integral when `Att ≡ 0` on `[t, τ]` (`lem:rep`, Eq. (4.4)). -/
theorem lem_rep_zero_att {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : EqOn Att (fun _ ↦ 0) (Icc t τ)) (hM : IntervalIntegrable M volume t τ) :
    attackGain Att M π ψ η a ε h t τ =
      ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η a ε h M s :=
  attackGain_eq_integral_bracket_of_zero_att htτ hAtt hM

/-- Exact bracket integral when `a = 0`, valid for arbitrary paths `Att` and `M` (`lem:rep`,
Eq. (4.4)). -/
theorem lem_rep_zero_rate (Att M : ℝ → ℝ) (π ψ η ε h t τ : ℝ) :
    attackGain Att M π ψ η 0 ε h t τ =
      ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η 0 ε h M s := by
  have hexp_c : Continuous fun s ↦ Real.exp (-((ψ + η) * (s - t))) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg)
  have hint1 : IntervalIntegrable
      (fun s ↦ -(1 - π) * h * ((ψ + η) * Real.exp (-((ψ + η) * (s - t))))) volume t τ :=
    ((continuous_const.mul hexp_c).const_mul _).intervalIntegrable t τ
  have hint2 : IntervalIntegrable
      (fun s ↦ Real.exp (-((ψ + η) * (s - t))) * (ψ * h)) volume t τ :=
    (hexp_c.mul continuous_const).intervalIntegrable t τ
  have h1 : (1 - π) * h * Real.exp (-((ψ + η) * (τ - t))) - (1 - π) * h =
      ∫ s in t..τ, -(1 - π) * h * ((ψ + η) * Real.exp (-((ψ + η) * (s - t)))) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_linear']
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]; ring
  rw [attackGain_apply, attackerValue_apply, nonAttackerValue_apply]
  simp only [phiInterval_zero_rate, add_zero, neg_zero, Real.exp_zero, mul_one, zero_mul, mul_zero]
  rw [show (1 - π) * h * Real.exp (-((ψ + η) * (τ - t))) +
        (∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * (ψ * h)) - (h - π * h) =
      (∫ s in t..τ, -(1 - π) * h * ((ψ + η) * Real.exp (-((ψ + η) * (s - t))))) +
        ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * (ψ * h) by rw [← h1]; ring,
    ← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [bracket_apply]; ring

/-- Local worthwhileness equivalence (Eq. (4.5)):
`B(s) > 0 ↔ η (1 - π) h < ψ π h + ε a Π_s`. -/
theorem bracket_pos_iff_worth (π ψ η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) :
    0 < bracket π ψ η a ε h M s ↔
      η * (1 - π) * h < ψ * π * h + ε * a * socialValue π h M s := by
  rw [bracket_eq_socialValue, sub_pos]

private lemma attackGain_sub_linear_bound {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ CA CM : ℝ}
    (ht₀τ : t₀ ≤ τ) (hCA : 0 ≤ CA) (hCM : 0 ≤ CM)
    (hAtt_int : IntervalIntegrable Att volume t₀ τ) (hAtt_bd : ∀ s ∈ Icc t₀ τ, |Att s| ≤ CA)
    (hM_int : IntervalIntegrable M volume t₀ τ) (hM_bd : ∀ s ∈ Icc t₀ τ, |M s| ≤ CM) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc t₀ τ,
      |attackGain Att M π ψ η a ε h t τ - bracket π ψ η a ε h M τ * (τ - t)| ≤
        K * (τ - t) ^ 2 + |ε * a * (π * h)| * ∫ s in t..τ, |M s - M τ| := by
  let k : ℝ := ψ + η; let K₁ : ℝ := |k| + |a| * CA; let R : ℝ := K₁ * (τ - t₀)
  let Cg : ℝ := |ε * a * (π * h)| * CM + |η * h|
  let C1 : ℝ := Real.exp R * (|a| * CA) * (Real.exp R * |k|) + Real.exp R * k ^ 2
  let K : ℝ := |π * h| * C1 + Real.exp R * K₁ * Cg
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  have hΔ : 0 ≤ τ - t := sub_nonneg.mpr ht.2
  have hAtt_t := iiSub' ht₀τ hAtt_int ht (right_mem_Icc.mpr ht₀τ)
  have hM_t := iiSub' ht₀τ hM_int ht (right_mem_Icc.mpr ht₀τ)
  let E : ℝ → ℝ := fun s ↦ Real.exp (-(k * (s - t) + phiInterval Att a t s))
  let g : ℝ → ℝ := fun s ↦ ε * a * socialValue π h M s - η * h
  have hphi_bd : ∀ s ∈ Icc t τ, |phiInterval Att a t s| ≤ |a| * CA * (s - t) := fun s hs ↦ by
    rw [phiInterval_apply]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := |a| * CA) fun u hu ↦ by
      rw [uIoc_of_le hs.1] at hu; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hAtt_bd u ⟨ht.1.trans hu.1.le, hu.2.trans hs.2⟩) (abs_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] using hbd
  have harg_bd : ∀ s ∈ Icc t τ, |k * (s - t) + phiInterval Att a t s| ≤ K₁ * (s - t) :=
    fun s hs ↦ (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.1)]; dsimp only [K₁]; linarith [hphi_bd s hs])
  have hR_le : ∀ s ∈ Icc t τ, K₁ * (s - t) ≤ R := fun s hs ↦
    mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.2]) hK₁
  have hT1 : |π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-(k * (τ - t)))) -
      π * h * k * (τ - t)| ≤ |π * h| * C1 * (τ - t) ^ 2 := by
    have hτm : τ ∈ Icc t τ := right_mem_Icc.mpr ht.2
    have hcore := abs_exp_neg_mul_one_sub_exp_sub_le (x := k * (τ - t)) (B := R)
      (by rw [abs_mul, abs_of_nonneg hΔ]
          exact (mul_le_mul_of_nonneg_right
            (show |k| ≤ K₁ by dsimp only [K₁]; linarith [mul_nonneg (abs_nonneg a) hCA])
            hΔ).trans (hR_le τ hτm))
      ((hphi_bd τ hτm).trans ((mul_le_mul_of_nonneg_right
        (show |a| * CA ≤ K₁ by dsimp only [K₁]; linarith [abs_nonneg k]) hΔ).trans (hR_le τ hτm)))
    rw [abs_mul, abs_of_nonneg hΔ] at hcore
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hphi_bd τ hτm) (Real.exp_pos R).le)
      (by positivity : 0 ≤ Real.exp R * (|k| * (τ - t)))
    have hcore' : |Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-(k * (τ - t)))) -
        k * (τ - t)| ≤ C1 * (τ - t) ^ 2 := by
      dsimp only [C1]; linarith [show Real.exp R * (|a| * CA * (τ - t)) *
        (Real.exp R * (|k| * (τ - t))) + Real.exp R * (k * (τ - t)) ^ 2 =
        (Real.exp R * (|a| * CA) * (Real.exp R * |k|) + Real.exp R * k ^ 2) * (τ - t) ^ 2 by ring]
    rw [show π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-(k * (τ - t)))) -
        π * h * k * (τ - t) = (π * h) * (Real.exp (-phiInterval Att a t τ) *
        (1 - Real.exp (-(k * (τ - t)))) - k * (τ - t)) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left hcore' (abs_nonneg _)).trans_eq (by ring)
  have hT2 : |(∫ s in t..τ, E s * g s) - g τ * (τ - t)| ≤
      Real.exp R * K₁ * Cg * (τ - t) ^ 2 + |ε * a * (π * h)| * ∫ s in t..τ, |M s - M τ| := by
    rw [show (∫ s in t..τ, E s * g s) - g τ * (τ - t) = ∫ s in t..τ, (E s * g s - g τ) by
      rw [intervalIntegral.integral_sub (intervalIntegrable_exp_mul_soc_sub hAtt_t hM_t)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    have habs : |∫ s in t..τ, (E s * g s - g τ)| ≤ ∫ s in t..τ, |E s * g s - g τ| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ E s * g s - g τ) ht.2
    have hRHS_int : IntervalIntegrable
        (fun s ↦ Real.exp R * K₁ * Cg * (τ - t) + |ε * a * (π * h)| * |M s - M τ|) volume t τ :=
      intervalIntegrable_const.add (((hM_t.sub intervalIntegrable_const).abs).const_mul _)
    have hint_le := intervalIntegral.integral_mono_on ht.2
      ((intervalIntegrable_exp_mul_soc_sub hAtt_t hM_t).sub intervalIntegrable_const).abs hRHS_int
      fun s hs ↦ by
        have hE : |E s - 1| ≤ Real.exp R * K₁ * (τ - t) := by
          have h1 := abs_exp_sub_one_le (x := -(k * (s - t) + phiInterval Att a t s)) (B := R)
            (by rw [abs_neg]; exact (harg_bd s hs).trans (hR_le s hs))
          rw [abs_neg] at h1
          have := mul_le_mul_of_nonneg_left (harg_bd s hs) (Real.exp_pos R).le
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (show s - t ≤ τ - t by linarith [hs.2]) hK₁)
            (Real.exp_pos R).le
          dsimp only [E]; linarith
        have hg_bd : |g s| ≤ Cg := by
          dsimp only [g, Cg]; rw [socialValue_apply,
            show ε * a * (π * h * M s) = (ε * a * (π * h)) * M s by ring]
          have h1 := abs_sub ((ε * a * (π * h)) * M s) (η * h); rw [abs_mul] at h1
          linarith [mul_le_mul_of_nonneg_left (hM_bd s ⟨ht.1.trans hs.1, hs.2⟩)
            (abs_nonneg (ε * a * (π * h)))]
        have hg_diff : |g s - g τ| = |ε * a * (π * h)| * |M s - M τ| := by
          dsimp only [g]; rw [socialValue_apply, socialValue_apply,
            show ε * a * (π * h * M s) - η * h - (ε * a * (π * h * M τ) - η * h) =
              (ε * a * (π * h)) * (M s - M τ) by ring, abs_mul]
        rw [show E s * g s - g τ = (E s - 1) * g s + (g s - g τ) by ring]
        have htri := abs_add_le ((E s - 1) * g s) (g s - g τ); rw [abs_mul, hg_diff] at htri
        linarith [mul_le_mul hE hg_bd (abs_nonneg _) (by positivity)]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (((hM_t.sub intervalIntegrable_const).abs).const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint_le
    linarith [show (τ - t) * (Real.exp R * K₁ * Cg * (τ - t)) =
      Real.exp R * K₁ * Cg * (τ - t) ^ 2 by ring]
  rw [lem_rep_exact hAtt_t hM_t,
    show bracket π ψ η a ε h M τ = π * h * k + g τ by
      dsimp only [k, g]; rw [bracket_apply, socialValue_apply]; ring,
    show π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-(k * (τ - t)))) +
        (∫ s in t..τ, E s * g s) - (π * h * k + g τ) * (τ - t) =
      (π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-(k * (τ - t)))) -
        π * h * k * (τ - t)) + ((∫ s in t..τ, E s * g s) - g τ * (τ - t)) by ring]
  exact (abs_add_le _ _).trans (by dsimp only [K]; linarith)

/-- Quadratic local expansion as `t ↑ τ` when `M` is left-Lipschitz at `τ` (`lem:rep`). -/
theorem lem_rep_asymptotics_isBigO {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ < τ)
    (hAtt_int : IntervalIntegrable Att volume t₀ τ) (hAtt_bdd : ∃ C, ∀ s ∈ Icc t₀ τ, |Att s| ≤ C)
    (hM_int : IntervalIntegrable M volume t₀ τ)
    (hM_lip : ∃ L, ∀ s ∈ Icc t₀ τ, |M s - M τ| ≤ L * (τ - s)) :
    (fun t ↦ attackGain Att M π ψ η a ε h t τ - bracket π ψ η a ε h M τ * (τ - t))
      =O[𝓝[<] τ] (fun t ↦ (τ - t) ^ 2) := by
  obtain ⟨CA', hCA'⟩ := hAtt_bdd; obtain ⟨L', hL'⟩ := hM_lip
  let L : ℝ := max L' 0; have hL : 0 ≤ L := le_max_right _ _
  have hM_lip' : ∀ s ∈ Icc t₀ τ, |M s - M τ| ≤ L * (τ - s) := fun s hs ↦
    (hL' s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hs.2))
  obtain ⟨K, _, hbd⟩ := attackGain_sub_linear_bound (π := π) (ψ := ψ) (η := η) (a := a)
    (ε := ε) (h := h) ht₀τ.le (le_max_right CA' 0)
    (add_nonneg (abs_nonneg (M τ)) (mul_nonneg hL (sub_nonneg.mpr ht₀τ.le))) hAtt_int
    (fun s hs ↦ (hCA' s hs).trans (le_max_left _ _)) hM_int fun s hs ↦ by
      linarith [hM_lip' s hs, abs_sub_abs_le_abs_sub (M s) (M τ),
        mul_le_mul_of_nonneg_left (show τ - s ≤ τ - t₀ by linarith [hs.1]) hL]
  rw [Asymptotics.isBigO_iff]; refine ⟨K + |ε * a * (π * h)| * L, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht₀τ] with t ht
  have ht_Icc : t ∈ Icc t₀ τ := ⟨ht.1.le, ht.2.le⟩
  have hM_t := iiSub' ht₀τ.le hM_int ht_Icc (right_mem_Icc.mpr ht₀τ.le)
  have hint_lip : (∫ s in t..τ, |M s - M τ|) ≤ L * (τ - t) ^ 2 := by
    have hle := intervalIntegral.integral_mono_on ht.2.le (hM_t.sub intervalIntegrable_const).abs
      (intervalIntegrable_const (c := L * (τ - t))) fun s hs ↦
        (hM_lip' s ⟨ht.1.le.trans hs.1, hs.2⟩).trans
          (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hL)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith [show (τ - t) * (L * (τ - t)) = L * (τ - t) ^ 2 by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (τ - t))]
  linarith [hbd t ht_Icc, mul_le_mul_of_nonneg_left hint_lip (abs_nonneg (ε * a * (π * h)))]

private lemma eventually_attackGain_sub_linear_le {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ}
    (ht₀τ : t₀ < τ) (hAtt_int : IntervalIntegrable Att volume t₀ τ)
    (hAtt_bdd : ∃ C, ∀ s ∈ Icc t₀ τ, |Att s| ≤ C) (hM_int : IntervalIntegrable M volume t₀ τ)
    (hM_cont : ContinuousWithinAt M (Iic τ) τ) :
    ∀ c > 0, ∀ᶠ t in 𝓝[Iic τ] τ,
      |attackGain Att M π ψ η a ε h t τ - bracket π ψ η a ε h M τ * (τ - t)| ≤ c * (τ - t) := by
  obtain ⟨CA', hCA'⟩ := hAtt_bdd
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hM_cont 1 zero_lt_one
  let t₁ : ℝ := max t₀ (τ - δ₁ / 2)
  have ht₀t₁ : t₀ ≤ t₁ := le_max_left _ _; have ht₁τ : t₁ < τ := max_lt ht₀τ (by linarith)
  obtain ⟨K, hK, hbd⟩ := attackGain_sub_linear_bound (π := π) (ψ := ψ) (η := η) (a := a)
    (ε := ε) (h := h) ht₁τ.le (le_max_right CA' 0) (by positivity : 0 ≤ |M τ| + 1)
    (iiSub' ht₀τ.le hAtt_int ⟨ht₀t₁, ht₁τ.le⟩ (right_mem_Icc.mpr ht₀τ.le))
    (fun s hs ↦ (hCA' s ⟨ht₀t₁.trans hs.1, hs.2⟩).trans (le_max_left _ _))
    (iiSub' ht₀τ.le hM_int ⟨ht₀t₁, ht₁τ.le⟩ (right_mem_Icc.mpr ht₀τ.le)) fun s hs ↦ by
      have h1 := hδ₁ hs.2 (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1, le_max_right t₀ (τ - δ₁ / 2)])
      rw [Real.dist_eq] at h1; linarith [abs_sub_abs_le_abs_sub (M s) (M τ)]
  intro c hc
  let α : ℝ := |ε * a * (π * h)| + 1; have hα : 0 < α := by positivity
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp hM_cont (c / (2 * α)) (by positivity)
  let δ : ℝ := min (min (τ - t₁) (δ₂ / 2)) (c / (2 * (K + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr ht₁τ) (by linarith)) (by positivity)
  have hδ1 : δ ≤ τ - t₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [Icc_mem_nhdsLE (show τ - δ < τ by linarith)] with t ht
  have ht_Icc : t ∈ Icc t₁ τ := ⟨by linarith [ht.1], ht.2⟩
  have hΔ : 0 ≤ τ - t := sub_nonneg.mpr ht.2
  have hM_t := iiSub' ht₀τ.le hM_int ⟨ht₀t₁.trans ht_Icc.1, ht.2⟩ (right_mem_Icc.mpr ht₀τ.le)
  have hint_le : (∫ s in t..τ, |M s - M τ|) ≤ (c / (2 * α)) * (τ - t) := by
    have hle := intervalIntegral.integral_mono_on ht.2 (hM_t.sub intervalIntegrable_const).abs
      (intervalIntegrable_const (c := c / (2 * α))) fun s hs ↦
        (Real.dist_eq _ _ ▸ hδ₂ hs.2 (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hs.1, ht.1])).le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle; exact hle
  have hK_le : K * (τ - t) ≤ c / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      ((show τ - t ≤ δ by linarith [ht.1]).trans (min_le_right _ _)) (by positivity : 0 ≤ K + 1)
    rw [show (K + 1) * (c / (2 * (K + 1))) = c / 2 by field_simp] at h1; nlinarith
  have hM_le : |ε * a * (π * h)| * (c / (2 * α)) ≤ c / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (show |ε * a * (π * h)| ≤ α by dsimp only [α]; linarith)
      (by positivity : 0 ≤ c / (2 * α))
    rw [show α * (c / (2 * α)) = c / 2 by field_simp] at h1; exact h1
  have hK_term : K * (τ - t) ^ 2 ≤ (c / 2) * (τ - t) := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hK_le hΔ
  have := mul_le_mul_of_nonneg_left hint_le (abs_nonneg (ε * a * (π * h)))
  have := mul_le_mul_of_nonneg_right hM_le hΔ; linarith [hbd t ht_Icc]

/-- First-order local asymptotics as `t ↑ τ` (`lem:rep`): `G(t, τ) - B(τ) (τ - t) = o(τ - t)`. -/
theorem lem_rep_asymptotics_isLittleO {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ < τ)
    (hAtt_int : IntervalIntegrable Att volume t₀ τ) (hAtt_bdd : ∃ C, ∀ s ∈ Icc t₀ τ, |Att s| ≤ C)
    (hM_int : IntervalIntegrable M volume t₀ τ) (hM_cont : ContinuousWithinAt M (Iic τ) τ) :
    (fun t ↦ attackGain Att M π ψ η a ε h t τ - bracket π ψ η a ε h M τ * (τ - t))
      =o[𝓝[<] τ] (fun t ↦ τ - t) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [(eventually_attackGain_sub_linear_le (π := π) (ψ := ψ) (η := η) (a := a)
      (ε := ε) (h := h) ht₀τ hAtt_int hAtt_bdd hM_int hM_cont c hc).filter_mono
      (nhdsWithin_mono τ Iio_subset_Iic_self), self_mem_nhdsWithin] with t ht hlt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlt.le)]; exact ht

/-- Left derivative of `t ↦ G(t, τ)` at `t = τ` equals `-B(τ)` (`lem:rep`, Eq. (4.5)). -/
theorem hasDerivWithinAt_attackGain_right {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ < τ)
    (hAtt_int : IntervalIntegrable Att volume t₀ τ) (hAtt_bdd : ∃ C, ∀ s ∈ Icc t₀ τ, |Att s| ≤ C)
    (hM_int : IntervalIntegrable M volume t₀ τ) (hM_cont : ContinuousWithinAt M (Iic τ) τ) :
    HasDerivWithinAt (fun t ↦ attackGain Att M π ψ η a ε h t τ)
      (-bracket π ψ η a ε h M τ) (Iic τ) τ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [eventually_attackGain_sub_linear_le (π := π) (ψ := ψ) (η := η) (a := a)
      (ε := ε) (h := h) ht₀τ hAtt_int hAtt_bdd hM_int hM_cont c hc,
    self_mem_nhdsWithin] with t ht hle
  rw [attackGain_self, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sub_comm t τ, abs_of_nonneg (sub_nonneg.mpr hle)]
  simpa only [show attackGain Att M π ψ η a ε h t τ - (t - τ) * -bracket π ψ η a ε h M τ =
    attackGain Att M π ψ η a ε h t τ - bracket π ψ η a ε h M τ * (τ - t) by ring] using ht

end RepresentationLemma

/-! ### 3. Complete Intervention at `π = 0` (`thm:pi`) and Discounted Extension -/

section TheoremPi

@[simp, grind =] theorem socialValue_zero_pi (h : ℝ) (M : ℝ → ℝ) (t : ℝ) :
    socialValue 0 h M t = 0 := by rw [socialValue_apply]; ring

@[simp, grind =] theorem nonAttackerValue_zero_pi (Att : ℝ → ℝ) (a h t τ : ℝ) :
    nonAttackerValue Att 0 a h t τ = h := by rw [nonAttackerValue_apply]; ring

/-- Exact attack-gain formula at `π = 0` for any interval-integrable attacking path `Att`. -/
theorem attackGain_zero_pi {Att M : ℝ → ℝ} {ψ η a ε h t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) :
    attackGain Att M 0 ψ η a ε h t τ =
      -(η * h) * ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) := by
  have heq : attackGain Att M 0 ψ η a ε h t τ = attackGain Att (fun _ ↦ 0) 0 ψ η a ε h t τ := by
    simp only [attackGain_apply, attackerValue_apply, socialValue_zero_pi]
  rw [heq, lem_rep_exact hAtt intervalIntegrable_const]
  simp only [zero_mul, zero_add, socialValue_zero_pi, mul_zero, zero_sub]
  rw [intervalIntegral.integral_mul_const]; ring

/-- **Theorem `thm:pi`**: when `π = 0`, `η ≥ 0`, `h > 0`, and `t < τ`, for any `ψ, a, ε, M` and
interval-integrable `Att`: `W_0 = h`, `X_0 ≤ W_0` (`G ≤ 0`), strictly when `η > 0`, and `X_0 = h`
when `η = 0`. -/
theorem thm_pi {Att M : ℝ → ℝ} {ψ η a ε h t τ : ℝ} (hη : 0 ≤ η) (hh : 0 < h) (htτ : t < τ)
    (hAtt : IntervalIntegrable Att volume t τ) :
    nonAttackerValue Att 0 a h t τ = h ∧
      (attackerValue Att M 0 ψ η a ε h t τ ≤ nonAttackerValue Att 0 a h t τ ∧
        attackGain Att M 0 ψ η a ε h t τ ≤ 0) ∧
      (0 < η → attackerValue Att M 0 ψ η a ε h t τ < nonAttackerValue Att 0 a h t τ ∧
        attackGain Att M 0 ψ η a ε h t τ < 0) ∧
      (η = 0 → attackerValue Att M 0 ψ 0 a ε h t τ = h) := by
  have hint_pos := integral_exp_neg_totalHazard_pos (k := ψ + η) (a := a) htτ hAtt
  have hG := attackGain_zero_pi (M := M) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h) hAtt
  have hG_le : attackGain Att M 0 ψ η a ε h t τ ≤ 0 := by
    rw [hG]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hη hh.le)) hint_pos.le
  refine ⟨nonAttackerValue_zero_pi Att a h t τ,
    ⟨by rw [attackGain_apply] at hG_le; linarith, hG_le⟩, fun hη_pos ↦ ?_, fun hη0 ↦ ?_⟩
  · have hG_lt : attackGain Att M 0 ψ η a ε h t τ < 0 := by
      rw [hG]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hη_pos hh)) hint_pos
    exact ⟨by rw [attackGain_apply] at hG_lt; linarith, hG_lt⟩
  · subst hη0; have hG0 : attackGain Att M 0 ψ 0 a ε h t τ = 0 := by rw [hG]; ring
    rw [attackGain_apply, nonAttackerValue_zero_pi] at hG0; linarith

/-- Population consequence of `thm:pi`: at `π = 0`, `σ ≡ ⊤` is the unique equilibrium under either
rule (`IsNoAttackProfile μ σ` and `attackFraction μ σ = 0`). -/
theorem thm_pi_unique_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {ψ η a ε h ηr : ℝ} (hη : 0 ≤ η) (hh : 0 < h) (hηr : 0 ≤ ηr) :
    IsEquilibriumOptimal μ 0 ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      IsEquilibriumFirstPassage μ 0 ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      ∀ σ, (IsEquilibriumOptimal μ 0 ψ η a ε h ηr σ ∨
          IsEquilibriumFirstPassage μ 0 ψ η a ε h ηr σ) →
        IsNoAttackProfile μ σ ∧ attackFraction μ σ = 0 ∧ ∀ t, attackerStock μ σ ηr t = 0 :=
  unique_noAttack_eq_of_attackGain_nonpos hμ hηr fun hσ s τ hsτ ↦
    (thm_pi hη hh hsτ (intervalIntegrable_attackerStock hσ hηr s τ)).2.1.2

/-- Discounted non-attacker value with terminal payout at `τ` (`sec:limits`). -/
noncomputable def discountedNonAttackerValue (ρ : ℝ) (Att : ℝ → ℝ) (π a h t τ : ℝ) : ℝ :=
  Real.exp (-ρ * (τ - t)) * nonAttackerValue Att π a h t τ
theorem discountedNonAttackerValue_def (ρ : ℝ) (Att : ℝ → ℝ) (π a h : ℝ) :
    discountedNonAttackerValue ρ Att π a h =
      fun t τ ↦ Real.exp (-ρ * (τ - t)) * nonAttackerValue Att π a h t τ := by rfl
theorem discountedNonAttackerValue_apply (ρ : ℝ) (Att : ℝ → ℝ) (π a h t τ : ℝ) :
    discountedNonAttackerValue ρ Att π a h t τ =
      Real.exp (-ρ * (τ - t)) * nonAttackerValue Att π a h t τ := by rfl
@[simp, grind =] theorem discountedNonAttackerValue_self (ρ : ℝ) (Att : ℝ → ℝ) (π a h τ : ℝ) :
    discountedNonAttackerValue ρ Att π a h τ τ = (1 - π) * h := by
  simp [discountedNonAttackerValue_apply]
@[simp, grind =] theorem discountedNonAttackerValue_zero_rate (Att : ℝ → ℝ) (π a h t τ : ℝ) :
    discountedNonAttackerValue 0 Att π a h t τ = nonAttackerValue Att π a h t τ := by
  simp [discountedNonAttackerValue_apply]

/-- Discounted attacker value with terminal payout at `τ` (`sec:limits`). -/
noncomputable def discountedAttackerValue (ρ : ℝ) (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) : ℝ :=
  Real.exp (-ρ * (τ - t)) * attackerValue Att M π ψ η a ε h t τ
theorem discountedAttackerValue_def (ρ : ℝ) (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    discountedAttackerValue ρ Att M π ψ η a ε h =
      fun t τ ↦ Real.exp (-ρ * (τ - t)) * attackerValue Att M π ψ η a ε h t τ := by rfl
theorem discountedAttackerValue_apply (ρ : ℝ) (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) :
    discountedAttackerValue ρ Att M π ψ η a ε h t τ =
      Real.exp (-ρ * (τ - t)) * attackerValue Att M π ψ η a ε h t τ := by rfl
@[simp, grind =] theorem discountedAttackerValue_self (ρ : ℝ) (Att M : ℝ → ℝ)
    (π ψ η a ε h τ : ℝ) : discountedAttackerValue ρ Att M π ψ η a ε h τ τ = (1 - π) * h := by
  simp [discountedAttackerValue_apply]
@[simp, grind =] theorem discountedAttackerValue_zero_rate (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) :
    discountedAttackerValue 0 Att M π ψ η a ε h t τ = attackerValue Att M π ψ η a ε h t τ := by
  simp [discountedAttackerValue_apply]

/-- Discounted terminal-payoff extension of `thm:pi` (`sec:limits`): for any discount rate `ρ` and
`π = 0`, `discountedAttackerValue ≤ discountedNonAttackerValue` (strictly when `η > 0`). -/
theorem thm_pi_discounted {Att M : ℝ → ℝ} {ρ ψ η a ε h t τ : ℝ} (hη : 0 ≤ η) (hh : 0 < h)
    (htτ : t < τ) (hAtt : IntervalIntegrable Att volume t τ) :
    discountedAttackerValue ρ Att M 0 ψ η a ε h t τ ≤
        discountedNonAttackerValue ρ Att 0 a h t τ ∧
      (0 < η → discountedAttackerValue ρ Att M 0 ψ η a ε h t τ <
        discountedNonAttackerValue ρ Att 0 a h t τ) := by
  have hpi := thm_pi (M := M) (ψ := ψ) (a := a) (ε := ε) hη hh htτ hAtt
  have hexp : 0 < Real.exp (-ρ * (τ - t)) := Real.exp_pos _
  rw [discountedAttackerValue_apply, discountedNonAttackerValue_apply]
  exact ⟨mul_le_mul_of_nonneg_left hpi.2.1.1 hexp.le,
    fun hη_pos ↦ mul_lt_mul_of_pos_left (hpi.2.2.1 hη_pos).1 hexp⟩

end TheoremPi

/-! ### 4. Collective Threshold Theorem `thm:pistar` and Corollary `cor:pistar` -/

section TheoremPiStar

/-- Forward direction of `thm:pistar`: whenever `M ≤ Mbar` on `[t, τ]` and `π ≤ π^{**}`,
`G(t, τ) ≤ 0` against any nonnegative attacking path (strictly when `π < π^{**}`). -/
theorem thm_pistar_guarantee {Att M : ℝ → ℝ} {π ψ η a ε h Mbar t τ : ℝ}
    (hM_le : ∀ s ∈ Icc t τ, M s ≤ Mbar) (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hh : 0 < h) (hπ0 : 0 ≤ π) (hden : 0 < ψ + η + ε * a * Mbar) (htτ : t < τ)
    (hAtt_nn : ∀ u ∈ Icc t τ, 0 ≤ Att u)
    (hAtt_int : IntervalIntegrable Att volume t τ)
    (hM_int : IntervalIntegrable M volume t τ) :
    (π ≤ piStarStar ψ η a ε Mbar → attackGain Att M π ψ η a ε h t τ ≤ 0) ∧
      (π < piStarStar ψ η a ε Mbar → attackGain Att M π ψ η a ε h t τ < 0) := by
  have hB_le : ∀ s ∈ Icc t τ,
      bracket π ψ η a ε h M s ≤ h * (π * (ψ + η + ε * a * Mbar) - η) := fun s hs ↦ by
    rw [bracket_eq_factor]
    have := mul_le_mul_of_nonneg_left (hM_le s hs) (mul_nonneg hε ha)
    exact mul_le_mul_of_nonneg_left (by nlinarith) hh.le
  have hB_int := intervalIntegrable_exp_mul_bracket_total (π := π) (ψ := ψ) (η := η) (a := a)
    (ε := ε) (h := h) hAtt_int hM_int
  have hrep := lem_rep_bound (ε := ε) htτ.le hπ0 hh.le (add_nonneg hψ hη) ha hAtt_nn hAtt_int hM_int
  refine ⟨fun hπ ↦ ?_, fun hπ ↦ ?_⟩
  · rw [piStarStar_apply, le_div_iff₀ hden] at hπ
    exact hrep.trans ((intervalIntegral.integral_mono_on htτ.le hB_int intervalIntegrable_const
      fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        ((hB_le s hs).trans (by nlinarith))).trans_eq intervalIntegral.integral_zero)
  · rw [piStarStar_apply, lt_div_iff₀ hden] at hπ
    let c : ℝ := h * (η - π * (ψ + η + ε * a * Mbar))
    have hc : 0 < c := by dsimp only [c]; nlinarith
    have hlt_int : (∫ s in t..τ, Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
        bracket π ψ η a ε h M s) ≤
        (-c) * ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on htτ.le hB_int
        ((continuousOn_const.mul (continuousOn_exp_neg_totalHazard hAtt_int)).intervalIntegrable)
        fun s hs ↦ ?_
      have : bracket π ψ η a ε h M s ≤ -c := by dsimp only [c]; linarith [hB_le s hs]
      nlinarith [Real.exp_pos (-((ψ + η) * (s - t) + phiInterval Att a t s))]
    nlinarith [integral_exp_neg_totalHazard_pos (k := ψ + η) (a := a) htτ hAtt_int]

/-- Population uniqueness consequence of `thm:pistar`: for `π ≤ π^{**}`, `σ ≡ ⊤` is an equilibrium
under both rules and every equilibrium under either rule is a no-attack profile. -/
theorem thm_pistar_unique_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {π ψ η a ε h ηr : ℝ}
    (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h) (hπ0 : 0 ≤ π)
    (hden : 0 < ψ + η + ε * a * sSup (Set.range (refBoardMass μ))) (hηr : 0 ≤ ηr)
    (hπ : π ≤ piStarStar ψ η a ε (sSup (Set.range (refBoardMass μ)))) :
    IsEquilibriumOptimal μ π ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      IsEquilibriumFirstPassage μ π ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      ∀ σ, (IsEquilibriumOptimal μ π ψ η a ε h ηr σ ∨
          IsEquilibriumFirstPassage μ π ψ η a ε h ηr σ) →
        IsNoAttackProfile μ σ ∧ attackFraction μ σ = 0 ∧ ∀ t, attackerStock μ σ ηr t = 0 :=
  unique_noAttack_eq_of_attackGain_nonpos hμ hηr fun {σ} hσ s τ hsτ ↦
    (thm_pistar_guarantee (Mbar := sSup (Set.range (refBoardMass μ)))
      (fun u _ ↦ (boardMass_le_refBoardMass hσ hηr u).trans
        (le_csSup (bddAbove_range_refBoardMass μ) ⟨u, rfl⟩))
      hψ hη ha hε hh hπ0 hden hsτ (fun u _ ↦ attackerStock_nonneg μ σ ηr u)
      (intervalIntegrable_attackerStock hσ hηr s τ)
      (intervalIntegrable_boardMass hσ hηr s τ)).1 hπ

/-- Converse direction of `thm:pistar` under the paper's explicit neighborhood hypothesis: if
`(1 - π) η h < π h (ψ + ε a M^{\mathrm{ref}}_s)` throughout `[t₀, τ)`, then against `Att ≡ 0`
the agent strictly gains from attacking at `t₀` and attacks under both rules. -/
theorem thm_pistar_converse {μ : Measure (ℝ × ℝ)} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ < τ)
    (hM_int : IntervalIntegrable (refBoardMass μ) volume t₀ τ)
    (hB_pos : ∀ s ∈ Ico t₀ τ,
      (1 - π) * η * h < π * h * (ψ + ε * a * refBoardMass μ s)) :
    0 < attackGain (fun _ ↦ 0) (refBoardMass μ) π ψ η a ε h t₀ τ ∧
      everAttacksFirstPassage π ψ η a ε h (fun _ ↦ 0) (refBoardMass μ) t₀ τ ∧
      everAttacksOptimal π ψ η a ε h (fun _ ↦ 0) (refBoardMass μ) t₀ τ := by
  let f : ℝ → ℝ := fun s ↦
    Real.exp (-((ψ + η) * (s - t₀))) * bracket π ψ η a ε h (refBoardMass μ) s
  have hf_int : IntervalIntegrable f volume t₀ τ := by
    simpa only [f, phiInterval_zero_fun, add_zero] using
      intervalIntegrable_exp_mul_bracket_total (Att := fun _ ↦ 0) (π := π) (ψ := ψ) (η := η)
        (a := a) (ε := ε) (h := h) intervalIntegrable_const hM_int
  have hB : ∀ s ∈ Ico t₀ τ, 0 < bracket π ψ η a ε h (refBoardMass μ) s := fun s hs ↦ by
    rw [bracket_apply]; linarith [hB_pos s hs]
  have hG_pos : 0 < attackGain (fun _ ↦ 0) (refBoardMass μ) π ψ η a ε h t₀ τ := by
    rw [lem_rep_zero_att ht₀τ.le (fun _ _ ↦ rfl) hM_int, intervalIntegral.integral_of_le ht₀τ.le]
    have hf_nn : 0 ≤ᵐ[volume.restrict (Ioc t₀ τ)] f := by
      change ∀ᵐ s ∂volume.restrict (Ioc t₀ τ), 0 ≤ f s
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ τ)] with s hs_ne hs_mem
      exact mul_nonneg (Real.exp_pos _).le (hB s ⟨hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int.1]
    have hsub : Ioo t₀ τ ⊆ Function.support f ∩ Ioc t₀ τ := fun s hs ↦
      ⟨(mul_pos (Real.exp_pos _) (hB s ⟨hs.1.le, hs.2⟩)).ne', hs.1, hs.2.le⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₀τ))
      (measure_mono hsub)
  have hFP : everAttacksFirstPassage π ψ η a ε h (fun _ ↦ 0) (refBoardMass μ) t₀ τ :=
    ⟨t₀, left_mem_Ico.mpr ht₀τ, hG_pos⟩
  exact ⟨hG_pos, hFP,
    (everAttacksOptimal_iff_everAttacksFirstPassage ht₀τ.le intervalIntegrable_const
      hM_int).mpr hFP⟩

/-- Population obstruction from `thm_pistar_converse`: if a positive-`μ`-measure set of cohorts
has presence intervals inside `{B > 0}` against `refBoardMass μ`, then `σ ≡ ⊤` is not an
equilibrium under either rule. -/
theorem thm_pistar_converse_not_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {π ψ η a ε h ηr : ℝ} {E : Set (ℝ × ℝ)} (hE_pos : 0 < μ E)
    (hE : ∀ p ∈ E, p.1 < p.2 ∧
      ∀ s ∈ Ico p.1 p.2, (1 - π) * η * h < π * h * (ψ + ε * a * refBoardMass μ s)) :
    ¬ IsEquilibriumOptimal μ π ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      ¬ IsEquilibriumFirstPassage μ π ψ η a ε h ηr (fun _ ↦ ⊤) :=
  ⟨fun hOpt ↦ not_isNoAttackProfile_of_isRuleConsistent_of_pos hOpt.1 hE_pos
      (fun p hp ↦ (thm_pistar_converse (hE p hp).1 (intervalIntegrable_refBoardMass hμ p.1 p.2)
        (hE p hp).2).2.2) (isNoAttackProfile_neverAttack μ),
    fun hFP ↦ not_isNoAttackProfile_of_isRuleConsistent_of_pos hFP.1 hE_pos
      (fun p hp ↦ (thm_pistar_converse (hE p hp).1 (intervalIntegrable_refBoardMass hμ p.1 p.2)
        (hE p hp).2).2.1) (isNoAttackProfile_neverAttack μ)⟩

/-- Unconditional converse of `thm:pistar` via `exists_pos_exiting_cohort_near_peak`: for ANY
finite arrival-exit law `μ` with `∀ᵐ p ∂μ, p.1 < p.2` and positive peak `Mbar > 0`, if
`π^{**} < π` then `σ ≡ ⊤` is NOT an equilibrium under either rule. -/
theorem thm_pistar_converse_unconditional {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {π ψ η a ε h ηr : ℝ}
    (hMbar : 0 < sSup (Set.range (refBoardMass μ)))
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h)
    (hden : 0 < ψ + η + ε * a * sSup (Set.range (refBoardMass μ)))
    (hπ : piStarStar ψ η a ε (sSup (Set.range (refBoardMass μ))) < π) :
    ¬ IsEquilibriumOptimal μ π ψ η a ε h ηr (fun _ ↦ ⊤) ∧
      ¬ IsEquilibriumFirstPassage μ π ψ η a ε h ηr (fun _ ↦ ⊤) := by
  set Mbar : ℝ := sSup (Set.range (refBoardMass μ))
  have hπ_pos : 0 < π :=
    lt_of_le_of_lt (by rw [piStarStar_apply]; exact div_nonneg hη hden.le) hπ
  rw [piStarStar_apply, div_lt_iff₀ hden] at hπ
  rcases (mul_nonneg hε ha).eq_or_lt with hεa0 | hεa_pos
  · have hμ_pos : 0 < μ {p : ℝ × ℝ | p.1 < p.2} := by
      rw [measure_congr (by filter_upwards [hμ] with p hp; simp [hp] :
        {p : ℝ × ℝ | p.1 < p.2} =ᵐ[μ] Set.univ)]
      by_contra h0
      have htot0 : totalEverBoardMass μ = 0 := by
        rw [totalEverBoardMass_def, measureReal_def,
          nonpos_iff_eq_zero.mp (le_of_not_gt h0), ENNReal.toReal_zero]
      linarith [csSup_le (Set.range_nonempty _) (show ∀ y ∈ Set.range (refBoardMass μ), y ≤ 0 by
        rintro _ ⟨t, rfl⟩; exact (refBoardMass_le_total μ t).trans htot0.le)]
    refine thm_pistar_converse_not_eq hμ hμ_pos fun p hp ↦ ⟨hp, fun s _ ↦ ?_⟩
    rw [show ε * a * refBoardMass μ s = 0 by rw [← hεa0, zero_mul]]
    rw [show ε * a * Mbar = 0 by rw [← hεa0, zero_mul]] at hπ; nlinarith
  · let δ : ℝ := min (Mbar / 2) ((π * (ψ + η + ε * a * Mbar) - η) / (2 * (π * (ε * a))))
    obtain ⟨t₁, t₂, _, hIco, hE_pos⟩ := exists_pos_exiting_cohort_near_peak hμ (δ := δ)
      (lt_min (by linarith) (div_pos (by linarith) (by positivity)))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t₁ ∧ t₁ < p.2 ∧ p.2 ≤ t₂}
    have hδ_ineq : π * (ε * a) * δ < π * (ψ + η + ε * a * Mbar) - η := by
      have h1 : δ ≤ (π * (ψ + η + ε * a * Mbar) - η) / (2 * (π * (ε * a))) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hπ_pos hεa_pos).le
      rw [← mul_div_assoc, show 2 * (π * (ε * a)) = (π * (ε * a)) * 2 by ring,
        mul_div_mul_left _ _ (mul_pos hπ_pos hεa_pos).ne'] at h2
      linarith
    have hE_FP : ∀ p ∈ E,
        everAttacksFirstPassage π ψ η a ε h (fun _ ↦ 0) (refBoardMass μ) p.1 p.2 := fun p hp ↦
      ⟨t₁, ⟨hp.1, hp.2.1⟩, (thm_pistar_converse (μ := μ) (π := π) (ψ := ψ) (η := η) (a := a)
        (ε := ε) (h := h) hp.2.1 (intervalIntegrable_refBoardMass hμ t₁ p.2) fun s hs ↦ by
          have := mul_lt_mul_of_pos_left (hIco s ⟨hs.1, lt_of_lt_of_le hs.2 hp.2.2⟩)
            (mul_pos hπ_pos hεa_pos)
          have : η < π * (ψ + η + ε * a * refBoardMass μ s) := by linarith
          nlinarith).1⟩
    exact ⟨fun hOpt ↦ not_isNoAttackProfile_of_isRuleConsistent_of_pos hOpt.1 hE_pos
        (fun p hp ↦ (everAttacksOptimal_iff_everAttacksFirstPassage (hp.1.trans hp.2.1.le)
          intervalIntegrable_const (intervalIntegrable_refBoardMass hμ p.1 p.2)).mpr (hE_FP p hp))
        (isNoAttackProfile_neverAttack μ),
      fun hFP ↦ not_isNoAttackProfile_of_isRuleConsistent_of_pos hFP.1 hE_pos hE_FP
        (isNoAttackProfile_neverAttack μ)⟩

/-- **Corollary `cor:pistar`**: when `ε = 0` or `a = 0`, `π^{**} = π^*`. -/
theorem cor_pistar {ψ η a ε Mbar : ℝ} (h : ε = 0 ∨ a = 0) :
    piStarStar ψ η a ε Mbar = piStar ψ η := by
  rcases h with rfl | rfl <;> simp [piStarStar_apply, piStar_apply]

end TheoremPiStar

/-! ### 5. Unreachable Record Intervention (`cor:tamper`) -/

section CorollaryTamper

/-- Closed form of `attackGain` when `ψ = 0` and `a = 0`, valid for arbitrary `ε, Att, M`. -/
theorem cor_tamper_formula (Att M : ℝ → ℝ) (π η ε h t τ : ℝ) :
    attackGain Att M π 0 η 0 ε h t τ = -((1 - π) * h * (1 - Real.exp (-η * (τ - t)))) := by
  rw [attackGain_apply, attackerValue_apply, nonAttackerValue_apply]
  simp only [phiInterval_zero_rate, zero_add, add_zero, neg_zero, Real.exp_zero, mul_one,
    zero_mul, mul_zero, intervalIntegral.integral_zero, neg_mul]; ring

/-- **Corollary `cor:tamper`**: when `ψ = 0`, `a = 0`, `η > 0`, `h > 0`, `π < 1`, and `t < τ`,
`G(t, τ) = -(1 - π) h (1 - exp(-η (τ - t))) < 0` for any `ε, Att, M`. -/
theorem cor_tamper {Att M : ℝ → ℝ} {π η ε h t τ : ℝ} (hη : 0 < η) (hh : 0 < h) (hπ : π < 1)
    (htτ : t < τ) :
    attackGain Att M π 0 η 0 ε h t τ = -((1 - π) * h * (1 - Real.exp (-η * (τ - t)))) ∧
      attackGain Att M π 0 η 0 ε h t τ < 0 := by
  have hform := cor_tamper_formula Att M π η ε h t τ
  refine ⟨hform, hform ▸ neg_lt_zero.mpr (mul_pos (mul_pos (sub_pos.mpr hπ) hh)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))⟩

/-- Population consequence of `cor:tamper`: when `ψ = a = 0`, `η > 0`, `h > 0`, `π < 1`,
and `ηr ≥ 0`, `σ ≡ ⊤` is the unique equilibrium under either rule. -/
theorem cor_tamper_unique_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {π η ε h ηr : ℝ} (hη : 0 < η) (hh : 0 < h) (hπ : π < 1)
    (hηr : 0 ≤ ηr) :
    IsEquilibriumOptimal μ π 0 η 0 ε h ηr (fun _ ↦ ⊤) ∧
      IsEquilibriumFirstPassage μ π 0 η 0 ε h ηr (fun _ ↦ ⊤) ∧
      ∀ σ, (IsEquilibriumOptimal μ π 0 η 0 ε h ηr σ ∨
          IsEquilibriumFirstPassage μ π 0 η 0 ε h ηr σ) →
        IsNoAttackProfile μ σ ∧ attackFraction μ σ = 0 ∧ ∀ t, attackerStock μ σ ηr t = 0 :=
  unique_noAttack_eq_of_attackGain_nonpos hμ hηr fun _ _ _ hsτ ↦ (cor_tamper hη hh hπ hsτ).2.le

/-- Sharpness of `η > 0` in `cor:tamper`: when `η = ψ = a = 0`, `G ≡ 0`. -/
@[simp, grind =] theorem cor_tamper_sharpness_eta_zero (Att M : ℝ → ℝ) (π ε h t τ : ℝ) :
    attackGain Att M π 0 0 0 ε h t τ = 0 := by rw [cor_tamper_formula]; simp

/-- Continuity of the intervention threshold: `piStarStar ψ η a ε Mbar → 1` as `(ψ, a) → (0, 0)`. -/
theorem tendsto_piStarStar_one {η : ℝ} (hη : 0 < η) (ε Mbar : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ piStarStar p.1 η p.2 ε Mbar) (𝓝 (0, 0)) (𝓝 1) := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ η / (p.1 + η + ε * p.2 * Mbar)) (0, 0) :=
    continuousAt_const.div ((continuous_fst.continuousAt.add continuousAt_const).add
      ((continuousAt_const.mul continuous_snd.continuousAt).mul continuousAt_const))
      (by simp [hη.ne'])
  simpa only [piStarStar_apply, zero_add, mul_zero, zero_mul, add_zero, div_self hη.ne'] using
    hcont.tendsto

end CorollaryTamper

/-! ### 6. Three Participation Regimes (`prop:regimes`) -/

section PropositionRegimes

/-- **Regime 1 of `prop:regimes`**: for `π ≤ π^{**}`, every equilibrium has `attackFraction = 0`. -/
theorem prop_regimes_regime1 {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {π ψ η a ε h ηr : ℝ} {σ : ℝ × ℝ → WithTop ℝ}
    (hψ : 0 ≤ ψ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h) (hπ0 : 0 ≤ π)
    (hden : 0 < ψ + η + ε * a * sSup (Set.range (refBoardMass μ))) (hηr : 0 ≤ ηr)
    (hπ : π ≤ piStarStar ψ η a ε (sSup (Set.range (refBoardMass μ))))
    (hEq : IsEquilibriumOptimal μ π ψ η a ε h ηr σ ∨
      IsEquilibriumFirstPassage μ π ψ η a ε h ηr σ) :
    attackFraction μ σ = 0 :=
  ((thm_pistar_unique_eq hμ hψ hη ha hε hh hπ0 hden hηr hπ).2.2 σ hEq).2.1

/-- Pointwise Regime-2 onset lemma (requiring only interval integrability, not continuity of `M`):
whenever `π^* < π` on `[t₀, τ)` with nonnegative `Att, M`, some `t ∈ [t₀, τ)` has `G(t, τ) > 0`. -/
theorem exists_attackGain_pos_of_piStar_lt {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ}
    (hk : 0 < ψ + η) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h)
    (hπ : piStar ψ η < π) (ht₀τ : t₀ < τ)
    (hAtt_int : IntervalIntegrable Att volume t₀ τ)
    (hM_int : IntervalIntegrable M volume t₀ τ)
    (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u) (hM_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ M u) :
    ∃ t ∈ Ico t₀ τ, 0 < attackGain Att M π ψ η a ε h t τ := by
  let k : ℝ := ψ + η
  have hπ_pos : 0 < π := lt_of_le_of_lt (by rw [piStar_apply]; exact div_nonneg hη hk.le) hπ
  have hphi_cont : ContinuousOn (fun t ↦ phiInterval Att a t τ) (Icc t₀ τ) := by
    have hg : ContinuousOn (fun t ↦ ∫ u in t₀..t, a * Att u) (Icc t₀ τ) := by
      simpa only [uIcc_of_le ht₀τ.le] using
        intervalIntegral.continuousOn_primitive_interval' (hAtt_int.const_mul a) left_mem_uIcc
    refine ((continuousOn_const (c := ∫ u in t₀..τ, a * Att u)).sub hg).congr fun t ht ↦ ?_
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (iiSub' ht₀τ.le (hAtt_int.const_mul a) (left_mem_Icc.mpr ht₀τ.le) ht)
      (iiSub' ht₀τ.le (hAtt_int.const_mul a) ht (right_mem_Icc.mpr ht₀τ.le))
    simp only [phiInterval_apply, Pi.sub_apply]; linarith
  have hF_cont : ContinuousOn (fun t ↦ π * Real.exp (-phiInterval Att a t τ) - piStar ψ η)
      (Icc t₀ τ) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hphi_cont.neg)).sub
      continuousOn_const
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hF_cont τ (right_mem_Icc.mpr ht₀τ.le)) _ (show 0 < π * Real.exp (-phiInterval Att a τ τ) -
      piStar ψ η by simp only [phiInterval_self, neg_zero, Real.exp_zero, mul_one]; linarith)
  let t : ℝ := max t₀ (τ - δ / 2)
  have ht_mem : t ∈ Ico t₀ τ := ⟨le_max_left _ _, max_lt ht₀τ (by linarith)⟩
  have ht_Icc : t ∈ Icc t₀ τ := ⟨ht_mem.1, ht_mem.2.le⟩
  have hF_t : 0 < π * Real.exp (-phiInterval Att a t τ) - piStar ψ η := by
    have h1 := hδ ht_Icc (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_mem.2.le)]
      linarith [le_max_right t₀ (τ - δ / 2)])
    rw [Real.dist_eq] at h1; linarith [abs_lt.mp h1]
  have hAtt_t := iiSub' ht₀τ.le hAtt_int ht_Icc (right_mem_Icc.mpr ht₀τ.le)
  have hM_t := iiSub' ht₀τ.le hM_int ht_Icc (right_mem_Icc.mpr ht₀τ.le)
  have hlow_val : (∫ s in t..τ, -(η * h) * Real.exp (-(k * (s - t)))) =
      -(h * piStar ψ η * (1 - Real.exp (-(k * (τ - t))))) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_linear_div hk.ne', piStar_apply]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]; ring
  have hint_ge : -(h * piStar ψ η * (1 - Real.exp (-(k * (τ - t))))) ≤
      ∫ s in t..τ, Real.exp (-(k * (s - t) + phiInterval Att a t s)) *
        (ε * a * socialValue π h M s - η * h) := by
    rw [← hlow_val]
    refine intervalIntegral.integral_mono_on ht_mem.2.le
      ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).neg))).intervalIntegrable t τ)
      (intervalIntegrable_exp_mul_soc_sub hAtt_t hM_t) fun s hs ↦ ?_
    have hphi_nn : 0 ≤ phiInterval Att a t s :=
      phiInterval_nonneg ha (fun u hu ↦ by
        rw [uIcc_of_le hs.1] at hu; exact hAtt_nn u ⟨ht_mem.1.trans hu.1, hu.2.trans hs.2⟩) hs.1
    have hsoc_nn : 0 ≤ ε * a * socialValue π h M s := by
      rw [socialValue_apply]
      exact mul_nonneg (mul_nonneg hε ha) (mul_nonneg (mul_nonneg hπ_pos.le hh.le)
        (hM_nn s ⟨ht_mem.1.trans hs.1, hs.2⟩))
    have h1 := mul_le_mul_of_nonpos_left
      (Real.exp_le_exp.mpr (by linarith : -(k * (s - t) + phiInterval Att a t s) ≤ -(k * (s - t))))
      (neg_nonpos.mpr (mul_nonneg hη hh.le))
    nlinarith [Real.exp_pos (-(k * (s - t) + phiInterval Att a t s))]
  refine ⟨t, ht_mem, ?_⟩
  rw [lem_rep_exact hAtt_t hM_t]
  have hpos := mul_pos (mul_pos hh (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht_mem.2] :
    -(k * (τ - t)) < 0)))) hF_t
  linarith [show h * (1 - Real.exp (-(k * (τ - t)))) *
      (π * Real.exp (-phiInterval Att a t τ) - piStar ψ η) =
      π * h * Real.exp (-phiInterval Att a t τ) * (1 - Real.exp (-(k * (τ - t)))) -
      h * piStar ψ η * (1 - Real.exp (-(k * (τ - t)))) by ring]

/-- **Regime 2 of `prop:regimes`**: for `π^* < π`, every equilibrium under either rule has
`attackFraction μ σ = 1`. -/
theorem prop_regimes_regime2 {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) (hpos : 0 < totalEverBoardMass μ)
    {π ψ η a ε h ηr : ℝ} {σ : ℝ × ℝ → WithTop ℝ}
    (hk : 0 < ψ + η) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h) (hηr : 0 ≤ ηr)
    (hπ : piStar ψ η < π)
    (hEq : IsEquilibriumOptimal μ π ψ η a ε h ηr σ ∨
      IsEquilibriumFirstPassage μ π ψ η a ε h ηr σ) :
    attackFraction μ σ = 1 := by
  have hFP : IsRuleConsistent (everAttacksFirstPassage π ψ η a ε h) μ ηr σ :=
    hEq.elim (fun h ↦ (isRuleConsistent_optimal_iff_firstPassage
      (hμ.mono fun _ h ↦ h.le) hηr).mp h.1) (fun h ↦ h.1)
  have hσ := ((isAdmissiblePolicy_iff μ σ).mp ((isRuleConsistent_iff _ _ _ _).mp hFP).1).1
  refine attackFraction_eq_one_of_isRuleConsistent hpos hFP ?_
  filter_upwards [hμ] with p hp
  exact exists_attackGain_pos_of_piStar_lt hk hη ha hε hh hπ hp
    (intervalIntegrable_attackerStock hσ hηr p.1 p.2)
    (intervalIntegrable_boardMass hσ hηr p.1 p.2)
    (fun u _ ↦ attackerStock_nonneg μ σ ηr u) (fun u _ ↦ boardMass_nonneg μ σ ηr u)

private lemma dirac2_real (S : Set (ℝ × ℝ)) :
    (ENNReal.ofReal (1 / 2) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
        ENNReal.ofReal 10 • Measure.dirac ((2 : ℝ), (3 : ℝ))).real S =
      S.indicator (fun _ ↦ (1 / 2 : ℝ)) ((0 : ℝ), (1 : ℝ)) +
        S.indicator (fun _ ↦ (10 : ℝ)) ((2 : ℝ), (3 : ℝ)) := by
  classical
  rw [measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply _ S, Measure.dirac_apply _ S, smul_eq_mul, smul_eq_mul]
  by_cases h1 : ((0 : ℝ), (1 : ℝ)) ∈ S <;> by_cases h2 : ((2 : ℝ), (3 : ℝ)) ∈ S
  · simp only [Set.indicator_of_mem, h1, h2, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  all_goals simp [Set.indicator, h1, h2]

/-- **Regime 3 of `prop:regimes`** (closed-form two-cohort equilibrium witness): with
`h = ψ = η = a = 1`, `ε = 1/2`, `π = 2/5`, `ηr = 0`, and cohorts of masses `1/2` on `[0, 1)` and
`10` on `[2, 3)`, we have `π^{**} = 1/7 < 2/5 < 1/2 = π^*`, and `σ(0, 1) = ⊤`, `σ(2, 3) = 2` is an
exact equilibrium under both rules with `attackFraction μ σ = 20 / 21 ∈ (0, 1)`. -/
theorem prop_regimes_regime3_witness :
    ∃ (μ : Measure (ℝ × ℝ)) (_ : IsFiniteMeasure μ) (σ : ℝ × ℝ → WithTop ℝ)
      (π ψ η a ε h ηr : ℝ),
      (∀ᵐ p ∂μ, p.1 < p.2) ∧ 0 < ψ ∧ 0 < η ∧ 0 < a ∧ 0 < ε ∧ 0 < h ∧ 0 ≤ ηr ∧
      piStarStar ψ η a ε (sSup (Set.range (refBoardMass μ))) < π ∧
      π ≤ piStar ψ η ∧
      IsEquilibriumOptimal μ π ψ η a ε h ηr σ ∧
      IsEquilibriumFirstPassage μ π ψ η a ε h ηr σ ∧
      0 < attackFraction μ σ ∧ attackFraction μ σ < 1 := by
  let μ : Measure (ℝ × ℝ) := ENNReal.ofReal (1 / 2) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
      ENNReal.ofReal 10 • Measure.dirac ((2 : ℝ), (3 : ℝ))
  have hfin : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
  have hμ_ae : ∀ P : ℝ × ℝ → Prop, P (0, 1) → P (2, 3) → ∀ᵐ p ∂μ, P p := fun P h1 h2 ↦ by
    rw [ae_iff]; dsimp only [μ]
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply]
    simp [Set.indicator, h1, h2]
  have hμ_lt : ∀ᵐ p ∂μ, p.1 < p.2 := hμ_ae _ (by norm_num) (by norm_num)
  let σ : ℝ × ℝ → WithTop ℝ := fun p ↦ if p = ((2 : ℝ), (3 : ℝ)) then ((2 : ℝ) : WithTop ℝ) else ⊤
  have hσ_meas : Measurable σ :=
    Measurable.ite (measurableSet_singleton ((2 : ℝ), (3 : ℝ))) measurable_const measurable_const
  have hσ_adm : IsAdmissiblePolicy μ σ :=
    (isAdmissiblePolicy_iff μ σ).mpr ⟨hσ_meas, hμ_ae _ (fun r hr ↦ by simp [σ] at hr)
      (fun r hr ↦ by simp only [σ, ↓reduceIte, WithTop.coe_eq_coe] at hr; subst hr; norm_num)⟩
  let A : ℝ → ℝ := attackerStock μ σ 0; let M : ℝ → ℝ := boardMass μ σ 0
  have href_eval : ∀ t : ℝ, refBoardMass μ t =
      (if 0 ≤ t ∧ t < 1 then (1 / 2 : ℝ) else 0) + (if 2 ≤ t ∧ t < 3 then (10 : ℝ) else 0) :=
    fun t ↦ by rw [refBoardMass_apply, dirac2_real]; simp [Set.indicator]
  have hMbar : sSup (Set.range (refBoardMass μ)) = 10 :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨t, rfl⟩; rw [href_eval]; split_ifs <;> linarith))
      (le_csSup (bddAbove_range_refBoardMass μ) ⟨2, by rw [href_eval]; norm_num⟩)
  have hM_eq : M = refBoardMass μ := funext (boardMass_eq_refBoardMass_of_zero_rate hσ_meas)
  have hAtt_eval : ∀ t : ℝ, A t = if 2 ≤ t ∧ t < 3 then (10 : ℝ) else 0 := fun t ↦ by
    dsimp only [A]; rw [attackerStock_apply]
    simp only [neg_zero, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
    rw [dirac2_real]
    have h1 : ¬ ((0 : ℝ) ≤ t ∧ t < 1 ∧ σ (0, 1) ≤ (t : WithTop ℝ)) := by
      simp [σ, not_le_of_gt (WithTop.coe_lt_top t)]
    have h2 : ((2 : ℝ) ≤ t ∧ t < 3 ∧ σ (2, 3) ≤ (t : WithTop ℝ)) ↔ (2 ≤ t ∧ t < 3) := by
      simp only [σ, ↓reduceIte, WithTop.coe_le_coe]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1⟩⟩
    simp only [Set.indicator, mem_ofPred_eq, h1, ↓reduceIte, zero_add, h2]
  have hA_int := fun a b ↦ intervalIntegrable_attackerStock (μ := μ) hσ_meas le_rfl a b
  have hM_int := fun a b ↦ intervalIntegrable_boardMass (μ := μ) hσ_meas le_rfl a b
  have hnot1 : ¬ everAttacksFirstPassage (2 / 5) 1 1 1 (1 / 2) 1 A M 0 1 := by
    rintro ⟨s, hs, hG⟩
    exact not_le_of_gt hG ((thm_pistar_guarantee (Att := A) (M := M) (π := 2 / 5) (ψ := 1)
      (η := 1) (a := 1) (ε := 1 / 2) (h := 1) (Mbar := 1 / 2)
      (fun u hu ↦ by
        rw [hM_eq, href_eval]
        have h23 : ¬ (2 ≤ u ∧ u < 3) := fun h ↦ by linarith [h.1, hu.2]
        simp only [h23, ↓reduceIte, add_zero]; split_ifs <;> norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs.2 (fun u _ ↦ attackerStock_nonneg μ σ 0 u)
      (hA_int s 1) (hM_int s 1)).1 (by rw [piStarStar_apply]; norm_num))
  have hphi2 : ∀ s u : ℝ, 2 ≤ s → s ≤ u → u ≤ 3 → phiInterval A 1 s u = 10 * (u - s) :=
    fun s u hs hsu hu ↦ by
      rw [phiInterval_apply, show (∫ r in s..u, 1 * A r) = ∫ _ in s..u, (10 : ℝ) from
          intervalIntegral.integral_congr_ae (by
            filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ r ∂volume, r ≠ (3 : ℝ))] with r hr hm
            rw [uIoc_of_le hsu] at hm
            have hr23 : 2 ≤ r ∧ r < 3 := ⟨hs.trans hm.1.le, lt_of_le_of_ne (hm.2.trans hu) hr⟩
            simp only [one_mul, hAtt_eval, hr23.1, hr23.2, and_self, ↓reduceIte]),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hX2 : ∀ s ∈ Icc (2 : ℝ) 3, attackerValue A M (2 / 5) 1 1 1 (1 / 2) 1 s 3 =
      13 / 12 - (29 / 60) * Real.exp (-(12 * (3 - s))) := fun s hs ↦ by
    rw [attackerValue_apply, hphi2 s 3 hs.1 hs.2 le_rfl,
      show (∫ r in s..3, Real.exp (-((1 + 1) * (r - s) + phiInterval A 1 s r)) *
            ((1 + 1 * A r) * 1 + (1 / 2) * 1 * socialValue (2 / 5) 1 M r)) =
          ∫ r in s..3, (13 : ℝ) * Real.exp (-(12 * (r - s))) from
        intervalIntegral.integral_congr_ae (by
          filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ r ∂volume, r ≠ (3 : ℝ))] with r hr hm
          rw [uIoc_of_le hs.2] at hm
          have hr23 : 2 ≤ r ∧ r < 3 := ⟨hs.1.trans hm.1.le, lt_of_le_of_ne hm.2 hr⟩
          have hnot01 : ¬ (0 ≤ r ∧ r < 1) := fun h ↦ by linarith [h.2, hr23.1]
          rw [hphi2 s r hs.1 hm.1.le hm.2, hAtt_eval, socialValue_apply, hM_eq, href_eval]
          simp only [hnot01, hr23.1, hr23.2, and_self, ↓reduceIte]; ring_nf),
      intervalIntegral.integral_const_mul, integral_exp_linear_div (by norm_num : (12 : ℝ) ≠ 0)]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    rw [show -((1 + 1) * (3 - s) + 10 * (3 - s)) = -(12 * (3 - s)) by ring]; ring
  have hG2_pos : 0 < attackGain A M (2 / 5) 1 1 1 (1 / 2) 1 2 3 := by
    rw [attackGain_apply, hX2 2 ⟨le_rfl, by norm_num⟩, nonAttackerValue_apply,
      hphi2 2 3 le_rfl (by norm_num) le_rfl]
    have he2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 2])
    rw [show Real.exp (-(12 * (3 - 2 : ℝ))) = Real.exp (-10) * Real.exp (-2) by
          rw [← Real.exp_add]; norm_num, show -(10 * (3 - 2 : ℝ)) = (-10 : ℝ) by norm_num]
    nlinarith [Real.exp_pos (-10 : ℝ)]
  have hV_eq_X : optimalValue A M (2 / 5) 1 1 1 (1 / 2) 1 2 3 =
      attackerValue A M (2 / 5) 1 1 1 (1 / 2) 1 2 3 := by
    refine le_antisymm ?_ (attackerValue_le_optimalValue (by norm_num) (hA_int 2 3) (hM_int 2 3))
    rw [optimalValue_apply]
    refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
    rintro _ ⟨s, hs, rfl⟩; dsimp only
    rw [stoppingPayoff_eq (hA_int 2 s), hphi2 2 s le_rfl hs.1 hs.2, hX2 s hs,
      hX2 2 ⟨le_rfl, by norm_num⟩,
      show 1 - (1 - (13 / 12 - 29 / 60 * Real.exp (-(12 * (3 - s))))) *
            Real.exp (-(10 * (s - 2))) =
          1 - (29 / 60) * (Real.exp (-(12 * (3 - s))) * Real.exp (-(10 * (s - 2)))) +
            (1 / 12) * Real.exp (-(10 * (s - 2))) by ring,
      show Real.exp (-(12 * (3 - s))) * Real.exp (-(10 * (s - 2))) = Real.exp (2 * s - 16) by
        rw [← Real.exp_add]; congr 1; ring, show -(12 * (3 - (2 : ℝ))) = (-12 : ℝ) by norm_num]
    linarith [Real.exp_le_exp.mpr (show (-12 : ℝ) ≤ 2 * s - 16 by linarith [hs.1]),
      Real.exp_le_one_iff.mpr (show -(10 * (s - 2)) ≤ 0 by linarith [hs.1])]
  have hFP_rc : IsRuleConsistent (everAttacksFirstPassage (2 / 5) 1 1 1 (1 / 2) 1) μ 0 σ :=
    (isRuleConsistent_iff _ _ _ _).mpr ⟨hσ_adm,
      hμ_ae _ ⟨fun h ↦ absurd h (by simp [σ]), fun h ↦ absurd h hnot1⟩
        ⟨fun _ ↦ ⟨2, left_mem_Ico.mpr (by norm_num), hG2_pos⟩,
          fun _ ↦ by simp only [σ, ↓reduceIte, WithTop.coe_lt_coe]; norm_num⟩⟩
  have hFP : IsEquilibriumFirstPassage μ (2 / 5) 1 1 1 (1 / 2) 1 0 σ :=
    ⟨hFP_rc, hμ_ae _ (fun _ hr ↦ by simp [σ] at hr) (fun r hr ↦ by
      simp only [σ, ↓reduceIte, WithTop.coe_eq_coe] at hr; subst hr
      have h2m : (2 : ℝ) ∈ {s ∈ Set.Ico (2 : ℝ) 3 |
          0 < attackGain A M (2 / 5) 1 1 1 (1 / 2) 1 s 3} :=
        ⟨left_mem_Ico.mpr (by norm_num), hG2_pos⟩
      exact ⟨fun s hs ↦ absurd hs.2 (not_lt.mpr hs.1),
        le_antisymm (le_csInf ⟨2, h2m⟩ fun _ h ↦ h.1.1) (csInf_le ⟨2, fun _ h ↦ h.1.1⟩ h2m)⟩)⟩
  have hOpt : IsEquilibriumOptimal μ (2 / 5) 1 1 1 (1 / 2) 1 0 σ :=
    ⟨(isRuleConsistent_optimal_iff_firstPassage (hμ_lt.mono fun _ h ↦ h.le) le_rfl).mpr hFP_rc,
      hμ_ae _ (fun _ hr ↦ by simp [σ] at hr) (fun r hr ↦ by
        simp only [σ, ↓reduceIte, WithTop.coe_eq_coe] at hr; subst hr
        exact ⟨by rw [hV_eq_X, stoppingPayoff_eq (hA_int 2 2), phiInterval_self]; simp; rfl,
          hV_eq_X⟩)⟩
  have hfrac : attackFraction μ σ = 20 / 21 := by
    rw [attackFraction_def, totalEverAttackedMass_def, totalEverBoardMass_def, dirac2_real,
      dirac2_real]
    have h1 : ¬ (σ (0, 1) < ((1 : ℝ) : WithTop ℝ)) := by simp [σ]
    have h2 : σ (2, 3) < ((3 : ℝ) : WithTop ℝ) := by
      simp only [σ, ↓reduceIte, WithTop.coe_lt_coe]; norm_num
    simp only [Set.indicator, mem_ofPred_eq, mem_univ, h1, h2, ↓reduceIte]; norm_num
  exact ⟨μ, hfin, σ, 2 / 5, 1, 1, 1, 1 / 2, 1, 0, hμ_lt, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, le_rfl, by rw [hMbar, piStarStar_apply]; norm_num,
    by rw [piStar_apply]; norm_num, hOpt, hFP, by rw [hfrac]; norm_num, by rw [hfrac]; norm_num⟩

/-- Band-width ratio identity (`sec:regimes`): `π^* / π^{**} = 1 + ε a Mbar / (ψ + η)`. -/
theorem piStar_div_piStarStar {ψ η a ε Mbar : ℝ} (hη : η ≠ 0) (hk : ψ + η ≠ 0) :
    piStar ψ η / piStarStar ψ η a ε Mbar = 1 + ε * a * Mbar / (ψ + η) := by
  rw [piStar_apply, piStarStar_apply]
  by_cases hden : ψ + η + ε * a * Mbar = 0
  · rw [hden, div_zero, div_zero, show ε * a * Mbar = -(ψ + η) by linarith,
      neg_div, div_self hk, add_neg_cancel]
  · field_simp

end PropositionRegimes

/-! ### 7. Reversal Remark (`rem:reversal`) and Strategic Substitutes (`sec:numerics`) -/

section ReversalAndSubstitutes

/-- Closed form of `attackGain` for constant `M ≡ M₀` and `Att ≡ 0` (`rem:reversal`). -/
theorem attackGain_const_M_zero_att {π ψ η a ε h M₀ t τ : ℝ} (hk : ψ + η ≠ 0) :
    attackGain (fun _ ↦ 0) (fun _ ↦ M₀) π ψ η a ε h t τ =
      bracket π ψ η a ε h (fun _ ↦ M₀) 0 * (1 - Real.exp (-((ψ + η) * (τ - t)))) / (ψ + η) := by
  rw [lem_rep_exact intervalIntegrable_const intervalIntegrable_const]
  simp only [phiInterval_zero_fun, neg_zero, Real.exp_zero, mul_one, add_zero, socialValue_apply]
  rw [intervalIntegral.integral_mul_const, integral_exp_linear_div hk]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]; rw [bracket_apply]; field_simp; ring

/-- Budget monotonicity for constant `M ≡ M₀` and `Att ≡ 0` (`rem:reversal`). -/
theorem attackGain_const_M_zero_att_mono_budget {π ψ η a ε h M₀ t₁ t₂ τ : ℝ}
    (hk : 0 < ψ + η) (h12 : t₁ ≤ t₂) :
    (0 ≤ bracket π ψ η a ε h (fun _ ↦ M₀) 0 →
        attackGain (fun _ ↦ 0) (fun _ ↦ M₀) π ψ η a ε h t₂ τ ≤
          attackGain (fun _ ↦ 0) (fun _ ↦ M₀) π ψ η a ε h t₁ τ) ∧
      (bracket π ψ η a ε h (fun _ ↦ M₀) 0 ≤ 0 →
        attackGain (fun _ ↦ 0) (fun _ ↦ M₀) π ψ η a ε h t₁ τ ≤
          attackGain (fun _ ↦ 0) (fun _ ↦ M₀) π ψ η a ε h t₂ τ) := by
  rw [attackGain_const_M_zero_att hk.ne', attackGain_const_M_zero_att hk.ne']
  have h1m : 1 - Real.exp (-((ψ + η) * (τ - t₂))) ≤ 1 - Real.exp (-((ψ + η) * (τ - t₁))) := by
    linarith [Real.exp_le_exp.mpr (by nlinarith : -((ψ + η) * (τ - t₁)) ≤ -((ψ + η) * (τ - t₂)))]
  exact ⟨fun hB ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1m hB) hk.le,
    fun hB ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left h1m hB) hk.le⟩

/-- Concrete budget-ordering reversal witness with `Att ≡ 0` (`rem:reversal`): time-concentration
of `M` alone (`M = 0` on `[0, 1)`, `M = 10` on `[1, 2]`) yields `G(0, 2) < 0 < G(1, 2)`. -/
theorem exists_reversal_witness_zero_att :
    ∃ (M : ℝ → ℝ) (π ψ η a ε h t₁ t₂ τ : ℝ),
      0 < h ∧ 0 < ψ ∧ 0 < η ∧ 0 < a ∧ 0 < ε ∧ 0 < π ∧ π < 1 ∧ t₁ < t₂ ∧ t₂ < τ ∧
      IntervalIntegrable M volume t₁ τ ∧
      attackGain (fun _ ↦ 0) M π ψ η a ε h t₁ τ < 0 ∧
      0 < attackGain (fun _ ↦ 0) M π ψ η a ε h t₂ τ := by
  let M : ℝ → ℝ := fun s ↦ if s < 1 then 0 else 10
  let B : ℝ → ℝ := bracket (1 / 3) 1 1 1 (1 / 2) 1 M
  have hM₁ : IntervalIntegrable M volume (0 : ℝ) 1 :=
    (intervalIntegrable_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs; simp [M, hs.2]).mpr
      intervalIntegrable_const
  have hM₂ : IntervalIntegrable M volume (1 : ℝ) 2 :=
    (intervalIntegrable_congr_uIoo (g := fun _ ↦ (10 : ℝ)) fun s hs ↦ by
      rw [uIoo_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs; simp [M, not_lt.mpr hs.1.le]).mpr
      intervalIntegrable_const
  have hM_int : IntervalIntegrable M volume (0 : ℝ) 2 := hM₁.trans hM₂
  have hG12 : 0 < attackGain (fun _ ↦ 0) M (1 / 3) 1 1 1 (1 / 2) 1 1 2 := by
    rw [lem_rep_zero_att (by norm_num) (fun _ _ ↦ rfl) hM₂,
      show (∫ s in (1 : ℝ)..2, Real.exp (-((1 + 1) * (s - 1))) * B s) =
        ∫ s in (1 : ℝ)..2, (4 / 3 : ℝ) * Real.exp (-(2 * (s - 1))) from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
        dsimp only [B]; rw [bracket_apply]; simp only [M, not_lt.mpr hs.1, ↓reduceIte]; ring_nf,
      intervalIntegral.integral_const_mul, integral_exp_linear_div (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    exact mul_pos (by norm_num)
      (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num))
  have hG02 : attackGain (fun _ ↦ 0) M (1 / 3) 1 1 1 (1 / 2) 1 0 2 < 0 := by
    have hBi : ∀ u v, IntervalIntegrable M volume u v →
        IntervalIntegrable (fun s ↦ Real.exp (-((1 + 1) * (s - 0))) * B s) volume u v :=
      fun u v hMv ↦ by
        have hB : IntervalIntegrable B volume u v := by
          rw [show B = fun s ↦ -(1 / 3 : ℝ) + (1 / 6 : ℝ) * M s by
            ext s; dsimp only [B]; rw [bracket_apply]; ring]
          exact intervalIntegrable_const.add (hMv.const_mul _)
        exact hB.continuousOn_mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).neg)).continuousOn
    rw [lem_rep_zero_att (by norm_num) (fun _ _ ↦ rfl) hM_int,
      ← intervalIntegral.integral_add_adjacent_intervals (hBi 0 1 hM₁) (hBi 1 2 hM₂),
      show (∫ s in (0 : ℝ)..1, Real.exp (-((1 + 1) * (s - 0))) * B s) =
          -(1 / 6) * (1 - Real.exp (-2)) by
        rw [show (∫ s in (0 : ℝ)..1, Real.exp (-((1 + 1) * (s - 0))) * B s) =
            ∫ s in (0 : ℝ)..1, (-(1 / 3 : ℝ)) * Real.exp (-(2 * (s - 0))) from
          intervalIntegral.integral_congr_ae (by
            filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ (1 : ℝ))] with s hs hm
            rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hm; dsimp only [B]
            rw [bracket_apply]; simp only [M, lt_of_le_of_ne hm.2 hs, ↓reduceIte]; ring_nf),
          intervalIntegral.integral_const_mul,
          integral_exp_linear_div (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring,
      show (∫ s in (1 : ℝ)..2, Real.exp (-((1 + 1) * (s - 0))) * B s) =
          (2 / 3) * (Real.exp (-2) - Real.exp (-4)) by
        rw [show (∫ s in (1 : ℝ)..2, Real.exp (-((1 + 1) * (s - 0))) * B s) =
            ∫ s in (1 : ℝ)..2, (4 / 3 : ℝ) * Real.exp (-(2 * (s - 0))) from
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs; dsimp only [B]
            rw [bracket_apply]; simp only [M, not_lt.mpr hs.1, ↓reduceIte]; ring_nf,
          intervalIntegral.integral_const_mul,
          integral_exp_linear_div (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring,
      show Real.exp (-4 : ℝ) = Real.exp (-2) * Real.exp (-2) by rw [← Real.exp_add]; norm_num]
    have hpow : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) 4
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
    have he_neg2 : Real.exp (-2 : ℝ) ≤ 16 / 81 := by
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hpow).trans_eq (by norm_num)
    nlinarith
  exact ⟨M, 1 / 3, 1, 1, 1, 1 / 2, 1, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hM_int, hG02, hG12⟩

/-- Closed form of `attackGain` for constant `Att ≡ A₀` and frozen `Π₀ = π h M₀` (`app:proofs`). -/
theorem attackGain_const_att_frozen_Pi {π ψ η a ε h A₀ M₀ t τ : ℝ} (hkA : ψ + η + a * A₀ ≠ 0) :
    attackGain (fun _ ↦ A₀) (fun _ ↦ M₀) π ψ η a ε h t τ =
      π * h * Real.exp (-(a * A₀ * (τ - t))) * (1 - Real.exp (-((ψ + η) * (τ - t)))) +
        (ε * a * socialValue π h (fun _ ↦ M₀) 0 - η * h) *
          (1 - Real.exp (-((ψ + η + a * A₀) * (τ - t)))) / (ψ + η + a * A₀) := by
  rw [lem_rep_exact intervalIntegrable_const intervalIntegrable_const]
  have hphi : ∀ s : ℝ, phiInterval (fun _ ↦ A₀) a t s = a * A₀ * (s - t) := fun s ↦ by
    rw [phiInterval_apply, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hphi τ,
    show (∫ s in t..τ, Real.exp (-((ψ + η) * (s - t) + phiInterval (fun _ ↦ A₀) a t s)) *
          (ε * a * socialValue π h (fun _ ↦ M₀) s - η * h)) =
        ∫ s in t..τ, Real.exp (-((ψ + η + a * A₀) * (s - t))) *
          (ε * a * socialValue π h (fun _ ↦ M₀) 0 - η * h) from
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [hphi s, socialValue_apply, socialValue_apply]; ring_nf,
    intervalIntegral.integral_mul_const, integral_exp_linear_div hkA]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]; ring

/-- Derivative of `attackGain` in constant `Att ≡ A` at `A₀` with frozen `Π₀` (`sec:numerics`). -/
theorem hasDerivAt_attackGain_const_att {π ψ η a ε h A₀ M₀ t τ : ℝ} (hkA : ψ + η + a * A₀ ≠ 0) :
    HasDerivAt (fun A ↦ attackGain (fun _ ↦ A) (fun _ ↦ M₀) π ψ η a ε h t τ)
      (-(a * (τ - t) * π * h * Real.exp (-(a * A₀ * (τ - t))) *
          (1 - Real.exp (-((ψ + η) * (τ - t))))) +
        a * (ε * a * socialValue π h (fun _ ↦ M₀) 0 - η * h) *
          ((1 + (ψ + η + a * A₀) * (τ - t)) *
            Real.exp (-((ψ + η + a * A₀) * (τ - t))) - 1) / (ψ + η + a * A₀) ^ 2)
      A₀ := by
  let Δ : ℝ := τ - t; let k : ℝ := ψ + η; let r : ℝ → ℝ := fun A ↦ k + a * A
  let c : ℝ := ε * a * socialValue π h (fun _ ↦ M₀) 0 - η * h
  have hev : (fun A ↦ attackGain (fun _ ↦ A) (fun _ ↦ M₀) π ψ η a ε h t τ) =ᶠ[𝓝 A₀]
      fun A ↦ π * h * Real.exp (-(a * A * Δ)) * (1 - Real.exp (-(k * Δ))) +
        c * (1 - Real.exp (-(r A * Δ))) / r A := by
    have hc : ContinuousAt r A₀ := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    filter_upwards [hc.eventually_ne hkA] with A hA; exact attackGain_const_att_frozen_Pi hA
  have hd_r : HasDerivAt r a A₀ := by
    simpa only [mul_one, zero_add] using ((hasDerivAt_id' A₀).const_mul a).const_add k
  have hd1 : HasDerivAt (fun A ↦ π * h * Real.exp (-(a * A * Δ)) * (1 - Real.exp (-(k * Δ))))
      (-(a * Δ * π * h * Real.exp (-(a * A₀ * Δ)) * (1 - Real.exp (-(k * Δ))))) A₀ :=
    (((((hasDerivAt_id' A₀).const_mul (-(a * Δ))).congr_of_eventuallyEq
      (Eventually.of_forall fun A ↦ by ring)).exp.const_mul (π * h)).mul_const _).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun A ↦ c * (1 - Real.exp (-(r A * Δ))) / r A)
      (a * c * ((1 + r A₀ * Δ) * Real.exp (-(r A₀ * Δ)) - 1) / (r A₀) ^ 2) A₀ :=
    ((((((hd_r.mul_const Δ).fun_neg).exp.const_sub 1).const_mul c).div hd_r hkA)).congr_deriv
      (by field_simp; ring)
  exact (hd1.add hd2).congr_of_eventuallyEq hev

/-- Small-budget expansion of `∂G/∂A|_{A₀}` to `O(Δ^3)` as `Δ → 0⁺` (`app:proofs`). -/
theorem strategic_substitutes_leading_term {π ψ η a ε h A₀ M₀ : ℝ} (hkA : ψ + η + a * A₀ ≠ 0) :
    (fun Δ ↦ deriv (fun A ↦ attackGain (fun _ ↦ A) (fun _ ↦ M₀) π ψ η a ε h 0 Δ) A₀ -
        a * ((η * h - ε * a * socialValue π h (fun _ ↦ M₀) 0) / 2 - π * h * (ψ + η)) * Δ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun Δ ↦ Δ ^ 3) := by
  let k : ℝ := ψ + η; let r : ℝ := k + a * A₀
  let c : ℝ := ε * a * socialValue π h (fun _ ↦ M₀) 0 - η * h
  let M : ℝ := |a * A₀| + |k| + |r| + 1; have hM : 0 < M := by positivity
  let B1 : ℝ := Real.exp 1 * |a * A₀| * (Real.exp 1 * |k|) + Real.exp 1 * k ^ 2
  rw [Asymptotics.isBigO_iff]; refine ⟨|a * π * h| * B1 + |a * c| * Real.exp 1 * |r|, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / M by positivity)] with Δ hΔ
  have hΔ0 : 0 ≤ Δ := hΔ.1.le
  have hΔM : Δ * M ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right hΔ.2 hM; rw [div_mul_cancel₀ _ hM.ne'] at h1; exact h1.le
  have hbd : ∀ x : ℝ, |x| ≤ M → |x * Δ| ≤ 1 := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg hΔ0]; nlinarith
  let e1 : ℝ := Real.exp (-(a * A₀ * Δ)) * (1 - Real.exp (-(k * Δ))) - k * Δ
  let e2 : ℝ := ((1 + r * Δ) * Real.exp (-(r * Δ)) - 1) / r ^ 2 + Δ ^ 2 / 2
  have hT1 : |e1| ≤ B1 * Δ ^ 2 := by
    have hcore := abs_exp_neg_mul_one_sub_exp_sub_le
      (hbd k (by dsimp only [M]; linarith [abs_nonneg (a * A₀), abs_nonneg r]))
      (hbd (a * A₀) (by dsimp only [M]; linarith [abs_nonneg k, abs_nonneg r]))
    rw [abs_mul (a * A₀), abs_mul k, abs_of_nonneg hΔ0] at hcore
    dsimp only [e1, B1]; linarith [show Real.exp 1 * (|a * A₀| * Δ) * (Real.exp 1 * (|k| * Δ)) +
      Real.exp 1 * (k * Δ) ^ 2 =
      (Real.exp 1 * |a * A₀| * (Real.exp 1 * |k|) + Real.exp 1 * k ^ 2) * Δ ^ 2 by ring]
  have hT2 : |e2| ≤ Real.exp 1 * |r| * Δ ^ 3 := by
    rw [show e2 = ((1 + r * Δ) * Real.exp (-(r * Δ)) - 1 + (r * Δ) ^ 2 / 2) / r ^ 2 by
      have hr : r ≠ 0 := hkA; dsimp only [e2]; field_simp, abs_div,
      abs_of_pos (sq_pos_of_ne_zero hkA)]
    exact (div_le_div_of_nonneg_right (abs_one_add_mul_exp_neg_sub_le
      (hbd r (by dsimp only [M]; linarith [abs_nonneg (a * A₀), abs_nonneg k])))
      (sq_nonneg r)).trans_eq (by
        rw [abs_mul, abs_of_nonneg hΔ0, mul_pow, ← sq_abs r]
        have hr_ne : |r| ≠ 0 := abs_ne_zero.mpr hkA; field_simp)
  have hder : deriv (fun A ↦ attackGain (fun _ ↦ A) (fun _ ↦ M₀) π ψ η a ε h 0 Δ) A₀ =
      -(a * Δ * π * h * Real.exp (-(a * A₀ * Δ)) * (1 - Real.exp (-(k * Δ)))) +
        a * c * ((1 + r * Δ) * Real.exp (-(r * Δ)) - 1) / r ^ 2 := by
    simpa only [sub_zero] using (hasDerivAt_attackGain_const_att (π := π) (ψ := ψ) (η := η)
      (a := a) (ε := ε) (h := h) (A₀ := A₀) (M₀ := M₀) (t := 0) (τ := Δ) hkA).deriv
  rw [hder, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hΔ0 3),
    show -(a * Δ * π * h * Real.exp (-(a * A₀ * Δ)) * (1 - Real.exp (-(k * Δ)))) +
        a * c * ((1 + r * Δ) * Real.exp (-(r * Δ)) - 1) / r ^ 2 -
        a * ((η * h - ε * a * socialValue π h (fun _ ↦ M₀) 0) / 2 - π * h * k) * Δ ^ 2 =
      (-(a * π * h) * Δ) * e1 + (a * c) * e2 by dsimp only [c, e1, e2]; ring]
  have htri := abs_add_le ((-(a * π * h) * Δ) * e1) ((a * c) * e2)
  rw [abs_mul (-(a * π * h) * Δ), abs_mul (-(a * π * h)), abs_neg, abs_of_nonneg hΔ0,
    abs_mul (a * c)] at htri
  have := mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ |a * π * h| * Δ)
  have := mul_le_mul_of_nonneg_left hT2 (abs_nonneg (a * c))
  linarith [show |a * π * h| * Δ * (B1 * Δ ^ 2) + |a * c| * (Real.exp 1 * |r| * Δ ^ 3) =
    (|a * π * h| * B1 + |a * c| * Real.exp 1 * |r|) * Δ ^ 3 by ring]

/-- At `Π₀ = 0`, the leading `Δ^2` strategic-substitutes coefficient is strictly negative iff
`π > π^* / 2` (`sec:numerics`, `app:proofs`). -/
theorem strategic_substitutes_coeff_neg_iff {π ψ η a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hk : 0 < ψ + η) : a * ((η * h) / 2 - π * h * (ψ + η)) < 0 ↔ piStar ψ η / 2 < π := by
  rw [show a * (η * h / 2 - π * h * (ψ + η)) = (a * h) * (η / 2 - π * (ψ + η)) by ring,
    piStar_apply, div_div, div_lt_iff₀ (by linarith)]
  constructor <;> intro H <;> nlinarith [mul_pos ha hh]

/-- The entire decided band `[π^{**}, π^*]` lies in the strategic-substitutes region
`[π^* / 2, 1]` iff `ε a Mbar ≤ ψ + η` (`sec:numerics`). -/
theorem piStarStar_ge_half_piStar_iff {ψ η a ε Mbar : ℝ} (hη : 0 < η) (hk : 0 < ψ + η)
    (hprod : 0 ≤ ε * a * Mbar) :
    piStar ψ η / 2 ≤ piStarStar ψ η a ε Mbar ↔ ε * a * Mbar ≤ ψ + η := by
  rw [piStar_apply, piStarStar_apply, div_div, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro H <;> nlinarith

end ReversalAndSubstitutes

end Papers.arxiv_2610_00902
