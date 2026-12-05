module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, "Individual and Uniform
   Eventual Positivity of Self-Adjoint Semigroups", arXiv:2609.00425,
   https://arxiv.org/abs/2609.00425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Constructions
public import Papers.arxiv_2609_00425.AppendixConvolution
public import Papers.arxiv_2609_00425.PerturbedSemigroup

import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Eventual Positivity Properties and Main Counterexample

This module formalizes Section 3 and the main theorem of Alexander Dobrick's preprint *Individual
and Uniform Eventual Positivity of Self-Adjoint Semigroups* (`arXiv:2609.00425`).

## Main declarations

- Individual eventual strong positivity of the reference semigroup:
  `S_A0_realOperator_eq_add_integral`, `proposition_base_individually_eventually_positive`.
- Perturbation supremum and decay relative to $u_n$:
  `sSup_mul_exp_neg_Ici`, `bddAbove_hFun_Ici`, `sSup_hFun_le`, `lemma_kernel_growth`.
- Individual eventual strong positivity of the perturbed semigroup:
  `proposition_individual`.
- Symmetric-mode Volterra estimate and failure of uniform eventual positivity:
  `kappa_dSeq_piSeq_eq_kappaU`, `kernelFun_dSeq_piSeq_eq_inner`, `lemma_reference_even_estimate`,
  `proposition_failure_of_uniform_eventual_positivity`.
- Main counterexample theorem and resolution of Open Problem 14.1.1:
  `theorem_main_l2Z`, `theorem_main`, `corollary_open_problem_14_1_1`.

## Source correspondence

- Section 1 (`final.tex`, lines 168–176) & Section 3
  (`final.tex`, lines 390–623):
  `proposition_base_individually_eventually_positive`, `lemma_kernel_growth`,
  `proposition_individual`, `lemma_reference_even_estimate`,
  `proposition_failure_of_uniform_eventual_positivity`, `theorem_main_l2Z`, `theorem_main`,
  `corollary_open_problem_14_1_1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2609_00425

/-! ### 1. Individual Eventual Strong Positivity of the Reference Semigroup -/

section BaseEventualPositivity

/-- Duhamel's variation-of-constants formula for `S_A0` as a rank-one perturbation of `S_negD`:
`e^{t A_0} z = e^{-t D} z + κ⁻¹ ∫ s in (0, t], ⟪Du, e^{s A_0} z⟫ • e^{-(t - s) D} Du`. -/
theorem S_A0_realOperator_eq_add_integral {t : ℝ} (ht : 0 ≤ t) (z : l2Z) :
    S_A0.realOperator t z = S_negD.toStronglyContinuousSemigroup.realOperator t z +
      ∫ s in Ioc 0 t, (kappaU⁻¹ * ⟪Du, S_A0.realOperator s z⟫_ℝ) •
        S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du := by
  have hduh := StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd
    S_A0_generator_eq_vadd z ht
  rw [hduh, S_negD.toStronglyContinuousSemigroup.duhamel_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [K_op_apply, map_smul]

private theorem continuousOn_duhamel_integrand (z : l2Z) (t : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (kappaU⁻¹ * ⟪Du, S_A0.realOperator s z⟫_ℝ) •
      S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du) (Icc 0 t) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ kappaU⁻¹ * ⟪Du, S_A0.realOperator s z⟫_ℝ) (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_const.inner
      ((S_A0.realOperator_continuousOn_Ici z).mono Icc_subset_Ici_self))
  have h2 : ContinuousOn
      (fun s : ℝ ↦ S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du) (Icc 0 t) :=
    S_negD.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn continuousOn_const
  exact h1.smul h2

private theorem integrableOn_duhamel_integrand (z : l2Z) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (kappaU⁻¹ * ⟪Du, S_A0.realOperator s z⟫_ℝ) •
      S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du) (Ioc 0 t) volume :=
  ((continuousOn_duhamel_integrand z t).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

private theorem integral_exp_neg_dWeight_sub {t₀ t : ℝ} (ht₀ : t₀ ≤ t) (k : ℤ) :
    ∫ s in Ioc t₀ t, Real.exp (-(dWeight k * (t - s))) =
      (dWeight k)⁻¹ * (1 - Real.exp (-(dWeight k * (t - t₀)))) := by
  have hd : 0 < dWeight k := dWeight_pos k
  rw [← intervalIntegral.integral_of_le ht₀]
  let F : ℝ → ℝ := fun s ↦ (dWeight k)⁻¹ * Real.exp (-(dWeight k * (t - s)))
  have hderiv : ∀ s ∈ uIcc t₀ t, HasDerivAt F (Real.exp (-(dWeight k * (t - s)))) s := by
    intro s _
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (0 - 1) s :=
      (hasDerivAt_const s t).sub (hasDerivAt_id s)
    have hlin : HasDerivAt (fun r : ℝ ↦ -(dWeight k * (t - r))) (-((dWeight k) * (0 - 1))) s :=
      (hsub.const_mul (dWeight k)).neg
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(dWeight k * (t - r))))
        (Real.exp (-(dWeight k * (t - s))) * (-((dWeight k) * (0 - 1)))) s :=
      Real.hasDerivAt_exp _ |>.comp s hlin
    exact (hexp.const_mul (dWeight k)⁻¹).congr_deriv (by field_simp [hd.ne']; ring)
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(dWeight k * (t - s)))) volume t₀ t :=
    Continuous.intervalIntegrable (by fun_prop) t₀ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  ring

/-- The reference semigroup $(\mathrm{e}^{t A_0})_{t \ge 0}$ is individually eventually strongly
positive with respect to $u$. -/
theorem proposition_base_individually_eventually_positive :
    IsIndividuallyEventuallyStronglyPositive S_A0 u := by
  intro x hx
  set α : ℝ := ⟪u, x⟫_ℝ
  have hα : 0 < α := isStrictlyPositive_u.inner_pos hx
  have htend_op : Tendsto (fun t : ℝ ↦ (S_A0.realOperator t - rankOneOp u u) x) atTop (𝓝 0) := by
    have h := (ContinuousLinearMap.apply ℝ l2Z x).continuous.tendsto (0 : l2Z →L[ℝ] l2Z) |>.comp
      tendsto_S_A0_rankOneOp
    rw [map_zero] at h
    exact h.congr fun t ↦ rfl
  have htend_Du : Tendsto (fun t : ℝ ↦ ⟪Du, S_A0.realOperator t x⟫_ℝ) atTop (𝓝 (α * kappaU)) := by
    have hdiff : Tendsto (fun t : ℝ ↦ ⟪Du, S_A0.realOperator t x⟫_ℝ - α * kappaU)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ ⟪Du, (S_A0.realOperator t - rankOneOp u u) x⟫_ℝ)
          atTop (𝓝 ⟪Du, (0 : l2Z)⟫_ℝ) :=
        (continuous_const.inner continuous_id).tendsto 0 |>.comp htend_op
      rw [inner_zero_right] at h1
      refine h1.congr fun t ↦ ?_
      rw [sub_apply, inner_sub_right, rankOneOp_apply, real_inner_smul_right]
      change _ - ⟪u, x⟫_ℝ * kappaU = _
      rfl
    simpa using hdiff.add_const (α * kappaU)
  have hhalf_pos : 0 < α * kappaU / 2 := by positivity [hα, kappaU_pos]
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    (htend_Du.eventually (eventually_ge_nhds (by linarith : α * kappaU / 2 < α * kappaU)))
  let t₀ : ℝ := max t₁ 0
  have ht₀_nn : 0 ≤ t₀ := le_max_right _ _
  have ht₀_ge : ∀ s : ℝ, t₀ ≤ s → α * kappaU / 2 ≤ ⟪Du, S_A0.realOperator s x⟫_ℝ :=
    fun s hs ↦ ht₁ s ((le_max_left t₁ 0).trans hs)
  let c : ℝ := (1 - Real.exp (-1)) / 2 * α
  have hc_pos : 0 < c := by
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  refine ⟨t₀ + 1, by positivity, fun t ht ↦ ⟨c, hc_pos, lp.le_def.mpr fun k ↦ ?_⟩⟩
  have ht_nn : 0 ≤ t := by linarith
  have ht₀_le_t : t₀ ≤ t := by linarith
  have hcoord : S_A0.realOperator t x k =
      S_negD.toStronglyContinuousSemigroup.realOperator t x k +
        ∫ s in Ioc 0 t, (kappaU⁻¹ * ⟪Du, S_A0.realOperator s x⟫_ℝ) *
          (Real.exp (-(dWeight k * (t - s))) * Du k) := by
    have heval := congrArg (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 k)
      (S_A0_realOperator_eq_add_integral ht_nn x)
    simp only [map_add] at heval
    rw [← (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 k).integral_comp_comm
      (integrableOn_duhamel_integrand x t)] at heval
    change S_A0.realOperator t x k = S_negD.toStronglyContinuousSemigroup.realOperator t x k +
      ∫ s in Ioc 0 t, lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 k _ at heval
    rw [heval]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    change ((kappaU⁻¹ * ⟪Du, S_A0.realOperator s x⟫_ℝ) •
      S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du) k = _
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      S_negD_realOperator_apply_of_nonneg (sub_nonneg.mpr hs.2), mul_comm (t - s) (dWeight k)]
  have h1_nn : 0 ≤ S_negD.toStronglyContinuousSemigroup.realOperator t x k := by
    rw [S_negD_realOperator_apply_of_nonneg ht_nn]
    exact mul_nonneg (Real.exp_pos _).le (lp.nonneg_iff.mp hx.le k)
  let g : ℝ → ℝ := fun s ↦ (kappaU⁻¹ * ⟪Du, S_A0.realOperator s x⟫_ℝ) *
    (Real.exp (-(dWeight k * (t - s))) * Du k)
  have hg_nn : ∀ s ∈ Ioc 0 t, 0 ≤ g s := fun s _ ↦ by
    have hsx : 0 ≤ S_A0.realOperator s x := isPositiveOp_S_A0_realOperator s hx.le
    have hinner : 0 ≤ ⟪Du, S_A0.realOperator s x⟫_ℝ := inner_nonneg_of_nonneg Du_nonneg hsx
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr kappaU_pos.le) hinner)
      (mul_nonneg (Real.exp_pos _).le (Du_coord_pos k).le)
  have hg_int : IntegrableOn g (Ioc 0 t) volume := by
    have hcont : ContinuousOn g (Icc 0 t) :=
      (continuousOn_const.mul (continuousOn_const.inner
        ((S_A0.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self))).mul
        ((Continuous.continuousOn (by fun_prop)).mul continuousOn_const)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsub_set : Ioc t₀ t ⊆ Ioc 0 t := fun s hs ↦ ⟨lt_of_le_of_lt ht₀_nn hs.1, hs.2⟩
  have hint_sub : ∫ s in Ioc t₀ t, g s ≤ ∫ s in Ioc 0 t, g s :=
    setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioc hg_nn)
      hsub_set.eventuallySubset
  have hint_lower : (α / 2) * (1 - Real.exp (-(dWeight k * (t - t₀)))) * u k ≤
      ∫ s in Ioc t₀ t, g s := by
    let g₀ : ℝ → ℝ := fun s ↦ (Du k * (α / 2)) * Real.exp (-(dWeight k * (t - s)))
    have hg₀_int : IntegrableOn g₀ (Ioc t₀ t) volume :=
      ((Continuous.continuousOn (by fun_prop) : ContinuousOn g₀ (Icc t₀ t)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hmono : ∫ s in Ioc t₀ t, g₀ s ≤ ∫ s in Ioc t₀ t, g s := by
      refine setIntegral_mono_on hg₀_int (hg_int.mono_set hsub_set) measurableSet_Ioc fun s hs ↦ ?_
      have hDu_ge := ht₀_ge s hs.1.le
      have hfac : α / 2 ≤ kappaU⁻¹ * ⟪Du, S_A0.realOperator s x⟫_ℝ := by
        have hmul := mul_le_mul_of_nonneg_left hDu_ge (inv_nonneg.mpr kappaU_pos.le)
        rwa [← mul_div_assoc, mul_comm α kappaU, ← mul_assoc, inv_mul_cancel₀ kappaU_pos.ne',
          one_mul] at hmul
      dsimp only [g₀, g]
      calc (Du k * (α / 2)) * Real.exp (-(dWeight k * (t - s)))
          = (α / 2) * (Real.exp (-(dWeight k * (t - s))) * Du k) := by ring
        _ ≤ (kappaU⁻¹ * ⟪Du, S_A0.realOperator s x⟫_ℝ) *
            (Real.exp (-(dWeight k * (t - s))) * Du k) :=
          mul_le_mul_of_nonneg_right hfac (mul_nonneg (Real.exp_pos _).le (Du_coord_pos k).le)
    refine le_trans ?_ hmono
    dsimp only [g₀]
    rw [integral_const_mul, integral_exp_neg_dWeight_sub ht₀_le_t k, Du_apply]
    have hd_ne : dWeight k ≠ 0 := (dWeight_pos k).ne'
    exact le_of_eq (by field_simp [hd_ne])
  have hexp_bound : Real.exp (-(dWeight k * (t - t₀))) ≤ Real.exp (-1) := by
    refine Real.exp_le_exp.mpr ?_
    have hd1 : 1 ≤ dWeight k := one_le_dWeight k
    have ht1 : 1 ≤ t - t₀ := by linarith
    have hprod : 1 ≤ dWeight k * (t - t₀) := by nlinarith
    linarith
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hcoord]
  have hc_le : c * u k ≤ (α / 2) * (1 - Real.exp (-(dWeight k * (t - t₀)))) * u k := by
    refine mul_le_mul_of_nonneg_right ?_ (u_coord_pos k).le
    dsimp only [c]
    have hsub_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(dWeight k * (t - t₀))) := by linarith
    nlinarith [hα]
  exact hc_le.trans ((hint_lower.trans hint_sub).trans (le_add_of_nonneg_left h1_nn))

end BaseEventualPositivity

/-! ### 2. Perturbation Kernel Growth and Individual Eventual Positivity of `S_A` -/

section PerturbedIndividualPositivity

private theorem mul_exp_neg_le_inv_exp_mul {a : ℝ} (ha : 0 < a) (t : ℝ) :
    t * Real.exp (-a * t) ≤ (Real.exp 1 * a)⁻¹ := by
  have h1 : a * t ≤ Real.exp (a * t - 1) := by
    linarith [Real.add_one_le_exp (a * t - 1)]
  have h2 : a * t * Real.exp (-a * t) ≤ Real.exp (-1) := by
    calc a * t * Real.exp (-a * t)
        ≤ Real.exp (a * t - 1) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : t * Real.exp (-a * t) ≤ a⁻¹ * Real.exp (-1) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ha.le)
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hmul
  rwa [Real.exp_neg, mul_comm a⁻¹, ← mul_inv] at h3

/-- Exact supremum $\sup_{t \ge 0} t \mathrm{e}^{-a t} = (\mathrm{e} a)^{-1}$ for $a > 0$. -/
theorem sSup_mul_exp_neg_Ici {a : ℝ} (ha : 0 < a) :
    sSup ((fun t : ℝ ↦ t * Real.exp (-a * t)) '' Ici 0) = (Real.exp 1 * a)⁻¹ := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨0, ⟨0, le_rfl, by simp⟩⟩ ?_ ?_
  · rintro _ ⟨t, _, rfl⟩
    exact mul_exp_neg_le_inv_exp_mul ha t
  · intro w hw
    refine ⟨(Real.exp 1 * a)⁻¹, ⟨a⁻¹, inv_nonneg.mpr ha.le, ?_⟩, hw⟩
    dsimp only
    have hprod : -a * a⁻¹ = -1 := by field_simp [ha.ne']
    rw [hprod, Real.exp_neg, mul_comm a⁻¹, ← mul_inv]

/-- For each $n \in \mathbb{N}_+$, $h_n$ is bounded above on $[0, \infty)$. -/
theorem bddAbove_hFun_Ici (n : ℕ+) : BddAbove (hFun n '' Ici 0) := by
  have ha : 0 < (n : ℝ) - delta n := sub_pos.mpr (delta_lt_coe n)
  refine ⟨delta n * (Real.exp 1 * ((n : ℝ) - delta n))⁻¹, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  calc hFun n t
      ≤ delta n * (t * Real.exp (-((n : ℝ) - delta n) * t)) := by
        simpa only [mul_assoc] using hFun_le_mul_exp n t
    _ ≤ delta n * (Real.exp 1 * ((n : ℝ) - delta n))⁻¹ :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv_exp_mul ha t) (delta_pos n).le

/-- Explicit uniform upper bound
$\sup_{t \ge 0} h_n(t) \le \frac{\delta_n}{\mathrm{e}(n - \delta_n)}$. -/
theorem sSup_hFun_le (n : ℕ+) :
    sSup (hFun n '' Ici 0) ≤ delta n * (Real.exp 1 * ((n : ℝ) - delta n))⁻¹ := by
  have ha : 0 < (n : ℝ) - delta n := sub_pos.mpr (delta_lt_coe n)
  refine csSup_le ⟨hFun n 0, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  calc hFun n t
      ≤ delta n * (t * Real.exp (-((n : ℝ) - delta n) * t)) := by
        simpa only [mul_assoc] using hFun_le_mul_exp n t
    _ ≤ delta n * (Real.exp 1 * ((n : ℝ) - delta n))⁻¹ :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv_exp_mul ha t) (delta_pos n).le

theorem sSup_hFun_nonneg (n : ℕ+) : 0 ≤ sSup (hFun n '' Ici 0) :=
  le_trans (by simp [hFun_def]) (le_csSup (bddAbove_hFun_Ici n) ⟨0, le_rfl, rfl⟩)

theorem le_sSup_hFun (n : ℕ+) {t : ℝ} (ht : 0 ≤ t) : hFun n t ≤ sSup (hFun n '' Ici 0) :=
  le_csSup (bddAbove_hFun_Ici n) ⟨t, ht, rfl⟩

/-- Uniform $\mathcal{O}(\mathrm{e}^{-2 n^2})$ bound on the antisymmetric-mode perturbation excess:
there exists $C > 0$ such that $\sup_{t \ge 0} h_n(t) \le C \mathrm{e}^{-2 n^2}$ for all
$n \in \mathbb{N}_+$. -/
theorem exists_sSup_hFun_le_exp_neg_two_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+, sSup (hFun n '' Ici 0) ≤ C * Real.exp (-2 * (n : ℝ) ^ 2) := by
  let C : ℝ := ((1 - Real.exp (-2)) * Real.exp 1)⁻¹
  have hexp2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hC_pos : 0 < C := inv_pos.mpr (mul_pos (sub_pos.mpr hexp2) (Real.exp_pos 1))
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hexp_le : Real.exp (-2 * (n : ℝ) ^ 2) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hgap : (1 - Real.exp (-2)) * (n : ℝ) ≤ (n : ℝ) - delta n := by
    rw [delta_def]
    nlinarith
  have hgap_pos : 0 < (1 - Real.exp (-2)) * (n : ℝ) := mul_pos (sub_pos.mpr hexp2) hn_pos
  have hinv_le : (Real.exp 1 * ((n : ℝ) - delta n))⁻¹ ≤
      (Real.exp 1 * ((1 - Real.exp (-2)) * (n : ℝ)))⁻¹ :=
    inv_anti₀ (mul_pos (Real.exp_pos 1) hgap_pos)
      (mul_le_mul_of_nonneg_left hgap (Real.exp_pos 1).le)
  refine (sSup_hFun_le n).trans ?_
  calc delta n * (Real.exp 1 * ((n : ℝ) - delta n))⁻¹
      ≤ delta n * (Real.exp 1 * ((1 - Real.exp (-2)) * (n : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (delta_pos n).le
    _ = C * Real.exp (-2 * (n : ℝ) ^ 2) := by
        dsimp only [C]
        rw [delta_def]
        have h1 : 1 - Real.exp (-2) ≠ 0 := (sub_pos.mpr hexp2).ne'
        have h2 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h3 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [h1, h2, h3]

/-- Decay of the perturbation kernel relative to the coordinates of $u$:
$\frac{\sup_{t \ge 0} h_n(t)}{u_n} \to 0$ as $n \to \infty$. -/
theorem lemma_kernel_growth :
    Tendsto (fun n : ℕ+ ↦ sSup (hFun n '' Ici 0) / u (n : ℤ)) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hsup_bound⟩ := exists_sSup_hFun_le_exp_neg_two_sq
  refine squeeze_zero (g := fun n : ℕ+ ↦ C * Real.exp (-(n : ℝ) / 2))
    (fun n ↦ div_nonneg (sSup_hFun_nonneg n) (u_coord_pos (n : ℤ)).le) (fun n ↦ ?_) ?_
  · have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hu_n : u (n : ℤ) = Real.exp (-3 * (n : ℝ) ^ 2 / 2) := by
      rw [u_apply, uSeq_of_ne_zero hn0]
      norm_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc sSup (hFun n '' Ici 0) / u (n : ℤ)
        ≤ (C * Real.exp (-2 * (n : ℝ) ^ 2)) / Real.exp (-3 * (n : ℝ) ^ 2 / 2) := by
          rw [hu_n]
          exact div_le_div_of_nonneg_right (hsup_bound n) (Real.exp_pos _).le
      _ = C * Real.exp (-(n : ℝ) ^ 2 / 2) := by
          rw [mul_div_assoc, ← Real.exp_sub]
          congr 2
          ring
      _ ≤ C * Real.exp (-(n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_pos.le
  · have htend_exp : Tendsto (fun n : ℕ+ ↦ Real.exp (-((1 / 2 : ℝ) * (n : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 1 / 2))
    simpa [div_eq_inv_mul] using htend_exp.const_mul C

private theorem tendsto_hFun_time_atTop_zero (n : ℕ+) :
    Tendsto (hFun n) atTop (𝓝 0) := by
  have ha : 0 < (n : ℝ) - delta n := sub_pos.mpr (delta_lt_coe n)
  have hb : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(((n : ℝ) - delta n) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-((n : ℝ) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
  have hsub : Tendsto (fun t : ℝ ↦ Real.exp (-(((n : ℝ) - delta n) * t)) -
      Real.exp (-((n : ℝ) * t))) atTop (𝓝 0) := by
    simpa using h1.sub h2
  refine hsub.congr fun t ↦ ?_
  rw [hFun_def]
  simp only [neg_mul]

/-- The perturbed semigroup $(\mathrm{e}^{t A})_{t \ge 0}$ is individually eventually strongly
positive with respect to $u$. -/
theorem proposition_individual : IsIndividuallyEventuallyStronglyPositive S_A u := by
  intro x hx
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.ne'
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨t₀, ht₀_nn, ht₀⟩ := proposition_base_individually_eventually_positive hx
  obtain ⟨c, hc_pos, hbase_t₀⟩ := ht₀ t₀ le_rfl
  have hbase_all : ∀ t : ℝ, t₀ ≤ t → c • u ≤ S_A0.realOperator t x := by
    intro t ht
    have hsub : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    have hadd : t = (t - t₀) + t₀ := by ring
    rw [hadd, S_A0.realOperator_add_apply (t - t₀) t₀ hsub ht₀_nn x]
    have hmono := (isPositiveOp_S_A0_realOperator (t - t₀)).monotone hbase_t₀
    rwa [map_smul, S_A0_realOperator_apply_u hsub] at hmono
  have hnorm_diff : ∀ n : ℕ+, |x (n : ℤ) - x (-(n : ℤ))| / 2 ≤ ‖x‖ / Real.sqrt 2 := by
    intro n
    have hqn : |⟪q n, x⟫_ℝ| ≤ ‖x‖ := by
      have h := abs_real_inner_le_norm (q n) x
      rwa [orthonormal_q.1 n, one_mul] at h
    rw [inner_q_left, abs_mul, abs_inv, abs_of_pos hsqrt2_pos] at hqn
    have hmul := mul_le_mul_of_nonneg_left hqn hsqrt2_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul zero_le_two
    refine hdiv.trans_eq ?_
    rw [eq_div_iff hsqrt2_pos.ne', div_mul_eq_mul_div, mul_comm _ (Real.sqrt 2), ← mul_assoc,
      Real.mul_self_sqrt zero_le_two, mul_div_cancel_left₀ _ two_ne_zero]
  have hthresh : 0 < (c / 2) * Real.sqrt 2 / ‖x‖ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (lemma_kernel_growth.eventually (eventually_le_nhds hthresh))
  have htail : ∀ n : ℕ+, N ≤ n → ∀ t : ℝ, 0 ≤ t →
      hFun n t * (|x (n : ℤ) - x (-(n : ℤ))| / 2) ≤ (c / 2) * u (n : ℤ) := by
    intro n hn t ht
    have hratio := hN n hn
    have hsup_le : sSup (hFun n '' Ici 0) * (‖x‖ / Real.sqrt 2) ≤ (c / 2) * u (n : ℤ) := by
      have h1 := (div_le_iff₀ (u_coord_pos (n : ℤ))).mp hratio
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hx_norm_pos.le hsqrt2_pos.le)
      refine h2.trans_eq ?_
      field_simp [hx_norm_pos.ne', hsqrt2_pos.ne']
    calc hFun n t * (|x (n : ℤ) - x (-(n : ℤ))| / 2)
        ≤ sSup (hFun n '' Ici 0) * (‖x‖ / Real.sqrt 2) :=
          mul_le_mul (le_sSup_hFun n ht) (hnorm_diff n) (by positivity) (sSup_hFun_nonneg n)
      _ ≤ (c / 2) * u (n : ℤ) := hsup_le
  let finIdx : Finset ℕ+ := (Finset.Ico 1 (N : ℕ)).attach.image
    fun m ↦ ⟨m.1, (Finset.mem_Ico.mp m.2).1⟩
  have hfin_ev : ∀ᶠ t : ℝ in atTop, ∀ n ∈ finIdx,
      hFun n t * (|x (n : ℤ) - x (-(n : ℤ))| / 2) ≤ (c / 2) * u (n : ℤ) := by
    rw [eventually_all_finset]
    intro n _
    have hpos_n : 0 < (c / 2) * u (n : ℤ) * (Real.sqrt 2 / ‖x‖) :=
      mul_pos (mul_pos (half_pos hc_pos) (u_coord_pos (n : ℤ)))
        (div_pos hsqrt2_pos hx_norm_pos)
    filter_upwards [(tendsto_hFun_time_atTop_zero n).eventually (eventually_le_nhds hpos_n),
      eventually_ge_atTop (0 : ℝ)] with t ht_le ht0
    calc hFun n t * (|x (n : ℤ) - x (-(n : ℤ))| / 2)
        ≤ hFun n t * (‖x‖ / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left (hnorm_diff n) (hFun_nonneg n ht0)
      _ ≤ ((c / 2) * u (n : ℤ) * (Real.sqrt 2 / ‖x‖)) * (‖x‖ / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_right ht_le (by positivity)
      _ = (c / 2) * u (n : ℤ) := by field_simp [hx_norm_pos.ne', hsqrt2_pos.ne']
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hfin_ev
  let T₀ : ℝ := max t₀ t₁
  have hT₀_nn : 0 ≤ T₀ := ht₀_nn.trans (le_max_left _ _)
  refine ⟨T₀, hT₀_nn, fun t ht ↦ ⟨c / 2, half_pos hc_pos, lp.le_def.mpr fun k ↦ ?_⟩⟩
  have ht_ge_t₀ : t₀ ≤ t := (le_max_left t₀ t₁).trans ht
  have ht_ge_t₁ : t₁ ≤ t := (le_max_right t₀ t₁).trans ht
  have ht_nn : 0 ≤ t := ht₀_nn.trans ht_ge_t₀
  have hbase_k : c * u k ≤ S_A0.realOperator t x k := by
    simpa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using lp.le_def.mp (hbase_all t ht_ge_t₀) k
  have hn_bound : ∀ n : ℕ+,
      hFun n t * (|x (n : ℤ) - x (-(n : ℤ))| / 2) ≤ (c / 2) * u (n : ℤ) := by
    intro n
    by_cases hnN : N ≤ n
    · exact htail n hnN t ht_nn
    · have hmem : n ∈ finIdx := by
        refine Finset.mem_image.mpr ⟨⟨(n : ℕ), Finset.mem_Ico.mpr ⟨n.pos, not_le.mp hnN⟩⟩,
          Finset.mem_attach _ _, PNat.eq rfl⟩
      exact ht₁ t ht_ge_t₁ n hmem
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases Int.lt_trichotomy k 0 with hk | rfl | hk
  · let n : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk.ne⟩
    have hk_eq : k = -(n : ℤ) := by
      have hcoe : (n : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk.le
      omega
    rw [hk_eq] at hbase_k ⊢
    rw [S_A_realOperator_sub_S_A0_apply_neg ht_nn x n]
    have hu_sym : u (-(n : ℤ)) = u (n : ℤ) := uSeq_neg (n : ℤ)
    have habs_le : hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2) ≤
        hFun n t * (|x (n : ℤ) - x (-(n : ℤ))| / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two)
        (hFun_nonneg n ht_nn)
    have hnb := hn_bound n
    rw [← hu_sym] at hnb
    linarith
  · rw [S_A_realOperator_sub_S_A0_apply_zero ht_nn x]
    nlinarith [u_coord_pos 0, hc_pos, hbase_k]
  · let n : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk.ne'⟩
    have hk_eq : k = (n : ℤ) := (Int.natAbs_of_nonneg hk.le).symm
    rw [hk_eq] at hbase_k ⊢
    rw [S_A_realOperator_sub_S_A0_apply_pos ht_nn x n]
    have habs_le : -(hFun n t * (|x (n : ℤ) - x (-(n : ℤ))| / 2)) ≤
        hFun n t * ((x (n : ℤ) - x (-(n : ℤ))) / 2) := by
      have h1 : -(|x (n : ℤ) - x (-(n : ℤ))| / 2) ≤ (x (n : ℤ) - x (-(n : ℤ))) / 2 := by
        have h := neg_abs_le (x (n : ℤ) - x (-(n : ℤ)))
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (hFun_nonneg n ht_nn)
      rwa [mul_neg] at h2
    have hnb := hn_bound n
    linarith

end PerturbedIndividualPositivity

/-! ### 3. Symmetric-Mode Volterra Estimate and Failure of Uniform Eventual Positivity -/

section FailureUniformPositivity

/-- The scalar normalization `kappa dSeq piSeq` from Appendix A coincides with
`kappaU = ⟪Du, u⟫`. -/
theorem kappa_dSeq_piSeq_eq_kappaU : kappa dSeq piSeq = kappaU := by
  rw [kappa_def, kappaU_eq_tsum_dSeq_mul_piSeq]

/-- Action of `S_negD.realOperator t` on the even basis vector `p j` for `t ≥ 0`. -/
theorem S_negD_realOperator_p {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    S_negD.toStronglyContinuousSemigroup.realOperator t (p j) =
      Real.exp (-(dSeq j * t)) • p j := by
  ext k
  rw [S_negD_realOperator_apply_of_nonneg ht, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = 0
  · subst hj
    simp only [p_zero, dSeq_zero, one_mul, e_apply]
    split_ifs with hk
    · subst hk; simp
    · ring
  · rw [p_apply_of_ne_zero hj, dSeq_of_ne_zero hj]
    split_ifs with hk
    · rcases hk with rfl | rfl
      · rw [dWeight_of_ne_zero (by exact_mod_cast hj), abs_of_nonneg (by positivity)]
        norm_cast
        ring_nf
      · rw [dWeight_of_ne_zero (by omega), Int.cast_neg, abs_neg, abs_of_nonneg (by positivity)]
        norm_cast
        ring_nf
    · ring

/-- For `t ≥ 0`, `⟪S_negD.realOperator t Du, p j⟫ = d_j √π_j e^{-d_j t}`. -/
theorem inner_S_negD_Du_p {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ⟪S_negD.toStronglyContinuousSemigroup.realOperator t Du, p j⟫_ℝ =
      dSeq j * Real.sqrt (piSeq j) * Real.exp (-(dSeq j * t)) := by
  rw [S_negD_isSelfAdjointSemigroup.inner_realOperator t Du (p j), S_negD_realOperator_p ht j,
    real_inner_smul_right, inner_Du_p j]
  ring

/-- Identification of the Appendix A kernel `kernelFun dSeq piSeq` with
`κ⁻¹ ⟪e^{-t D} Du, Du⟫` on `[0, ∞)`. -/
theorem kernelFun_dSeq_piSeq_eq_inner {t : ℝ} (ht : 0 ≤ t) :
    kernelFun dSeq piSeq t =
      kappaU⁻¹ * ⟪S_negD.toStronglyContinuousSemigroup.realOperator t Du, Du⟫_ℝ := by
  rw [kernelFun_apply_nonneg dSeq piSeq ht, kappa_dSeq_piSeq_eq_kappaU, div_eq_inv_mul]
  congr 1
  let v : Heven := ⟨S_negD.toStronglyContinuousSemigroup.realOperator t Du, by
    intro k
    rw [S_negD_realOperator_apply_of_nonneg ht, S_negD_realOperator_apply_of_nonneg ht,
      dWeight_neg, (mem_Heven_iff Du).mp Du_mem_Heven k]⟩
  let w : Heven := ⟨Du, Du_mem_Heven⟩
  have hparseval := hilbertBasis_p.hasSum_inner_mul_inner v w
  have hinner_vw : ⟪v, w⟫_ℝ = ⟪S_negD.toStronglyContinuousSemigroup.realOperator t Du, Du⟫_ℝ := rfl
  rw [← hinner_vw, ← hparseval.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hvj : ⟪v, hilbertBasis_p j⟫_ℝ =
      ⟪S_negD.toStronglyContinuousSemigroup.realOperator t Du, p j⟫_ℝ := by
    change ⟪(v : l2Z), ((hilbertBasis_p j : Heven) : l2Z)⟫_ℝ = _
    rw [coe_hilbertBasis_p]
  have hwj : ⟪hilbertBasis_p j, w⟫_ℝ = ⟪Du, p j⟫_ℝ := by
    change ⟪((hilbertBasis_p j : Heven) : l2Z), (w : l2Z)⟫_ℝ = _
    rw [coe_hilbertBasis_p, real_inner_comm]
  rw [hvj, hwj, inner_S_negD_Du_p ht j, inner_Du_p j]
  have hsq : Real.sqrt (piSeq j) * Real.sqrt (piSeq j) = piSeq j :=
    Real.mul_self_sqrt (piSeq_pos j).le
  calc (dSeq j) ^ 2 * piSeq j * Real.exp (-dSeq j * t)
      = (dSeq j) ^ 2 * (Real.sqrt (piSeq j) * Real.sqrt (piSeq j)) * Real.exp (-(dSeq j * t)) := by
        rw [hsq, neg_mul]
    _ = dSeq j * Real.sqrt (piSeq j) * Real.exp (-(dSeq j * t)) *
        (dSeq j * Real.sqrt (piSeq j)) := by ring

private theorem cube_mul_exp_neg_sq_le_six (x : ℝ) (hx : 1 ≤ x) :
    x ^ 3 * Real.exp (-(x ^ 2)) ≤ 6 := by
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hsum := Real.sum_le_exp_of_nonneg hx2_nn 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hsum
  norm_num [Nat.factorial] at hsum
  have hfourth : x ^ 3 ≤ 6 * ((x ^ 2) ^ 2 / 2) := by
    have hx4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [hx4]
    have hmul : x ^ 3 * 1 ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hx (by positivity)
    nlinarith
  have hexp_ge : x ^ 3 ≤ 6 * Real.exp (x ^ 2) := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hexp_ge

/-- Symmetric-mode estimate at time $t = n$: there exists $C > 0$ such that
$\langle \mathrm{e}^{n A_0}|_{H_{\mathrm{even}}} p_n, p_n \rangle =
\langle \mathrm{e}^{n A_0} p_n, p_n \rangle \le \mathrm{e}^{-n^2} + C \mathrm{e}^{-3 n^2}$ for all
$n \in \mathbb{N}_+$. -/
theorem lemma_reference_even_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+,
      ⟪(S_A0.restrict Heven (fun t _ hx ↦ S_A0_mapsTo_Heven t hx)).realOperator (n : ℝ)
          ⟨p (n : ℕ), p_mem_Heven (n : ℕ)⟩,
        ⟨p (n : ℕ), p_mem_Heven (n : ℕ)⟩⟫_ℝ =
        ⟪S_A0.realOperator (n : ℝ) (p (n : ℕ)), p (n : ℕ)⟫_ℝ ∧
      ⟪S_A0.realOperator (n : ℝ) (p (n : ℕ)), p (n : ℕ)⟫_ℝ ≤
        Real.exp (-(n : ℝ) ^ 2) + C * Real.exp (-3 * (n : ℝ) ^ 2) := by
  have hd : ∀ j, 1 ≤ dSeq j := one_le_dSeq
  have hπ_pos : ∀ j, 0 < piSeq j := piSeq_pos
  let k := kernelFun dSeq piSeq
  let ρ := convResolvent k
  have hconv_lem := lemma_convolution hd hπ_pos hasSum_piSeq summable_dSeq_mul_piSeq
    summable_dSeq_sq_mul_piSeq
  let M : ℝ := k 0 + 1
  have hk0_nn : 0 ≤ k 0 := (hconv_lem.2.2.2.2.1 0 le_rfl).1.trans (hconv_lem.2.2.2.2.1 0 le_rfl).2
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hρ_le_M : ∀ t ≥ 0, 0 ≤ ρ t ∧ ρ t ≤ M := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hconv_lem.2.2.2.2.1 t ht
    exact ⟨h1, h2.trans (by dsimp only [M]; linarith)⟩
  let C : ℝ := 2 * (6 + M) / kappaU
  have hC_pos : 0 < C := by positivity [hM_pos, kappaU_pos]
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hrestrict_eq :
      ⟪(S_A0.restrict Heven (fun t _ hx ↦ S_A0_mapsTo_Heven t hx)).realOperator (n : ℝ)
          ⟨p (n : ℕ), p_mem_Heven (n : ℕ)⟩,
        ⟨p (n : ℕ), p_mem_Heven (n : ℕ)⟩⟫_ℝ =
        ⟪S_A0.realOperator (n : ℝ) (p (n : ℕ)), p (n : ℕ)⟫_ℝ := by
    change ⟪(((S_A0.restrict Heven _).realOperator (n : ℝ) ⟨p (n : ℕ), _⟩ : Heven) : l2Z),
      p (n : ℕ)⟫_ℝ = _
    rw [S_A0.coe_restrict_realOperator_apply]
  refine ⟨hrestrict_eq, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hπn_pos : 0 < Real.sqrt (piSeq (n : ℕ)) := Real.sqrt_pos.mpr (piSeq_pos (n : ℕ))
  have hdSeq_n : dSeq (n : ℕ) = (n : ℝ) := dSeq_of_ne_zero n.ne_zero
  let f : ℝ → ℝ := fun t ↦ (n : ℝ) * Real.exp (-(n : ℝ) * t)
  let y : ℝ → ℝ := fun t ↦ (Real.sqrt (piSeq (n : ℕ)))⁻¹ *
    ⟪S_A0.realOperator t (p (n : ℕ)), Du⟫_ℝ
  have hf_cont : ContinuousOn f (Ici 0) := Continuous.continuousOn (by fun_prop)
  have hy_cont : ContinuousOn y (Ici 0) :=
    continuousOn_const.mul ((S_A0.realOperator_continuousOn_Ici (p (n : ℕ))).inner
      continuousOn_const)
  have hy_volterra : ∀ t ≥ 0, y t = f t + conv k y t := by
    intro t ht
    have hinner : ⟪S_A0.realOperator t (p (n : ℕ)), Du⟫_ℝ =
        ⟪S_negD.toStronglyContinuousSemigroup.realOperator t (p (n : ℕ)) +
          ∫ s in Ioc 0 t, (kappaU⁻¹ * ⟪Du, S_A0.realOperator s (p (n : ℕ))⟫_ℝ) •
            S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du, Du⟫_ℝ :=
      congrArg (fun z : l2Z ↦ ⟪z, Du⟫_ℝ) (S_A0_realOperator_eq_add_integral ht (p (n : ℕ)))
    rw [inner_add_left] at hinner
    have hint_comm : ⟪∫ s in Ioc 0 t, (kappaU⁻¹ * ⟪Du, S_A0.realOperator s (p (n : ℕ))⟫_ℝ) •
          S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du, Du⟫_ℝ =
        ∫ s in Ioc 0 t, (kappaU⁻¹ * ⟪Du, S_A0.realOperator s (p (n : ℕ))⟫_ℝ) *
          ⟪S_negD.toStronglyContinuousSemigroup.realOperator (t - s) Du, Du⟫_ℝ := by
      rw [real_inner_comm]
      change (innerSL ℝ Du) (∫ s in Ioc 0 t, _) = _
      rw [← (innerSL ℝ Du).integral_comp_comm (integrableOn_duhamel_integrand (p (n : ℕ)) t)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [innerSL_apply_apply, real_inner_smul_right]
      rw [real_inner_comm Du]
    rw [hint_comm] at hinner
    have hterm1 : (Real.sqrt (piSeq (n : ℕ)))⁻¹ *
        ⟪S_negD.toStronglyContinuousSemigroup.realOperator t (p (n : ℕ)), Du⟫_ℝ = f t := by
      rw [S_negD_realOperator_p ht (n : ℕ), real_inner_smul_left, real_inner_comm Du (p (n : ℕ)),
        inner_Du_p (n : ℕ), hdSeq_n]
      dsimp only [f]
      field_simp [hπn_pos.ne']
    dsimp only [y]
    rw [hinner, mul_add, hterm1]
    congr 1
    rw [← integral_const_mul, conv_apply, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [k]
    rw [kernelFun_dSeq_piSeq_eq_inner (sub_nonneg.mpr hs.2),
      real_inner_comm (S_A0.realOperator s (p (n : ℕ))) Du]
    ring
  have hy_rep : ∀ t ≥ 0, y t = f t + conv ρ f t :=
    volterra_resolvent_unique_everywhere hd hπ_pos hasSum_piSeq summable_dSeq_mul_piSeq
      summable_dSeq_sq_mul_piSeq (hf_cont.locallyIntegrableOn measurableSet_Ici)
      (hy_cont.locallyIntegrableOn measurableSet_Ici) hy_volterra
  have hf_int_le : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, f s ≤ 1 := by
    intro t ht
    let F : ℝ → ℝ := fun s ↦ -Real.exp (-(n : ℝ) * s)
    have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt F (f s) s := by
      intro s _
      have hlin : HasDerivAt (fun r : ℝ ↦ -(n : ℝ) * r) (-(n : ℝ) * 1) s :=
        (hasDerivAt_id s).const_mul (-(n : ℝ))
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(n : ℝ) * r))
          (Real.exp (-(n : ℝ) * s) * (-(n : ℝ) * 1)) s :=
        Real.hasDerivAt_exp _ |>.comp s hlin
      exact hexp.neg.congr_deriv (by dsimp only [f]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    simp only [F, mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(n : ℝ) * t)]
  have hy_le : ∀ t ≥ 0, y t ≤ (n : ℝ) * Real.exp (-(n : ℝ) * t) + M := by
    intro t ht
    rw [hy_rep t ht]
    have hconv_le : conv ρ f t ≤ M := by
      rw [conv_apply]
      have hρ_cont : ContinuousOn ρ (Ici 0) := hconv_lem.2.1
      have hmaps : MapsTo (fun s : ℝ ↦ t - s) (Icc 0 t) (Ici 0) :=
        fun s hs ↦ mem_Ici.mpr (sub_nonneg.mpr hs.2)
      have hint1 : IntervalIntegrable (fun s ↦ ρ (t - s) * f s) volume 0 t := by
        refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
        exact (hρ_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps).mul
          (hf_cont.mono Icc_subset_Ici_self)
      have hint2 : IntervalIntegrable (fun s ↦ M * f s) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) 0 t
      have hmono : ∫ s in (0 : ℝ)..t, ρ (t - s) * f s ≤ ∫ s in (0 : ℝ)..t, M * f s := by
        refine intervalIntegral.integral_mono_on ht hint1 hint2 fun s hs ↦ ?_
        have hf_nn : 0 ≤ f s := by dsimp only [f]; positivity
        exact mul_le_mul_of_nonneg_right (hρ_le_M (t - s) (sub_nonneg.mpr hs.2)).2 hf_nn
      refine hmono.trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_of_le_one_right hM_pos.le (hf_int_le t ht)
    dsimp only [f]
    linarith
  have hy_nn : ∀ t ≥ 0, 0 ≤ y t := fun t _ ↦ by
    dsimp only [y]
    exact mul_nonneg (inv_nonneg.mpr hπn_pos.le)
      (inner_nonneg_of_nonneg
        (isPositiveOp_S_A0_realOperator t (lp.nonneg_iff.mpr fun k ↦ by
          rw [p_apply_pos n k]; split_ifs <;> positivity)) Du_nonneg)
  have hp_duh : ⟪S_A0.realOperator (n : ℝ) (p (n : ℕ)), p (n : ℕ)⟫_ℝ =
      Real.exp (-(n : ℝ) ^ 2) + ((n : ℝ) * piSeq (n : ℕ) / kappaU) *
        ∫ s in (0 : ℝ)..(n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * y s := by
    have hinner : ⟪S_A0.realOperator (n : ℝ) (p (n : ℕ)), p (n : ℕ)⟫_ℝ =
        ⟪S_negD.toStronglyContinuousSemigroup.realOperator (n : ℝ) (p (n : ℕ)) +
          ∫ s in Ioc 0 (n : ℝ), (kappaU⁻¹ * ⟪Du, S_A0.realOperator s (p (n : ℕ))⟫_ℝ) •
            S_negD.toStronglyContinuousSemigroup.realOperator ((n : ℝ) - s) Du, p (n : ℕ)⟫_ℝ :=
      congrArg (fun z : l2Z ↦ ⟪z, p (n : ℕ)⟫_ℝ)
        (S_A0_realOperator_eq_add_integral hn_pos.le (p (n : ℕ)))
    rw [inner_add_left] at hinner
    have h1 : ⟪S_negD.toStronglyContinuousSemigroup.realOperator (n : ℝ) (p (n : ℕ)),
        p (n : ℕ)⟫_ℝ = Real.exp (-(n : ℝ) ^ 2) := by
      rw [S_negD_realOperator_p hn_pos.le (n : ℕ), real_inner_smul_left,
        real_inner_self_eq_norm_sq, orthonormal_p.1 (n : ℕ), one_pow, mul_one, hdSeq_n]
      congr 1
      ring
    have hint_comm : ⟪∫ s in Ioc 0 (n : ℝ),
          (kappaU⁻¹ * ⟪Du, S_A0.realOperator s (p (n : ℕ))⟫_ℝ) •
            S_negD.toStronglyContinuousSemigroup.realOperator ((n : ℝ) - s) Du, p (n : ℕ)⟫_ℝ =
        ∫ s in Ioc 0 (n : ℝ), (kappaU⁻¹ * ⟪Du, S_A0.realOperator s (p (n : ℕ))⟫_ℝ) *
          ⟪S_negD.toStronglyContinuousSemigroup.realOperator ((n : ℝ) - s) Du, p (n : ℕ)⟫_ℝ := by
      rw [real_inner_comm]
      change (innerSL ℝ (p (n : ℕ))) (∫ s in Ioc 0 (n : ℝ), _) = _
      rw [← (innerSL ℝ (p (n : ℕ))).integral_comp_comm
        (integrableOn_duhamel_integrand (p (n : ℕ)) (n : ℝ))]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [innerSL_apply_apply, real_inner_smul_right]
      rw [real_inner_comm (p (n : ℕ))]
    rw [hinner, h1, hint_comm, ← intervalIntegral.integral_of_le hn_pos.le,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hn_pos.le] at hs
    rw [inner_S_negD_Du_p (sub_nonneg.mpr hs.2) (n : ℕ), hdSeq_n,
      real_inner_comm (S_A0.realOperator s (p (n : ℕ))) Du]
    dsimp only [y]
    have hsq_pi : Real.sqrt (piSeq (n : ℕ)) * Real.sqrt (piSeq (n : ℕ)) = piSeq (n : ℕ) :=
      Real.mul_self_sqrt (piSeq_pos (n : ℕ)).le
    have hrew : piSeq (n : ℕ) * (Real.sqrt (piSeq (n : ℕ)))⁻¹ = Real.sqrt (piSeq (n : ℕ)) := by
      nth_rw 1 [← hsq_pi]
      rw [mul_assoc, mul_inv_cancel₀ hπn_pos.ne', mul_one]
    calc kappaU⁻¹ * ⟪S_A0.realOperator s (p (n : ℕ)), Du⟫_ℝ *
          ((n : ℝ) * Real.sqrt (piSeq (n : ℕ)) * Real.exp (-((n : ℝ) * ((n : ℝ) - s))))
        = ((n : ℝ) * (piSeq (n : ℕ) * (Real.sqrt (piSeq (n : ℕ)))⁻¹) / kappaU) *
            Real.exp (-(n : ℝ) * ((n : ℝ) - s)) *
            ⟪S_A0.realOperator s (p (n : ℕ)), Du⟫_ℝ := by
          rw [hrew, neg_mul]
          ring
      _ = (n : ℝ) * piSeq (n : ℕ) / kappaU *
          (Real.exp (-(n : ℝ) * ((n : ℝ) - s)) *
            ((Real.sqrt (piSeq (n : ℕ)))⁻¹ * ⟪S_A0.realOperator s (p (n : ℕ)), Du⟫_ℝ)) := by
          ring
  have hint_est : ∫ s in (0 : ℝ)..(n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * y s ≤
      (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ 2) + M / (n : ℝ) := by
    have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * y s)
        volume 0 (n : ℝ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hn_pos.le ?_
      exact (Continuous.continuousOn (by fun_prop)).mul (hy_cont.mono Icc_subset_Ici_self)
    let ub : ℝ → ℝ := fun s ↦ (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) +
      M * Real.exp (-(n : ℝ) * ((n : ℝ) - s))
    have hint2 : IntervalIntegrable ub volume 0 (n : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (n : ℝ)
    have hmono : ∫ s in (0 : ℝ)..(n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * y s ≤
        ∫ s in (0 : ℝ)..(n : ℝ), ub s := by
      refine intervalIntegral.integral_mono_on hn_pos.le hint1 hint2 fun s hs ↦ ?_
      have hyle := hy_le s hs.1
      have hmul := mul_le_mul_of_nonneg_left hyle (Real.exp_pos (-(n : ℝ) * ((n : ℝ) - s))).le
      refine hmul.trans_eq ?_
      dsimp only [ub]
      have hexp_prod : Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * Real.exp (-(n : ℝ) * s) =
          Real.exp (-(n : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * ((n : ℝ) * Real.exp (-(n : ℝ) * s) + M)
          = (n : ℝ) * (Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * Real.exp (-(n : ℝ) * s)) +
              M * Real.exp (-(n : ℝ) * ((n : ℝ) - s)) := by ring
        _ = (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) + M * Real.exp (-(n : ℝ) * ((n : ℝ) - s)) := by
            rw [hexp_prod]
    refine hmono.trans ?_
    dsimp only [ub]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 (n : ℝ))
      (Continuous.intervalIntegrable (by fun_prop) 0 (n : ℝ)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hn_pos.le]
    have hd_eq : dWeight (n : ℤ) = (n : ℝ) := dWeight_nat_pos n
    have hint_exp : ∫ s in Ioc 0 (n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) ≤ (n : ℝ)⁻¹ := by
      have heq : ∫ s in Ioc 0 (n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) =
          ∫ s in Ioc 0 (n : ℝ), Real.exp (-(dWeight (n : ℤ) * ((n : ℝ) - s))) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hd_eq, neg_mul]
      rw [heq, integral_exp_neg_dWeight_sub hn_pos.le (n : ℤ), hd_eq, sub_zero]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hn_pos.le)
        (by linarith [Real.exp_pos (-((n : ℝ) * (n : ℝ)))])
    have hmul_M : M * ∫ s in Ioc 0 (n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) ≤ M / (n : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hint_exp hM_pos.le
    have hsq_n : (n : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) ^ 2)) =
        (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ 2) := by ring
    linarith
  have hpi_n : piSeq (n : ℕ) = 2 * Real.exp (-3 * (n : ℝ) ^ 2) := by
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    rw [piSeq_of_ne_zero n.ne_zero, u_apply, uSeq_of_ne_zero hn0, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hp_duh]
  have hsecond : ((n : ℝ) * piSeq (n : ℕ) / kappaU) *
      ∫ s in (0 : ℝ)..(n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * y s ≤
      C * Real.exp (-3 * (n : ℝ) ^ 2) := by
    have hpref_nn : 0 ≤ (n : ℝ) * piSeq (n : ℕ) / kappaU :=
      div_nonneg (mul_nonneg hn_pos.le (piSeq_pos (n : ℕ)).le) kappaU_pos.le
    calc ((n : ℝ) * piSeq (n : ℕ) / kappaU) *
          ∫ s in (0 : ℝ)..(n : ℝ), Real.exp (-(n : ℝ) * ((n : ℝ) - s)) * y s
        ≤ ((n : ℝ) * piSeq (n : ℕ) / kappaU) *
            ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ 2) + M / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_est hpref_nn
      _ = (2 * Real.exp (-3 * (n : ℝ) ^ 2) / kappaU) *
            ((n : ℝ) ^ 3 * Real.exp (-(n : ℝ) ^ 2) + M) := by
          rw [hpi_n]
          field_simp [hn_pos.ne', kappaU_pos.ne']
      _ ≤ (2 * Real.exp (-3 * (n : ℝ) ^ 2) / kappaU) * (6 + M) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_left (cube_mul_exp_neg_sq_le_six (n : ℝ) hn1) M)
            (div_nonneg (by positivity) kappaU_pos.le)
      _ = C * Real.exp (-3 * (n : ℝ) ^ 2) := by
          dsimp only [C]
          ring
  linarith

/-- For all sufficiently large $n \in \mathbb{N}_+$, the off-diagonal matrix entry
$\langle \mathrm{e}^{n A} e_n, e_{-n} \rangle$ is strictly negative, so $\mathrm{e}^{n A}$ is not a
positive operator and $(\mathrm{e}^{t A})_{t \ge 0}$ is not uniformly eventually positive. -/
theorem proposition_failure_of_uniform_eventual_positivity :
    (∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
      ⟪S_A.realOperator (n : ℝ) (e (n : ℤ)), e (-(n : ℤ))⟫_ℝ < 0) ∧
    (∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ¬ IsPositiveOp (S_A.realOperator (n : ℕ))) ∧
    ¬ IsUniformlyEventuallyPositive S_A := by
  obtain ⟨C, hC_pos, hest⟩ := lemma_reference_even_estimate
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt C + 1)
  let N : ℕ+ := ⟨max N₀ 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)⟩
  have hneg_entry : ∀ n : ℕ+, N ≤ n →
      ⟪S_A.realOperator (n : ℝ) (e (n : ℤ)), e (-(n : ℤ))⟫_ℝ < 0 := by
    intro n hn
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [inner_S_A_e_pos_e_neg hn_nn n]
    have hp_le := (hest n).2
    have hexp_shift : Real.exp (-(n : ℝ) ^ 2) + (n : ℝ) ^ 2 * Real.exp (-3 * (n : ℝ) ^ 2) ≤
        Real.exp (-((n : ℝ) - delta n) * (n : ℝ)) := by
      have hrew : Real.exp (-((n : ℝ) - delta n) * (n : ℝ)) =
          Real.exp (-(n : ℝ) ^ 2) * Real.exp (delta n * (n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h1 : 1 + delta n * (n : ℝ) ≤ Real.exp (delta n * (n : ℝ)) := by
        linarith [Real.add_one_le_exp (delta n * (n : ℝ))]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(n : ℝ) ^ 2)).le
      rw [hrew]
      refine le_trans ?_ h2
      rw [mul_add, mul_one, delta_def]
      have hexp3 : Real.exp (-(n : ℝ) ^ 2) * ((n : ℝ) * Real.exp (-2 * (n : ℝ) ^ 2) * (n : ℝ)) =
          (n : ℝ) ^ 2 * Real.exp (-3 * (n : ℝ) ^ 2) := by
        calc Real.exp (-(n : ℝ) ^ 2) * ((n : ℝ) * Real.exp (-2 * (n : ℝ) ^ 2) * (n : ℝ))
            = (n : ℝ) ^ 2 * (Real.exp (-(n : ℝ) ^ 2) * Real.exp (-2 * (n : ℝ) ^ 2)) := by ring
          _ = (n : ℝ) ^ 2 * Real.exp (-3 * (n : ℝ) ^ 2) := by
              rw [← Real.exp_add]
              congr 2
              ring
      rw [hexp3]
    have hn_gt : Real.sqrt C < (n : ℝ) := by
      have h1 : Real.sqrt C + 1 < (N₀ : ℝ) := hN₀
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ 1
      have h3 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hC_lt_sq : C < (n : ℝ) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hn_gt (Real.sqrt_nonneg C) two_ne_zero
      rwa [Real.sq_sqrt hC_pos.le] at hsq
    have hdiff_neg : (C - (n : ℝ) ^ 2) * Real.exp (-3 * (n : ℝ) ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hC_lt_sq) (Real.exp_pos _)
    linarith
  have hnot_pos : ∀ n : ℕ+, N ≤ n → ¬ IsPositiveOp (S_A.realOperator (n : ℕ)) := fun n hn ↦
    not_isPositiveOp_of_inner_neg (e_nonneg (n : ℤ)) (e_nonneg (-(n : ℤ))) (hneg_entry n hn)
  have hnot_unif : ¬ IsUniformlyEventuallyPositive S_A :=
    not_isUniformlyEventuallyPositive_of_not_isPositiveOp_nat fun M ↦
      ⟨max N M, le_max_right N M, hnot_pos (max N M) (le_max_left N M)⟩
  exact ⟨⟨N, hneg_entry⟩, ⟨N, hnot_pos⟩, hnot_unif⟩

end FailureUniformPositivity

/-! ### 4. Main Counterexample Theorem and Resolution of Open Problem 14.1.1 -/

section MainTheorem

/-- Concrete counterexample on $H = \ell^2(\mathbb{Z})$: the real self-adjoint semigroup $S_A$
with strictly positive unit vector $u \in \ell^2(\mathbb{Z})$ has a generator with compact
resolvent, is individually eventually strongly positive with respect to $u$ (hence individually
eventually positive), fails to be positive at time $t = n$ for all sufficiently large
$n \in \mathbb{N}_+$, and is neither uniformly eventually positive nor uniformly eventually
positive with respect to $u \otimes u$. -/
theorem theorem_main_l2Z :
    IsSelfAdjointSemigroup S_A ∧
      IsStrictlyPositive u ∧
      S_A.generator.HasCompactResolvent ∧
      IsIndividuallyEventuallyStronglyPositive S_A u ∧
      IsIndividuallyEventuallyPositive S_A ∧
      (∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ¬ IsPositiveOp (S_A.realOperator (n : ℕ))) ∧
      ¬ IsUniformlyEventuallyPositive S_A ∧
      ¬ IsUniformlyEventuallyPositiveWrt S_A u := by
  obtain ⟨_, ⟨N, hnot_pos⟩, hnot_unif⟩ := proposition_failure_of_uniform_eventual_positivity
  refine ⟨isSelfAdjointSemigroup_S_A, isStrictlyPositive_u, ?_, proposition_individual,
    proposition_individual.isIndividuallyEventuallyPositive u_nonneg, ⟨N, hnot_pos⟩, hnot_unif,
    not_isUniformlyEventuallyPositiveWrt_of_not_isUniformlyEventuallyPositive u_nonneg hnot_unif⟩
  rw [S_A_generator]
  exact hasCompactResolvent_A_op

/-- **Main Theorem**: There exist a real Hilbert lattice $H$, a real self-adjoint $C_0$-semigroup
$(\mathrm{e}^{t A})_{t \ge 0}$ on $H$, and a strictly positive vector $u \in H$ such that:
(i) the generator $A$ has compact resolvent,
(ii) $(\mathrm{e}^{t A})_{t \ge 0}$ is individually eventually strongly positive with respect to
$u$,
(iii) $\mathrm{e}^{n A}$ is not positive for each sufficiently large $n \in \mathbb{N}_+$, and
in particular $(\mathrm{e}^{t A})_{t \ge 0}$ is neither uniformly eventually positive nor uniformly
eventually positive with respect to $u \otimes u$. -/
theorem theorem_main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : Lattice H) (_ : IsOrderedAddMonoid H) (_ : PosSMulMono ℝ H) (_ : HasSolidNorm H)
      (S : StronglyContinuousSemigroup H) (u₀ : H),
      IsSelfAdjointSemigroup S ∧
        IsStrictlyPositive u₀ ∧
        S.generator.HasCompactResolvent ∧
        IsIndividuallyEventuallyStronglyPositive S u₀ ∧
        (∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ¬ IsPositiveOp (S.realOperator (n : ℕ))) ∧
        ¬ IsUniformlyEventuallyPositive S ∧
        ¬ IsUniformlyEventuallyPositiveWrt S u₀ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨hsa, hstrict, hcomp, hstrong, _, hnot_pos, hnot_unif, hnot_wrt⟩ := theorem_main_l2Z
  exact ⟨l2Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S_A, u, hsa, hstrict, hcomp, hstrong, hnot_pos, hnot_unif,
    hnot_wrt⟩

/-- Negative resolution of Open Problem 14.1.1(a,b) in Arora–Glück–Mui (*Eventual Positivity*,
29th Internet Seminar lecture notes, 2026): for real self-adjoint $C_0$-semigroups with compact
resolvent on $\ell^2(\mathbb{Z})$ (an $L^2$-space over the counting measure on $\mathbb{Z}$),
neither individual eventual positivity and uniform eventual positivity nor individual eventual
strong positivity with respect to $u$ and uniform eventual positivity with respect to
$u \otimes u$ are equivalent. -/
theorem corollary_open_problem_14_1_1 :
    (∃ S : StronglyContinuousSemigroup l2Z,
      IsSelfAdjointSemigroup S ∧ S.generator.HasCompactResolvent ∧
        IsIndividuallyEventuallyPositive S ∧ ¬ IsUniformlyEventuallyPositive S) ∧
    (∃ (S : StronglyContinuousSemigroup l2Z) (u₀ : l2Z),
      IsSelfAdjointSemigroup S ∧ S.generator.HasCompactResolvent ∧ IsStrictlyPositive u₀ ∧
        IsIndividuallyEventuallyStronglyPositive S u₀ ∧
        ¬ IsUniformlyEventuallyPositiveWrt S u₀) := by
  obtain ⟨hsa, hstrict, hcomp, hstrong, hind, _, hnot_unif, hnot_wrt⟩ := theorem_main_l2Z
  exact ⟨⟨S_A, hsa, hcomp, hind, hnot_unif⟩, ⟨S_A, u, hsa, hcomp, hstrict, hstrong, hnot_wrt⟩⟩

end MainTheorem

end Papers.arxiv_2609_00425

end
