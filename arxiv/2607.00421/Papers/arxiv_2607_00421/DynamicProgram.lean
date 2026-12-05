module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Behavioral Dynamic Program, Value Functions, and Rigorous Reduction Bound

This module formalizes Section 3 ("Behavioral Optimization"), Appendix A ("Derivation of
$V_k(a)$"), Remark `\ref{rem:tau0}`, Eq. `\eqref{eq:foc}`, and Lemma `\ref{lem:delta}`
("Rigorous reduction bound") of Fabio Sanchez, *"When Self-Protection Backfires: Adaptive Contact
Behavior Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse"*
(`arXiv:2607.00421v1`):

1. **Contact flow utility and strong concavity**: `flowUtility`, `addictedDisutility`,
   `susceptibleStaticUtility`, `reformedStaticUtility`, static optimality
   `isMaxOn_flowUtility_staticOpt`, and global strong concavity on `[0, b^s / 2]` with modulus
   `flowUtilityStrongConcavity` (`\kappa_u`).
2. **Addicted continuation value (`\eqref{eq:Vi}`, Appendix `\ref{app:Vi}`)**: `recoveryProb`,
   `addictedValue` defined via the one-step Markov recovery recurrence, and
   `addictedValue_eq_closedForm` establishing the closed-form geometric difference formula.
3. **Susceptible Bellman dynamic program (`\eqref{eq:bellman}`, `\eqref{eq:Pa}`,
   `\eqref{eq:foc}`)**: `addictionProb`, `bellmanObj`, `susceptibleValue`, `optimalContact`,
   existence of maximizers `exists_isMaxOn_bellmanObj`, value-gap bounds
   `susceptibleValue_sub_addictedValue_le` and `addictedValue_lt_susceptibleValue`, interior
   positivity `optimalContact_pos_of_gammau_lt_one`, first-order optimality condition
   `bellman_foc_eq_zero`, and zero-horizon limit `optimalContact_zero`.
4. **Rigorous reduction bound (Lemma `\ref{lem:delta}`)**: `valueDiffUpperBound` ($K_{\max}$),
   `addictionProbIntervalLipschitz` ($L_p$), `contactReduction_le`, and strict variant
   `contactReduction_lt`.

## Main declarations

- `Papers.arxiv_2607_00421.flowUtility`, `Papers.arxiv_2607_00421.addictedDisutility`,
  `Papers.arxiv_2607_00421.isMaxOn_flowUtility_staticOpt`,
  `Papers.arxiv_2607_00421.flowUtilityStrongConcavity`
- `Papers.arxiv_2607_00421.recoveryProb`, `Papers.arxiv_2607_00421.addictedValue`,
  `Papers.arxiv_2607_00421.addictedValue_eq_closedForm`
- `Papers.arxiv_2607_00421.addictionProb`, `Papers.arxiv_2607_00421.bellmanObj`,
  `Papers.arxiv_2607_00421.susceptibleValue`, `Papers.arxiv_2607_00421.optimalContact`,
  `Papers.arxiv_2607_00421.bellman_foc_eq_zero`,
  `Papers.arxiv_2607_00421.optimalContact_zero`
- `Papers.arxiv_2607_00421.valueDiffUpperBound`,
  `Papers.arxiv_2607_00421.addictionProbIntervalLipschitz`,
  `Papers.arxiv_2607_00421.addictionProbLipschitzBound`,
  `Papers.arxiv_2607_00421.contactReduction_le`,
  `Papers.arxiv_2607_00421.contactReduction_lt`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Section 3.1, Eq. `\label{eq:utility}`, `\label{eq:staticopt}`: `flowUtility`,
    `addictedDisutility`, `isMaxOn_flowUtility_staticOpt`, `flowUtilityStrongConcavity`.
  - Section 3.2 & Appendix `\label{app:Vi}`, Eq. `\label{eq:Vi}`: `recoveryProb`,
    `addictedValue`, `addictedValue_succ`, `addictedValue_eq_closedForm`.
  - Section 3.3, Eq. `\label{eq:bellman}`, `\label{eq:Pa}`: `addictionProb`, `bellmanObj`,
    `susceptibleValue`, `optimalContact`, `exists_isMaxOn_bellmanObj`.
  - Section 3.4, Eq. `\label{eq:foc}`, Remark `\label{rem:tau0}`: `bellman_foc_eq_zero`,
    `optimalContact_zero`.
  - Lemma `\label{lem:delta}`, Eq. `\label{eq:Deltabound}`: `valueDiffUpperBound`,
    `addictionProbIntervalLipschitz`, `contactReduction_le`, `contactReduction_lt`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-! ### Contact flow utility and strong concavity -/

/-- Contact flow utility `u^h(C) = (b^h C - C²) ^ γ_u - a^h`. -/
def flowUtility (b aConst γu C : ℝ) : ℝ :=
  (b * C - C ^ 2) ^ γu - aConst

/-- Definitional expansion of `flowUtility`. -/
lemma flowUtility_def (b aConst γu C : ℝ) :
    flowUtility b aConst γu C = (b * C - C ^ 2) ^ γu - aConst :=
  rfl

/-- Normalized addicted state disutility `a^a = (b^a / 2) ^ (2 γ_u)` ensuring `u^a(C^{a*}) = 0`. -/
def addictedDisutility (q : BehavioralParams) : ℝ :=
  (q.ba * (q.ba / 2) - (q.ba / 2) ^ 2) ^ q.γu

/-- Definitional expansion of `addictedDisutility`. -/
lemma addictedDisutility_def (q : BehavioralParams) :
    addictedDisutility q = (q.ba * (q.ba / 2) - (q.ba / 2) ^ 2) ^ q.γu :=
  rfl

lemma flowUtility_addicted_staticOpt_eq_zero (q : BehavioralParams) :
    flowUtility q.ba (addictedDisutility q) q.γu (staticAddictedContact q) = 0 := by
  rw [flowUtility_def, addictedDisutility_def, staticAddictedContact_def, sub_self]

/-- Flow utility of a susceptible at static optimum `c₀ = b^s / 2`. -/
def susceptibleStaticUtility (q : BehavioralParams) : ℝ :=
  flowUtility q.bs 0 q.γu (staticSusceptibleContact q)

/-- Flow utility of a reformed individual at static optimum `C^{r*} = b^r / 2`. -/
def reformedStaticUtility (q : BehavioralParams) : ℝ :=
  flowUtility q.br 0 q.γu (staticReformedContact q)

lemma susceptibleStaticUtility_def (q : BehavioralParams) :
    susceptibleStaticUtility q = flowUtility q.bs 0 q.γu (staticSusceptibleContact q) := rfl

lemma reformedStaticUtility_def (q : BehavioralParams) :
    reformedStaticUtility q = flowUtility q.br 0 q.γu (staticReformedContact q) := rfl

lemma reformedStaticUtility_eq_susceptible {q : BehavioralParams} (hq : q.IsAdmissible) :
    reformedStaticUtility q = susceptibleStaticUtility q := by
  rw [reformedStaticUtility_def, susceptibleStaticUtility_def, staticReformedContact_eq hq,
    hq.br_eq_bs]

lemma susceptibleStaticUtility_pos {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 < susceptibleStaticUtility q := by
  rw [susceptibleStaticUtility_def, flowUtility_def, staticSusceptibleContact_def, sub_zero]
  have hbase : 0 < q.bs * (q.bs / 2) - (q.bs / 2) ^ 2 := by
    have hbs : 0 < q.bs := hq.bs_pos
    nlinarith
  exact Real.rpow_pos_of_pos hbase q.γu

lemma quadKernel_nonneg_of_mem_Icc {b C : ℝ} (hC : C ∈ Set.Icc 0 b) :
    0 ≤ b * C - C ^ 2 := by
  calc
    0 ≤ C * (b - C) := mul_nonneg hC.1 (sub_nonneg.mpr hC.2)
    _ = b * C - C ^ 2 := by ring

lemma quadKernel_pos_of_mem_Ioo {b C : ℝ} (hC : C ∈ Set.Ioo 0 b) :
    0 < b * C - C ^ 2 := by
  calc
    0 < C * (b - C) := mul_pos hC.1 (sub_pos.mpr hC.2)
    _ = b * C - C ^ 2 := by ring

/-- Static contact optimality `C^{h*} = b^h / 2` maximizes `u^h(C)` on `[0, b^h]`. -/
theorem isMaxOn_flowUtility_staticOpt {b aConst γu : ℝ} (hγ : 0 < γu) :
    IsMaxOn (flowUtility b aConst γu) (Set.Icc 0 b) (b / 2) := by
  intro C hC
  change flowUtility b aConst γu C ≤ flowUtility b aConst γu (b / 2)
  rw [flowUtility_def, flowUtility_def]
  refine sub_le_sub_right ?_ aConst
  refine Real.rpow_le_rpow (quadKernel_nonneg_of_mem_Icc hC) ?_ hγ.le
  have hsq : 0 ≤ (C - b / 2) ^ 2 := sq_nonneg (C - b / 2)
  linarith

lemma continuousOn_flowUtility {b aConst γu : ℝ} (hγ : 0 < γu) :
    ContinuousOn (flowUtility b aConst γu) (Set.Icc 0 b) := by
  refine ContinuousOn.sub ?_ continuousOn_const
  refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hγ.le
  exact ((continuous_const.mul continuous_id).sub (continuous_id.pow 2)).continuousOn

private lemma hasDerivAt_quadKernel (b C : ℝ) :
    HasDerivAt (fun c : ℝ ↦ b * c - c ^ 2) (b - 2 * C) C := by
  have h := ((hasDerivAt_id C).const_mul b).sub ((hasDerivAt_id C).pow 2)
  have hfun : (fun c : ℝ ↦ b * c - c ^ 2) = (fun y ↦ b * id y) - id ^ 2 := by
    ext y
    simp
  rw [hfun]
  exact h.congr_deriv (by simp [id_eq])

/-- First derivative of `flowUtility b aConst γu` on the open interval `(0, b)`. -/
theorem hasDerivAt_flowUtility {b aConst γu C : ℝ} (hC : C ∈ Set.Ioo 0 b) :
    HasDerivAt (flowUtility b aConst γu)
      (γu * (b * C - C ^ 2) ^ (γu - 1) * (b - 2 * C)) C := by
  have hpos : 0 < b * C - C ^ 2 := quadKernel_pos_of_mem_Ioo hC
  have hrpow : HasDerivAt (fun c : ℝ ↦ (b * c - c ^ 2) ^ γu)
      ((b - 2 * C) * γu * (b * C - C ^ 2) ^ (γu - 1)) C :=
    (hasDerivAt_quadKernel b C).rpow_const (Or.inl hpos.ne')
  exact (hrpow.sub_const aConst).congr_deriv (by ring)

/-- Second derivative of `flowUtility b aConst γu` on `(0, b)`. -/
theorem hasDerivAt_flowUtilityDeriv {b γu C : ℝ} (hC : C ∈ Set.Ioo 0 b) :
    HasDerivAt (fun c : ℝ ↦ γu * (b * c - c ^ 2) ^ (γu - 1) * (b - 2 * c))
      (γu * (γu - 1) * (b * C - C ^ 2) ^ (γu - 2) * (b - 2 * C) ^ 2 -
        2 * γu * (b * C - C ^ 2) ^ (γu - 1)) C := by
  have hpos : 0 < b * C - C ^ 2 := quadKernel_pos_of_mem_Ioo hC
  have hrpow : HasDerivAt (fun c : ℝ ↦ (b * c - c ^ 2) ^ (γu - 1))
      ((b - 2 * C) * (γu - 1) * (b * C - C ^ 2) ^ (γu - 1 - 1)) C :=
    (hasDerivAt_quadKernel b C).rpow_const (Or.inl hpos.ne')
  have hlin : HasDerivAt (fun c : ℝ ↦ b - 2 * c) (-2) C := by
    have h := (hasDerivAt_const C b).sub ((hasDerivAt_id C).const_mul 2)
    have hfun : (fun c : ℝ ↦ b - 2 * c) = (fun _ : ℝ ↦ b) - fun y ↦ 2 * id y := by
      ext y
      simp
    rw [hfun]
    exact h.congr_deriv (by ring)
  have hmul := (hrpow.const_mul γu).mul hlin
  have hfun : (fun c : ℝ ↦ γu * (b * c - c ^ 2) ^ (γu - 1) * (b - 2 * c)) =
      (fun y ↦ γu * (b * y - y ^ 2) ^ (γu - 1)) * fun c ↦ b - 2 * c := by
    ext y
    simp [mul_assoc]
  rw [hfun]
  exact hmul.congr_deriv (by ring_nf)

/-- Global strong-concavity modulus `κ_u = 2 γ_u (b^s / 2) ^ (2 γ_u - 2)` of `u^s` on
`(0, b^s / 2]`. -/
def flowUtilityStrongConcavity (q : BehavioralParams) : ℝ :=
  2 * q.γu * (staticSusceptibleContact q) ^ (2 * q.γu - 2)

lemma flowUtilityStrongConcavity_def (q : BehavioralParams) :
    flowUtilityStrongConcavity q = 2 * q.γu * (staticSusceptibleContact q) ^ (2 * q.γu - 2) :=
  rfl

lemma flowUtilityStrongConcavity_pos {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 < flowUtilityStrongConcavity q :=
  mul_pos (mul_pos two_pos hq.gammau_pos)
    (Real.rpow_pos_of_pos (staticSusceptibleContact_pos hq) _)

/-- Lower bound on `-u^s''(C)` for all `C ∈ (0, b^s / 2]`: `-u^s''(C) ≥ κ_u`. -/
lemma flowUtilityStrongConcavity_le_neg_secondDeriv {q : BehavioralParams} (hq : q.IsAdmissible)
    {C : ℝ} (hC0 : 0 < C) (hC1 : C ≤ staticSusceptibleContact q) :
    flowUtilityStrongConcavity q ≤
      -(q.γu * (q.γu - 1) * (q.bs * C - C ^ 2) ^ (q.γu - 2) * (q.bs - 2 * C) ^ 2 -
        2 * q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1)) := by
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hC_lt : C < q.bs := by
    have : c0 < q.bs := by dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos]
    exact hC1.trans_lt this
  have hquad_pos : 0 < q.bs * C - C ^ 2 := quadKernel_pos_of_mem_Ioo ⟨hC0, hC_lt⟩
  have hquad_le : q.bs * C - C ^ 2 ≤ c0 ^ 2 := by
    have hsq : 0 ≤ (C - c0) ^ 2 := sq_nonneg (C - c0)
    have hc0_eq : q.bs = 2 * c0 := by dsimp [c0]; rw [staticSusceptibleContact_def]; ring
    rw [hc0_eq]
    linarith
  have hterm1 : q.γu * (q.γu - 1) * (q.bs * C - C ^ 2) ^ (q.γu - 2) * (q.bs - 2 * C) ^ 2 ≤ 0 := by
    have h1 : q.γu * (q.γu - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq.gammau_pos.le (sub_nonpos.mpr hq.gammau_le_one)
    have h2 : 0 ≤ (q.bs * C - C ^ 2) ^ (q.γu - 2) := Real.rpow_nonneg hquad_pos.le _
    have h3 : 0 ≤ (q.bs - 2 * C) ^ 2 := sq_nonneg _
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) h3
  have hrpow_ge : c0 ^ (2 * q.γu - 2) ≤ (q.bs * C - C ^ 2) ^ (q.γu - 1) := by
    have hpow_eq : (c0 ^ 2) ^ (q.γu - 1) = c0 ^ (2 * q.γu - 2) := by
      rw [← Real.rpow_natCast c0 2, ← Real.rpow_mul hc0_pos.le]
      congr 1
      ring
    rw [← hpow_eq]
    exact Real.rpow_le_rpow_of_nonpos hquad_pos hquad_le (sub_nonpos.mpr hq.gammau_le_one)
  have hterm2 : flowUtilityStrongConcavity q ≤ 2 * q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1) := by
    rw [flowUtilityStrongConcavity_def]
    exact mul_le_mul_of_nonneg_left hrpow_ge (mul_nonneg two_pos.le hq.gammau_pos.le)
  linarith

/-- Strong concavity quadratic gap for `u^s` on `[0, b^s / 2]`:
`u^s(c₀) - u^s(C) ≥ (κ_u / 2) (c₀ - C)²` for every `C ∈ [0, c₀]`. -/
theorem flowUtility_quadratic_gap {q : BehavioralParams} (hq : q.IsAdmissible) (aConst : ℝ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ staticSusceptibleContact q) :
    flowUtilityStrongConcavity q / 2 * (staticSusceptibleContact q - C) ^ 2 ≤
      flowUtility q.bs aConst q.γu (staticSusceptibleContact q) -
        flowUtility q.bs aConst q.γu C := by
  set c0 := staticSusceptibleContact q
  set ku := flowUtilityStrongConcavity q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  let h : ℝ → ℝ := fun x ↦ flowUtility q.bs aConst q.γu x + ku / 2 * (c0 - x) ^ 2
  have hsub_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ c0 - y) (-1) x := by
    intro x
    have h1 := (hasDerivAt_const x c0).sub (hasDerivAt_id x)
    have hfun : (fun y : ℝ ↦ c0 - y) = (fun _ : ℝ ↦ c0) - id := by
      ext y
      simp
    rw [hfun]
    exact h1.congr_deriv (by ring)
  have hquad_term : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ku / 2 * (c0 - y) ^ 2) (-ku * (c0 - x)) x :=
    fun x ↦ (((hsub_deriv x).pow 2).const_mul (ku / 2)).congr_deriv (by ring)
  have hderiv : ∀ x ∈ Set.Ioo 0 q.bs,
      HasDerivAt h
        (q.γu * (q.bs * x - x ^ 2) ^ (q.γu - 1) * (q.bs - 2 * x) - ku * (c0 - x)) x := by
    intro x hx
    have h1 := hasDerivAt_flowUtility (b := q.bs) (aConst := aConst) (γu := q.γu) hx
    exact (h1.add (hquad_term x)).congr_deriv (by ring)
  have hmono_eps : ∀ ε : ℝ, 0 < ε → ε ≤ c0 → h ε ≤ h c0 := by
    intro ε hε0 hε1
    have hsub : Set.Icc ε c0 ⊆ Set.Ioo 0 q.bs := fun x hx ↦
      ⟨hε0.trans_le hx.1, hx.2.trans_lt
        (by dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
    let h' : ℝ → ℝ := fun x ↦
      q.γu * (q.bs * x - x ^ 2) ^ (q.γu - 1) * (q.bs - 2 * x) - ku * (c0 - x)
    have hderiv2 : ∀ x ∈ Set.Ioo 0 q.bs,
        HasDerivAt h'
          (q.γu * (q.γu - 1) * (q.bs * x - x ^ 2) ^ (q.γu - 2) * (q.bs - 2 * x) ^ 2 -
            2 * q.γu * (q.bs * x - x ^ 2) ^ (q.γu - 1) + ku) x := fun x hx ↦
      ((hasDerivAt_flowUtilityDeriv (b := q.bs) (γu := q.γu) hx).sub
        ((hsub_deriv x).const_mul ku)).congr_deriv (by ring)
    have hanti : AntitoneOn h' (Set.Icc ε c0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ε c0)
      · exact fun x hx ↦ (hderiv2 x (hsub hx)).continuousAt.continuousWithinAt
      · exact fun x hx ↦
          (hderiv2 x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc ε c0 := interior_subset hx
        rw [(hderiv2 x (hsub hx')).deriv]
        have hbound := flowUtilityStrongConcavity_le_neg_secondDeriv hq
          (hε0.trans_le hx'.1) hx'.2
        dsimp [ku]
        linarith
    have hmono : MonotoneOn h (Set.Icc ε c0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ε c0)
      · exact fun x hx ↦ (hderiv x (hsub hx)).continuousAt.continuousWithinAt
      · exact fun x hx ↦
          (hderiv x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc ε c0 := interior_subset hx
        rw [(hderiv x (hsub hx')).deriv]
        have hc0_mem : c0 ∈ Set.Icc ε c0 := ⟨hε1, le_rfl⟩
        have hle := hanti hx' hc0_mem hx'.2
        have hc0_val : h' c0 = 0 := by
          dsimp [h', c0]
          rw [staticSusceptibleContact_def]
          ring
        linarith
    exact hmono ⟨le_rfl, hε1⟩ ⟨hε1, le_rfl⟩ hε1
  have hC_le_hc0 : h C ≤ h c0 := by
    by_cases hC_pos : 0 < C
    · exact hmono_eps C hC_pos hC1
    · have hC_zero : C = 0 := le_antisymm (not_lt.mp hC_pos) hC0
      subst hC_zero
      have hcont : ContinuousOn h (Set.Icc 0 c0) := by
        have h1 : ContinuousOn (flowUtility q.bs aConst q.γu) (Set.Icc 0 c0) :=
          (continuousOn_flowUtility hq.gammau_pos).mono fun x hx ↦
            ⟨hx.1, hx.2.trans
              (by dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
        have h2 : ContinuousOn (fun x : ℝ ↦ ku / 2 * (c0 - x) ^ 2) (Set.Icc 0 c0) :=
          (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
        exact h1.add h2
      have hseq_tend : Tendsto (fun n : ℕ ↦ min c0 (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hmin : Tendsto (fun n : ℕ ↦ min c0 (1 / ((n : ℝ) + 1))) atTop (𝓝 (min c0 0)) :=
          tendsto_const_nhds.min h1
        simpa [min_eq_right hc0_pos.le] using hmin
      have hmem_seq : ∀ n : ℕ, min c0 (1 / ((n : ℝ) + 1)) ∈ Set.Icc 0 c0 := fun n ↦
        ⟨le_min hc0_pos.le (by positivity), min_le_left _ _⟩
      have hlim : Tendsto (fun n : ℕ ↦ h (min c0 (1 / ((n : ℝ) + 1)))) atTop (𝓝 (h 0)) :=
        (hcont 0 ⟨le_rfl, hc0_pos.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
            (Eventually.of_forall hmem_seq))
      exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
        hmono_eps _ (lt_min hc0_pos (by positivity)) (min_le_left _ _))
  have hc0_simp : h c0 = flowUtility q.bs aConst q.γu c0 := by
    simp [h]
  dsimp [h] at hC_le_hc0
  linarith

/-! ### Value of being addicted (`\eqref{eq:Vi}` and Appendix `\ref{app:Vi}`) -/

/-- Per-period exogenous recovery probability `P^r = 1 - exp(-γ)` for an addicted individual. -/
def recoveryProb (p : EpidemiologicalParams) : ℝ :=
  1 - Real.exp (-p.γ)

lemma recoveryProb_def (p : EpidemiologicalParams) :
    recoveryProb p = 1 - Real.exp (-p.γ) := rfl

lemma recoveryProb_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    0 < recoveryProb p := by
  rw [recoveryProb_def, sub_pos, Real.exp_lt_one_iff]
  linarith [hp.gamma_pos]

lemma recoveryProb_lt_one (p : EpidemiologicalParams) :
    recoveryProb p < 1 := by
  rw [recoveryProb_def]
  linarith [Real.exp_pos (-p.γ)]

/-- Discounted stream of reformed utility `V_k(r) = u^r(C^{r*}) (1 - δ^k) / (1 - δ)` over `k`
remaining periods. -/
def reformedStreamValue (q : BehavioralParams) (k : ℕ) : ℝ :=
  reformedStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ))

lemma reformedStreamValue_def (q : BehavioralParams) (k : ℕ) :
    reformedStreamValue q k = reformedStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) := rfl

/-- Value `V_k(a)` of being addicted with `k` periods remaining in the planning horizon, defined by
the absorbing-recovery Bellman recurrence `V₀(a) = 0`,
`V_{k+1}(a) = δ [(1 - P^r) V_k(a) + P^r V_k(r)]`. -/
def addictedValue (p : EpidemiologicalParams) (q : BehavioralParams) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    q.δ * ((1 - recoveryProb p) * addictedValue p q k +
      recoveryProb p * reformedStreamValue q k)

@[simp, grind =]
lemma addictedValue_zero (p : EpidemiologicalParams) (q : BehavioralParams) :
    addictedValue p q 0 = 0 := rfl

@[simp, grind =]
lemma addictedValue_succ (p : EpidemiologicalParams) (q : BehavioralParams) (k : ℕ) :
    addictedValue p q (k + 1) =
      q.δ * ((1 - recoveryProb p) * addictedValue p q k +
        recoveryProb p * reformedStreamValue q k) := rfl

/-- **Closed form for `V_k(a)`**: solves the one-step Markov recovery recurrence to give
`V_k(a) = u^r(C^{r*}) [(1 - δ^k)/(1 - δ) - (1 - (δ(1 - P^r))^k)/(1 - δ(1 - P^r))]`. -/
theorem addictedValue_eq_closedForm {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (k : ℕ) :
    addictedValue p q k =
      reformedStaticUtility q *
        ((1 - q.δ ^ k) / (1 - q.δ) -
          (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p))) := by
  have h1d : 1 - q.δ ≠ 0 := sub_ne_zero.mpr hq.delta_lt_one.ne'
  set pr := recoveryProb p
  have hpr_pos : 0 < pr := recoveryProb_pos hp
  have hpr_lt : pr < 1 := recoveryProb_lt_one p
  have hdq_lt : q.δ * (1 - pr) < 1 := by
    have : q.δ * (1 - pr) ≤ q.δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hq.delta_pos.le
    linarith [hq.delta_lt_one]
  have h1dq : 1 - q.δ * (1 - pr) ≠ 0 := sub_ne_zero.mpr hdq_lt.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [addictedValue_succ, ih, reformedStreamValue_def]
    change q.δ * ((1 - pr) * (reformedStaticUtility q *
        ((1 - q.δ ^ k) / (1 - q.δ) - (1 - (q.δ * (1 - pr)) ^ k) / (1 - q.δ * (1 - pr)))) +
      pr * (reformedStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)))) =
      reformedStaticUtility q *
        ((1 - q.δ ^ (k + 1)) / (1 - q.δ) -
          (1 - (q.δ * (1 - pr)) ^ (k + 1)) / (1 - q.δ * (1 - pr)))
    field_simp [h1d, h1dq]
    ring

lemma addictedValue_nonneg {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (k : ℕ) :
    0 ≤ addictedValue p q k := by
  have hur : 0 < reformedStaticUtility q := by
    rw [reformedStaticUtility_eq_susceptible hq]
    exact susceptibleStaticUtility_pos hq
  have hpr_pos : 0 < recoveryProb p := recoveryProb_pos hp
  have hpr_lt : recoveryProb p < 1 := recoveryProb_lt_one p
  induction k with
  | zero => simp
  | succ k ih =>
    rw [addictedValue_succ]
    have hr : 0 ≤ reformedStreamValue q k := by
      rw [reformedStreamValue_def]
      exact mul_nonneg hur.le (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq.delta_pos.le
        hq.delta_lt_one.le)) (sub_nonneg.mpr hq.delta_lt_one.le))
    exact mul_nonneg hq.delta_pos.le
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hpr_lt.le) ih) (mul_nonneg hpr_pos.le hr))

private lemma delta_mul_one_sub_recoveryProb_bounds {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 ≤ q.δ * (1 - recoveryProb p) ∧ q.δ * (1 - recoveryProb p) < 1 := by
  have hpr_pos : 0 < recoveryProb p := recoveryProb_pos hp
  have hpr_lt : recoveryProb p < 1 := recoveryProb_lt_one p
  have hdq_nonneg : 0 ≤ q.δ * (1 - recoveryProb p) :=
    mul_nonneg hq.delta_pos.le (sub_nonneg.mpr hpr_lt.le)
  have hdq_lt : q.δ * (1 - recoveryProb p) < 1 := by
    have : q.δ * (1 - recoveryProb p) ≤ q.δ * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 hpr_pos.le) hq.delta_pos.le
    linarith [hq.delta_lt_one]
  exact ⟨hdq_nonneg, hdq_lt⟩

lemma addictedValue_le_reformedStreamValue {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (k : ℕ) :
    addictedValue p q k ≤ reformedStreamValue q k := by
  rw [addictedValue_eq_closedForm hp hq, reformedStreamValue_def]
  have hur : 0 ≤ reformedStaticUtility q := by
    rw [reformedStaticUtility_eq_susceptible hq]
    exact (susceptibleStaticUtility_pos hq).le
  obtain ⟨hdq_nonneg, hdq_lt⟩ := delta_mul_one_sub_recoveryProb_bounds hp hq
  have hsub_nonneg : 0 ≤ (1 - (q.δ * (1 - recoveryProb p)) ^ k) /
      (1 - q.δ * (1 - recoveryProb p)) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hdq_nonneg hdq_lt.le)) (sub_pos.mpr hdq_lt).le
  nlinarith

private lemma reformedStreamValue_sub_addictedValue_le {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) (k : ℕ) :
    reformedStreamValue q k - addictedValue p q k ≤
      susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p)) := by
  have hus_pos : 0 < susceptibleStaticUtility q := susceptibleStaticUtility_pos hq
  rw [addictedValue_eq_closedForm hp hq k, reformedStreamValue_def,
    reformedStaticUtility_eq_susceptible hq]
  obtain ⟨hdq_nonneg, hdq_lt⟩ := delta_mul_one_sub_recoveryProb_bounds hp hq
  have hnum_le : 1 - (q.δ * (1 - recoveryProb p)) ^ k ≤ 1 := by
    linarith [pow_nonneg hdq_nonneg k]
  have hdiv_le : (1 - (q.δ * (1 - recoveryProb p)) ^ k) /
      (1 - q.δ * (1 - recoveryProb p)) ≤ 1 / (1 - q.δ * (1 - recoveryProb p)) :=
    div_le_div_of_nonneg_right hnum_le (sub_pos.mpr hdq_lt).le
  calc
    susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
        susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
          (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))
        = susceptibleStaticUtility q * ((1 - (q.δ * (1 - recoveryProb p)) ^ k) /
            (1 - q.δ * (1 - recoveryProb p))) := by ring
    _ ≤ susceptibleStaticUtility q * (1 / (1 - q.δ * (1 - recoveryProb p))) :=
        mul_le_mul_of_nonneg_left hdiv_le hus_pos.le
    _ = susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p)) := by ring

/-! ### Susceptible dynamic program (`\eqref{eq:bellman}`, `\eqref{eq:Pa}`, `\eqref{eq:foc}`) -/

/-- Per-period probability `P^a(C^s) = 1 - exp(-λ(C^s; s, a, s̃))` of becoming addicted. -/
def addictionProb (p : EpidemiologicalParams) (q : BehavioralParams) (Cs s a st : ℝ) : ℝ :=
  1 - Real.exp (-forceOfAddiction p q Cs s a st)

lemma addictionProb_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (Cs s a st : ℝ) :
    addictionProb p q Cs s a st = 1 - Real.exp (-forceOfAddiction p q Cs s a st) := rfl

lemma forceOfAddiction_nonneg {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {Cs s a st : ℝ}
    (hCs : 0 ≤ Cs) (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) :
    0 ≤ forceOfAddiction p q Cs s a st := by
  rw [forceOfAddiction_def, bioTransmissibility_def, mixingRate_def]
  have h1 : 0 ≤ p.β / staticAddictedContact q :=
    div_nonneg hp.beta_pos.le (staticAddictedContact_pos hq).le
  have h2 : 0 ≤ reducingFn p st := (reducingFn_pos hp hst).le
  have h3 : 0 ≤ meanContact q s a st Cs := by
    rw [meanContact_def]
    exact add_nonneg (add_nonneg (mul_nonneg hs hCs)
      (mul_nonneg ha (staticAddictedContact_pos hq).le))
      (mul_nonneg hst
        (by rw [staticReformedContact_eq hq]; exact (staticSusceptibleContact_pos hq).le))
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) ha)
    (div_nonneg (mul_nonneg hCs (staticAddictedContact_pos hq).le) h3)

lemma addictionProb_nonneg {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {Cs s a st : ℝ}
    (hCs : 0 ≤ Cs) (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) :
    0 ≤ addictionProb p q Cs s a st := by
  rw [addictionProb_def, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  exact forceOfAddiction_nonneg hp hq hCs hs ha hst

lemma addictionProb_lt_one (p : EpidemiologicalParams) (q : BehavioralParams)
    (Cs s a st : ℝ) :
    addictionProb p q Cs s a st < 1 := by
  rw [addictionProb_def]
  linarith [Real.exp_pos (-forceOfAddiction p q Cs s a st)]

/-- Derivative of `C^s ↦ P^a(C^s; s, a, s̃)` with respect to `C^s`. -/
theorem hasDerivAt_addictionProb (p : EpidemiologicalParams) {q : BehavioralParams}
    (hq : q.IsAdmissible) {Cs s a st : ℝ} (hmean : meanContact q s a st Cs ≠ 0) :
    HasDerivAt (fun c ↦ addictionProb p q c s a st)
      (Real.exp (-forceOfAddiction p q Cs s a st) *
        (p.β * reducingFn p st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) /
            (meanContact q s a st Cs) ^ 2)) Cs := by
  have hm := hasDerivAt_mixingFactor q hmean
  have hlam : HasDerivAt (fun c ↦ forceOfAddiction p q c s a st)
      (p.β * reducingFn p st * a *
        ((a * staticAddictedContact q + st * staticReformedContact q) /
          (meanContact q s a st Cs) ^ 2)) Cs := by
    have hfun : (fun c ↦ forceOfAddiction p q c s a st) =
        fun c ↦ p.β * reducingFn p st * a * mixingFactor q c s a st := by
      ext c
      exact forceOfAddiction_eq_classical_mul_mixingFactor p hq c s a st
    rw [hfun]
    exact hm.const_mul (p.β * reducingFn p st * a)
  have hexp := hlam.neg.exp
  have hpa : HasDerivAt (fun c ↦ addictionProb p q c s a st)
      (-(Real.exp (-forceOfAddiction p q Cs s a st) *
        -(p.β * reducingFn p st * a *
          ((a * staticAddictedContact q + st * staticReformedContact q) /
            (meanContact q s a st Cs) ^ 2)))) Cs := by
    have h1 := (hasDerivAt_const Cs (1 : ℝ)).sub hexp
    have hfun : (fun c ↦ addictionProb p q c s a st) =
        (fun _ : ℝ ↦ (1 : ℝ)) -
          fun x ↦ Real.exp ((-fun c ↦ forceOfAddiction p q c s a st) x) := by
      ext c
      simp [addictionProb_def]
    rw [hfun]
    exact h1.congr_deriv (by dsimp; ring)
  exact hpa.congr_deriv (by ring)

/-- Local Lipschitz constant `L_p(cLow)` of `C^s ↦ P^a(C^s)` on `[cLow, b^s / 2]`, attained at
the lower endpoint `cLow` since `∂λ/∂C^s` and `exp(-λ)` are both decreasing in `C^s`. -/
def addictionProbIntervalLipschitz (p : EpidemiologicalParams) (q : BehavioralParams)
    (cLow s a st : ℝ) : ℝ :=
  Real.exp (-forceOfAddiction p q cLow s a st) *
    (p.β * reducingFn p st * a *
      (a * staticAddictedContact q + st * staticReformedContact q) /
        (meanContact q s a st cLow) ^ 2)

lemma addictionProbIntervalLipschitz_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (cLow s a st : ℝ) :
    addictionProbIntervalLipschitz p q cLow s a st =
      Real.exp (-forceOfAddiction p q cLow s a st) *
        (p.β * reducingFn p st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) /
            (meanContact q s a st cLow) ^ 2) := rfl

/-- Global Lipschitz bound `L_p(0) = β g(s̃) a / (a C^a + s̃ C^r)` of `P^a` on `[0, b^s / 2]`. -/
def addictionProbLipschitzBound (p : EpidemiologicalParams) (q : BehavioralParams)
    (a st : ℝ) : ℝ :=
  p.β * reducingFn p st * a / (a * staticAddictedContact q + st * staticReformedContact q)

lemma addictionProbLipschitzBound_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (a st : ℝ) :
    addictionProbLipschitzBound p q a st =
      p.β * reducingFn p st * a / (a * staticAddictedContact q + st * staticReformedContact q) :=
  rfl

lemma addictionProbIntervalLipschitz_le_bound {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {cLow s a st : ℝ} (hcLow : 0 ≤ cLow) (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st)
    (hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q) :
    addictionProbIntervalLipschitz p q cLow s a st ≤ addictionProbLipschitzBound p q a st := by
  set A0 := a * staticAddictedContact q + st * staticReformedContact q
  have hmean_ge : A0 ≤ meanContact q s a st cLow := by
    rw [meanContact_def]
    have : 0 ≤ s * cLow := mul_nonneg hs hcLow
    linarith
  have hmean_pos : 0 < meanContact q s a st cLow := hA0.trans_le hmean_ge
  have hexp_le : Real.exp (-forceOfAddiction p q cLow s a st) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact forceOfAddiction_nonneg hp hq hcLow hs ha hst
  have hfrac_le : p.β * reducingFn p st * a * A0 / (meanContact q s a st cLow) ^ 2 ≤
      p.β * reducingFn p st * a / A0 := by
    have hnum_nonneg : 0 ≤ p.β * reducingFn p st * a :=
      mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha
    have hsq : A0 ^ 2 ≤ (meanContact q s a st cLow) ^ 2 :=
      sq_le_sq' (by linarith) hmean_ge
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero hmean_pos.ne') hA0]
    calc
      p.β * reducingFn p st * a * A0 * A0
          = p.β * reducingFn p st * a * A0 ^ 2 := by ring
      _ ≤ p.β * reducingFn p st * a * (meanContact q s a st cLow) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hnum_nonneg
  rw [addictionProbIntervalLipschitz_def, addictionProbLipschitzBound_def]
  have hfrac_nonneg : 0 ≤ p.β * reducingFn p st * a * A0 / (meanContact q s a st cLow) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha)
      hA0.le) (sq_nonneg _)
  calc
    Real.exp (-forceOfAddiction p q cLow s a st) *
        (p.β * reducingFn p st * a * A0 / (meanContact q s a st cLow) ^ 2)
        ≤ 1 * (p.β * reducingFn p st * a * A0 / (meanContact q s a st cLow) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le hfrac_nonneg
    _ = p.β * reducingFn p st * a * A0 / (meanContact q s a st cLow) ^ 2 := one_mul _
    _ ≤ p.β * reducingFn p st * a / A0 := hfrac_le

/-- Monotonicity and Lipschitz increment bound `P^a(c₂) - P^a(c₁) ≤ L_p(c₁) (c₂ - c₁)` for
`0 ≤ c₁ ≤ c₂`. -/
theorem addictionProb_sub_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st c₁ c₂ : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st)
    (hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q)
    (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) :
    addictionProb p q c₂ s a st - addictionProb p q c₁ s a st ≤
      addictionProbIntervalLipschitz p q c₁ s a st * (c₂ - c₁) := by
  rcases eq_or_lt_of_le hc₁₂ with rfl | hlt
  · simp
  · have hmean_pos : ∀ c ∈ Set.Icc c₁ c₂, 0 < meanContact q s a st c := fun c hc ↦ by
      rw [meanContact_def]
      have : 0 ≤ s * c := mul_nonneg hs (hc₁.trans hc.1)
      linarith
    have hdiff : ∀ c ∈ Set.Icc c₁ c₂,
        HasDerivAt (fun x ↦ addictionProb p q x s a st)
          (addictionProbIntervalLipschitz p q c s a st) c := fun c hc ↦
      hasDerivAt_addictionProb p hq (hmean_pos c hc).ne'
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun x ↦ addictionProb p q x s a st)
      (fun x ↦ addictionProbIntervalLipschitz p q x s a st) hlt
      (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx))
    have hslope : addictionProb p q c₂ s a st - addictionProb p q c₁ s a st =
        addictionProbIntervalLipschitz p q ξ s a st * (c₂ - c₁) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_eq
      exact hξ_eq.symm
    rw [hslope]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hc₁₂)
    set A0 := a * staticAddictedContact q + st * staticReformedContact q
    have hmean_c1 : 0 < meanContact q s a st c₁ := hmean_pos c₁ ⟨le_rfl, hc₁₂⟩
    have hmean_xi : meanContact q s a st c₁ ≤ meanContact q s a st ξ := by
      rw [meanContact_def, meanContact_def]
      have : s * c₁ ≤ s * ξ := mul_le_mul_of_nonneg_left hξ_mem.1.le hs
      linarith
    have hlam_le : forceOfAddiction p q c₁ s a st ≤ forceOfAddiction p q ξ s a st := by
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c₁ s a st,
        forceOfAddiction_eq_classical_mul_mixingFactor p hq ξ s a st,
        mixingFactor_def, mixingFactor_def]
      have hcoef : 0 ≤ p.β * reducingFn p st * a :=
        mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha
      refine mul_le_mul_of_nonneg_left ?_ hcoef
      rw [div_le_div_iff₀ hmean_c1 (hmean_c1.trans_le hmean_xi), meanContact_def, meanContact_def]
      have hA_le : c₁ * A0 ≤ ξ * A0 := mul_le_mul_of_nonneg_right hξ_mem.1.le hA0.le
      nlinarith
    have hexp_le : Real.exp (-forceOfAddiction p q ξ s a st) ≤
        Real.exp (-forceOfAddiction p q c₁ s a st) :=
      Real.exp_le_exp.mpr (neg_le_neg hlam_le)
    have hnum_nonneg : 0 ≤ p.β * reducingFn p st * a * A0 :=
      mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha) hA0.le
    have hfrac_le : p.β * reducingFn p st * a * A0 / (meanContact q s a st ξ) ^ 2 ≤
        p.β * reducingFn p st * a * A0 / (meanContact q s a st c₁) ^ 2 :=
      div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_ne_zero hmean_c1.ne')
        (sq_le_sq' (by linarith) hmean_xi)
    rw [addictionProbIntervalLipschitz_def, addictionProbIntervalLipschitz_def]
    exact mul_le_mul hexp_le hfrac_le (div_nonneg hnum_nonneg (sq_nonneg _))
      (Real.exp_pos _).le

/-- Strict Lipschitz increment bound `P^a(c₂) - P^a(c₁) < L_p(c₁) (c₂ - c₁)` whenever `0 < a`
and `0 ≤ c₁ < c₂` (because `P^a` is strictly concave in `C^s`). -/
theorem addictionProb_sub_lt {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st c₁ c₂ : ℝ}
    (hs : 0 ≤ s) (ha : 0 < a) (hst : 0 ≤ st) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ < c₂) :
    addictionProb p q c₂ s a st - addictionProb p q c₁ s a st <
      addictionProbIntervalLipschitz p q c₁ s a st * (c₂ - c₁) := by
  have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
    have h1 : 0 < a * staticAddictedContact q := mul_pos ha (staticAddictedContact_pos hq)
    have h2 : 0 ≤ st * staticReformedContact q :=
      mul_nonneg hst
        (by rw [staticReformedContact_eq hq]; exact (staticSusceptibleContact_pos hq).le)
    linarith
  have hmean_pos : ∀ c ∈ Set.Icc c₁ c₂, 0 < meanContact q s a st c := fun c hc ↦ by
    rw [meanContact_def]
    have : 0 ≤ s * c := mul_nonneg hs (hc₁.trans hc.1)
    linarith
  have hdiff : ∀ c ∈ Set.Icc c₁ c₂,
      HasDerivAt (fun x ↦ addictionProb p q x s a st)
        (addictionProbIntervalLipschitz p q c s a st) c := fun c hc ↦
    hasDerivAt_addictionProb p hq (hmean_pos c hc).ne'
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun x ↦ addictionProb p q x s a st)
    (fun x ↦ addictionProbIntervalLipschitz p q x s a st) hc₁₂
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx))
  have hslope : addictionProb p q c₂ s a st - addictionProb p q c₁ s a st =
      addictionProbIntervalLipschitz p q ξ s a st * (c₂ - c₁) := by
    rw [eq_div_iff (sub_ne_zero.mpr hc₁₂.ne')] at hξ_eq
    exact hξ_eq.symm
  rw [hslope]
  refine mul_lt_mul_of_pos_right ?_ (sub_pos.mpr hc₁₂)
  set A0 := a * staticAddictedContact q + st * staticReformedContact q
  have hmean_c1 : 0 < meanContact q s a st c₁ := hmean_pos c₁ ⟨le_rfl, hc₁₂.le⟩
  have hmean_xi : meanContact q s a st c₁ ≤ meanContact q s a st ξ := by
    rw [meanContact_def, meanContact_def]
    have : s * c₁ ≤ s * ξ := mul_le_mul_of_nonneg_left hξ_mem.1.le hs
    linarith
  have hlam_lt : forceOfAddiction p q c₁ s a st < forceOfAddiction p q ξ s a st := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c₁ s a st,
      forceOfAddiction_eq_classical_mul_mixingFactor p hq ξ s a st,
      mixingFactor_def, mixingFactor_def]
    have hcoef : 0 < p.β * reducingFn p st * a :=
      mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hst)) ha
    refine mul_lt_mul_of_pos_left ?_ hcoef
    rw [div_lt_div_iff₀ hmean_c1 (hmean_c1.trans_le hmean_xi), meanContact_def, meanContact_def]
    have hA_lt : c₁ * A0 < ξ * A0 := mul_lt_mul_of_pos_right hξ_mem.1 hA0
    nlinarith
  have hexp_lt : Real.exp (-forceOfAddiction p q ξ s a st) <
      Real.exp (-forceOfAddiction p q c₁ s a st) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hlam_lt)
  have hnum_pos : 0 < p.β * reducingFn p st * a * A0 :=
    mul_pos (mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hst)) ha) hA0
  have hfrac_le : p.β * reducingFn p st * a * A0 / (meanContact q s a st ξ) ^ 2 ≤
      p.β * reducingFn p st * a * A0 / (meanContact q s a st c₁) ^ 2 :=
    div_le_div_of_nonneg_left hnum_pos.le (sq_pos_of_ne_zero hmean_c1.ne')
      (sq_le_sq' (by linarith) hmean_xi)
  have hfrac_pos : 0 < p.β * reducingFn p st * a * A0 / (meanContact q s a st ξ) ^ 2 :=
    div_pos hnum_pos (sq_pos_of_ne_zero (hmean_c1.trans_le hmean_xi).ne')
  rw [addictionProbIntervalLipschitz_def, addictionProbIntervalLipschitz_def]
  calc
    Real.exp (-forceOfAddiction p q ξ s a st) *
        (p.β * reducingFn p st * a * A0 / (meanContact q s a st ξ) ^ 2)
        < Real.exp (-forceOfAddiction p q c₁ s a st) *
            (p.β * reducingFn p st * a * A0 / (meanContact q s a st ξ) ^ 2) :=
          mul_lt_mul_of_pos_right hexp_lt hfrac_pos
    _ ≤ Real.exp (-forceOfAddiction p q c₁ s a st) *
          (p.β * reducingFn p st * a * A0 / (meanContact q s a st c₁) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac_le (Real.exp_pos _).le

/-- Single-step Bellman objective `u^s(C^s) + δ [(1 - P^a(C^s)) V_next(s) + P^a(C^s) V_next(a)]`. -/
def bellmanObj (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st vNextS vNextA Cs : ℝ) : ℝ :=
  flowUtility q.bs 0 q.γu Cs +
    q.δ * ((1 - addictionProb p q Cs s a st) * vNextS +
      addictionProb p q Cs s a st * vNextA)

lemma bellmanObj_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st vNextS vNextA Cs : ℝ) :
    bellmanObj p q s a st vNextS vNextA Cs =
      flowUtility q.bs 0 q.γu Cs +
        q.δ * ((1 - addictionProb p q Cs s a st) * vNextS +
          addictionProb p q Cs s a st * vNextA) := rfl

lemma bellmanObj_eq_sub (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st vNextS vNextA Cs : ℝ) :
    bellmanObj p q s a st vNextS vNextA Cs =
      flowUtility q.bs 0 q.γu Cs + q.δ * vNextS -
        q.δ * (vNextS - vNextA) * addictionProb p q Cs s a st := by
  rw [bellmanObj_def]
  ring

lemma continuousOn_bellmanObj (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (vNextS vNextA : ℝ) :
    ContinuousOn (bellmanObj p q s a st vNextS vNextA)
      (Set.Icc 0 (staticSusceptibleContact q)) := by
  set c0 := staticSusceptibleContact q
  have hsub : Set.Icc 0 c0 ⊆ Set.Icc 0 q.bs := fun C hC ↦
    ⟨hC.1, hC.2.trans (by dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
  have hu : ContinuousOn (flowUtility q.bs 0 q.γu) (Set.Icc 0 c0) :=
    (continuousOn_flowUtility hq.gammau_pos).mono hsub
  have hpa : ContinuousOn (fun C ↦ addictionProb p q C s a st) (Set.Icc 0 c0) := by
    by_cases ha0 : a = 0
    · subst ha0
      have hconst : (fun C ↦ addictionProb p q C s 0 st) = fun _ ↦ 0 := by
        ext C
        simp [addictionProb_def, forceOfAddiction_def]
      rw [hconst]
      exact continuousOn_const
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      refine continuousOn_const.sub (ContinuousOn.rexp (ContinuousOn.neg ?_))
      have hlam_eq : (fun c ↦ forceOfAddiction p q c s a st) =
          fun c ↦ p.β * reducingFn p st * a * (c / meanContact q s a st c) := by
        ext c
        rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c s a st, mixingFactor_def]
      rw [hlam_eq]
      refine ContinuousOn.const_mul ?_ _
      refine ContinuousOn.div continuousOn_id ?_ fun c hc ↦
        (meanContact_pos hq hs ha hst hsum hc.1 (Or.inl ha_pos)).ne'
      have hden_eq : (fun c : ℝ ↦ meanContact q s a st c) =
          fun c : ℝ ↦ s * c + (a * staticAddictedContact q + st * staticReformedContact q) := by
        ext c
        rw [meanContact_def]
        ring
      change ContinuousOn (fun c : ℝ ↦ meanContact q s a st c) (Set.Icc 0 c0)
      rw [hden_eq]
      exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  refine hu.add (ContinuousOn.const_mul ?_ q.δ)
  exact ((continuousOn_const.sub hpa).mul continuousOn_const).add (hpa.mul continuousOn_const)

/-- Existence of a global maximizer of `bellmanObj` on `[0, b^s / 2]`. -/
theorem exists_isMaxOn_bellmanObj (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (vNextS vNextA : ℝ) :
    ∃ Cs ∈ Set.Icc 0 (staticSusceptibleContact q),
      IsMaxOn (bellmanObj p q s a st vNextS vNextA)
        (Set.Icc 0 (staticSusceptibleContact q)) Cs := by
  have hc0_pos : 0 < staticSusceptibleContact q := staticSusceptibleContact_pos hq
  have hne : (Set.Icc 0 (staticSusceptibleContact q)).Nonempty := ⟨0, ⟨le_rfl, hc0_pos.le⟩⟩
  exact isCompact_Icc.exists_isMaxOn hne
    (continuousOn_bellmanObj p hq hs ha hst hsum vNextS vNextA)

/-- Susceptible Bellman value function `V_k(s)` with `k` periods remaining (`V₀(s) = 0`). -/
def susceptibleValue (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    sSup ((bellmanObj p q s a st (susceptibleValue p q s a st k)
      (addictedValue p q k)) '' Set.Icc 0 (staticSusceptibleContact q))

@[simp, grind =]
lemma susceptibleValue_zero (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st : ℝ) : susceptibleValue p q s a st 0 = 0 := rfl

lemma susceptibleValue_succ (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st : ℝ) (k : ℕ) :
    susceptibleValue p q s a st (k + 1) =
      sSup ((bellmanObj p q s a st (susceptibleValue p q s a st k)
        (addictedValue p q k)) '' Set.Icc 0 (staticSusceptibleContact q)) := rfl

/-- Optimal susceptible contact `C^{s*}(s, a, s̃; τ)` solving the finite-horizon dynamic program
with horizon `τ` (`C^{s*} = b^s / 2` at `τ = 0`). -/
def optimalContact (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st : ℝ) : ℕ → ℝ
  | 0 => staticSusceptibleContact q
  | k + 1 => by
    classical
    exact if h : ∃ Cs ∈ Set.Icc 0 (staticSusceptibleContact q),
        IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
          (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs then
      Classical.choose h
    else staticSusceptibleContact q

@[simp, grind =]
lemma optimalContact_zero (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st : ℝ) :
    optimalContact p q s a st 0 = staticSusceptibleContact q := rfl

private lemma optimalContact_succ_spec (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) (k : ℕ) :
    optimalContact p q s a st (k + 1) ∈ Set.Icc 0 (staticSusceptibleContact q) ∧
      IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k))
        (Set.Icc 0 (staticSusceptibleContact q)) (optimalContact p q s a st (k + 1)) := by
  classical
  have hex := exists_isMaxOn_bellmanObj p hq hs ha hst hsum
    (susceptibleValue p q s a st k) (addictedValue p q k)
  have heq : optimalContact p q s a st (k + 1) = Classical.choose hex := by
    change (if h : ∃ Cs ∈ Set.Icc 0 (staticSusceptibleContact q),
        IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
          (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs then
      Classical.choose h else staticSusceptibleContact q) = Classical.choose hex
    exact dite_eq_left hex
  rw [heq]
  exact Classical.choose_spec hex

lemma optimalContact_mem_Icc (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) (τ : ℕ) :
    optimalContact p q s a st τ ∈ Set.Icc 0 (staticSusceptibleContact q) := by
  cases τ with
  | zero =>
    rw [optimalContact_zero]
    exact ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
  | succ k =>
    exact (optimalContact_succ_spec p hq hs ha hst hsum k).1

lemma isMaxOn_optimalContact (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) (k : ℕ) :
    IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k))
      (Set.Icc 0 (staticSusceptibleContact q)) (optimalContact p q s a st (k + 1)) :=
  (optimalContact_succ_spec p hq hs ha hst hsum k).2

/-- At horizon `τ = 1` (zero continuation value `V₀(s) = V₀(a) = 0`), `optimalContact` also
attains the static optimum `b^s / 2`. -/
lemma optimalContact_one_eq_static (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) :
    bellmanObj p q s a st 0 0 (optimalContact p q s a st 1) =
      susceptibleStaticUtility q := by
  have hmem := optimalContact_mem_Icc p hq hs ha hst hsum 1
  have hmax := isMaxOn_optimalContact p hq hs ha hst hsum 0
  rw [susceptibleValue_zero, addictedValue_zero] at hmax
  have hc0_mem : staticSusceptibleContact q ∈ Set.Icc 0 (staticSusceptibleContact q) :=
    ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
  have h1 : bellmanObj p q s a st 0 0 (staticSusceptibleContact q) ≤
      bellmanObj p q s a st 0 0 (optimalContact p q s a st 1) := hmax hc0_mem
  have h2 : bellmanObj p q s a st 0 0 (optimalContact p q s a st 1) ≤
      bellmanObj p q s a st 0 0 (staticSusceptibleContact q) := by
    simp only [bellmanObj_def, mul_zero, add_zero]
    have hsub : Set.Icc 0 (staticSusceptibleContact q) ⊆ Set.Icc 0 q.bs := fun C hC ↦
      ⟨hC.1, hC.2.trans (by rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
    exact isMaxOn_flowUtility_staticOpt hq.gammau_pos (hsub hmem)
  have hc0_val : bellmanObj p q s a st 0 0 (staticSusceptibleContact q) =
      susceptibleStaticUtility q := by
    simp [bellmanObj_def, susceptibleStaticUtility_def]
  linarith

lemma susceptibleValue_succ_eq_bellmanObj (p : EpidemiologicalParams)
    (q : BehavioralParams) (s a st : ℝ) (k : ℕ) {Cs : ℝ}
    (hCs_mem : Cs ∈ Set.Icc 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
      (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs) :
    susceptibleValue p q s a st (k + 1) =
      bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) Cs := by
  rw [susceptibleValue_succ]
  refine IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hCs_mem, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hCs_max hx

/-- Value advantage of remaining susceptible over becoming addicted: `V_k(a) ≤ V_k(s)` for all
`k : ℕ`, and strict `V_k(a) < V_k(s)` for all `k ≥ 1`. -/
theorem addictedValue_le_susceptibleValue {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) (k : ℕ) :
    addictedValue p q k ≤ susceptibleValue p q s a st k := by
  set c0 := staticSusceptibleContact q
  have hc0_mem : c0 ∈ Set.Icc 0 c0 := ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
  have hus_pos : 0 < susceptibleStaticUtility q := susceptibleStaticUtility_pos hq
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨Cs, hCs_mem, hCs_max⟩ := exists_isMaxOn_bellmanObj p hq hs ha hst hsum
      (susceptibleValue p q s a st k) (addictedValue p q k)
    rw [susceptibleValue_succ_eq_bellmanObj p q s a st k hCs_mem hCs_max]
    have hge_c0 : bellmanObj p q s a st (susceptibleValue p q s a st k)
        (addictedValue p q k) c0 ≤
        bellmanObj p q s a st (susceptibleValue p q s a st k)
          (addictedValue p q k) Cs := hCs_max hc0_mem
    have hcont_ge : addictedValue p q k ≤
        (1 - addictionProb p q c0 s a st) * susceptibleValue p q s a st k +
          addictionProb p q c0 s a st * addictedValue p q k := by
      have hpa0 : 0 ≤ addictionProb p q c0 s a st :=
        addictionProb_nonneg hp hq (staticSusceptibleContact_pos hq).le hs ha hst
      have hpa1 : addictionProb p q c0 s a st < 1 := addictionProb_lt_one p q c0 s a st
      nlinarith
    have hvs_ge : susceptibleStaticUtility q + q.δ * addictedValue p q k ≤
        bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 := by
      rw [bellmanObj_def, ← susceptibleStaticUtility_def]
      nlinarith [hq.delta_pos]
    have hgap : addictedValue p q (k + 1) ≤
        susceptibleStaticUtility q + q.δ * addictedValue p q k := by
      rw [addictedValue_succ]
      have hpr_pos : 0 < recoveryProb p := recoveryProb_pos hp
      have hvr_le := reformedStreamValue_sub_addictedValue_le hp hq k
      have h1dq_pos : 0 < 1 - q.δ * (1 - recoveryProb p) :=
        sub_pos.mpr (delta_mul_one_sub_recoveryProb_bounds hp hq).2
      have hcoef_le : q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p)) ≤ 1 := by
        rw [div_le_one h1dq_pos]
        linarith [hq.delta_lt_one]
      calc
        q.δ * ((1 - recoveryProb p) * addictedValue p q k +
            recoveryProb p * reformedStreamValue q k)
            = q.δ * addictedValue p q k +
                q.δ * recoveryProb p * (reformedStreamValue q k - addictedValue p q k) := by ring
        _ ≤ q.δ * addictedValue p q k +
              q.δ * recoveryProb p *
                (susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p))) := by
            gcongr
            exact mul_nonneg hq.delta_pos.le hpr_pos.le
        _ = q.δ * addictedValue p q k +
              (q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p))) *
                susceptibleStaticUtility q := by ring
        _ ≤ q.δ * addictedValue p q k + 1 * susceptibleStaticUtility q := by
            gcongr
        _ = susceptibleStaticUtility q + q.δ * addictedValue p q k := by ring
    linarith

/-- Strict value advantage `V_{k+1}(a) < V_{k+1}(s)` for every positive remaining horizon
`k + 1`. -/
theorem addictedValue_lt_susceptibleValue {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) (k : ℕ) :
    addictedValue p q (k + 1) < susceptibleValue p q s a st (k + 1) := by
  set c0 := staticSusceptibleContact q
  have hc0_mem : c0 ∈ Set.Icc 0 c0 := ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
  have hus_pos : 0 < susceptibleStaticUtility q := susceptibleStaticUtility_pos hq
  obtain ⟨Cs, hCs_mem, hCs_max⟩ := exists_isMaxOn_bellmanObj p hq hs ha hst hsum
    (susceptibleValue p q s a st k) (addictedValue p q k)
  rw [susceptibleValue_succ_eq_bellmanObj p q s a st k hCs_mem hCs_max]
  have hge_c0 : bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 ≤
      bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) Cs :=
    hCs_max hc0_mem
  have hle_k := addictedValue_le_susceptibleValue hp hq hs ha hst hsum k
  have hcont_ge : addictedValue p q k ≤
      (1 - addictionProb p q c0 s a st) * susceptibleValue p q s a st k +
        addictionProb p q c0 s a st * addictedValue p q k := by
    have hpa0 : 0 ≤ addictionProb p q c0 s a st :=
      addictionProb_nonneg hp hq (staticSusceptibleContact_pos hq).le hs ha hst
    have hpa1 : addictionProb p q c0 s a st < 1 := addictionProb_lt_one p q c0 s a st
    nlinarith
  have hvs_ge : susceptibleStaticUtility q + q.δ * addictedValue p q k ≤
      bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 := by
    rw [bellmanObj_def, ← susceptibleStaticUtility_def]
    nlinarith [hq.delta_pos]
  rw [addictedValue_succ]
  have hpr_pos : 0 < recoveryProb p := recoveryProb_pos hp
  have hvr_le := reformedStreamValue_sub_addictedValue_le hp hq k
  have h1dq_pos : 0 < 1 - q.δ * (1 - recoveryProb p) :=
    sub_pos.mpr (delta_mul_one_sub_recoveryProb_bounds hp hq).2
  have hcoef_lt : q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p)) < 1 := by
    rw [div_lt_one h1dq_pos]
    linarith [hq.delta_lt_one]
  have hstrict : q.δ * ((1 - recoveryProb p) * addictedValue p q k +
      recoveryProb p * reformedStreamValue q k) <
      susceptibleStaticUtility q + q.δ * addictedValue p q k := by
    calc
      q.δ * ((1 - recoveryProb p) * addictedValue p q k +
          recoveryProb p * reformedStreamValue q k)
          = q.δ * addictedValue p q k +
              q.δ * recoveryProb p * (reformedStreamValue q k - addictedValue p q k) := by ring
      _ ≤ q.δ * addictedValue p q k +
            q.δ * recoveryProb p *
              (susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p))) := by
          gcongr
          exact mul_nonneg hq.delta_pos.le hpr_pos.le
      _ = q.δ * addictedValue p q k +
            (q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p))) *
              susceptibleStaticUtility q := by ring
      _ < q.δ * addictedValue p q k + 1 * susceptibleStaticUtility q := by
          gcongr
      _ = susceptibleStaticUtility q + q.δ * addictedValue p q k := by ring
  linarith

/-- Upper bound on the susceptible value function: a susceptible earns at most `u^s(c₀)` per period,
so `V_k(s) ≤ u^s(c₀) (1 - δ^k) / (1 - δ)` for all `k : ℕ`. -/
theorem susceptibleValue_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) (k : ℕ) :
    susceptibleValue p q s a st k ≤
      susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) := by
  have h1d : 1 - q.δ ≠ 0 := sub_ne_zero.mpr hq.delta_lt_one.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨Cs, hCs_mem, hCs_max⟩ := exists_isMaxOn_bellmanObj p hq hs ha hst hsum
      (susceptibleValue p q s a st k) (addictedValue p q k)
    rw [susceptibleValue_succ_eq_bellmanObj p q s a st k hCs_mem hCs_max]
    have hu_le : flowUtility q.bs 0 q.γu Cs ≤ susceptibleStaticUtility q := by
      have hsub : Set.Icc 0 (staticSusceptibleContact q) ⊆ Set.Icc 0 q.bs := fun C hC ↦
        ⟨hC.1, hC.2.trans (by rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
      exact isMaxOn_flowUtility_staticOpt hq.gammau_pos (hsub hCs_mem)
    have hcont_le : (1 - addictionProb p q Cs s a st) * susceptibleValue p q s a st k +
        addictionProb p q Cs s a st * addictedValue p q k ≤ susceptibleValue p q s a st k := by
      have hpa0 : 0 ≤ addictionProb p q Cs s a st :=
        addictionProb_nonneg hp hq hCs_mem.1 hs ha hst
      have hle := addictedValue_le_susceptibleValue hp hq hs ha hst hsum k
      nlinarith
    have hstep : bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) Cs ≤
        susceptibleStaticUtility q + q.δ * susceptibleValue p q s a st k := by
      rw [bellmanObj_def]
      nlinarith [hq.delta_pos]
    have hgeom : susceptibleStaticUtility q +
        q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ))) =
        susceptibleStaticUtility q * ((1 - q.δ ^ (k + 1)) / (1 - q.δ)) := by
      field_simp [h1d]
      ring
    nlinarith [hq.delta_pos]

/-- Closed-form upper bound `K_max(τ) = δ [u^s(c₀)(1 - δ^τ)/(1 - δ) - V_τ(a)]` on the discounted
value gap `K = δ(V(s) - V(a))`. -/
def valueDiffUpperBound (p : EpidemiologicalParams) (q : BehavioralParams) (τ : ℕ) : ℝ :=
  q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ τ) / (1 - q.δ)) - addictedValue p q τ)

lemma valueDiffUpperBound_def (p : EpidemiologicalParams) (q : BehavioralParams) (τ : ℕ) :
    valueDiffUpperBound p q τ =
      q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ τ) / (1 - q.δ)) - addictedValue p q τ) :=
  rfl

lemma valueDiffUpperBound_nonneg {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (τ : ℕ) :
    0 ≤ valueDiffUpperBound p q τ := by
  rw [valueDiffUpperBound_def, ← reformedStaticUtility_eq_susceptible hq,
    ← reformedStreamValue_def]
  exact mul_nonneg hq.delta_pos.le
    (sub_nonneg.mpr (addictedValue_le_reformedStreamValue hp hq τ))

/-- The discounted continuation value gap `δ(V_k(s) - V_k(a))` at step `k ≤ τ` is bounded above by
`K_max(τ)`. -/
theorem delta_mul_valueDiff_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    {k τ : ℕ} (hk : k ≤ τ) :
    q.δ * (susceptibleValue p q s a st k - addictedValue p q k) ≤
      valueDiffUpperBound p q τ := by
  have hvs := susceptibleValue_le hp hq hs ha hst hsum k
  have hmono : susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) - addictedValue p q k ≤
      susceptibleStaticUtility q * ((1 - q.δ ^ τ) / (1 - q.δ)) - addictedValue p q τ := by
    rw [addictedValue_eq_closedForm hp hq k, addictedValue_eq_closedForm hp hq τ,
      reformedStaticUtility_eq_susceptible hq]
    have hus : 0 ≤ susceptibleStaticUtility q := (susceptibleStaticUtility_pos hq).le
    obtain ⟨hdq_nonneg, hdq_lt⟩ := delta_mul_one_sub_recoveryProb_bounds hp hq
    have hpow_le : (q.δ * (1 - recoveryProb p)) ^ τ ≤ (q.δ * (1 - recoveryProb p)) ^ k :=
      pow_le_pow_of_le_one hdq_nonneg hdq_lt.le hk
    have h1dq_pos : 0 < 1 - q.δ * (1 - recoveryProb p) := sub_pos.mpr hdq_lt
    have hdiv_le : (1 - (q.δ * (1 - recoveryProb p)) ^ k) /
        (1 - q.δ * (1 - recoveryProb p)) ≤
        (1 - (q.δ * (1 - recoveryProb p)) ^ τ) /
        (1 - q.δ * (1 - recoveryProb p)) :=
      div_le_div_of_nonneg_right (by linarith) h1dq_pos.le
    calc
      susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
          susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))
          = susceptibleStaticUtility q * ((1 - (q.δ * (1 - recoveryProb p)) ^ k) /
              (1 - q.δ * (1 - recoveryProb p))) := by ring
      _ ≤ susceptibleStaticUtility q * ((1 - (q.δ * (1 - recoveryProb p)) ^ τ) /
              (1 - q.δ * (1 - recoveryProb p))) :=
          mul_le_mul_of_nonneg_left hdiv_le hus
      _ = susceptibleStaticUtility q * ((1 - q.δ ^ τ) / (1 - q.δ)) -
          susceptibleStaticUtility q * ((1 - q.δ ^ τ) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ τ) / (1 - q.δ * (1 - recoveryProb p))) := by ring
  rw [valueDiffUpperBound_def]
  exact mul_le_mul_of_nonneg_left (by linarith) hq.delta_pos.le

/-! ### First-order optimality condition and rigorous reduction bound (Lemma `\ref{lem:delta}`) -/

/-- **First-order optimality condition**: any interior maximizer `C^{s*} ∈ (0, b^s / 2)` of the
Bellman objective satisfies `∂u^s/∂C^s = δ (V_next(s) - V_next(a)) ∂P^a/∂C^s`. -/
theorem bellman_foc_eq_zero (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st vNextS vNextA Cs : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (hCs_int : Cs ∈ Set.Ioo 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st vNextS vNextA)
      (Set.Icc 0 (staticSusceptibleContact q)) Cs) :
    q.γu * (q.bs * Cs - Cs ^ 2) ^ (q.γu - 1) * (q.bs - 2 * Cs) =
      q.δ * (vNextS - vNextA) * addictionProbIntervalLipschitz p q Cs s a st := by
  have hc0_pos : 0 < staticSusceptibleContact q := staticSusceptibleContact_pos hq
  have hmean_pos : 0 < meanContact q s a st Cs :=
    meanContact_pos hq hs ha hst hsum hCs_int.1.le (Or.inr (Or.inr hCs_int.1))
  have hCs_bs : Cs ∈ Set.Ioo 0 q.bs :=
    ⟨hCs_int.1, hCs_int.2.trans (by rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
  have hu := hasDerivAt_flowUtility (b := q.bs) (aConst := 0) (γu := q.γu) hCs_bs
  have hpa := hasDerivAt_addictionProb p hq hmean_pos.ne'
  have hobj : HasDerivAt (bellmanObj p q s a st vNextS vNextA)
      (q.γu * (q.bs * Cs - Cs ^ 2) ^ (q.γu - 1) * (q.bs - 2 * Cs) -
        q.δ * (vNextS - vNextA) * addictionProbIntervalLipschitz p q Cs s a st) Cs := by
    have hfun : bellmanObj p q s a st vNextS vNextA =
        fun c ↦ flowUtility q.bs 0 q.γu c + q.δ * vNextS -
          q.δ * (vNextS - vNextA) * addictionProb p q c s a st := by
      ext c
      exact bellmanObj_eq_sub p q s a st vNextS vNextA c
    rw [hfun]
    exact (hu.add_const (q.δ * vNextS)).sub (hpa.const_mul (q.δ * (vNextS - vNextA)))
  have hderiv_zero : deriv (bellmanObj p q s a st vNextS vNextA) Cs = 0 :=
    hCs_max.isLocalMax (Icc_mem_nhds hCs_int.1 hCs_int.2) |>.deriv_eq_zero
  rw [hobj.deriv] at hderiv_zero
  linarith

/-- For any utility curvature `γ_u ∈ (0, 1)`, no boundary point `C^s = 0` can maximize the Bellman
objective when `vNextA ≤ vNextS` and `0 < a` (since `∂u^s/∂C^s(0⁺) = +∞`). -/
theorem optimalContact_pos_of_gammau_lt_one {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (hγ : q.γu < 1) {s a st vNextS vNextA Cs : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (hv : vNextA ≤ vNextS) (hCs_mem : Cs ∈ Set.Icc 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st vNextS vNextA)
      (Set.Icc 0 (staticSusceptibleContact q)) Cs) :
    0 < Cs := by
  by_contra hle
  have hCs0 : Cs = 0 := le_antisymm (not_lt.mp hle) hCs_mem.1
  subst hCs0
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have h0_val : bellmanObj p q s a st vNextS vNextA 0 = q.δ * vNextS := by
    simp [bellmanObj_def, flowUtility_def, Real.zero_rpow hq.gammau_pos.ne', addictionProb_def,
      forceOfAddiction_def, mixingRate_def]
  by_cases ha0 : a = 0
  · subst ha0
    have hc0_val : bellmanObj p q s 0 st vNextS vNextA c0 =
        susceptibleStaticUtility q + q.δ * vNextS := by
      simp [bellmanObj_def, susceptibleStaticUtility_def, addictionProb_def,
        forceOfAddiction_def, mixingRate_def, c0]
    have hle' : bellmanObj p q s 0 st vNextS vNextA c0 ≤
        bellmanObj p q s 0 st vNextS vNextA 0 := hCs_max ⟨hc0_pos.le, le_rfl⟩
    rw [h0_val, hc0_val] at hle'
    linarith [susceptibleStaticUtility_pos hq]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hA0_pos : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
      have h1 : 0 < a * staticAddictedContact q := mul_pos ha_pos (staticAddictedContact_pos hq)
      have h2 : 0 ≤ st * staticReformedContact q :=
        mul_nonneg hst
          (by rw [staticReformedContact_eq hq]; exact (staticSusceptibleContact_pos hq).le)
      linarith
    set Lp := addictionProbLipschitzBound p q a st
    set K := q.δ * (vNextS - vNextA)
    have hK_nonneg : 0 ≤ K := mul_nonneg hq.delta_pos.le (sub_nonneg.mpr hv)
    set r := 1 - q.γu
    have hr_pos : 0 < r := sub_pos.mpr hγ
    set M := max ((K * Lp + 1) / c0 ^ q.γu + 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htend : Tendsto (fun t : ℝ ↦ t ^ (-r)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hr_pos
    have hev : ∀ᶠ t : ℝ in atTop, t ^ (-r) < M⁻¹ :=
      htend.eventually_lt_const (inv_pos.mpr hM_pos)
    obtain ⟨B, hB⟩ := eventually_atTop.mp hev
    set t : ℝ := max (B + 1) (max 1 (1 / c0) + 1)
    have ht_ge : max 1 (1 / c0) < t :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have ht_rpow : t ^ (-r) < M⁻¹ := hB t (by linarith [le_max_left (B + 1) (max 1 (1 / c0) + 1)])
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 (1 / c0)) ht_ge.le)
    set c : ℝ := t⁻¹
    have hc_pos : 0 < c := inv_pos.mpr ht_pos
    have hc_le_c0 : c ≤ c0 := by
      have h1c0 : 1 / c0 < t := lt_of_le_of_lt (le_max_right 1 (1 / c0)) ht_ge
      have h2 : t⁻¹ < (1 / c0)⁻¹ := inv_strictAnti₀ (one_div_pos.mpr hc0_pos) h1c0
      simpa [c] using h2.le
    have hc_big : (K * Lp + 1) / c0 ^ q.γu < c ^ (q.γu - 1) := by
      have htrpow_pos : 0 < t ^ (-r) := Real.rpow_pos_of_pos ht_pos _
      have hinv : M < (t ^ (-r))⁻¹ := lt_inv_of_lt_inv₀ htrpow_pos ht_rpow
      have hcrpow : (t ^ (-r))⁻¹ = c ^ (q.γu - 1) := by
        rw [← Real.inv_rpow ht_pos.le (-r)]
        change c ^ (-r) = c ^ (q.γu - 1)
        congr 1
        dsimp [r]
        ring
      have hM_gt : (K * Lp + 1) / c0 ^ q.γu < M :=
        lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
      linarith
    have hquad_ge : c0 * c ≤ q.bs * c - c ^ 2 := by
      have hc0_eq : q.bs = 2 * c0 := by dsimp [c0]; rw [staticSusceptibleContact_def]; ring
      rw [hc0_eq]
      nlinarith
    have hu_ge : (c0 * c) ^ q.γu ≤ flowUtility q.bs 0 q.γu c := by
      rw [flowUtility_def, sub_zero]
      exact Real.rpow_le_rpow (mul_nonneg hc0_pos.le hc_pos.le) hquad_ge hq.gammau_pos.le
    have hpa_bound : addictionProb p q c s a st ≤ Lp * c := by
      have h1 := addictionProb_sub_le hp hq hs ha hst hA0_pos le_rfl hc_pos.le
      have hpa0 : addictionProb p q 0 s a st = 0 := by
        simp [addictionProb_def, forceOfAddiction_def, mixingRate_def]
      have hL1 := addictionProbIntervalLipschitz_le_bound hp hq le_rfl hs ha hst hA0_pos
      rw [hpa0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hL1 hc_pos.le)
    have hgt : bellmanObj p q s a st vNextS vNextA 0 <
        bellmanObj p q s a st vNextS vNextA c := by
      rw [h0_val, bellmanObj_eq_sub]
      have hKLp : K * Lp * c < (c0 * c) ^ q.γu := by
        rw [Real.mul_rpow hc0_pos.le hc_pos.le]
        have hrpow_eq : c ^ q.γu = c ^ (q.γu - 1) * c := by
          rw [← Real.rpow_add_one hc_pos.ne' (q.γu - 1)]
          congr 1
          ring
        rw [hrpow_eq]
        have hstep1 : K * Lp < c0 ^ q.γu * c ^ (q.γu - 1) := by
          have hc0_rpow : 0 < c0 ^ q.γu := Real.rpow_pos_of_pos hc0_pos _
          rw [div_lt_iff₀' hc0_rpow] at hc_big
          linarith
        nlinarith
      have hKpa : K * addictionProb p q c s a st ≤ K * Lp * c := by
        calc
          K * addictionProb p q c s a st ≤ K * (Lp * c) :=
            mul_le_mul_of_nonneg_left hpa_bound hK_nonneg
          _ = K * Lp * c := by ring
      linarith
    exact absurd (hCs_max ⟨hc_pos.le, hc_le_c0⟩) (not_le.mpr hgt)

/-- **Rigorous contact reduction bound**: `c₀ - C^{s*} ≤ 2 K_max L_p / κ_u` for any Bellman
maximizer `C^{s*} ∈ [0, c₀]`. -/
theorem contactReduction_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    {k τ : ℕ} (hk : k ≤ τ) {Cs : ℝ}
    (hCs_mem : Cs ∈ Set.Icc 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
      (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs)
    {Lp : ℝ} (hLp_nonneg : 0 ≤ Lp)
    (hLp : addictionProb p q (staticSusceptibleContact q) s a st -
      addictionProb p q Cs s a st ≤ Lp * (staticSusceptibleContact q - Cs)) :
    staticSusceptibleContact q - Cs ≤
      2 * valueDiffUpperBound p q τ * Lp / flowUtilityStrongConcavity q := by
  set c0 := staticSusceptibleContact q
  set ku := flowUtilityStrongConcavity q
  have hku_pos : 0 < ku := flowUtilityStrongConcavity_pos hq
  rcases eq_or_lt_of_le hCs_mem.2 with hCs_eq | hCs_lt
  · rw [hCs_eq, sub_self]
    exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le (valueDiffUpperBound_nonneg hp hq τ))
      hLp_nonneg) hku_pos.le
  · have hΔ_pos : 0 < c0 - Cs := sub_pos.mpr hCs_lt
    have hc0_mem : c0 ∈ Set.Icc 0 c0 := ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
    have hopt : bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 ≤
        bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) Cs :=
      hCs_max hc0_mem
    rw [bellmanObj_eq_sub, bellmanObj_eq_sub] at hopt
    set K := q.δ * (susceptibleValue p q s a st k - addictedValue p q k)
    have hK_nonneg : 0 ≤ K := mul_nonneg hq.delta_pos.le
      (sub_nonneg.mpr (addictedValue_le_susceptibleValue hp hq hs ha hst hsum k))
    have hK_le : K ≤ valueDiffUpperBound p q τ :=
      delta_mul_valueDiff_le hp hq hs ha hst hsum hk
    have hu_gap := flowUtility_quadratic_gap hq 0 hCs_mem.1 hCs_mem.2
    have hpa_diff : K * (addictionProb p q c0 s a st - addictionProb p q Cs s a st) ≤
        valueDiffUpperBound p q τ * Lp * (c0 - Cs) := by
      have h1 : K * (addictionProb p q c0 s a st - addictionProb p q Cs s a st) ≤
          K * (Lp * (c0 - Cs)) := mul_le_mul_of_nonneg_left hLp hK_nonneg
      have h2 : K * (Lp * (c0 - Cs)) ≤ valueDiffUpperBound p q τ * (Lp * (c0 - Cs)) :=
        mul_le_mul_of_nonneg_right hK_le (mul_nonneg hLp_nonneg hΔ_pos.le)
      linarith
    have hquad_le : ku / 2 * (c0 - Cs) ^ 2 ≤ valueDiffUpperBound p q τ * Lp * (c0 - Cs) := by
      linarith
    rw [le_div_iff₀ hku_pos]
    have hcancel : (c0 - Cs) * ku * (c0 - Cs) ≤ 2 * valueDiffUpperBound p q τ * Lp * (c0 - Cs) := by
      linarith
    exact le_of_mul_le_mul_right hcancel hΔ_pos

/-- Strict contact reduction upper bound when `C^{s*} < c₀` and `0 < a` (using strict concavity
of `P^a` in `C^s`), showing `c₀ - C^{s*} < 2 K_max L_p / κ_u`. -/
theorem contactReduction_lt {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 < a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    {k τ : ℕ} (hk : k ≤ τ) {Cs : ℝ}
    (hCs_mem : Cs ∈ Set.Icc 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
      (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs)
    (hCs_lt : Cs < staticSusceptibleContact q)
    {Lp : ℝ} (hLp : addictionProbIntervalLipschitz p q Cs s a st ≤ Lp) :
    staticSusceptibleContact q - Cs <
      2 * valueDiffUpperBound p q τ * Lp / flowUtilityStrongConcavity q := by
  set c0 := staticSusceptibleContact q
  set ku := flowUtilityStrongConcavity q
  have hku_pos : 0 < ku := flowUtilityStrongConcavity_pos hq
  have hΔ_pos : 0 < c0 - Cs := sub_pos.mpr hCs_lt
  have hc0_mem : c0 ∈ Set.Icc 0 c0 := ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
  have hopt : bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 ≤
      bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) Cs :=
    hCs_max hc0_mem
  rw [bellmanObj_eq_sub, bellmanObj_eq_sub] at hopt
  set K := q.δ * (susceptibleValue p q s a st k - addictedValue p q k)
  have hK_pos : 0 < K := by
    cases k with
    | zero =>
      exfalso
      have hle : flowUtility q.bs 0 q.γu Cs ≤ susceptibleStaticUtility q := by
        have hsub : Set.Icc 0 c0 ⊆ Set.Icc 0 q.bs := fun C hC ↦
          ⟨hC.1, hC.2.trans
            (by dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
        exact isMaxOn_flowUtility_staticOpt hq.gammau_pos (hsub hCs_mem)
      have hu_gap := flowUtility_quadratic_gap hq 0 hCs_mem.1 hCs_mem.2
      have hK0 : K = 0 := by simp [K]
      rw [hK0, zero_mul, zero_mul, sub_zero, sub_zero] at hopt
      have hsq_pos : 0 < ku / 2 * (c0 - Cs) ^ 2 := mul_pos (half_pos hku_pos) (sq_pos_of_pos hΔ_pos)
      linarith
    | succ m =>
      exact mul_pos hq.delta_pos
        (sub_pos.mpr (addictedValue_lt_susceptibleValue hp hq hs ha.le hst hsum m))
  have hK_le : K ≤ valueDiffUpperBound p q τ :=
    delta_mul_valueDiff_le hp hq hs ha.le hst hsum hk
  have hu_gap := flowUtility_quadratic_gap hq 0 hCs_mem.1 hCs_mem.2
  have hpa_strict : addictionProb p q c0 s a st - addictionProb p q Cs s a st <
      Lp * (c0 - Cs) := by
    have h1 := addictionProb_sub_lt hp hq hs ha hst hCs_mem.1 hCs_lt
    have h2 : addictionProbIntervalLipschitz p q Cs s a st * (c0 - Cs) ≤ Lp * (c0 - Cs) :=
      mul_le_mul_of_nonneg_right hLp hΔ_pos.le
    exact h1.trans_le h2
  have hpa_diff : K * (addictionProb p q c0 s a st - addictionProb p q Cs s a st) <
      valueDiffUpperBound p q τ * Lp * (c0 - Cs) := by
    have h1 : K * (addictionProb p q c0 s a st - addictionProb p q Cs s a st) <
        K * (Lp * (c0 - Cs)) := mul_lt_mul_of_pos_left hpa_strict hK_pos
    have hLp_pos : 0 < Lp := by
      have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
        have h1' : 0 < a * staticAddictedContact q := mul_pos ha (staticAddictedContact_pos hq)
        have h2' : 0 ≤ st * staticReformedContact q :=
          mul_nonneg hst
            (by rw [staticReformedContact_eq hq]; exact (staticSusceptibleContact_pos hq).le)
        linarith
      have hmean_pos : 0 < meanContact q s a st Cs :=
        meanContact_pos hq hs ha.le hst hsum hCs_mem.1 (Or.inl ha)
      have hL_pos : 0 < addictionProbIntervalLipschitz p q Cs s a st := by
        rw [addictionProbIntervalLipschitz_def]
        exact mul_pos (Real.exp_pos _)
          (div_pos (mul_pos (mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hst)) ha) hA0)
            (sq_pos_of_ne_zero hmean_pos.ne'))
      exact hL_pos.trans_le hLp
    have h2 : K * (Lp * (c0 - Cs)) ≤ valueDiffUpperBound p q τ * (Lp * (c0 - Cs)) :=
      mul_le_mul_of_nonneg_right hK_le (mul_pos hLp_pos hΔ_pos).le
    linarith
  have hquad_lt : ku / 2 * (c0 - Cs) ^ 2 < valueDiffUpperBound p q τ * Lp * (c0 - Cs) := by
    linarith
  rw [lt_div_iff₀ hku_pos]
  have hcancel : (c0 - Cs) * ku * (c0 - Cs) < 2 * valueDiffUpperBound p q τ * Lp * (c0 - Cs) := by
    linarith
  exact lt_of_mul_lt_mul_right hcancel hΔ_pos.le

end Papers.arxiv_2607_00421

end
