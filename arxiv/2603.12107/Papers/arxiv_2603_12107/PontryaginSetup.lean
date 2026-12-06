module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor D Olson, Timothy C Reluga, "Social
   Distancing Equilibria in Games under Conventional SI Dynamics", arXiv:2603.12107 (v3),
   https://arxiv.org/abs/2603.12107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2603_12107.DelayStrategies

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Pontryagin Maximum Principle and Decision-Potential System

Formalization of Section 5 and the initial-value well-posedness of Section 6 of Connor D. Olson
and Timothy C. Reluga, *"Social Distancing Equilibria in Games under Conventional SI Dynamics"*
(`arXiv:2603.12107v3`), under standard Lean axioms.

## Main declarations

- `sisdgHamiltonian`, `neg_sisdgHamiltonian_eq_pontryaginHamiltonian`, `IsSISDGAdjoint`,
  `sisdgAdjoint`, `isSISDGAdjoint_sisdgAdjoint`, `eq_sisdgAdjoint`,
  `sisdgDisutility_eq_neg_adjoint_zero`: Pontryagin Hamiltonian (identified with
  `Dynamics.pontryaginHamiltonian`), personal-state adjoint equation, closed-form adjoint
  trajectory, and initial-value disutility identity.
- `sisdgDisutility_sub_eq_integral_adjoint`, `InBestResponseControlSet`, `pontryagin_sufficiency`,
  `pontryagin_sufficiency_nash`, `pontryagin_necessity_at_continuousAt`,
  `pontryagin_necessity_inBestResponse`: exact nonlinear perturbation identity, pointwise
  best-response characterization, Pontryagin sufficiency, and needle-perturbation necessity.
- `IsFilippovIVSolution`, `IsDecisionPotentialSolution`, `IsDecisionPotentialBVP`,
  `adjoint_terminal_zero_implies_mem_Icc`, `adjoint_terminal_zero_implies_init_mem_Icc`,
  `IsFilippovIVSolution.to_decisionPotential`, `IsDecisionPotentialSolution.to_filippovIV`,
  `filippovIV_zero_terminal_iff_decisionPotentialBVP`,
  `isSISDGNashEquilibrium_implies_decisionPotentialBVP`,
  `isSubgamePerfectSISDGNash_implies_decisionPotentialBVP`, `decisionPotential_integrating_factor`,
  `decisionPotential_const_zero`, `decisionPotential_const_inv_efficiency`,
  `IsDecisionPotentialSolution.pos_and_strictMonoOn`, `exists_decisionPotentialSolution`,
  `eq_decisionPotentialSolution`, `exists_unique_decisionPotentialSolution_of_Ioc`,
  `exists_unique_decisionPotentialSolution`: Filippov system, divergence bounds,
  decision-potential coordinate transformation, integrating-factor formula, and global IVP
  well-posedness on `[0, I₀]`.

## Source correspondence

`arXiv:2603.12107v3`:
- Section 5 (`main.tex:860-1063`): Hamiltonian, adjoint ODE, Eq. (31), Eq. (32), Eqs. (33a)–(33c),
  Lemma 1 (`main.tex:945-949`), decision potential `Φ = I(V + 1)` (Eq. (35)), Necessary
  Conditions 1 / Eqs. (37a)–(37c) (`main.tex:1018-1038`), and Lemma 2 / Eq. (38)
  (`main.tex:1043-1050`, stated at zero discounting `h = 0` as in Eq. (37c), with explicit ODE
  regularity hypotheses on `[0, t_f]`).
-/

public section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_12107

@[fun_prop] private lemma continuous_thresholdRisk (m : ℝ) : Continuous (thresholdRisk m) := by
  rw [thresholdRisk_def]; fun_prop

private lemma logistic_den_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    0 < I₀ + (1 - I₀) * Real.exp (-u) := by
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rcases hI₀.1.eq_or_lt with rfl | hpos
  · simpa using hexp
  · nlinarith [hI₀.2]

private lemma exp_logistic_den_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    0 < I₀ * Real.exp u + (1 - I₀) := by
  rcases hI₀.1.eq_or_lt with rfl | hgt
  · norm_num
  · linarith [mul_pos hgt (Real.exp_pos u), hI₀.2]

private lemma integral_ftc_off_finset_Icc {f g : ℝ → ℝ} {a b x y : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable g volume a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y)
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (g t) t) :
    (∫ s in x..y, g s) = f y - f x :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    ((uIcc_of_le hxy).symm ▸ hcont.mono (Icc_subset_Icc hx.1 hy.2))
    (fun s hs ↦ by
      rw [min_eq_left hxy, max_eq_right hxy] at hs
      exact hderiv s ⟨⟨hx.1.trans_lt hs.1.1, hs.1.2.trans_le hy.2⟩, hs.2⟩)
    (intervalIntegrable_mono_Icc hab hxy (Icc_subset_Icc hx.1 hy.2) hint)

/-! ### 1. Pontryagin Hamiltonian, Adjoint `V`, and Perturbation Identity -/

section PontryaginPrinciple

/-- Pontryagin control Hamiltonian `H(m, p, I, V, k, c, cbar)` for the normalized SISDG. -/
def sisdgHamiltonian (m p_state I V k c cbar : ℝ) : ℝ :=
  -(c + thresholdRisk m c * I) * p_state - thresholdRisk m c * I * p_state * V +
    k * thresholdRisk m cbar * I * (1 - I)
/-- Definitional equality for `sisdgHamiltonian`. -/
theorem sisdgHamiltonian_def (m p_state I V k : ℝ) :
    sisdgHamiltonian m p_state I V k = fun c cbar ↦
      -(c + thresholdRisk m c * I) * p_state - thresholdRisk m c * I * p_state * V +
        k * thresholdRisk m cbar * I * (1 - I) := by rfl
/-- Pointwise evaluation of `sisdgHamiltonian`. -/
@[simp, grind =] theorem sisdgHamiltonian_apply (m p_state I V k c cbar : ℝ) :
    sisdgHamiltonian m p_state I V k c cbar =
      -(c + thresholdRisk m c * I) * p_state - thresholdRisk m c * I * p_state * V +
        k * thresholdRisk m cbar * I * (1 - I) := by rfl

/-- Identification of `-sisdgHamiltonian` with the canonical Pontryagin control Hamiltonian
`Dynamics.pontryaginHamiltonian` on `WithLp 2 (ℝ × ℝ)` for state `(p_state, I)` and costate
`(-V, -k)`. -/
theorem neg_sisdgHamiltonian_eq_pontryaginHamiltonian (m p_state I V k c cbar : ℝ) :
    -sisdgHamiltonian m p_state I V k c cbar =
      Dynamics.pontryaginHamiltonian
        (fun _ (x : WithLp 2 (ℝ × ℝ)) (u : ℝ) ↦
          WithLp.toLp 2 (-thresholdRisk m u * x.ofLp.2 * x.ofLp.1,
            thresholdRisk m cbar * x.ofLp.2 * (1 - x.ofLp.2)))
        (fun _ (x : WithLp 2 (ℝ × ℝ)) (u : ℝ) ↦
          (u + thresholdRisk m u * x.ofLp.2) * x.ofLp.1)
        0 (WithLp.toLp 2 (p_state, I)) (WithLp.toLp 2 (-V, -k)) c := by
  simp only [sisdgHamiltonian_apply, Dynamics.pontryaginHamiltonian_apply,
    WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Solution predicate for the personal-state adjoint ODE `V'(t) = σ(c(t)) I(t) (V(t) + 1) + c(t)`
with terminal condition `V(t_f) = 0`. -/
def IsSISDGAdjoint (m t_f : ℝ) (c I V : ℝ → ℝ) : Prop :=
  V t_f = 0 ∧ ContinuousOn V (Icc 0 t_f) ∧
    IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (V t + 1) + c t) volume 0 t_f ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      HasDerivAt V (thresholdRisk m (c t) * I t * (V t + 1) + c t) t
/-- Definitional equality for `IsSISDGAdjoint`. -/
theorem isSISDGAdjoint_def (m t_f : ℝ) (c I V : ℝ → ℝ) :
    IsSISDGAdjoint m t_f c I V = (V t_f = 0 ∧ ContinuousOn V (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (V t + 1) + c t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt V (thresholdRisk m (c t) * I t * (V t + 1) + c t) t) := by rfl
/-- Logical characterization of `IsSISDGAdjoint`. -/
theorem isSISDGAdjoint_iff {m t_f : ℝ} {c I V : ℝ → ℝ} :
    IsSISDGAdjoint m t_f c I V ↔ V t_f = 0 ∧ ContinuousOn V (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (V t + 1) + c t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt V (thresholdRisk m (c t) * I t * (V t + 1) + c t) t := by exact Iff.rfl

/-- Closed-form personal-state adjoint `V(t)` along `(c, cbar)`. -/
noncomputable def sisdgAdjoint (m t_f I₀ : ℝ) (c cbar : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t)⁻¹ *
    ∫ s in t..t_f, (c s + thresholdRisk m (c s) * sisdgPrevalence m I₀ cbar s) *
      sisdgSurvival m c (sisdgPrevalence m I₀ cbar) s
/-- Definitional equality for `sisdgAdjoint`. -/
theorem sisdgAdjoint_def (m t_f I₀ : ℝ) (c cbar : ℝ → ℝ) :
    sisdgAdjoint m t_f I₀ c cbar = fun t ↦
      -(sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t)⁻¹ *
        ∫ s in t..t_f, (c s + thresholdRisk m (c s) * sisdgPrevalence m I₀ cbar s) *
          sisdgSurvival m c (sisdgPrevalence m I₀ cbar) s := by rfl
/-- Pointwise evaluation of `sisdgAdjoint`. -/
@[simp, grind =] theorem sisdgAdjoint_apply (m t_f I₀ : ℝ) (c cbar : ℝ → ℝ) (t : ℝ) :
    sisdgAdjoint m t_f I₀ c cbar t =
      -(sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t)⁻¹ *
        ∫ s in t..t_f, (c s + thresholdRisk m (c s) * sisdgPrevalence m I₀ cbar s) *
          sisdgSurvival m c (sisdgPrevalence m I₀ cbar) s := by rfl

/-- At the terminal horizon `t_f`, `sisdgAdjoint` vanishes. -/
theorem sisdgAdjoint_end (m t_f I₀ : ℝ) (c cbar : ℝ → ℝ) :
    sisdgAdjoint m t_f I₀ c cbar t_f = 0 := by simp [sisdgAdjoint_apply]

/-- Initial disutility identity `D(c, cbar) = -V(0)`. -/
theorem sisdgDisutility_eq_neg_adjoint_zero (m t_f I₀ : ℝ) (c cbar : ℝ → ℝ) :
    sisdgDisutility m t_f I₀ c cbar = -sisdgAdjoint m t_f I₀ c cbar 0 := by
  simp [sisdgDisutility_apply, sisdgAdjoint_apply]

/-- `sisdgAdjoint` solves the personal-state adjoint ODE on `[0, t_f]`. -/
theorem isSISDGAdjoint_sisdgAdjoint {m t_f I₀ : ℝ} {c cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    IsSISDGAdjoint m t_f c (sisdgPrevalence m I₀ cbar) (sisdgAdjoint m t_f I₀ c cbar) := by
  classical
  let I : ℝ → ℝ := sisdgPrevalence m I₀ cbar
  let p : ℝ → ℝ := sisdgSurvival m c I
  let g : ℝ → ℝ := fun s ↦ (c s + thresholdRisk m (c s) * I s) * p s
  have hI_cont : ContinuousOn I (Icc 0 t_f) := continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar
  obtain ⟨_, hp_cont, -, F₁, hp_deriv⟩ :=
    isSISDGSurvival_iff.mp (isSISDGSurvival_sisdgSurvival (m := m) htf hc hI_cont)
  have hg_pw : IsPiecewiseContinuousOn g 0 t_f :=
    hc.comp₃ (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ (q.1 + thresholdRisk m q.1 * q.2.1) *
      q.2.2) hI_cont hp_cont
  have hg_int : IntervalIntegrable g volume 0 t_f := hg_pw.intervalIntegrable htf
  let W : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..t_f, g s) - ∫ s in (0 : ℝ)..t, g s
  have hW_eq : ∀ t ∈ Icc 0 t_f, sisdgAdjoint m t_f I₀ c cbar t = -(p t)⁻¹ * W t := fun t ht ↦ by
    rw [sisdgAdjoint_apply]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc htf ht.1 (Icc_subset_Icc_right ht.2) hg_int)
      (intervalIntegrable_mono_Icc htf ht.2 (Icc_subset_Icc_left ht.1) hg_int)
    dsimp only [W, p, I, g]; rw [← hsplit]; ring
  have hW_cont : ContinuousOn W (Icc 0 t_f) :=
    continuousOn_const.sub (continuousOn_integral_of_piecewiseContinuousOn htf hg_pw)
  have hV_cont : ContinuousOn (sisdgAdjoint m t_f I₀ c cbar) (Icc 0 t_f) :=
    ((hp_cont.inv₀ fun t _ ↦ (sisdgSurvival_pos m c I t).ne').neg.mul hW_cont).congr hW_eq
  have hint_rhs : IntervalIntegrable
      (fun t ↦ thresholdRisk m (c t) * I t * (sisdgAdjoint m t_f I₀ c cbar t + 1) + c t)
      volume 0 t_f :=
    hc.intervalIntegrable_comp₃
      (fun q ↦ thresholdRisk m q.1 * q.2.1 * (q.2.2 + 1) + q.1) htf hI_cont hV_cont
  obtain ⟨F₂, hG_deriv⟩ := hasDerivAt_integral_of_piecewiseContinuousOn htf hg_pw
  refine ⟨sisdgAdjoint_end m t_f I₀ c cbar, hV_cont, hint_rhs, F₁ ∪ F₂, fun t ht ↦ ?_⟩
  have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
  have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
  have hp_pos : 0 < p t := sisdgSurvival_pos m c I t
  have hW_deriv : HasDerivAt W (-g t) t :=
    ((hasDerivAt_const t (∫ s in (0 : ℝ)..t_f, g s)).sub (hG_deriv t ⟨ht.1, ht₂⟩)).congr_deriv
      (by simp)
  have hlocal : (-(p)⁻¹ * W) =ᶠ[𝓝 t] sisdgAdjoint m t_f I₀ c cbar := by
    filter_upwards [isOpen_Ioo.mem_nhds ht.1] with u hu
    exact (hW_eq u (Ioo_subset_Icc_self hu)).symm
  refine (((hp_deriv t ⟨ht.1, ht₁⟩).inv hp_pos.ne').neg.mul hW_deriv).congr_of_eventuallyEq
    hlocal.symm |>.congr_deriv ?_
  have hVt : sisdgAdjoint m t_f I₀ c cbar t = -(p t)⁻¹ * W t := hW_eq t (Ioo_subset_Icc_self ht.1)
  rw [hVt]; dsimp only [Pi.neg_apply, Pi.inv_apply, g, p, I]; field_simp [hp_pos.ne']; ring

private lemma eq_sisdgAdjoint_of_continuousOn {m t_f : ℝ} {c I V₁ V₂ : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hI : ContinuousOn I (Icc 0 t_f))
    (hV₁ : IsSISDGAdjoint m t_f c I V₁) (hV₂ : IsSISDGAdjoint m t_f c I V₂) :
    ∀ t ∈ Icc 0 t_f, V₁ t = V₂ t := by
  classical
  let p : ℝ → ℝ := sisdgSurvival m c I
  obtain ⟨_, hp_cont, -, F_p, hp_deriv⟩ :=
    isSISDGSurvival_iff.mp (isSISDGSurvival_sisdgSurvival (m := m) htf hc hI)
  obtain ⟨hV₁_end, hV₁_cont, -, F₁, hV₁_deriv⟩ := hV₁
  obtain ⟨hV₂_end, hV₂_cont, -, F₂, hV₂_deriv⟩ := hV₂
  have hconst := eq_of_hasDerivAt_zero_off_finset (F := F_p ∪ F₁ ∪ F₂) htf
    (hp_cont.mul (hV₁_cont.sub hV₂_cont)) fun t ht ↦ by
      have htp : t ∉ (F_p : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      exact ((hp_deriv t ⟨ht.1, htp⟩).mul
        ((hV₁_deriv t ⟨ht.1, ht₁⟩).sub (hV₂_deriv t ⟨ht.1, ht₂⟩))).congr_deriv
        (by simp only [Pi.sub_apply]; ring)
  intro t ht
  have h_t := (hconst t ht).trans (hconst t_f ⟨htf, le_rfl⟩).symm
  simp only [Pi.mul_apply, Pi.sub_apply, hV₁_end, hV₂_end, sub_self, mul_zero] at h_t
  exact sub_eq_zero.mp ((mul_eq_zero.mp h_t).resolve_left (sisdgSurvival_pos m c I t).ne')

/-- Uniqueness of solutions to the personal-state adjoint ODE on `[0, t_f]`. -/
theorem eq_sisdgAdjoint {m t_f I₀ : ℝ} {c cbar V : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f)
    (hV : IsSISDGAdjoint m t_f c (sisdgPrevalence m I₀ cbar) V) :
    ∀ t ∈ Icc 0 t_f, V t = sisdgAdjoint m t_f I₀ c cbar t :=
  eq_sisdgAdjoint_of_continuousOn htf hc (continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar)
    hV (isSISDGAdjoint_sisdgAdjoint htf hI₀ hc hcbar)

/-- **Exact nonlinear perturbation identity** comparing `D(c, cbar)` and `D(c_star, cbar)`
via the survival probability `p_c` and the adjoint `sisdgAdjoint` of `c_star`. -/
theorem sisdgDisutility_sub_eq_integral_adjoint {m t_f I₀ : ℝ} {c c_star cbar : ℝ → ℝ}
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hc_star : IsPiecewiseContinuousOn c_star 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    let I := sisdgPrevalence m I₀ cbar
    let p_c := sisdgSurvival m c I
    sisdgDisutility m t_f I₀ c cbar - sisdgDisutility m t_f I₀ c_star cbar =
      ∫ t in (0 : ℝ)..t_f, p_c t *
        ((c t + thresholdRisk m (c t) * I t * (sisdgAdjoint m t_f I₀ c_star cbar t + 1)) -
          (c_star t + thresholdRisk m (c_star t) * I t *
            (sisdgAdjoint m t_f I₀ c_star cbar t + 1))) := by
  classical
  intro I p_c
  let V_star : ℝ → ℝ := sisdgAdjoint m t_f I₀ c_star cbar
  have hI_cont : ContinuousOn I (Icc 0 t_f) := continuousOn_sisdgPrevalence (m := m) htf hI₀ hcbar
  obtain ⟨hp₀, hp_cont, -, F_p, hp_deriv⟩ :=
    isSISDGSurvival_iff.mp (isSISDGSurvival_sisdgSurvival (m := m) htf hc hI_cont)
  obtain ⟨hV_end, hV_cont, -, F_V, hV_deriv⟩ := isSISDGAdjoint_sisdgAdjoint htf hI₀ hc_star hcbar
  let Φ_star : ℝ → ℝ := fun t ↦ I t * (V_star t + 1)
  have hΦ_cont : ContinuousOn Φ_star (Icc 0 t_f) := hI_cont.mul (hV_cont.add continuousOn_const)
  let g_diff : ℝ → ℝ := fun t ↦
    p_c t * ((c t + thresholdRisk m (c t) * I t * (V_star t + 1)) -
      (c_star t + thresholdRisk m (c_star t) * I t * (V_star t + 1)))
  let g_c : ℝ → ℝ := fun t ↦ (c t + thresholdRisk m (c t) * I t) * p_c t
  have hint_c : IntervalIntegrable g_c volume 0 t_f :=
    hc.intervalIntegrable_comp₃ (fun q ↦ (q.1 + thresholdRisk m q.1 * q.2.1) * q.2.2)
      htf hI_cont hp_cont
  have hint_diff : IntervalIntegrable g_diff volume 0 t_f :=
    ((hc.intervalIntegrable_comp₃ (fun q ↦ (q.1 + thresholdRisk m q.1 * q.2.1) * q.2.2)
      htf hΦ_cont hp_cont).sub
      (hc_star.intervalIntegrable_comp₃ (fun q ↦ (q.1 + thresholdRisk m q.1 * q.2.1) * q.2.2)
        htf hΦ_cont hp_cont)).congr (fun t _ ↦ by dsimp only [g_diff, Φ_star]; ring)
  have hftc := integral_ftc_off_finset_Icc (F := F_p ∪ F_V) htf (hp_cont.mul hV_cont)
    (hint_c.sub hint_diff) ⟨le_rfl, htf⟩ ⟨htf, le_rfl⟩ htf fun t ht ↦ by
      have htp : t ∉ (F_p : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      have htV : t ∉ (F_V : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      exact ((hp_deriv t ⟨ht.1, htp⟩).mul (hV_deriv t ⟨ht.1, htV⟩)).congr_deriv
        (by dsimp only [g_c, g_diff]; ring)
  rw [intervalIntegral.integral_sub hint_c hint_diff] at hftc
  have hf_end : p_c t_f * V_star t_f = 0 := by dsimp only [V_star]; rw [hV_end, mul_zero]
  have hf_zero : p_c 0 * V_star 0 = -sisdgDisutility m t_f I₀ c_star cbar := by
    dsimp only [p_c, V_star]; rw [hp₀, one_mul, sisdgDisutility_eq_neg_adjoint_zero]; ring
  rw [sisdgDisutility_apply]
  dsimp only [Pi.mul_apply, g_c, g_diff, V_star, p_c, I] at hftc hf_end hf_zero ⊢
  linarith

/-- For `m > 0` and `Φ < 1 / m`, `u ↦ u + thresholdRisk m u * Φ` is uniquely minimized over
`u ≥ 0` at `u = 0`. -/
theorem thresholdRisk_min_of_lt {m Φ u : ℝ} (hm : 0 < m) (hΦ : Φ < 1 / m) (hu : 0 ≤ u) :
    0 + thresholdRisk m 0 * Φ ≤ u + thresholdRisk m u * Φ ∧
      (0 < u → 0 + thresholdRisk m 0 * Φ < u + thresholdRisk m u * Φ) := by
  have hmΦ : m * Φ < 1 := by linarith [(lt_div_iff₀ hm).mp hΦ]
  rw [thresholdRisk_zero, zero_add, one_mul]
  rcases le_total (m * u) 1 with hle | hge
  · rw [thresholdRisk_eq_of_le hle]
    have hident : u + (1 - m * u) * Φ - Φ = u * (1 - m * Φ) := by ring
    exact ⟨by nlinarith, fun hu_pos ↦ by nlinarith [mul_pos hu_pos (sub_pos.mpr hmΦ)]⟩
  · rw [thresholdRisk_eq_zero_of_ge hge, zero_mul, add_zero]
    have hu_ge : 1 / m ≤ u := (div_le_iff₀ hm).mpr (by linarith)
    exact ⟨le_trans hΦ.le hu_ge, fun _ ↦ lt_of_lt_of_le hΦ hu_ge⟩

/-- For `m > 0` and `Φ = 1 / m`, `u ↦ u + thresholdRisk m u * Φ` attains minimum `1 / m` over
`u ≥ 0` precisely on `u ∈ [0, 1 / m]`. -/
theorem thresholdRisk_min_of_eq {m Φ u : ℝ} (hm : 0 < m) (hΦ : Φ = 1 / m) (hu : 0 ≤ u) :
    1 / m ≤ u + thresholdRisk m u * Φ ∧
      (u + thresholdRisk m u * Φ = 1 / m ↔ u ∈ Icc 0 (1 / m)) := by
  subst hΦ
  rcases le_total (m * u) 1 with hle | hge
  · rw [thresholdRisk_eq_of_le hle]
    have heq : u + (1 - m * u) * (1 / m) = 1 / m := by field_simp [hm.ne']; ring
    exact ⟨heq.ge, ⟨fun _ ↦ ⟨hu, (le_div_iff₀ hm).mpr (by linarith)⟩, fun _ ↦ heq⟩⟩
  · rw [thresholdRisk_eq_zero_of_ge hge, zero_mul, add_zero]
    have hu_ge : 1 / m ≤ u := (div_le_iff₀ hm).mpr (by linarith)
    exact ⟨hu_ge, ⟨fun heq ↦ ⟨hu, heq.le⟩, fun hmem ↦ le_antisymm hmem.2 hu_ge⟩⟩

/-- For `m > 0` and `1 / m < Φ`, `u ↦ u + thresholdRisk m u * Φ` is uniquely minimized over
`u ≥ 0` at `u = 1 / m`. -/
theorem thresholdRisk_min_of_gt {m Φ u : ℝ} (hm : 0 < m) (hΦ : 1 / m < Φ) (hu : 0 ≤ u) :
    1 / m + thresholdRisk m (1 / m) * Φ ≤ u + thresholdRisk m u * Φ ∧
      (u ≠ 1 / m → 1 / m + thresholdRisk m (1 / m) * Φ < u + thresholdRisk m u * Φ) := by
  have hmΦ : 1 < m * Φ := by linarith [(div_lt_iff₀ hm).mp hΦ]
  rw [thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self, zero_mul, add_zero]
  rcases lt_trichotomy u (1 / m) with hlt | rfl | hgt
  · have hmu : m * u ≤ 1 := by linarith [(lt_div_iff₀ hm).mp hlt]
    rw [thresholdRisk_eq_of_le hmu]
    have hdiff : u + (1 - m * u) * Φ - 1 / m = (1 / m - u) * (m * Φ - 1) := by
      field_simp [hm.ne']; ring
    have hpos : 0 < (1 / m - u) * (m * Φ - 1) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hmΦ)
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · rw [thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self, zero_mul, add_zero]
    exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  · have hmu : 1 ≤ m * u := by linarith [(div_lt_iff₀ hm).mp hgt]
    rw [thresholdRisk_eq_zero_of_ge hmu, zero_mul, add_zero]
    exact ⟨hgt.le, fun _ ↦ hgt⟩

/-- Pointwise best-response control correspondence `c*(Φ) ∈ {0}` (`Φ < 1 / m`), `[0, 1 / m]`
(`Φ = 1 / m`), or `{1 / m}` (`Φ > 1 / m`). -/
def InBestResponseControlSet (m Φ u : ℝ) : Prop :=
  (Φ < 1 / m ∧ u = 0) ∨ (Φ = 1 / m ∧ u ∈ Icc 0 (1 / m)) ∨ (1 / m < Φ ∧ u = 1 / m)
/-- Definitional equality for `InBestResponseControlSet`. -/
theorem inBestResponseControlSet_def (m Φ u : ℝ) :
    InBestResponseControlSet m Φ u =
      ((Φ < 1 / m ∧ u = 0) ∨ (Φ = 1 / m ∧ u ∈ Icc 0 (1 / m)) ∨ (1 / m < Φ ∧ u = 1 / m)) := by rfl
/-- Logical characterization of `InBestResponseControlSet`. -/
theorem inBestResponseControlSet_iff {m Φ u : ℝ} :
    InBestResponseControlSet m Φ u ↔
      (Φ < 1 / m ∧ u = 0) ∨ (Φ = 1 / m ∧ u ∈ Icc 0 (1 / m)) ∨ (1 / m < Φ ∧ u = 1 / m) := by
  exact Iff.rfl

/-- Characterization of `InBestResponseControlSet` as global minimization of
`v ↦ v + thresholdRisk m v * Φ` over `v ≥ 0` for `m > 0`. -/
theorem inBestResponseControlSet_iff_isMinOn {m Φ u : ℝ} (hm : 0 < m) :
    InBestResponseControlSet m Φ u ↔
      0 ≤ u ∧ ∀ v ≥ 0, u + thresholdRisk m u * Φ ≤ v + thresholdRisk m v * Φ := by
  constructor
  · rintro (⟨hΦ, rfl⟩ | ⟨rfl, hu⟩ | ⟨hΦ, rfl⟩)
    · exact ⟨le_rfl, fun v hv ↦ (thresholdRisk_min_of_lt hm hΦ hv).1⟩
    · refine ⟨hu.1, fun v hv ↦ ?_⟩
      rw [(thresholdRisk_min_of_eq hm rfl hu.1).2.mpr hu]
      exact (thresholdRisk_min_of_eq hm rfl hv).1
    · exact ⟨div_nonneg zero_le_one hm.le, fun v hv ↦ (thresholdRisk_min_of_gt hm hΦ hv).1⟩
  · rintro ⟨hu, hmin⟩
    rcases lt_trichotomy Φ (1 / m) with hlt | heq | hgt
    · left; refine ⟨hlt, le_antisymm ?_ hu⟩
      by_contra hpos; push Not at hpos
      linarith [(thresholdRisk_min_of_lt hm hlt hu).2 hpos, hmin 0 le_rfl]
    · right; left; refine ⟨heq, (thresholdRisk_min_of_eq hm heq hu).2.mp (le_antisymm ?_ ?_)⟩
      · have h0 := hmin 0 le_rfl; rw [thresholdRisk_zero, zero_add, one_mul] at h0; linarith
      · exact (thresholdRisk_min_of_eq hm heq hu).1
    · right; right; refine ⟨hgt, ?_⟩
      by_contra hne
      linarith [(thresholdRisk_min_of_gt hm hgt hu).2 hne,
        hmin (1 / m) (div_nonneg zero_le_one hm.le)]

private lemma inBestResponseControlSet_nonneg {m Φ u : ℝ} (hm : 0 < m)
    (h : InBestResponseControlSet m Φ u) : 0 ≤ u :=
  ((inBestResponseControlSet_iff_isMinOn hm).mp h).1

/-- **Pontryagin Sufficiency**: if `c_star` minimizes the pointwise Hamiltonian expression
`u ↦ u + thresholdRisk m u * Φ(t)` against `c` off a finite set in `(0, t_f)`, then
`D(c_star, cbar) ≤ D(c, cbar)`. -/
theorem pontryagin_sufficiency {m t_f I₀ : ℝ} {c c_star cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hc_star : IsPiecewiseContinuousOn c_star 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f)
    (hmin : ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      let Φ := sisdgPrevalence m I₀ cbar t * (sisdgAdjoint m t_f I₀ c_star cbar t + 1)
      c_star t + thresholdRisk m (c_star t) * Φ ≤ c t + thresholdRisk m (c t) * Φ) :
    sisdgDisutility m t_f I₀ c_star cbar ≤ sisdgDisutility m t_f I₀ c cbar := by
  obtain ⟨F, hF⟩ := hmin
  have hpert := sisdgDisutility_sub_eq_integral_adjoint (m := m) htf hI₀ hc hc_star hcbar
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..t_f,
      sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t *
        ((c t + thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t *
          (sisdgAdjoint m t_f I₀ c_star cbar t + 1)) -
        (c_star t + thresholdRisk m (c_star t) * sisdgPrevalence m I₀ cbar t *
          (sisdgAdjoint m t_f I₀ c_star cbar t + 1))) := by
    rw [intervalIntegral.integral_of_le htf]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    filter_upwards [ae_not_mem_finset (insert t_f F)] with t ht ht_ioc
    have ht_ioo : t ∈ Ioo 0 t_f \ (F : Set ℝ) :=
      ⟨⟨ht_ioc.1, ht_ioc.2.lt_of_ne fun h ↦ ht (by simp [h])⟩,
        fun h ↦ ht (by simp [Finset.mem_coe.mp h])⟩
    have hle := hF t ht_ioo; dsimp only at hle
    exact mul_nonneg (sisdgSurvival_pos m c (sisdgPrevalence m I₀ cbar) t).le
      (by linarith [show thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t *
        (sisdgAdjoint m t_f I₀ c_star cbar t + 1) =
        thresholdRisk m (c t) * (sisdgPrevalence m I₀ cbar t *
          (sisdgAdjoint m t_f I₀ c_star cbar t + 1)) by ring,
        show thresholdRisk m (c_star t) * sisdgPrevalence m I₀ cbar t *
          (sisdgAdjoint m t_f I₀ c_star cbar t + 1) =
        thresholdRisk m (c_star t) * (sisdgPrevalence m I₀ cbar t *
          (sisdgAdjoint m t_f I₀ c_star cbar t + 1)) by ring])
  linarith

/-- **Pontryagin Sufficiency for Nash Equilibrium**: any admissible strategy `c_star` satisfying
`InBestResponseControlSet` along its own prevalence and adjoint off a finite set is a Nash
equilibrium. -/
theorem pontryagin_sufficiency_nash {m t_f I₀ : ℝ} {c_star : ℝ → ℝ} (hm : 0 < m)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1) (hc_star : IsAdmissibleSISDGStrategy t_f c_star)
    (hbr : ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      InBestResponseControlSet m
        (sisdgPrevalence m I₀ c_star t * (sisdgAdjoint m t_f I₀ c_star c_star t + 1))
        (c_star t)) :
    IsSISDGNashEquilibrium m t_f I₀ c_star := by
  obtain ⟨F, hF⟩ := hbr
  have hc_star' := isAdmissibleSISDGStrategy_iff.mp hc_star
  rw [isSISDGNashEquilibrium_iff]
  refine ⟨hc_star, fun c hc ↦ ?_⟩
  have hc' := isAdmissibleSISDGStrategy_iff.mp hc
  exact pontryagin_sufficiency htf hI₀ hc'.1 hc_star'.1 hc_star'.1
    ⟨F, fun t ht ↦ ((inBestResponseControlSet_iff_isMinOn hm).mp (hF t ht)).2
      (c t) (hc'.2 t (Ioo_subset_Icc_self ht.1))⟩

/-- **Pontryagin Needle-Perturbation Necessity** at continuity points: along any Nash equilibrium
`c_star` (`0 < t_f`, `I₀ ∈ [0, 1]`), at every continuity point `t₀ ∈ (0, t_f)` of `c_star`,
`c_star t₀` minimizes `v ↦ v + thresholdRisk m v * Φ(t₀)` over all `v ≥ 0`. -/
theorem pontryagin_necessity_at_continuousAt {m t_f I₀ t₀ v : ℝ} {c_star : ℝ → ℝ}
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1) (hnash : IsSISDGNashEquilibrium m t_f I₀ c_star)
    (ht₀ : t₀ ∈ Ioo 0 t_f) (hcont : ContinuousAt c_star t₀) (hv : 0 ≤ v) :
    let Φ := sisdgPrevalence m I₀ c_star t₀ * (sisdgAdjoint m t_f I₀ c_star c_star t₀ + 1)
    c_star t₀ + thresholdRisk m (c_star t₀) * Φ ≤ v + thresholdRisk m v * Φ := by
  classical
  intro Φ
  obtain ⟨hc_star_adm, hnash_min⟩ := isSISDGNashEquilibrium_iff.mp hnash
  obtain ⟨hc_star_pw, hc_star_nn⟩ := isAdmissibleSISDGStrategy_iff.mp hc_star_adm
  by_contra hlt; push Not at hlt
  let I : ℝ → ℝ := sisdgPrevalence m I₀ c_star
  let V_star : ℝ → ℝ := sisdgAdjoint m t_f I₀ c_star c_star
  let Φ_fn : ℝ → ℝ := fun t ↦ I t * (V_star t + 1)
  let Δ : ℝ → ℝ := fun t ↦
    (v + thresholdRisk m v * Φ_fn t) - (c_star t + thresholdRisk m (c_star t) * Φ_fn t)
  have hI_cont : ContinuousOn I (Icc 0 t_f) :=
    continuousOn_sisdgPrevalence (m := m) htf.le hI₀ hc_star_pw
  have hV_cont : ContinuousOn V_star (Icc 0 t_f) :=
    (isSISDGAdjoint_sisdgAdjoint htf.le hI₀ hc_star_pw hc_star_pw).2.1
  have hΦ_contAt : ContinuousAt Φ_fn t₀ :=
    ((hI_cont.continuousWithinAt (Ioo_subset_Icc_self ht₀)).continuousAt
      (Icc_mem_nhds ht₀.1 ht₀.2)).mul
      (((hV_cont.continuousWithinAt (Ioo_subset_Icc_self ht₀)).continuousAt
        (Icc_mem_nhds ht₀.1 ht₀.2)).add continuousAt_const)
  have hΔ_contAt : ContinuousAt Δ t₀ := by dsimp only [Δ]; fun_prop
  have hΔ₀ : Δ t₀ < 0 := sub_neg.mpr hlt
  let δ : ℝ := -Δ t₀ / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hΔ_contAt δ hδ
  let ε : ℝ := min (r / 2) (min t₀ (t_f - t₀) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2)))
  have hε_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  let a : ℝ := t₀ - ε
  let b : ℝ := t₀ + ε
  have ha_pos : 0 < a := by
    have : ε ≤ t₀ / 2 := (min_le_right _ _).trans (by linarith [min_le_left t₀ (t_f - t₀)])
    dsimp only [a]; linarith [ht₀.1]
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb_lt : b < t_f := by
    have : ε ≤ (t_f - t₀) / 2 := (min_le_right _ _).trans (by linarith [min_le_right t₀ (t_f - t₀)])
    dsimp only [b]; linarith [ht₀.2]
  let c_ε : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then v else c_star t
  have hc_ε_pw : IsPiecewiseContinuousOn c_ε 0 t_f :=
    (IsPiecewiseContinuousOn.const v 0 t_f).if_mem_Icc hc_star_pw
  have hc_ε_adm : IsAdmissibleSISDGStrategy t_f c_ε := by
    rw [isAdmissibleSISDGStrategy_iff]
    refine ⟨hc_ε_pw, fun t ht ↦ ?_⟩
    dsimp only [c_ε]; split_ifs; exacts [hv, hc_star_nn t ht]
  have hnash_le : 0 ≤ sisdgDisutility m t_f I₀ c_ε c_star -
      sisdgDisutility m t_f I₀ c_star c_star := sub_nonneg.mpr (hnash_min c_ε hc_ε_adm)
  have hpert :=
    sisdgDisutility_sub_eq_integral_adjoint (m := m) htf.le hI₀ hc_ε_pw hc_star_pw hc_star_pw
  let p_ε : ℝ → ℝ := sisdgSurvival m c_ε I
  let Δ_ε : ℝ → ℝ := fun t ↦
    (c_ε t + thresholdRisk m (c_ε t) * I t * (V_star t + 1)) -
      (c_star t + thresholdRisk m (c_star t) * I t * (V_star t + 1))
  have hint_full : IntervalIntegrable (fun t ↦ p_ε t * Δ_ε t) volume 0 t_f := by
    have hp_cont := continuousOn_sisdgSurvival (m := m) htf.le hc_ε_pw hI_cont
    have hΦ_cont_on : ContinuousOn Φ_fn (Icc 0 t_f) := hI_cont.mul (hV_cont.add continuousOn_const)
    exact ((hc_ε_pw.intervalIntegrable_comp₃
      (fun q ↦ (q.1 + thresholdRisk m q.1 * q.2.1) * q.2.2) htf.le hΦ_cont_on hp_cont).sub
      (hc_star_pw.intervalIntegrable_comp₃
        (fun q ↦ (q.1 + thresholdRisk m q.1 * q.2.1) * q.2.2) htf.le hΦ_cont_on hp_cont)).congr
      (fun t _ ↦ by dsimp only [Δ_ε, Φ_fn]; ring)
  have h0a := intervalIntegrable_mono_Icc htf.le ha_pos.le
    (Icc_subset_Icc_right (hab.le.trans hb_lt.le)) hint_full
  have hab_int := intervalIntegrable_mono_Icc htf.le hab.le
    (Icc_subset_Icc ha_pos.le hb_lt.le) hint_full
  have hbt := intervalIntegrable_mono_Icc htf.le hb_lt.le
    (Icc_subset_Icc_left (ha_pos.le.trans hab.le)) hint_full
  have hsplit : (∫ t in (0 : ℝ)..t_f, p_ε t * Δ_ε t) =
      (∫ t in (0 : ℝ)..a, p_ε t * Δ_ε t) + (∫ t in a..b, p_ε t * Δ_ε t) +
        (∫ t in b..t_f, p_ε t * Δ_ε t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h0a hab_int,
      intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab_int) hbt]
  have hint_left_zero : (∫ t in (0 : ℝ)..a, p_ε t * Δ_ε t) = 0 := by
    rw [intervalIntegral.integral_of_le ha_pos.le]
    have hae : (fun t ↦ p_ε t * Δ_ε t) =ᵐ[volume.restrict (Ioc 0 a)] 0 := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [ae_not_mem_finset ({a} : Finset ℝ)] with t ht ht_ioc
      have hnot : t ∉ Icc a b := fun h ↦
        not_le_of_gt (ht_ioc.2.lt_of_ne fun h' ↦ ht (by simp [h'])) h.1
      dsimp only [Δ_ε, c_ε]; rw [ite_eq_right hnot]; simp
    rw [integral_congr_ae hae]; simp
  have hint_right_zero : (∫ t in b..t_f, p_ε t * Δ_ε t) = 0 := by
    rw [intervalIntegral.integral_of_le hb_lt.le]
    have hae : (fun t ↦ p_ε t * Δ_ε t) =ᵐ[volume.restrict (Ioc b t_f)] 0 := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards with t ht_ioc
      dsimp only [Δ_ε, c_ε]; rw [ite_eq_right fun h ↦ not_lt_of_ge h.2 ht_ioc.1]; simp
    rw [integral_congr_ae hae]; simp
  obtain ⟨_, M, _, hbdd_ε⟩ := isPiecewiseContinuousOn_iff.mp hc_ε_pw
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hbdd_ε 0 ⟨le_rfl, htf.le⟩)
  let B : ℝ := 1 + |m| * M
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let c_min : ℝ := Real.exp (-t_f * B)
  have hc_min_pos : 0 < c_min := Real.exp_pos _
  have hp_min_le : ∀ t ∈ Icc a b, c_min ≤ p_ε t := fun t ht ↦ by
    dsimp only [p_ε, c_min]; rw [sisdgSurvival_apply]
    refine Real.exp_le_exp.mpr ?_
    have hint_risk : IntervalIntegrable (fun s ↦ thresholdRisk m (c_ε s) * I s) volume 0 t_f :=
      (hc_ε_pw.comp (continuous_thresholdRisk m)).mul_continuousOn hI_cont
        |>.intervalIntegrable htf.le
    have ht_cc : t ∈ Icc 0 t_f := ⟨ha_pos.le.trans ht.1, ht.2.trans hb_lt.le⟩
    have hle : (∫ s in (0 : ℝ)..t, thresholdRisk m (c_ε s) * I s) ≤ t * B := by
      calc (∫ s in (0 : ℝ)..t, thresholdRisk m (c_ε s) * I s) ≤ ∫ _ in (0 : ℝ)..t, B :=
            intervalIntegral.integral_mono_on ht_cc.1
              (intervalIntegrable_mono_Icc htf.le ht_cc.1 (Icc_subset_Icc_right ht_cc.2) hint_risk)
              (intervalIntegrable_const (μ := volume)) fun s hs ↦ by
                have hcs : |c_ε s| ≤ M := hbdd_ε s ⟨hs.1, hs.2.trans ht_cc.2⟩
                have hrisk_le : thresholdRisk m (c_ε s) ≤ B := by
                  rw [thresholdRisk_apply]; dsimp only [B]
                  exact max_le hB_nn (by linarith [neg_le_abs (m * c_ε s), abs_mul m (c_ε s),
                    mul_le_mul_of_nonneg_left hcs (abs_nonneg m)])
                exact (mul_le_mul_of_nonneg_right hrisk_le
                  (hI₀.1.trans (sisdgPrevalence_mem_Icc hI₀ hs.1 c_star).1)).trans
                  (mul_le_of_le_one_right hB_nn (sisdgPrevalence_mem_Icc hI₀ hs.1 c_star).2)
        _ = t * B := by simp
    linarith [mul_le_mul_of_nonneg_right ht_cc.2 hB_nn]
  have hmid_le : (∫ t in a..b, p_ε t * Δ_ε t) ≤ (b - a) * (-c_min * δ) := by
    calc (∫ t in a..b, p_ε t * Δ_ε t) ≤ ∫ _ in a..b, (-c_min * δ) :=
          intervalIntegral.integral_mono_on hab.le hab_int (intervalIntegrable_const (μ := volume))
            fun t ht ↦ by
              have hce : c_ε t = v := ite_eq_left ht
              have hΔ_eq : Δ_ε t = Δ t := by simp only [Δ_ε, Δ, Φ_fn, hce]; ring
              have hdist : dist t t₀ < r := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by dsimp only [a] at ht; linarith [ht.1, hε_r],
                  by dsimp only [b] at ht; linarith [ht.2, hε_r]⟩
              have hΔt : Δ t ≤ -δ := by
                have := hr hdist; rw [Real.dist_eq, abs_lt] at this
                dsimp only [δ] at this ⊢; linarith [this.2]
              calc p_ε t * Δ_ε t = p_ε t * Δ t := by rw [hΔ_eq]
                _ ≤ p_ε t * (-δ) := mul_le_mul_of_nonneg_left hΔt (sisdgSurvival_pos m c_ε I t).le
                _ ≤ c_min * (-δ) := mul_le_mul_of_nonpos_right (hp_min_le t ht) (by linarith)
                _ = -c_min * δ := by ring
      _ = (b - a) * (-c_min * δ) := by simp; ring
  have hmid_neg : (b - a) * (-c_min * δ) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hab) (by nlinarith)
  dsimp only [p_ε, Δ_ε, I, V_star] at hpert hsplit hint_left_zero hint_right_zero hmid_le
  linarith

/-- **Pontryagin Needle-Perturbation Necessity** in best-response form: for `m > 0`, `t_f ≥ 0`,
and `I₀ ∈ [0, 1]`, any Nash equilibrium `c_star` satisfies `InBestResponseControlSet` along its
prevalence and adjoint off a finite set in `(0, t_f)`. -/
theorem pontryagin_necessity_inBestResponse {m t_f I₀ : ℝ} {c_star : ℝ → ℝ} (hm : 0 < m)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Icc 0 1) (hnash : IsSISDGNashEquilibrium m t_f I₀ c_star) :
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      InBestResponseControlSet m
        (sisdgPrevalence m I₀ c_star t * (sisdgAdjoint m t_f I₀ c_star c_star t + 1))
        (c_star t) := by
  rcases htf.eq_or_lt with rfl | htf_pos
  · refine ⟨∅, fun t ht ↦ ?_⟩; exfalso; linarith [ht.1.1, ht.1.2]
  · obtain ⟨hc_pw, hc_nn⟩ :=
      isAdmissibleSISDGStrategy_iff.mp (isSISDGNashEquilibrium_iff.mp hnash).1
    obtain ⟨F, hF⟩ := hc_pw.exists_finset_continuousAt
    refine ⟨F, fun t ht ↦ (inBestResponseControlSet_iff_isMinOn hm).mpr
      ⟨hc_nn t (Ioo_subset_Icc_self ht.1), fun v hv ↦ ?_⟩⟩
    have hnec := pontryagin_necessity_at_continuousAt htf_pos hI₀ hnash ht.1 (hF t ht) hv
    dsimp only at hnec
    linarith [show thresholdRisk m (c_star t) * sisdgPrevalence m I₀ c_star t *
      (sisdgAdjoint m t_f I₀ c_star c_star t + 1) =
      thresholdRisk m (c_star t) * (sisdgPrevalence m I₀ c_star t *
        (sisdgAdjoint m t_f I₀ c_star c_star t + 1)) by ring,
      show thresholdRisk m v * sisdgPrevalence m I₀ c_star t *
        (sisdgAdjoint m t_f I₀ c_star c_star t + 1) =
      thresholdRisk m v * (sisdgPrevalence m I₀ c_star t *
        (sisdgAdjoint m t_f I₀ c_star c_star t + 1)) by ring]

end PontryaginPrinciple

/-! ### 2. Filippov System, Divergence Lemma, and Decision Potential Transformation -/

section DecisionPotentialSystem

/-- Solution predicate for the coupled Filippov initial-value problem in `(I, V, c)`. -/
def IsFilippovIVSolution (m t_f I₀ V₀ : ℝ) (I V c : ℝ → ℝ) : Prop :=
  I 0 = I₀ ∧ V 0 = V₀ ∧ IsPiecewiseContinuousOn c 0 t_f ∧
    ContinuousOn I (Icc 0 t_f) ∧ ContinuousOn V (Icc 0 t_f) ∧
    IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (1 - I t)) volume 0 t_f ∧
    IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (V t + 1) + c t) volume 0 t_f ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      InBestResponseControlSet m (I t * (V t + 1)) (c t) ∧
        HasDerivAt I (thresholdRisk m (c t) * I t * (1 - I t)) t ∧
        HasDerivAt V (thresholdRisk m (c t) * I t * (V t + 1) + c t) t
/-- Definitional equality for `IsFilippovIVSolution`. -/
theorem isFilippovIVSolution_def (m t_f I₀ V₀ : ℝ) (I V c : ℝ → ℝ) :
    IsFilippovIVSolution m t_f I₀ V₀ I V c =
      (I 0 = I₀ ∧ V 0 = V₀ ∧ IsPiecewiseContinuousOn c 0 t_f ∧
        ContinuousOn I (Icc 0 t_f) ∧ ContinuousOn V (Icc 0 t_f) ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (1 - I t)) volume 0 t_f ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (V t + 1) + c t) volume 0 t_f ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
          InBestResponseControlSet m (I t * (V t + 1)) (c t) ∧
            HasDerivAt I (thresholdRisk m (c t) * I t * (1 - I t)) t ∧
            HasDerivAt V (thresholdRisk m (c t) * I t * (V t + 1) + c t) t) := by rfl
/-- Logical characterization of `IsFilippovIVSolution`. -/
theorem isFilippovIVSolution_iff {m t_f I₀ V₀ : ℝ} {I V c : ℝ → ℝ} :
    IsFilippovIVSolution m t_f I₀ V₀ I V c ↔
      I 0 = I₀ ∧ V 0 = V₀ ∧ IsPiecewiseContinuousOn c 0 t_f ∧
        ContinuousOn I (Icc 0 t_f) ∧ ContinuousOn V (Icc 0 t_f) ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (1 - I t)) volume 0 t_f ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (V t + 1) + c t) volume 0 t_f ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
          InBestResponseControlSet m (I t * (V t + 1)) (c t) ∧
            HasDerivAt I (thresholdRisk m (c t) * I t * (1 - I t)) t ∧
            HasDerivAt V (thresholdRisk m (c t) * I t * (V t + 1) + c t) t := by exact Iff.rfl

/-- Solution predicate for the decision-potential Filippov initial-value problem in `(I, Φ, c)`. -/
def IsDecisionPotentialSolution (m t_f I₀ Φ₀ : ℝ) (I Φ c : ℝ → ℝ) : Prop :=
  I 0 = I₀ ∧ Φ 0 = Φ₀ ∧ IsPiecewiseContinuousOn c 0 t_f ∧
    ContinuousOn I (Icc 0 t_f) ∧ ContinuousOn Φ (Icc 0 t_f) ∧
    IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (1 - I t)) volume 0 t_f ∧
    IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * Φ t + c t * I t) volume 0 t_f ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      InBestResponseControlSet m (Φ t) (c t) ∧
        HasDerivAt I (thresholdRisk m (c t) * I t * (1 - I t)) t ∧
        HasDerivAt Φ (thresholdRisk m (c t) * Φ t + c t * I t) t
/-- Definitional equality for `IsDecisionPotentialSolution`. -/
theorem isDecisionPotentialSolution_def (m t_f I₀ Φ₀ : ℝ) (I Φ c : ℝ → ℝ) :
    IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c =
      (I 0 = I₀ ∧ Φ 0 = Φ₀ ∧ IsPiecewiseContinuousOn c 0 t_f ∧
        ContinuousOn I (Icc 0 t_f) ∧ ContinuousOn Φ (Icc 0 t_f) ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (1 - I t)) volume 0 t_f ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * Φ t + c t * I t) volume 0 t_f ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
          InBestResponseControlSet m (Φ t) (c t) ∧
            HasDerivAt I (thresholdRisk m (c t) * I t * (1 - I t)) t ∧
            HasDerivAt Φ (thresholdRisk m (c t) * Φ t + c t * I t) t) := by rfl
/-- Logical characterization of `IsDecisionPotentialSolution`. -/
theorem isDecisionPotentialSolution_iff {m t_f I₀ Φ₀ : ℝ} {I Φ c : ℝ → ℝ} :
    IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c ↔
      I 0 = I₀ ∧ Φ 0 = Φ₀ ∧ IsPiecewiseContinuousOn c 0 t_f ∧
        ContinuousOn I (Icc 0 t_f) ∧ ContinuousOn Φ (Icc 0 t_f) ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (1 - I t)) volume 0 t_f ∧
        IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * Φ t + c t * I t) volume 0 t_f ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
          InBestResponseControlSet m (Φ t) (c t) ∧
            HasDerivAt I (thresholdRisk m (c t) * I t * (1 - I t)) t ∧
            HasDerivAt Φ (thresholdRisk m (c t) * Φ t + c t * I t) t := by exact Iff.rfl

/-- Boundary-value problem predicate in decision-potential coordinates: a decision-potential
solution satisfying `Φ(t_f) = I(t_f)`. -/
def IsDecisionPotentialBVP (m t_f I₀ : ℝ) (I Φ c : ℝ → ℝ) : Prop :=
  IsDecisionPotentialSolution m t_f I₀ (Φ 0) I Φ c ∧ Φ t_f = I t_f
/-- Definitional equality for `IsDecisionPotentialBVP`. -/
theorem isDecisionPotentialBVP_def (m t_f I₀ : ℝ) (I Φ c : ℝ → ℝ) :
    IsDecisionPotentialBVP m t_f I₀ I Φ c =
      (IsDecisionPotentialSolution m t_f I₀ (Φ 0) I Φ c ∧ Φ t_f = I t_f) := by rfl
/-- Logical characterization of `IsDecisionPotentialBVP`. -/
theorem isDecisionPotentialBVP_iff {m t_f I₀ : ℝ} {I Φ c : ℝ → ℝ} :
    IsDecisionPotentialBVP m t_f I₀ I Φ c ↔
      IsDecisionPotentialSolution m t_f I₀ (Φ 0) I Φ c ∧ Φ t_f = I t_f := by exact Iff.rfl

private lemma hitting_time_lt_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hfa : f a < 0) (hfb : 0 ≤ f b) :
    ∃ t₁ ∈ Ioc a b, f t₁ = 0 ∧ ∀ t ∈ Ico a t₁, f t < 0 := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' Ici 0
  have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hfb⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ h ↦ h.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_lt : a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
    have : 0 ≤ f a := heq ▸ ht₁_mem.2; linarith
  have hlt_on : ∀ t ∈ Ico a t₁, f t < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hge⟩) ht.2
  refine ⟨t₁, ⟨ha_lt, ht₁_mem.1.2⟩, le_antisymm ?_ ht₁_mem.2, hlt_on⟩
  by_contra hgt; push Not at hgt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hcont.continuousWithinAt ht₁_mem.1) (f t₁) hgt
  let t_mid : ℝ := max a (t₁ - δ / 2)
  have ht_mid_ico : t_mid ∈ Ico a t₁ := ⟨le_max_left _ _, max_lt ha_lt (by linarith)⟩
  have hdist : dist t_mid t₁ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_mid_ico.2)]
    have : t₁ - δ / 2 ≤ t_mid := le_max_right _ _; linarith
  have hdiff := hδ ⟨ht_mid_ico.1, ht_mid_ico.2.le.trans ht₁_mem.1.2⟩ hdist
  rw [Real.dist_eq, abs_lt] at hdiff
  linarith [hlt_on t_mid ht_mid_ico]

private lemma prevalence_mem_Icc_of_ode {m t_f I₀ : ℝ} {I c : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hI_init : I 0 = I₀) (hc_pw : IsPiecewiseContinuousOn c 0 t_f)
    (hI_cont : ContinuousOn I (Icc 0 t_f))
    (hint_I : IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * (1 - I t)) volume 0 t_f)
    (hI_deriv : ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      HasDerivAt I (thresholdRisk m (c t) * I t * (1 - I t)) t) :
    ∀ t ∈ Icc 0 t_f, I t ∈ Icc I₀ 1 := by
  have hI_eq := eq_sisdgPrevalence htf hI₀ hc_pw
    (isSISDGPrevalence_iff.mpr ⟨hI_init, hI_cont, hint_I, hI_deriv⟩)
  exact fun t ht ↦ hI_eq t ht ▸ sisdgPrevalence_mem_Icc hI₀ ht.1 c

/-- **Adjoint Divergence Lemma** (trajectory form): if `m > 0`, `I₀ ∈ (0, 1]`, `(I, V, c)` solves
the Filippov ODE on `[0, t_f]` (`0 ≤ t_f`), and `V(t_f) = 0`, then `V(t) ∈ [-1, 0]` for all
`t ∈ [0, t_f]`. -/
theorem adjoint_terminal_zero_implies_mem_Icc {m t_f I₀ V₀ : ℝ} {I V c : ℝ → ℝ} (hm : 0 < m)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) (hsol : IsFilippovIVSolution m t_f I₀ V₀ I V c)
    (hVtf : V t_f = 0) : ∀ t ∈ Icc 0 t_f, V t ∈ Icc (-1) 0 := by
  obtain ⟨hI_init, _, hc_pw, hI_cont, hV_cont, hint_I, hint_V, F, hF⟩ := hsol
  have hI_mem := prevalence_mem_Icc_of_ode htf ⟨hI₀.1.le, hI₀.2⟩ hI_init hc_pw hI_cont hint_I
    ⟨F, fun t ht ↦ (hF t ht).2.1⟩
  have hI_pos : ∀ t ∈ Icc 0 t_f, 0 < I t := fun t ht ↦ hI₀.1.trans_le (hI_mem t ht).1
  intro t₀ ht₀; refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨t₁, ht₁, hVt₁, hlt_on⟩ := hitting_time_lt_of_continuousOn ht₀.2
      ((hV_cont.add (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) (Icc 0 t_f))).mono
        (Icc_subset_Icc_left ht₀.1)) (by simp; linarith) (by simp [hVtf])
    have hanti := strictAntiOn_of_hasDerivAt_neg_off_finset (F := F) ht₁.1.le
      (hV_cont.mono (Icc_subset_Icc ht₀.1 ht₁.2))
      (intervalIntegrable_mono_Icc htf ht₁.1.le (Icc_subset_Icc ht₀.1 ht₁.2) hint_V)
      fun t ht ↦ by
        have ht_full : t ∈ Ioo 0 t_f \ (F : Set ℝ) :=
          ⟨⟨ht₀.1.trans_lt ht.1.1, ht.1.2.trans_le ht₁.2⟩, ht.2⟩
        obtain ⟨hbr, _, hVd⟩ := hF t ht_full
        have hVt_lt : V t < -1 := by have := hlt_on t ⟨ht.1.1.le, ht.1.2⟩; simp at this; linarith
        have hIt_pos : 0 < I t := hI_pos t (Ioo_subset_Icc_self ht_full.1)
        have hΦ_neg : I t * (V t + 1) < 1 / m :=
          lt_trans (mul_neg_of_pos_of_neg hIt_pos (by linarith)) (div_pos zero_lt_one hm)
        have hct : c t = 0 := by
          rcases hbr with ⟨_, h0⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩ <;> [exact h0; linarith; linarith]
        refine ⟨hVd, ?_⟩
        rw [hct, thresholdRisk_zero, one_mul, add_zero]
        exact mul_neg_of_pos_of_neg hIt_pos (by linarith)
    have := hanti ⟨le_rfl, ht₁.1.le⟩ ⟨ht₁.1.le, le_rfl⟩ ht₁.1; simp at hVt₁; linarith
  · by_contra hgt; push Not at hgt
    obtain ⟨t₁, ht₁, hVt₁, hgt_on⟩ := hitting_time_lt_of_continuousOn ht₀.2
      (hV_cont.neg.mono (Icc_subset_Icc_left ht₀.1)) (by simp; linarith) (by simp [hVtf])
    have hmono := strictMonoOn_of_hasDerivAt_pos_off_finset (F := F) ht₁.1.le
      (hV_cont.mono (Icc_subset_Icc ht₀.1 ht₁.2))
      (intervalIntegrable_mono_Icc htf ht₁.1.le (Icc_subset_Icc ht₀.1 ht₁.2) hint_V)
      fun t ht ↦ by
        have ht_full : t ∈ Ioo 0 t_f \ (F : Set ℝ) :=
          ⟨⟨ht₀.1.trans_lt ht.1.1, ht.1.2.trans_le ht₁.2⟩, ht.2⟩
        obtain ⟨hbr, _, hVd⟩ := hF t ht_full
        have hVt_pos : 0 < V t := by have hneg : -V t < 0 := hgt_on t ⟨ht.1.1.le, ht.1.2⟩; linarith
        have hIt_pos : 0 < I t := hI_pos t (Ioo_subset_Icc_self ht_full.1)
        refine ⟨hVd, ?_⟩
        rcases hbr with ⟨_, h0⟩ | ⟨_, hc_mem⟩ | ⟨_, hinv⟩
        · rw [h0, thresholdRisk_zero, one_mul, add_zero]; exact mul_pos hIt_pos (by linarith)
        · have h1 : 0 ≤ thresholdRisk m (c t) * I t * (V t + 1) :=
            mul_nonneg (mul_nonneg (thresholdRisk_nonneg m (c t)) hIt_pos.le) (by linarith)
          rcases hc_mem.1.eq_or_lt with h0 | hc_pos
          · rw [← h0, thresholdRisk_zero, one_mul, add_zero]; exact mul_pos hIt_pos (by linarith)
          · linarith
        · rw [hinv, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self,
            zero_mul, zero_mul, zero_add]; exact div_pos zero_lt_one hm
    have := hmono ⟨le_rfl, ht₁.1.le⟩ ⟨ht₁.1.le, le_rfl⟩ ht₁.1; simp at hVt₁; linarith

/-- **Adjoint Divergence Lemma** (initial-value form): if `m > 0`, `I₀ ∈ (0, 1]`, `(I, V, c)` solves
the Filippov ODE on `[0, t_f]` (`0 ≤ t_f`), and `V(t_f) = 0`, then `V₀ ∈ [-1, 0]`. -/
theorem adjoint_terminal_zero_implies_init_mem_Icc {m t_f I₀ V₀ : ℝ} {I V c : ℝ → ℝ} (hm : 0 < m)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) (hsol : IsFilippovIVSolution m t_f I₀ V₀ I V c)
    (hVtf : V t_f = 0) : V₀ ∈ Icc (-1) 0 := by
  rw [← hsol.2.1]; exact adjoint_terminal_zero_implies_mem_Icc hm htf hI₀ hsol hVtf 0 ⟨le_rfl, htf⟩

/-- Forward coordinate transformation `Φ(t) = I(t)(V(t) + 1)` from `(I, V, c)` to
decision-potential coordinates `(I, Φ, c)`. -/
theorem IsFilippovIVSolution.to_decisionPotential {m t_f I₀ V₀ : ℝ} {I V c : ℝ → ℝ}
    (htf : 0 ≤ t_f) (hsol : IsFilippovIVSolution m t_f I₀ V₀ I V c) :
    IsDecisionPotentialSolution m t_f I₀ (I₀ * (V₀ + 1)) I (fun t ↦ I t * (V t + 1)) c := by
  obtain ⟨hI₀, hV₀, hc_pw, hI_cont, hV_cont, hint_I, _, F, hF⟩ := hsol
  have hΦ_cont : ContinuousOn (fun t ↦ I t * (V t + 1)) (Icc 0 t_f) :=
    hI_cont.mul (hV_cont.add continuousOn_const)
  refine ⟨hI₀, by simp [hI₀, hV₀], hc_pw, hI_cont, hΦ_cont, hint_I,
    hc_pw.intervalIntegrable_comp₃ (fun q ↦ thresholdRisk m q.1 * q.2.1 + q.1 * q.2.2)
      htf hΦ_cont hI_cont, F, fun t ht ↦ ?_⟩
  obtain ⟨hbr, hId, hVd⟩ := hF t ht
  exact ⟨hbr, hId, (hId.mul (hVd.add_const 1)).congr_deriv (by ring)⟩

/-- Inverse coordinate transformation `V(t) = Φ(t) / I(t) - 1` from decision-potential
coordinates `(I, Φ, c)` back to `(I, V, c)` when `I₀ ∈ (0, 1]`. -/
theorem IsDecisionPotentialSolution.to_filippovIV {m t_f I₀ Φ₀ : ℝ} {I Φ c : ℝ → ℝ}
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) (hsol : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c) :
    IsFilippovIVSolution m t_f I₀ (Φ₀ / I₀ - 1) I (fun t ↦ Φ t / I t - 1) c := by
  obtain ⟨hI_init, hΦ_init, hc_pw, hI_cont, hΦ_cont, hint_I, _, F, hF⟩ := hsol
  have hI_mem := prevalence_mem_Icc_of_ode htf ⟨hI₀.1.le, hI₀.2⟩ hI_init hc_pw hI_cont hint_I
    ⟨F, fun t ht ↦ (hF t ht).2.1⟩
  have hI_pos : ∀ t ∈ Icc 0 t_f, 0 < I t := fun t ht ↦ hI₀.1.trans_le (hI_mem t ht).1
  have hV_cont : ContinuousOn (fun t ↦ Φ t / I t - 1) (Icc 0 t_f) :=
    (hΦ_cont.div hI_cont fun t ht ↦ (hI_pos t ht).ne').sub continuousOn_const
  refine ⟨hI_init, by simp [hI_init, hΦ_init], hc_pw, hI_cont, hV_cont, hint_I,
    hc_pw.intervalIntegrable_comp₃ (fun q ↦ thresholdRisk m q.1 * q.2.1 * (q.2.2 + 1) + q.1)
      htf hI_cont hV_cont, F, fun t ht ↦ ?_⟩
  obtain ⟨hbr, hId, hΦd⟩ := hF t ht
  have hIt_ne : I t ≠ 0 := (hI_pos t (Ioo_subset_Icc_self ht.1)).ne'
  have hIV_eq : I t * (Φ t / I t - 1 + 1) = Φ t := by field_simp [hIt_ne]; ring
  exact ⟨by rwa [hIV_eq], hId, ((hΦd.div hId hIt_ne).sub_const 1).congr_deriv
    (by field_simp [hIt_ne]; ring)⟩

/-- Equivalence between Filippov trajectories with terminal condition `V(t_f) = 0` and
decision-potential BVP trajectories with `Φ(t_f) = I(t_f)`. -/
theorem filippovIV_zero_terminal_iff_decisionPotentialBVP {m t_f I₀ : ℝ} {I Φ c : ℝ → ℝ}
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) :
    IsDecisionPotentialBVP m t_f I₀ I Φ c ↔
      ∃ V₀, IsFilippovIVSolution m t_f I₀ V₀ I (fun t ↦ Φ t / I t - 1) c ∧
        (Φ t_f / I t_f - 1) = 0 := by
  constructor
  · intro ⟨hsol, hterm⟩
    have hI_mem := prevalence_mem_Icc_of_ode htf ⟨hI₀.1.le, hI₀.2⟩ hsol.1 hsol.2.2.1
      hsol.2.2.2.1 hsol.2.2.2.2.2.1
      ⟨hsol.2.2.2.2.2.2.2.choose, fun t ht ↦ (hsol.2.2.2.2.2.2.2.choose_spec t ht).2.1⟩
    exact ⟨Φ 0 / I₀ - 1, hsol.to_filippovIV htf hI₀,
      by rw [hterm, div_self (hI₀.1.trans_le (hI_mem t_f ⟨htf, le_rfl⟩).1).ne', sub_self]⟩
  · rintro ⟨V₀, hfil, hVtf⟩
    have hI_mem := prevalence_mem_Icc_of_ode htf ⟨hI₀.1.le, hI₀.2⟩ hfil.1 hfil.2.2.1
      hfil.2.2.2.1 hfil.2.2.2.2.2.1
      ⟨hfil.2.2.2.2.2.2.2.choose, fun t ht ↦ (hfil.2.2.2.2.2.2.2.choose_spec t ht).2.1⟩
    have hI_pos : ∀ t ∈ Icc 0 t_f, 0 < I t := fun t ht ↦ hI₀.1.trans_le (hI_mem t ht).1
    have hΦ_eq : ∀ t ∈ Icc 0 t_f, I t * ((Φ t / I t - 1) + 1) = Φ t := fun t ht ↦ by
      have hne := (hI_pos t ht).ne'; field_simp [hne]; ring
    obtain ⟨hI₀', _, hc_pw, hI_cont, _, hint_I, _, F, hF⟩ := hfil.to_decisionPotential htf
    have hΦ_cont : ContinuousOn Φ (Icc 0 t_f) :=
      (hI_cont.mul ((hfil.2.2.2.2.1).add continuousOn_const)).congr fun t ht ↦ (hΦ_eq t ht).symm
    refine ⟨⟨hI₀', rfl, hc_pw, hI_cont, hΦ_cont, hint_I,
      hc_pw.intervalIntegrable_comp₃ (fun q ↦ thresholdRisk m q.1 * q.2.1 + q.1 * q.2.2)
        htf hΦ_cont hI_cont, F, fun t ht ↦ ?_⟩,
      (div_eq_one_iff_eq (hI_pos t_f ⟨htf, le_rfl⟩).ne').mp (by linarith)⟩
    obtain ⟨hbr, hId, hΦd⟩ := hF t ht
    have ht_cc := Ioo_subset_Icc_self ht.1
    have hlocal : Φ =ᶠ[𝓝 t] fun s ↦ I s * ((Φ s / I s - 1) + 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht.1] with s hs
      exact (hΦ_eq s (Ioo_subset_Icc_self hs)).symm
    exact ⟨by dsimp only at hbr; rwa [hΦ_eq t ht_cc] at hbr, hId,
      (hΦd.congr_of_eventuallyEq hlocal).congr_deriv (by dsimp only; rw [hΦ_eq t ht_cc])⟩

/-- **Necessary Conditions**: every full-game Nash equilibrium `c_star` (`m > 0`, `t_f ≥ 0`,
`I₀ ∈ (0, 1]`) induces a solution `(I, Φ, c_star)` to `IsDecisionPotentialBVP`. -/
theorem isSISDGNashEquilibrium_implies_decisionPotentialBVP {m t_f I₀ : ℝ} {c_star : ℝ → ℝ}
    (hm : 0 < m) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1)
    (hnash : IsSISDGNashEquilibrium m t_f I₀ c_star) :
    let I := sisdgPrevalence m I₀ c_star
    let Φ := fun t ↦ I t * (sisdgAdjoint m t_f I₀ c_star c_star t + 1)
    IsDecisionPotentialBVP m t_f I₀ I Φ c_star := by
  intro I Φ
  have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have hc_star_pw := (isAdmissibleSISDGStrategy_iff.mp (isSISDGNashEquilibrium_iff.mp hnash).1).1
  obtain ⟨hI_init, hI_cont, hint_I, F₁, hI_deriv⟩ :=
    isSISDGPrevalence_iff.mp (isSISDGPrevalence_sisdgPrevalence (m := m) htf hI₀_cc hc_star_pw)
  obtain ⟨hV_end, hV_cont, _, F₂, hV_deriv⟩ :=
    isSISDGAdjoint_sisdgAdjoint (m := m) htf hI₀_cc hc_star_pw hc_star_pw
  obtain ⟨F₃, hbr⟩ := pontryagin_necessity_inBestResponse hm htf hI₀_cc hnash
  have hΦ_cont : ContinuousOn Φ (Icc 0 t_f) := hI_cont.mul (hV_cont.add continuousOn_const)
  refine ⟨⟨hI_init, rfl, hc_star_pw, hI_cont, hΦ_cont, hint_I,
    hc_star_pw.intervalIntegrable_comp₃ (fun q ↦ thresholdRisk m q.1 * q.2.1 + q.1 * q.2.2)
      htf hΦ_cont hI_cont, F₁ ∪ F₂ ∪ F₃, fun t ht ↦ ?_⟩,
    by dsimp only [Φ]; rw [hV_end]; ring⟩
  have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
  have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
  have ht₃ : t ∉ (F₃ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
  exact ⟨hbr t ⟨ht.1, ht₃⟩, hI_deriv t ⟨ht.1, ht₁⟩,
    ((hI_deriv t ⟨ht.1, ht₁⟩).mul ((hV_deriv t ⟨ht.1, ht₂⟩).add_const 1)).congr_deriv
      (by dsimp only [Φ, I]; ring)⟩

/-- Every subgame-perfect Nash equilibrium is in particular a Nash equilibrium of the full game. -/
theorem IsSubgamePerfectSISDGNash.isSISDGNashEquilibrium {m t_f I₀ : ℝ} {c_star : ℝ → ℝ}
    (htf : 0 ≤ t_f) (hsp : IsSubgamePerfectSISDGNash m t_f I₀ c_star) :
    IsSISDGNashEquilibrium m t_f I₀ c_star := by
  simpa only [sub_zero, sisdgPrevalence_zero, zero_add] using
    (isSubgamePerfectSISDGNash_iff.mp hsp).2 0 ⟨le_rfl, htf⟩

/-- Every subgame-perfect Nash equilibrium (`m > 0`, `t_f ≥ 0`, `I₀ ∈ (0, 1]`) induces a solution
to `IsDecisionPotentialBVP`. -/
theorem isSubgamePerfectSISDGNash_implies_decisionPotentialBVP {m t_f I₀ : ℝ} {c_star : ℝ → ℝ}
    (hm : 0 < m) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1)
    (hsp : IsSubgamePerfectSISDGNash m t_f I₀ c_star) :
    let I := sisdgPrevalence m I₀ c_star
    let Φ := fun t ↦ I t * (sisdgAdjoint m t_f I₀ c_star c_star t + 1)
    IsDecisionPotentialBVP m t_f I₀ I Φ c_star :=
  isSISDGNashEquilibrium_implies_decisionPotentialBVP hm htf hI₀
    (hsp.isSISDGNashEquilibrium htf)

/-- **Constant-control integrating-factor identity**: when `c(s) = c₀` off a finite set on
`(t₀, t₁) ⊆ (0, t_f)`, the decision potential satisfies
`Φ(t₁) exp (-σ(c₀)(t₁ - t₀)) - Φ(t₀) = ∫_{t₀}^{t₁} c₀ I(s) exp (-σ(c₀)(s - t₀)) ds`. -/
theorem decisionPotential_integrating_factor {m t_f I₀ Φ₀ t₀ t₁ c₀ : ℝ} {I Φ c : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t_f)
    (hsol : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c)
    (hc_const : ∃ F : Finset ℝ, ∀ s ∈ Ioo t₀ t₁ \ (F : Set ℝ), c s = c₀) :
    Φ t₁ * Real.exp (-thresholdRisk m c₀ * (t₁ - t₀)) - Φ t₀ =
      ∫ s in t₀..t₁, c₀ * I s * Real.exp (-thresholdRisk m c₀ * (s - t₀)) := by
  classical
  obtain ⟨_, _, _, hI_cont, hΦ_cont, _, _, F₁, hF₁⟩ := hsol
  obtain ⟨F₂, hF₂⟩ := hc_const
  let σ₀ : ℝ := thresholdRisk m c₀
  let f : ℝ → ℝ := fun s ↦ Φ s * Real.exp (-σ₀ * (s - t₀))
  let g : ℝ → ℝ := fun s ↦ c₀ * I s * Real.exp (-σ₀ * (s - t₀))
  have hf_cont : ContinuousOn f (Icc t₀ t₁) :=
    (hΦ_cont.mono (Icc_subset_Icc ht₀ ht₁)).mul
      (by fun_prop : ContinuousOn (fun s ↦ Real.exp (-σ₀ * (s - t₀))) (Icc t₀ t₁))
  have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
    (continuousOn_const.mul (hI_cont.mono (Icc_subset_Icc ht₀ ht₁))).mul
      (by fun_prop : ContinuousOn (fun s ↦ Real.exp (-σ₀ * (s - t₀))) (Icc t₀ t₁))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F₁ ∪ F₂)
    ((uIcc_of_le ht₀₁).symm ▸ hf_cont)
    (fun s hs ↦ by
      rw [min_eq_left ht₀₁, max_eq_right ht₀₁] at hs
      have hs₁ : s ∉ (F₁ : Set ℝ) := fun h ↦ hs.2 (by simp [Finset.mem_coe.mp h])
      have hs₂ : s ∉ (F₂ : Set ℝ) := fun h ↦ hs.2 (by simp [Finset.mem_coe.mp h])
      obtain ⟨_, _, hΦd⟩ := hF₁ s ⟨⟨ht₀.trans_lt hs.1.1, hs.1.2.trans_le ht₁⟩, hs₁⟩
      rw [hF₂ s ⟨hs.1, hs₂⟩] at hΦd
      have hexp_d : HasDerivAt (fun u ↦ Real.exp (-σ₀ * (u - t₀)))
          (-σ₀ * Real.exp (-σ₀ * (s - t₀))) s :=
        (((hasDerivAt_id s).sub_const t₀).const_mul (-σ₀)).exp.congr_deriv (by simp [mul_comm])
      exact (hΦd.mul hexp_d).congr_deriv (by dsimp only [g, σ₀]; ring))
    (hg_cont.intervalIntegrable_of_Icc ht₀₁)
  dsimp only [f, g, σ₀] at hftc
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hftc
  exact hftc.symm

/-- Explicit decision-potential evolution `Φ(t₁) = Φ(t₀) exp (t₁ - t₀)` under zero control
`c = 0` on `(t₀, t₁)`. -/
theorem decisionPotential_const_zero {m t_f I₀ Φ₀ t₀ t₁ : ℝ} {I Φ c : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t_f)
    (hsol : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c)
    (hc_const : ∃ F : Finset ℝ, ∀ s ∈ Ioo t₀ t₁ \ (F : Set ℝ), c s = 0) :
    Φ t₁ = Φ t₀ * Real.exp (t₁ - t₀) := by
  have h := decisionPotential_integrating_factor ht₀ ht₀₁ ht₁ hsol hc_const
  simp only [thresholdRisk_zero, zero_mul, intervalIntegral.integral_zero] at h
  calc Φ t₁ = (Φ t₁ * Real.exp (-(1 : ℝ) * (t₁ - t₀))) * Real.exp (t₁ - t₀) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = Φ t₀ * Real.exp (t₁ - t₀) := by rw [sub_eq_zero.mp h]

/-- Explicit decision-potential evolution `Φ(t₁) = Φ(t₀) + (I(t₀) / m) (t₁ - t₀)` under full
distancing `c = 1 / m` on `(t₀, t₁)` (`m > 0`). -/
theorem decisionPotential_const_inv_efficiency {m t_f I₀ Φ₀ t₀ t₁ : ℝ} {I Φ c : ℝ → ℝ}
    (hm : 0 < m) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t_f)
    (hsol : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c)
    (hc_const : ∃ F : Finset ℝ, ∀ s ∈ Ioo t₀ t₁ \ (F : Set ℝ), c s = 1 / m) :
    Φ t₁ = Φ t₀ + (I t₀ / m) * (t₁ - t₀) := by
  classical
  have h := decisionPotential_integrating_factor ht₀ ht₀₁ ht₁ hsol hc_const
  obtain ⟨_, _, _, hI_cont, _, _, _, F₁, hF₁⟩ := hsol
  obtain ⟨F₂, hF₂⟩ := hc_const
  have hI_const := eq_of_hasDerivAt_zero_off_finset (F := F₁ ∪ F₂) ht₀₁
    (hI_cont.mono (Icc_subset_Icc ht₀ ht₁)) fun s hs ↦ by
      have hs₁ : s ∉ (F₁ : Set ℝ) := fun h ↦ hs.2 (by simp [Finset.mem_coe.mp h])
      have hs₂ : s ∉ (F₂ : Set ℝ) := fun h ↦ hs.2 (by simp [Finset.mem_coe.mp h])
      obtain ⟨_, hId, _⟩ := hF₁ s ⟨⟨ht₀.trans_lt hs.1.1, hs.1.2.trans_le ht₁⟩, hs₁⟩
      rw [hF₂ s ⟨hs.1, hs₂⟩, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self,
        max_self, zero_mul, zero_mul] at hId
      exact hId
  rw [thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self] at h
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h
  have hint_eq : (∫ s in t₀..t₁, (1 / m) * I s) = (I t₀ / m) * (t₁ - t₀) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ I t₀ / m) fun s hs ↦ by
      rw [uIcc_of_le ht₀₁] at hs; rw [hI_const s hs]; ring]
    simp; ring
  linarith

end DecisionPotentialSystem

/-! ### 3. Global Existence and Uniqueness of the Decision-Potential IVP -/

section DecisionPotentialIVP

/-- Positivity, strict monotonicity, and exponential decay bound for any decision-potential
solution starting from `I₀ ∈ (0, 1]` and `Φ₀ > 0`. -/
theorem IsDecisionPotentialSolution.pos_and_strictMonoOn {m t_f I₀ Φ₀ : ℝ} {I Φ c : ℝ → ℝ}
    (hm : 0 < m) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : 0 < Φ₀)
    (hsol : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c) :
    (∀ t ∈ Icc 0 t_f, I t ∈ Icc I₀ 1) ∧ (∀ t ∈ Icc 0 t_f, 0 < Φ t) ∧
      StrictMonoOn Φ (Icc 0 t_f) ∧ (∀ t ∈ Icc 0 t_f, Φ t * Real.exp (-t) ≤ Φ₀) := by
  obtain ⟨hI_init, hΦ_init, hc_pw, hI_cont, hΦ_cont, hint_I, hint_Φ, F, hF⟩ := hsol
  have hI_mem := prevalence_mem_Icc_of_ode htf ⟨hI₀.1.le, hI₀.2⟩ hI_init hc_pw hI_cont hint_I
    ⟨F, fun t ht ↦ (hF t ht).2.1⟩
  have hΦ_pos : ∀ t ∈ Icc 0 t_f, 0 < Φ t := fun t₁ ht₁ ↦ by
    by_contra hle; push Not at hle
    obtain ⟨t₂, ht₂, hΦt₂, hgt_on⟩ := hitting_time_lt_of_continuousOn ht₁.1
      (hΦ_cont.neg.mono (Icc_subset_Icc_right ht₁.2)) (by simp [hΦ_init, hΦ₀]) (by simp; linarith)
    have hmono := monotoneOn_of_hasDerivAt_nonneg_off_finset (F := F) ht₂.1.le
      (hΦ_cont.mono (Icc_subset_Icc_right (ht₂.2.trans ht₁.2)))
      (intervalIntegrable_mono_Icc htf ht₂.1.le (Icc_subset_Icc_right (ht₂.2.trans ht₁.2)) hint_Φ)
      fun t ht ↦ by
        have ht_full : t ∈ Ioo 0 t_f \ (F : Set ℝ) :=
          ⟨⟨ht.1.1, ht.1.2.trans_le (ht₂.2.trans ht₁.2)⟩, ht.2⟩
        obtain ⟨hbr, _, hΦd⟩ := hF t ht_full
        have hneg : -Φ t < 0 := hgt_on t ⟨ht.1.1.le, ht.1.2⟩
        refine ⟨hΦd, add_nonneg (mul_nonneg (thresholdRisk_nonneg m (c t)) (by linarith))
          (mul_nonneg (inBestResponseControlSet_nonneg hm hbr)
            (hI₀.1.le.trans (hI_mem t (Ioo_subset_Icc_self ht_full.1)).1))⟩
    have := hmono ⟨le_rfl, ht₂.1.le⟩ ⟨ht₂.1.le, le_rfl⟩ ht₂.1.le; simp at hΦt₂; linarith
  have hΦ_mono : StrictMonoOn Φ (Icc 0 t_f) :=
    strictMonoOn_of_hasDerivAt_pos_off_finset (F := F) htf hΦ_cont hint_Φ fun t ht ↦ by
      obtain ⟨hbr, _, hΦd⟩ := hF t ht
      have hIt := hI_mem t (Ioo_subset_Icc_self ht.1)
      have hIt_pos : 0 < I t := hI₀.1.trans_le hIt.1
      refine ⟨hΦd, ?_⟩
      rcases hbr with ⟨_, h0⟩ | ⟨hΦ_eq, hc_mem⟩ | ⟨_, hinv⟩
      · rw [h0, thresholdRisk_zero, one_mul, zero_mul, add_zero]
        exact hΦ_pos t (Ioo_subset_Icc_self ht.1)
      · rw [hΦ_eq, thresholdRisk_eq_of_le (by linarith [(le_div_iff₀ hm).mp hc_mem.2])]
        have hident : (1 - m * c t) * (1 / m) + c t * I t =
            I t / m + (1 / m - c t) * (1 - I t) := by field_simp [hm.ne']; ring
        have hrem : 0 ≤ (1 / m - c t) * (1 - I t) :=
          mul_nonneg (sub_nonneg.mpr hc_mem.2) (sub_nonneg.mpr hIt.2)
        linarith [div_pos hIt_pos hm]
      · rw [hinv, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self,
          zero_mul, zero_add]; exact mul_pos (div_pos zero_lt_one hm) hIt_pos
  have h_decay : ∀ t ∈ Icc 0 t_f, Φ t * Real.exp (-t) ≤ Φ₀ := by
    let g : ℝ → ℝ := fun t ↦ -(Φ t * Real.exp (-t))
    let g' : ℝ → ℝ := fun t ↦ -((thresholdRisk m (c t) - 1) * Φ t + c t * I t) * Real.exp (-t)
    have hg_cont : ContinuousOn g (Icc 0 t_f) :=
      (hΦ_cont.mul (by fun_prop : ContinuousOn (fun t ↦ Real.exp (-t)) (Icc 0 t_f))).neg
    have hg_int : IntervalIntegrable g' volume 0 t_f :=
      ((hc_pw.comp₃ (f := fun q : ℝ × ℝ × ℝ ↦ -((thresholdRisk m q.1 - 1) * q.2.1 + q.1 * q.2.2))
        (by fun_prop) hΦ_cont hI_cont).mul_continuousOn
        (by fun_prop : ContinuousOn (fun t ↦ Real.exp (-t)) (Icc 0 t_f))).intervalIntegrable htf
    have hg_mono := monotoneOn_of_hasDerivAt_nonneg_off_finset (F := F) htf hg_cont hg_int
      fun t ht ↦ by
        obtain ⟨hbr, _, hΦd⟩ := hF t ht
        have ht_cc := Ioo_subset_Icc_self ht.1
        have hexp_d : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
          (hasDerivAt_id t).neg.exp.congr_deriv (by simp)
        refine ⟨((hΦd.mul hexp_d).neg).congr_deriv (by dsimp only [g']; ring), ?_⟩
        have hnonpos : (thresholdRisk m (c t) - 1) * Φ t + c t * I t ≤ 0 := by
          rcases hbr with ⟨_, h0⟩ | ⟨hΦ_eq, hc_mem⟩ | ⟨hgt, hinv⟩
          · rw [h0, thresholdRisk_zero]; ring_nf; exact le_rfl
          · rw [hΦ_eq, thresholdRisk_eq_of_le (by linarith [(le_div_iff₀ hm).mp hc_mem.2])]
            have hident : (1 - m * c t - 1) * (1 / m) + c t * I t = -c t * (1 - I t) := by
              field_simp [hm.ne']; ring
            nlinarith [hc_mem.1, (hI_mem t ht_cc).2]
          · rw [hinv, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self]
            have hinv_le : (1 / m) * I t ≤ 1 / m := mul_le_of_le_one_right
              (div_nonneg zero_le_one hm.le) (hI_mem t ht_cc).2
            linarith
        dsimp only [g']; exact mul_nonneg (neg_nonneg.mpr hnonpos) (Real.exp_pos (-t)).le
    intro t ht
    have h0 := hg_mono ⟨le_rfl, htf⟩ ht ht.1
    dsimp only [g] at h0; simp only [hΦ_init, neg_zero, Real.exp_zero, mul_one] at h0; linarith
  exact ⟨hI_mem, hΦ_pos, hΦ_mono, h_decay⟩

private noncomputable def canonicalSwitchTime (m t_f Φ₀ : ℝ) : ℝ :=
  if 1 / m ≤ Φ₀ then 0 else min t_f (-Real.log (m * Φ₀))

private lemma canonicalSwitchTime_mem_Icc {m t_f Φ₀ : ℝ} (hm : 0 < m) (htf : 0 ≤ t_f)
    (hΦ₀ : 0 < Φ₀) : canonicalSwitchTime m t_f Φ₀ ∈ Icc 0 t_f := by
  dsimp only [canonicalSwitchTime]; split_ifs with hge
  · exact ⟨le_rfl, htf⟩
  · push Not at hge
    have hlog_neg := Real.log_neg (mul_pos hm hΦ₀) (by linarith [(lt_div_iff₀ hm).mp hge])
    exact ⟨le_min htf (by linarith), min_le_left _ _⟩

/-- **Global existence** of solutions to the decision-potential Filippov IVP for any `m > 0`,
`t_f ≥ 0`, `I₀ ∈ (0, 1]`, and `Φ₀ > 0` (constructed explicitly as a two-phase delay trajectory). -/
theorem exists_decisionPotentialSolution {m t_f I₀ Φ₀ : ℝ} (hm : 0 < m) (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : 0 < Φ₀) :
    let τ := if 1 / m ≤ Φ₀ then 0 else min t_f (-Real.log (m * Φ₀))
    IsDecisionPotentialSolution m t_f I₀ Φ₀
      (fun t ↦ logisticPrevalence I₀ (min t τ))
      (fun t ↦ if t ≤ τ then Φ₀ * Real.exp t else
        Φ₀ * Real.exp τ + (logisticPrevalence I₀ τ / m) * (t - τ))
      (delayStrategy m t_f (t_f - τ)) := by
  intro τ
  have hτ_def : τ = canonicalSwitchTime m t_f Φ₀ := rfl
  let I : ℝ → ℝ := fun t ↦ logisticPrevalence I₀ (min t τ)
  let Φ : ℝ → ℝ := fun t ↦ if t ≤ τ then Φ₀ * Real.exp t else
    Φ₀ * Real.exp τ + (logisticPrevalence I₀ τ / m) * (t - τ)
  let c : ℝ → ℝ := delayStrategy m t_f (t_f - τ)
  have hτ_mem : τ ∈ Icc 0 t_f := hτ_def ▸ canonicalSwitchTime_mem_Icc hm htf hΦ₀
  have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have hc_pw := isPiecewiseContinuousOn_delayStrategy m t_f (t_f - τ)
  have hI_cont : ContinuousOn I (Icc 0 t_f) :=
    ((continuous_logisticPrevalence hI₀_cc).comp (continuous_id.min continuous_const)).continuousOn
  have hΦ_cont : ContinuousOn Φ (Icc 0 t_f) :=
    (continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop)
      (fun x hx ↦ by subst hx; ring)).continuousOn
  refine ⟨by dsimp only [I]; rw [min_eq_left hτ_mem.1, logisticPrevalence_zero],
    by dsimp only [Φ]; rw [ite_eq_left hτ_mem.1, Real.exp_zero, mul_one], hc_pw, hI_cont, hΦ_cont,
    hc_pw.intervalIntegrable_comp₃ (fun q ↦ thresholdRisk m q.1 * q.2.1 * (1 - q.2.1))
      htf hI_cont hI_cont,
    hc_pw.intervalIntegrable_comp₃ (fun q ↦ thresholdRisk m q.1 * q.2.1 + q.1 * q.2.2)
      htf hΦ_cont hI_cont, {τ}, fun t ht ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h ↦ ht.2 (by simp [h]) : t ≠ τ) with hlt | hgt
  · have hct : c t = 0 := delayStrategy_of_lt (by linarith)
    have hΦ₀_lt : Φ₀ < 1 / m := by
      by_contra hge; push Not at hge
      have hτ0 : τ = 0 := by rw [hτ_def, canonicalSwitchTime]; exact ite_eq_left hge
      linarith [ht.1.1]
    have hτ_eq : τ = min t_f (-Real.log (m * Φ₀)) := by
      rw [hτ_def, canonicalSwitchTime]; exact ite_eq_right (not_le_of_gt hΦ₀_lt)
    have hΦt_eq : Φ t = Φ₀ * Real.exp t := ite_eq_left hlt.le
    have hΦt_lt : Φ t < 1 / m := by
      rw [hΦt_eq]; calc Φ₀ * Real.exp t < Φ₀ * Real.exp (-Real.log (m * Φ₀)) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
              (lt_of_lt_of_le hlt (hτ_eq ▸ min_le_right _ _))) hΦ₀
        _ = 1 / m := by
            rw [Real.exp_neg, Real.exp_log (mul_pos hm hΦ₀)]; field_simp [hm.ne', hΦ₀.ne']
    have hId : HasDerivAt I (logisticPrevalence I₀ t * (1 - logisticPrevalence I₀ t)) t :=
      (hasDerivAt_logisticPrevalence hI₀_cc t).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        change logisticPrevalence I₀ (min s τ) = logisticPrevalence I₀ s
        rw [min_eq_left (le_of_lt hs)])
    have hΦd : HasDerivAt Φ (Φ₀ * Real.exp t) t :=
      (((hasDerivAt_id t).exp.const_mul Φ₀).congr_deriv (by simp)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        dsimp only [Φ]; exact ite_eq_left (le_of_lt hs))
    refine ⟨Or.inl ⟨hΦt_lt, hct⟩, ?_, ?_⟩
    · refine hId.congr_deriv ?_
      change logisticPrevalence I₀ t * (1 - logisticPrevalence I₀ t) =
        thresholdRisk m (c t) * I t * (1 - I t)
      dsimp only [I]; rw [hct, thresholdRisk_zero, min_eq_left hlt.le]; ring
    · refine hΦd.congr_deriv ?_
      change Φ₀ * Real.exp t = thresholdRisk m (c t) * Φ t + c t * I t
      rw [hct, hΦt_eq, thresholdRisk_zero]; ring
  · have hct : c t = 1 / m := delayStrategy_of_gt (by linarith)
    have hΦτ_ge : 1 / m ≤ Φ₀ * Real.exp τ := by
      by_cases hge : 1 / m ≤ Φ₀
      · have hτ0 : τ = 0 := by rw [hτ_def, canonicalSwitchTime]; exact ite_eq_left hge
        rw [hτ0, Real.exp_zero, mul_one]; exact hge
      · push Not at hge
        have hτ_eq : τ = min t_f (-Real.log (m * Φ₀)) := by
          rw [hτ_def, canonicalSwitchTime]; exact ite_eq_right (not_le_of_gt hge)
        have hτ_log : τ = -Real.log (m * Φ₀) := by
          rw [hτ_eq]; rcases min_cases t_f (-Real.log (m * Φ₀)) with ⟨h1, _⟩ | ⟨h2, _⟩
          · linarith [hτ_eq ▸ hgt.trans ht.1.2]
          · exact h2
        rw [hτ_log, Real.exp_neg, Real.exp_log (mul_pos hm hΦ₀)]
        exact le_of_eq (by field_simp [hm.ne', hΦ₀.ne'])
    have hIτ_pos : 0 < logisticPrevalence I₀ τ :=
      logisticPrevalence_pos hI₀ τ
    have hΦt_eq : Φ t = Φ₀ * Real.exp τ + (logisticPrevalence I₀ τ / m) * (t - τ) :=
      ite_eq_right (not_le_of_gt hgt)
    have hΦt_gt : 1 / m < Φ t := by
      rw [hΦt_eq]; linarith [mul_pos (div_pos hIτ_pos hm) (sub_pos.mpr hgt)]
    have hId : HasDerivAt I 0 t :=
      (hasDerivAt_const t (logisticPrevalence I₀ τ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        change logisticPrevalence I₀ (min s τ) = logisticPrevalence I₀ τ
        rw [min_eq_right (le_of_lt hs)])
    have hΦd : HasDerivAt Φ (logisticPrevalence I₀ τ / m) t :=
      ((((hasDerivAt_id t).sub_const τ).const_mul (logisticPrevalence I₀ τ / m)).const_add
        (Φ₀ * Real.exp τ) |>.congr_deriv (by simp)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          dsimp only [Φ]; exact ite_eq_right (not_le_of_gt hs))
    refine ⟨Or.inr (Or.inr ⟨hΦt_gt, hct⟩), ?_, ?_⟩
    · refine hId.congr_deriv ?_
      change 0 = thresholdRisk m (c t) * I t * (1 - I t)
      rw [hct, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self]; ring
    · refine hΦd.congr_deriv ?_
      have hIt : I t = logisticPrevalence I₀ τ := by dsimp only [I]; rw [min_eq_right hgt.le]
      change logisticPrevalence I₀ τ / m = thresholdRisk m (c t) * Φ t + c t * I t
      rw [hct, hIt, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self]; ring

/-- **Global uniqueness** of solutions to the decision-potential Filippov IVP for any `m > 0`,
`t_f ≥ 0`, `I₀ ∈ (0, 1]`, and `Φ₀ > 0`: any two solutions agree on `(I, Φ)` everywhere on
`[0, t_f]` and on `c` off a finite set. -/
theorem eq_decisionPotentialSolution {m t_f I₀ Φ₀ : ℝ} {I₁ Φ₁ c₁ I₂ Φ₂ c₂ : ℝ → ℝ}
    (hm : 0 < m) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : 0 < Φ₀)
    (hsol₁ : IsDecisionPotentialSolution m t_f I₀ Φ₀ I₁ Φ₁ c₁)
    (hsol₂ : IsDecisionPotentialSolution m t_f I₀ Φ₀ I₂ Φ₂ c₂) :
    (∀ t ∈ Icc 0 t_f, I₁ t = I₂ t ∧ Φ₁ t = Φ₂ t) ∧
      ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ), c₁ t = c₂ t := by
  classical
  let τ : ℝ := canonicalSwitchTime m t_f Φ₀
  have hτ_mem : τ ∈ Icc 0 t_f := canonicalSwitchTime_mem_Icc hm htf hΦ₀
  have hcan : ∀ {I Φ c : ℝ → ℝ}, IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c →
      (∀ t ∈ Icc 0 t_f, I t = logisticPrevalence I₀ (min t τ) ∧
        Φ t = if t ≤ τ then Φ₀ * Real.exp t else
          Φ₀ * Real.exp τ + (logisticPrevalence I₀ τ / m) * (t - τ)) ∧
      ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ), c t = delayStrategy m t_f (t_f - τ) t := by
    intro I Φ c hsol
    obtain ⟨_, hΦ_pos, hΦ_mono, _⟩ := hsol.pos_and_strictMonoOn hm htf hI₀ hΦ₀
    have ⟨hI_init, hΦ_init, hc_pw, hI_cont, hΦ_cont, hint_I, _, F, hF⟩ := hsol
    have hI_eq_prev := eq_sisdgPrevalence htf ⟨hI₀.1.le, hI₀.2⟩ hc_pw
      (isSISDGPrevalence_iff.mpr ⟨hI_init, hI_cont, hint_I, F, fun t ht ↦ (hF t ht).2.1⟩)
    have hc_zero_on : ∀ t ∈ Ioo 0 τ \ (F : Set ℝ), c t = 0 := fun t ht ↦ by
      have hτ_pos : 0 < τ := ht.1.1.trans ht.1.2
      have hΦ₀_lt : Φ₀ < 1 / m := by
        by_contra hge; push Not at hge
        dsimp only [τ, canonicalSwitchTime] at hτ_pos; rw [ite_eq_left hge] at hτ_pos; linarith
      have hτ_le_log : τ ≤ -Real.log (m * Φ₀) := by
        dsimp only [τ, canonicalSwitchTime]; rw [ite_eq_right (not_le_of_gt hΦ₀_lt)]
        exact min_le_right _ _
      have hΦt_lt : Φ t < 1 / m := by
        by_contra hge; push Not at hge
        have ht_le_tf : t ≤ t_f := ht.1.2.le.trans hτ_mem.2
        obtain ⟨t', ht', hΦt'⟩ := intermediate_value_Icc ht.1.1.le
          (hΦ_cont.mono (Icc_subset_Icc_right ht_le_tf)) ⟨hΦ_init ▸ hΦ₀_lt.le, hge⟩
        have ht'_pos : 0 < t' := lt_of_le_of_ne (ht'.1 : 0 ≤ t') fun h0 ↦ by
          rw [← h0, hΦ_init] at hΦt'; linarith
        have hzero' : ∀ s ∈ Ioo 0 t' \ (F : Set ℝ), c s = 0 := fun s hs ↦ by
          have hΦs_lt : Φ s < 1 / m := by
            rw [← hΦt']
            exact hΦ_mono ⟨hs.1.1.le, hs.1.2.le.trans (ht'.2.trans ht_le_tf)⟩
              ⟨ht'.1, ht'.2.trans ht_le_tf⟩ hs.1.2
          rcases (hF s ⟨⟨hs.1.1, hs.1.2.trans_le (ht'.2.trans ht_le_tf)⟩, hs.2⟩).1 with
            ⟨_, h0⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩ <;> [exact h0; linarith; linarith]
        have h_exp := decisionPotential_const_zero le_rfl (ht'.1 : 0 ≤ t')
          (ht'.2.trans ht_le_tf) hsol ⟨F, hzero'⟩
        rw [hΦ_init, sub_zero] at h_exp
        have hlog_eq : t' = -Real.log (m * Φ₀) := by
          have : m * Φ₀ * Real.exp t' = 1 := by
            have := congr_arg (m * ·) h_exp; rw [hΦt'] at this
            field_simp [hm.ne'] at this; linarith
          have hexp_eq : Real.exp t' = (m * Φ₀)⁻¹ := by
            have hne := (mul_pos hm hΦ₀).ne'; field_simp [hne]; linarith
          have hlog := congr_arg Real.log hexp_eq
          rw [Real.log_exp, Real.log_inv] at hlog; exact hlog
        linarith [ht'.2, ht.1.2]
      rcases (hF t ⟨⟨ht.1.1, ht.1.2.trans_le hτ_mem.2⟩, ht.2⟩).1 with
        ⟨_, h0⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩ <;> [exact h0; linarith; linarith]
    have hΦ_le_τ : ∀ t ∈ Icc 0 τ, Φ t = Φ₀ * Real.exp t := fun t ht ↦ by
      have := decisionPotential_const_zero le_rfl ht.1 (ht.2.trans hτ_mem.2) hsol
        ⟨F, fun s hs ↦ hc_zero_on s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩⟩
      simpa [hΦ_init] using this
    have hI_le_τ : ∀ t ∈ Icc 0 τ, I t = logisticPrevalence I₀ t := fun t ht ↦ by
      rw [hI_eq_prev t ⟨ht.1, ht.2.trans hτ_mem.2⟩, sisdgPrevalence_apply, logisticPrevalence_def]
      have hint_risk : IntervalIntegrable (fun s ↦ thresholdRisk m (c s)) volume 0 t :=
        intervalIntegrable_mono_Icc htf ht.1 (Icc_subset_Icc_right (ht.2.trans hτ_mem.2))
          ((hc_pw.comp (continuous_thresholdRisk m)).intervalIntegrable htf)
      have hint_eq : (∫ s in (0 : ℝ)..t, thresholdRisk m (c s)) = t := by
        calc (∫ s in (0 : ℝ)..t, thresholdRisk m (c s)) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
              intervalIntegral.integral_congr_ae (by
                filter_upwards [ae_not_mem_finset (insert t F)] with s hs hs_ioc
                rw [uIoc_of_le ht.1] at hs_ioc
                have hs_ioo : s ∈ Ioo 0 τ \ (F : Set ℝ) :=
                  ⟨⟨hs_ioc.1, (hs_ioc.2.lt_of_ne fun h ↦ hs (by simp [h])).trans_le ht.2⟩,
                    fun h ↦ hs (by simp [Finset.mem_coe.mp h])⟩
                simp [hc_zero_on s hs_ioo])
          _ = t := by simp
      rw [hint_eq]
    have hΦτ_ge : τ < t_f → 1 / m ≤ Φ τ := fun hτ_lt ↦ by
      by_cases hge : 1 / m ≤ Φ₀
      · have hτ0 : τ = 0 := by dsimp only [τ, canonicalSwitchTime]; exact ite_eq_left hge
        rw [hτ0, hΦ_init]; exact hge
      · push Not at hge
        have hτ_eq : τ = min t_f (-Real.log (m * Φ₀)) := by
          dsimp only [τ, canonicalSwitchTime]; exact ite_eq_right (not_le_of_gt hge)
        have hτ_log : τ = -Real.log (m * Φ₀) := by
          rw [hτ_eq]; rcases min_cases t_f (-Real.log (m * Φ₀)) with ⟨h1, _⟩ | ⟨h2, _⟩
          · linarith [hτ_eq ▸ hτ_lt]
          · exact h2
        rw [hΦ_le_τ τ ⟨hτ_mem.1, le_rfl⟩, hτ_log, Real.exp_neg, Real.exp_log (mul_pos hm hΦ₀)]
        exact le_of_eq (by field_simp [hm.ne', hΦ₀.ne'])
    have hc_inv_on : ∀ t ∈ Ioo τ t_f \ (F : Set ℝ), c t = 1 / m := fun t ht ↦ by
      have hΦt_gt : 1 / m < Φ t := lt_of_le_of_lt (hΦτ_ge (ht.1.1.trans ht.1.2))
        (hΦ_mono hτ_mem ⟨hτ_mem.1.trans ht.1.1.le, ht.1.2.le⟩ ht.1.1)
      rcases (hF t ⟨⟨hτ_mem.1.trans_lt ht.1.1, ht.1.2⟩, ht.2⟩).1 with
        ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, hinv⟩ <;> [linarith; linarith; exact hinv]
    have hI_ge_τ : ∀ t ∈ Icc τ t_f, I t = logisticPrevalence I₀ τ := fun t ht ↦ by
      have hconst := eq_of_hasDerivAt_zero_off_finset (F := F) ht.1
        (hI_cont.mono (Icc_subset_Icc hτ_mem.1 ht.2)) fun s hs ↦ by
          obtain ⟨_, hId, _⟩ := hF s ⟨⟨hτ_mem.1.trans_lt hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩
          rw [hc_inv_on s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩, thresholdRisk_apply,
            mul_one_div_cancel hm.ne', sub_self, max_self, zero_mul, zero_mul] at hId
          exact hId
      exact (hconst t ⟨ht.1, le_rfl⟩).trans (hI_le_τ τ ⟨hτ_mem.1, le_rfl⟩)
    refine ⟨fun t ht ↦ ?_, F ∪ {0, τ, t_f}, fun t ht ↦ ?_⟩
    · by_cases hle : t ≤ τ
      · exact ⟨by rw [min_eq_left hle]; exact hI_le_τ t ⟨ht.1, hle⟩,
          by rw [ite_eq_left hle]; exact hΦ_le_τ t ⟨ht.1, hle⟩⟩
      · push Not at hle
        have hΦ_ge := decisionPotential_const_inv_efficiency hm hτ_mem.1 hle.le ht.2 hsol
          ⟨F, fun s hs ↦ hc_inv_on s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩⟩
        rw [hΦ_le_τ τ ⟨hτ_mem.1, le_rfl⟩, hI_le_τ τ ⟨hτ_mem.1, le_rfl⟩] at hΦ_ge
        exact ⟨by rw [min_eq_right hle.le]; exact hI_ge_τ t ⟨hle.le, ht.2⟩,
          by rw [ite_eq_right (not_le_of_gt hle)]; exact hΦ_ge⟩
    · have ht_ne0 : t ≠ 0 := fun h ↦ ht.2 (by simp [h])
      have ht_neτ : t ≠ τ := fun h ↦ ht.2 (by simp [h])
      have ht_netf : t ≠ t_f := fun h ↦ ht.2 (by simp [h])
      have ht_notF : t ∉ (F : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      rcases lt_or_gt_of_ne ht_neτ with hlt | hgt
      · exact (hc_zero_on t ⟨⟨ht.1.1.lt_of_ne ht_ne0.symm, hlt⟩, ht_notF⟩).trans
          (delayStrategy_of_lt (by linarith)).symm
      · exact (hc_inv_on t ⟨⟨hgt, ht.1.2.lt_of_ne ht_netf⟩, ht_notF⟩).trans
          (delayStrategy_of_gt (by linarith)).symm
  obtain ⟨hIF₁, F₁, hc₁⟩ := hcan hsol₁
  obtain ⟨hIF₂, F₂, hc₂⟩ := hcan hsol₂
  refine ⟨fun t ht ↦ ⟨(hIF₁ t ht).1.trans (hIF₂ t ht).1.symm,
    (hIF₁ t ht).2.trans (hIF₂ t ht).2.symm⟩, ⟨F₁ ∪ F₂, fun t ht ↦ ?_⟩⟩
  have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
  have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
  exact (hc₁ t ⟨ht.1, ht₁⟩).trans (hc₂ t ⟨ht.1, ht₂⟩).symm

/-- **Global well-posedness** of the decision-potential Filippov IVP on the positive initial
potential slice `Φ₀ ∈ (0, I₀]` (`m > 0`, `t_f ≥ 0`, `I₀ ∈ (0, 1]`): existence of a solution together
with uniqueness of `(I, Φ)` on `[0, t_f]` and of `c` off a finite set. -/
theorem exists_unique_decisionPotentialSolution_of_Ioc {m t_f I₀ Φ₀ : ℝ} (hm : 0 < m) (htf : 0 ≤
    t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) :
    (∃ I Φ c, IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c) ∧
      ∀ {I₁ Φ₁ c₁ I₂ Φ₂ c₂},
        IsDecisionPotentialSolution m t_f I₀ Φ₀ I₁ Φ₁ c₁ →
        IsDecisionPotentialSolution m t_f I₀ Φ₀ I₂ Φ₂ c₂ →
        (∀ t ∈ Icc 0 t_f, I₁ t = I₂ t ∧ Φ₁ t = Φ₂ t) ∧
          ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ), c₁ t = c₂ t :=
  ⟨⟨_, _, _, exists_decisionPotentialSolution hm htf hI₀ hΦ₀.1⟩,
    fun h₁ h₂ ↦ eq_decisionPotentialSolution hm htf hI₀ hΦ₀.1 h₁ h₂⟩

/-- **Global well-posedness** of the decision-potential Filippov IVP for `m > 0`, `t_f ≥ 0`,
`I₀ ∈ (0, 1]`, and `Φ₀ ∈ [0, I₀]`: existence of a solution together with uniqueness of `(I, Φ)`
on `[0, t_f]` and of `c` off a finite set. -/
theorem exists_unique_decisionPotentialSolution {m t_f I₀ Φ₀ : ℝ} (hm : 0 < m) (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : Φ₀ ∈ Icc 0 I₀) :
    (∃ I Φ c, IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c) ∧
      ∀ {I₁ Φ₁ c₁ I₂ Φ₂ c₂},
        IsDecisionPotentialSolution m t_f I₀ Φ₀ I₁ Φ₁ c₁ →
        IsDecisionPotentialSolution m t_f I₀ Φ₀ I₂ Φ₂ c₂ →
        (∀ t ∈ Icc 0 t_f, I₁ t = I₂ t ∧ Φ₁ t = Φ₂ t) ∧
          ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ), c₁ t = c₂ t := by
  rcases hΦ₀.1.eq_or_lt with rfl | hΦ₀_pos
  · have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
    have hlog_cont : Continuous (logisticPrevalence I₀) := continuous_logisticPrevalence hI₀_cc
    have hex : IsDecisionPotentialSolution m t_f I₀ 0
        (logisticPrevalence I₀) (fun _ ↦ 0) (fun _ ↦ 0) :=
      ⟨logisticPrevalence_zero I₀, rfl, .const 0 0 t_f, hlog_cont.continuousOn, continuousOn_const,
        ((continuous_const.mul hlog_cont).mul (continuous_const.sub hlog_cont)).intervalIntegrable
          0 t_f,
        (continuous_const.add (continuous_const.mul hlog_cont)).intervalIntegrable 0 t_f,
        ∅, fun t _ ↦ ⟨Or.inl ⟨div_pos zero_lt_one hm, rfl⟩,
          (hasDerivAt_logisticPrevalence hI₀_cc t).congr_deriv (by rw [thresholdRisk_zero]; ring),
          (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)⟩⟩
    have hcan : ∀ {I Φ c : ℝ → ℝ}, IsDecisionPotentialSolution m t_f I₀ 0 I Φ c →
        (∀ t ∈ Icc 0 t_f, I t = logisticPrevalence I₀ t ∧ Φ t = 0) ∧
          ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ), c t = 0 := by
      intro I Φ c hsol
      obtain ⟨hI_init, hΦ_init, hc_pw, hI_cont', hΦ_cont, hint_I, _, F, hF⟩ := id hsol
      have hΦ_lt : ∀ t ∈ Icc 0 t_f, Φ t < 1 / m := by
        intro t₀ ht₀
        by_contra hge; push Not at hge
        have hhalf_le : 1 / (2 * m) ≤ 1 / m :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        obtain ⟨t₁, ht₁, hΦt₁, hlt_on⟩ := hitting_time_lt_of_continuousOn
          (f := fun t ↦ Φ t - 1 / (2 * m)) ht₀.1
          ((hΦ_cont.sub continuousOn_const).mono (Icc_subset_Icc_right ht₀.2))
          (by rw [hΦ_init, zero_sub, neg_lt_zero]; positivity)
          (by linarith)
        have hzero : ∀ s ∈ Ioo 0 t₁ \ (F : Set ℝ), c s = 0 := fun s hs ↦ by
          have hΦs_lt : Φ s < 1 / m := by
            have := hlt_on s ⟨hs.1.1.le, hs.1.2⟩; linarith
          rcases (hF s ⟨⟨hs.1.1, hs.1.2.trans_le (ht₁.2.trans ht₀.2)⟩, hs.2⟩).1 with
            ⟨_, h0⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩ <;> [exact h0; linarith; linarith]
        have h_exp := decisionPotential_const_zero le_rfl ht₁.1.le (ht₁.2.trans ht₀.2) hsol
          ⟨F, hzero⟩
        rw [hΦ_init, zero_mul] at h_exp
        have : Φ t₁ = 1 / (2 * m) := sub_eq_zero.mp hΦt₁
        have : 0 < 1 / (2 * m) := by positivity
        linarith
      have hc_zero_ioo : ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ), c t = 0 := fun t ht ↦ by
        have hΦt_lt := hΦ_lt t (Ioo_subset_Icc_self ht.1)
        rcases (hF t ht).1 with ⟨_, h0⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩ <;> [exact h0; linarith; linarith]
      have hI_eq_prev := eq_sisdgPrevalence htf hI₀_cc hc_pw
        (isSISDGPrevalence_iff.mpr ⟨hI_init, hI_cont', hint_I, F, fun t ht ↦ (hF t ht).2.1⟩)
      refine ⟨fun t ht ↦ ⟨?_, ?_⟩, F ∪ {0, t_f}, fun t ht ↦ ?_⟩
      · rw [hI_eq_prev t ht, sisdgPrevalence_apply, logisticPrevalence_def]
        have hint_risk : IntervalIntegrable (fun s ↦ thresholdRisk m (c s)) volume 0 t :=
          intervalIntegrable_mono_Icc htf ht.1 (Icc_subset_Icc_right ht.2)
            ((hc_pw.comp (continuous_thresholdRisk m)).intervalIntegrable htf)
        have hint_eq : (∫ s in (0 : ℝ)..t, thresholdRisk m (c s)) = t := by
          calc (∫ s in (0 : ℝ)..t, thresholdRisk m (c s)) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
                intervalIntegral.integral_congr_ae (by
                  filter_upwards [ae_not_mem_finset (insert t F)] with s hs hs_ioc
                  rw [uIoc_of_le ht.1] at hs_ioc
                  have hs_ioo : s ∈ Ioo 0 t_f \ (F : Set ℝ) :=
                    ⟨⟨hs_ioc.1, (hs_ioc.2.lt_of_ne fun h ↦ hs (by simp [h])).trans_le ht.2⟩,
                      fun h ↦ hs (by simp [Finset.mem_coe.mp h])⟩
                  simp [hc_zero_ioo s hs_ioo])
            _ = t := by simp
        rw [hint_eq]
      · have h_exp := decisionPotential_const_zero le_rfl ht.1 ht.2 hsol
          ⟨F, fun s hs ↦ hc_zero_ioo s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩⟩
        simpa [hΦ_init] using h_exp
      · have ht_ne0 : t ≠ 0 := fun h ↦ ht.2 (by simp [h])
        have ht_netf : t ≠ t_f := fun h ↦ ht.2 (by simp [h])
        have ht_notF : t ∉ (F : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
        exact hc_zero_ioo t ⟨⟨ht.1.1.lt_of_ne ht_ne0.symm, ht.1.2.lt_of_ne ht_netf⟩, ht_notF⟩
    refine ⟨⟨_, _, _, hex⟩, fun h₁ h₂ ↦ ?_⟩
    obtain ⟨hIF₁, F₁, hc₁⟩ := hcan h₁
    obtain ⟨hIF₂, F₂, hc₂⟩ := hcan h₂
    refine ⟨fun t ht ↦ ⟨(hIF₁ t ht).1.trans (hIF₂ t ht).1.symm,
      (hIF₁ t ht).2.trans (hIF₂ t ht).2.symm⟩, ⟨F₁ ∪ F₂, fun t ht ↦ ?_⟩⟩
    have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
    have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
    exact (hc₁ t ⟨ht.1, ht₁⟩).trans (hc₂ t ⟨ht.1, ht₂⟩).symm
  · exact exists_unique_decisionPotentialSolution_of_Ioc hm htf hI₀ ⟨hΦ₀_pos, hΦ₀.2⟩

end DecisionPotentialIVP

end Papers.arxiv_2603_12107

