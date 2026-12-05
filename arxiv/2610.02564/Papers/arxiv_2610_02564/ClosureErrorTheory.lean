module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, John Harlim, Senwei Liang,
   "Learning Closure of Dynamical Systems with Kernel Ridge Regression", arXiv:2610.02564,
   https://arxiv.org/abs/2610.02564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.Gronwall

/-!
# Closure Model and Error Analysis for Hybrid Dynamical Systems

This module formalizes Subsection "Closure model and error analysis" and Appendix "Proof of
Theorem" of Evan Habbershaw, John Harlim, and Senwei Liang, *Learning Closure of Dynamical Systems
with Kernel Ridge Regression* (`arXiv:2610.02564`), under standard Lean axioms.

Note on the unresolved rollout error condition `(approxerror)`: the source text writes
$\max_{0 \le n \le N_T} \| (\widetilde{\Phi}_y)^n(z_0) - (\Phi_y)^n(z_0) \| =$
$\delta(\varepsilon, N)$ as shorthand for the coupled $y$-rollout error bound
$\|\widehat{y}_k - y(k \Delta t)\| \le \delta$ along the hybrid trajectory used throughout the
error proof; our theorem hypotheses model that coupled rollout bound directly without proxy
predicates.

## Main declarations

* `Papers.arxiv_2610_02564.localExactSol`: unique exact solution $\widetilde{x}$ on
  $[t_n, t_{n+1}]$ of the locally forced ODE
  $\widetilde{x}'(t) = f(\widetilde{x}(t), y_{\mathrm{curve}}(t))$,
  $\widetilde{x}(t_n) = x_{\mathrm{init}}$, constructed for any $\Delta t > 0$ via Banach's
  fixed-point theorem on an iterate of the Picard operator.
* `Papers.arxiv_2610_02564.localExactSol_init`, `localExactSol_eq_integral`,
  `hasDerivWithinAt_localExactSol`, `localExactSol_unique`: characterizing API for `localExactSol`.
* `Papers.arxiv_2610_02564.hybridRollout`, `hybridX`, `hybridY`, `hybridYExt`: coupled discrete
  closure rollout $(\widehat{x}_n, \widehat{y}_n)$ with integer-indexed history extension
  $\widehat{y}_{\mathrm{ext}}$ avoiding truncated natural subtraction on startup stencils.
* `Papers.arxiv_2610_02564.interp_perturbation_bound`: interpolation perturbation estimate for
  $\mathcal{I}_n(\widehat{y}_{n-p+1}, \ldots, \widehat{y}_{n+1})(t) - y(t)$.
* `Papers.arxiv_2610_02564.localExactSol_sub_exact_le`: continuous Grönwall divergence bound
  between `localExactSol` and the exact coupled ODE trajectory $x_{\mathrm{sol}}$.
* `Papers.arxiv_2610_02564.oneStep_error_recurrence`: one-step error recurrence for
  $\|\widehat{x}_{n+1} - x_{\mathrm{sol}}(t_{n+1})\|$.
* `Papers.arxiv_2610_02564.errorConst`, `closure_rollout_error_bound_with_init`,
  `closure_rollout_error_bound`, `closure_rollout_max_error_bound`,
  `closure_rollout_sSup_error_bound`: global discrete Grönwall closure error bounds over
  $0 \le n \le N_T$ with explicit $\Delta t$-independent constant $C_T$.

## Source correspondence

* `02_sections.tex` (Subsection "Closure model and error analysis",
  `eq:ode`, `eq:estimator`, `approxerror`, `thm1`): `hybridRollout`,
  `closure_rollout_error_bound`, `closure_rollout_max_error_bound`,
  `closure_rollout_sSup_error_bound`.
* `03_appendix.tex` (Appendix "Proof of Theorem"):
  `localExactSol`, `interp_perturbation_bound`, `localExactSol_sub_exact_le`,
  `oneStep_error_recurrence`, `closure_rollout_error_bound_with_init`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped Nat NNReal Topology

namespace Papers.arxiv_2610_02564

/-! ### Part 1: Local exact forced ODE solution -/

section LocalExactSol

variable {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_y]

omit [NormedSpace ℝ E_x] in
private lemma lipschitz_continuous_uncurry {f : E_x → E_y → E_x} {L_x L_y : ℝ}
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖) :
    Continuous (fun p : E_x × E_y ↦ f p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨x₀, y₀⟩ ε hε
  let L : ℝ := max L_x 0 + max L_y 0 + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hxy
  rw [dist_eq_norm]
  have hx : ‖x - x₀‖ < ε / L := (le_max_left _ _).trans_lt hxy
  have hy : ‖y - y₀‖ < ε / L := (le_max_right _ _).trans_lt hxy
  calc ‖f x y - f x₀ y₀‖ ≤ L_x * ‖x - x₀‖ + L_y * ‖y - y₀‖ := hf_lip x x₀ y y₀
    _ ≤ max L_x 0 * ‖x - x₀‖ + max L_y 0 * ‖y - y₀‖ := by gcongr <;> exact le_max_left _ _
    _ ≤ max L_x 0 * (ε / L) + max L_y 0 * (ε / L) := by gcongr
    _ = (max L_x 0 + max L_y 0) * (ε / L) := by ring
    _ < L * (ε / L) := mul_lt_mul_of_pos_right (by simp [L]) (div_pos hε hL)
    _ = ε := mul_div_cancel₀ ε hL.ne'

private noncomputable def picardForced {a b : ℝ} (hab : a ≤ b)
    {f : E_x → E_y → E_x} {L_x L_y : ℝ}
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (x_init : E_x) (y_curve : C(Icc a b, E_y)) (α : C(Icc a b, E_x)) : C(Icc a b, E_x) where
  toFun t := x_init + ∫ s in a..t.1, f (IccExtend hab α s) (IccExtend hab y_curve s)
  continuous_toFun := by
    have hcont : Continuous (fun s ↦ f (IccExtend hab α s) (IccExtend hab y_curve s)) :=
      (lipschitz_continuous_uncurry hf_lip).comp
        (α.continuous.Icc_extend'.prodMk y_curve.continuous.Icc_extend')
    have hI : IntegrableOn (fun s ↦ f (IccExtend hab α s) (IccExtend hab y_curve s))
        (uIcc a b) := by rw [uIcc_of_le hab]; exact hcont.continuousOn.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hab] at hprim
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtype_val Subtype.prop

private lemma picardForced_apply {a b : ℝ} (hab : a ≤ b)
    {f : E_x → E_y → E_x} {L_x L_y : ℝ}
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (x_init : E_x) (y_curve : C(Icc a b, E_y)) (α : C(Icc a b, E_x)) (t : Icc a b) :
    picardForced hab hf_lip x_init y_curve α t =
      x_init + ∫ s in a..t.1, f (IccExtend hab α s) (IccExtend hab y_curve s) := rfl

private lemma dist_iterate_picardForced_apply_le {a b : ℝ} (hab : a ≤ b)
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (x_init : E_x) (y_curve : C(Icc a b, E_y)) (m : ℕ) (α β : C(Icc a b, E_x)) (t : Icc a b) :
    dist ((picardForced hab hf_lip x_init y_curve)^[m] α t)
        ((picardForced hab hf_lip x_init y_curve)^[m] β t) ≤
      (L_x * (t.1 - a)) ^ m / m ! * dist α β := by
  let P := picardForced hab hf_lip x_init y_curve
  induction m generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := α) (g := β) t
  | succ m ih =>
    set A := P^[m] α; set B := P^[m] β
    have hcont : ∀ W : C(Icc a b, E_x), Continuous
        (fun s ↦ f (IccExtend hab W s) (IccExtend hab y_curve s)) := fun W ↦
      (lipschitz_continuous_uncurry hf_lip).comp
        (W.continuous.Icc_extend'.prodMk y_curve.continuous.Icc_extend')
    have hint : ∀ W : C(Icc a b, E_x), IntervalIntegrable
        (fun s ↦ f (IccExtend hab W s) (IccExtend hab y_curve s)) volume a t.1 :=
      fun W ↦ (hcont W).intervalIntegrable a t.1
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm,
      picardForced_apply, picardForced_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint A) (hint B)]
    calc ‖∫ s in a..t.1, (f (IccExtend hab A s) (IccExtend hab y_curve s) -
            f (IccExtend hab B s) (IccExtend hab y_curve s))‖
        ≤ ∫ s in a..t.1, L_x * ((L_x * (s - a)) ^ m / m ! * dist α β) := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
            (Eventually.of_forall fun s hs ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
          have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans t.2.2⟩
          rw [IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs']
          have hlip := hf_lip (A ⟨s, hs'⟩) (B ⟨s, hs'⟩) (y_curve ⟨s, hs'⟩) (y_curve ⟨s, hs'⟩)
          simp only [sub_self, norm_zero, mul_zero, add_zero] at hlip
          exact hlip.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using ih ⟨s, hs'⟩)
            hLx)
      _ = (L_x * (t.1 - a)) ^ (m + 1) / (m + 1)! * dist α β := by
          have hfac : ∫ s in a..t.1, L_x * ((L_x * (s - a)) ^ m / m ! * dist α β) =
              L_x ^ (m + 1) * dist α β / m ! * ∫ s in a..t.1, (s - a) ^ m := by
            rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; rw [mul_pow, pow_succ]; ring
          rw [hfac, intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ m), integral_pow,
            sub_self, zero_pow m.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast; field_simp

private lemma exists_contractingWith_iterate_picardForced {a b : ℝ} (hab : a ≤ b)
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (x_init : E_x) (y_curve : C(Icc a b, E_y)) :
    ∃ (m : ℕ) (C : ℝ≥0), ContractingWith C (picardForced hab hf_lip x_init y_curve)^[m] := by
  obtain ⟨m, hm⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop (L_x * (b - a))
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  have hnonneg : 0 ≤ (L_x * (b - a)) ^ m / m ! := by
    have : 0 ≤ b - a := sub_nonneg.2 hab; positivity
  refine ⟨m, ((L_x * (b - a)) ^ m / m !).toNNReal, Real.toNNReal_lt_one.2 hm,
    LipschitzWith.of_dist_le_mul fun α β ↦ ?_⟩
  rw [Real.coe_toNNReal _ hnonneg, ContinuousMap.dist_le (by positivity)]
  intro t
  refine (dist_iterate_picardForced_apply_le hab hLx hf_lip x_init y_curve m α β t).trans ?_
  have h1 : 0 ≤ L_x * (t.1 - a) := mul_nonneg hLx (sub_nonneg.2 t.2.1)
  have h2 : L_x * (t.1 - a) ≤ L_x * (b - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hLx
  gcongr

omit [NormedSpace ℝ E_x] in
private lemma completeSpace_continuousMap_Icc [CompleteSpace E_x] (a b : ℝ) :
    CompleteSpace C(Icc a b, E_x) := by
  rw [completeSpace_iff_isComplete_range
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact (Icc a b) E_x).isUniformInducing,
    (ContinuousMap.equivBoundedOfCompact (Icc a b) E_x).range_eq_univ]
  exact completeSpace_iff_isComplete_univ.mp inferInstance

private noncomputable def forcedLocalExactSol [CompleteSpace E_x] {a b : ℝ} (hab : a ≤ b)
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (x_init : E_x) (y_curve : C(Icc a b, E_y)) : ℝ → E_x :=
  let P : C(Icc a b, E_x) → C(Icc a b, E_x) := picardForced hab hf_lip x_init y_curve
  let hex := exists_contractingWith_iterate_picardForced hab hLx hf_lip x_init y_curve
  let _ : Nonempty C(Icc a b, E_x) := ⟨ContinuousMap.const _ x_init⟩
  let _ : CompleteSpace C(Icc a b, E_x) := completeSpace_continuousMap_Icc a b
  let sol : C(Icc a b, E_x) :=
    ContractingWith.fixedPoint (P^[hex.choose]) hex.choose_spec.choose_spec
  IccExtend hab sol

private lemma forcedLocalExactSol_continuous [CompleteSpace E_x] {a b : ℝ} (hab : a ≤ b)
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (x_init : E_x) (y_curve : C(Icc a b, E_y)) :
    Continuous (forcedLocalExactSol hab hLx hf_lip x_init y_curve) :=
  ContinuousMap.continuous _ |>.Icc_extend'

private lemma forcedLocalExactSol_eq_integral [CompleteSpace E_x] {a b : ℝ} (hab : a ≤ b)
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (x_init : E_x) (y_curve : C(Icc a b, E_y)) {t : ℝ} (ht : t ∈ Icc a b) :
    forcedLocalExactSol hab hLx hf_lip x_init y_curve t =
      x_init + ∫ s in a..t,
        f (forcedLocalExactSol hab hLx hf_lip x_init y_curve s) (IccExtend hab y_curve s) := by
  dsimp [forcedLocalExactSol]
  let P : C(Icc a b, E_x) → C(Icc a b, E_x) := picardForced hab hf_lip x_init y_curve
  let hex := exists_contractingWith_iterate_picardForced hab hLx hf_lip x_init y_curve
  let _ : Nonempty C(Icc a b, E_x) := ⟨ContinuousMap.const _ x_init⟩
  let _ : CompleteSpace C(Icc a b, E_x) := completeSpace_continuousMap_Icc a b
  let sol : C(Icc a b, E_x) :=
    ContractingWith.fixedPoint (P^[hex.choose]) hex.choose_spec.choose_spec
  have hfix : IsFixedPt P sol := hex.choose_spec.choose_spec.isFixedPt_fixedPoint_iterate
  rw [IccExtend_of_mem hab sol ht]
  conv_lhs => rw [← hfix]
  rfl

private lemma step_interval_le (n : ℕ) {Δt : ℝ} (hΔt : 0 < Δt) :
    (n : ℝ) * Δt ≤ ((n + 1 : ℕ) : ℝ) * Δt :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt.le

/-- The unique exact solution `x̃` on `[n Δt, (n + 1) Δt]` of the locally forced ODE
`x̃'(t) = f(x̃(t), y_curve(t))` with initial condition `x̃(n Δt) = x_init`, constructed for any
positive step size `Δt > 0` via Banach's fixed-point theorem on an iterate of the Picard
operator. -/
noncomputable def localExactSol [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    {Δt : ℝ} (hΔt : 0 < Δt) (n : ℕ) (x_init : E_x)
    (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y)) : ℝ → E_x :=
  forcedLocalExactSol (step_interval_le n hΔt) hLx hf_lip x_init y_curve

/-- Continuity of `localExactSol` on `ℝ`. -/
theorem localExactSol_continuous [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    {Δt : ℝ} (hΔt : 0 < Δt) (n : ℕ) (x_init : E_x)
    (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y)) :
    Continuous (localExactSol hLx hf_lip hΔt n x_init y_curve) :=
  forcedLocalExactSol_continuous (step_interval_le n hΔt) hLx hf_lip x_init y_curve

/-- Integral-equation identity for `localExactSol` on `[n Δt, (n + 1) Δt]`. -/
theorem localExactSol_eq_integral [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    {Δt : ℝ} (hΔt : 0 < Δt) (n : ℕ) (x_init : E_x)
    (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    {t : ℝ} (ht : t ∈ Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)) :
    localExactSol hLx hf_lip hΔt n x_init y_curve t =
      x_init + ∫ s in ((n : ℝ) * Δt)..t,
        f (localExactSol hLx hf_lip hΔt n x_init y_curve s)
          (IccExtend (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt.le)
            y_curve s) :=
  forcedLocalExactSol_eq_integral (step_interval_le n hΔt) hLx hf_lip x_init y_curve ht

/-- Initial condition `localExactSol ... (n Δt) = x_init`. -/
@[simp]
theorem localExactSol_init [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    {Δt : ℝ} (hΔt : 0 < Δt) (n : ℕ) (x_init : E_x)
    (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y)) :
    localExactSol hLx hf_lip hΔt n x_init y_curve ((n : ℝ) * Δt) = x_init := by
  have ht₀ : (n : ℝ) * Δt ∈ Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt) :=
    left_mem_Icc.2 (step_interval_le n hΔt)
  rw [localExactSol_eq_integral hLx hf_lip hΔt n x_init y_curve ht₀, intervalIntegral.integral_same,
    add_zero]

/-- `localExactSol` solves the forced ODE `x̃'(t) = f(x̃(t), y_curve(t))` within
`[n Δt, (n + 1) Δt]`. -/
theorem hasDerivWithinAt_localExactSol [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    {Δt : ℝ} (hΔt : 0 < Δt) (n : ℕ) (x_init : E_x)
    (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    {t : ℝ} (ht : t ∈ Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)) :
    HasDerivWithinAt (localExactSol hLx hf_lip hΔt n x_init y_curve)
      (f (localExactSol hLx hf_lip hΔt n x_init y_curve t) (y_curve ⟨t, ht⟩))
      (Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)) t := by
  let a := (n : ℝ) * Δt
  let b := ((n + 1 : ℕ) : ℝ) * Δt
  let xTilde := localExactSol hLx hf_lip hΔt n x_init y_curve
  let F : ℝ → E_x := fun s ↦ f (xTilde s) (IccExtend (step_interval_le n hΔt) y_curve s)
  have hF_cont : Continuous F :=
    (lipschitz_continuous_uncurry hf_lip).comp
      ((localExactSol_continuous hLx hf_lip hΔt n x_init y_curve).prodMk
        y_curve.continuous.Icc_extend')
  have hprim : HasDerivWithinAt (fun u ↦ x_init + ∫ s in a..u, F s) (F t) (Icc a b) t := by
    have : Fact (t ∈ Icc a b) := ⟨ht⟩
    refine HasDerivWithinAt.const_add x_init ?_
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hF_cont.intervalIntegrable a t)
      (hF_cont.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hF_cont.continuousAt.continuousWithinAt)
  have heq : EqOn xTilde (fun u ↦ x_init + ∫ s in a..u, F s) (Icc a b) := fun u hu ↦
    localExactSol_eq_integral hLx hf_lip hΔt n x_init y_curve hu
  have hres := hprim.congr heq (heq ht)
  dsimp only [F, xTilde, a, b] at hres
  rw [IccExtend_of_mem (step_interval_le n hΔt) y_curve ht] at hres
  exact hres

/-- Uniqueness of `localExactSol` on `[n Δt, (n + 1) Δt]`. -/
theorem localExactSol_unique [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {L_x L_y : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    {Δt : ℝ} (hΔt : 0 < Δt) (n : ℕ) (x_init : E_x)
    (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    {w : ℝ → E_x} (hw_init : w ((n : ℝ) * Δt) = x_init)
    (hw_deriv : ∀ t (ht : t ∈ Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)),
      HasDerivWithinAt w (f (w t) (y_curve ⟨t, ht⟩))
        (Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)) t) :
    EqOn w (localExactSol hLx hf_lip hΔt n x_init y_curve)
      (Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)) := by
  let a := (n : ℝ) * Δt
  let b := ((n + 1 : ℕ) : ℝ) * Δt
  let xTilde := localExactSol hLx hf_lip hΔt n x_init y_curve
  let diff := fun t ↦ w t - xTilde t
  have hdiff_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt diff
        (f (w t) (IccExtend (step_interval_le n hΔt) y_curve t) -
          f (xTilde t) (IccExtend (step_interval_le n hΔt) y_curve t))
        (Icc a b) t := by
    intro t ht
    have h1 := hw_deriv t ht
    have h2 := hasDerivWithinAt_localExactSol hLx hf_lip hΔt n x_init y_curve ht
    rw [← IccExtend_of_mem (step_interval_le n hΔt) y_curve ht] at h1 h2
    exact h1.sub h2
  have hbound : ∀ t ∈ Icc a b,
      ‖f (w t) (IccExtend (step_interval_le n hΔt) y_curve t) -
        f (xTilde t) (IccExtend (step_interval_le n hΔt) y_curve t)‖ ≤ L_x * ‖diff t‖ := by
    intro t ht
    have hlip := hf_lip (w t) (xTilde t)
      (IccExtend (step_interval_le n hΔt) y_curve t)
      (IccExtend (step_interval_le n hΔt) y_curve t)
    simpa [diff] using hlip
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hdiff_deriv hbound
    (left_mem_Icc.2 (step_interval_le n hΔt))
    (by simp [diff, hw_init, xTilde, a])
  intro t ht
  exact sub_eq_zero.1 (hzero t ht)

end LocalExactSol

/-! ### Part 2: Hybrid discrete rollout `(x̂_n, ŷ_n)` -/

section HybridRollout

variable {E_x E_y : Type*} [TopologicalSpace E_y]

/-- Coupled discrete hybrid closure rollout `(x̂_n, ŷ_n)` of the closure model:
`ŷ_{n+1} = Φ̃_y(x̂_n, ŷ_n)`, `ŷ_interp = I_n(ŷ_{n-p+1}, …, ŷ_{n+1})`, and
`x̂_{n+1} = Φ_x(x̂_n, ŷ_interp)` with `(x̂_0, ŷ_0) = (x₀, y₀_hist 0)` and startup values
`ŷ_k = y₀_hist k` for `k < 0`. -/
@[expose] def hybridRollout (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) : ℕ → E_x × E_y
  | 0 => (x₀, y₀_hist 0)
  | n + 1 =>
    let prev := hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist n
    let yNext := phiTildeY prev.1 prev.2
    let stencil : Fin (p + 1) → E_y := fun j ↦
      if hjp : j.1 < p then
        let k : ℤ := (n : ℤ) - (p : ℤ) + 1 + (j.1 : ℤ)
        if _hk : 0 ≤ k then (hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist k.toNat).2
        else y₀_hist k
      else yNext
    (Φ_x n prev.1 (I n stencil), yNext)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · omega

/-- Resolved state `x̂_n` of the coupled hybrid rollout. -/
@[expose] def hybridX (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) : E_x :=
  (hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist n).1

/-- Unresolved state `ŷ_n` of the coupled hybrid rollout. -/
@[expose] def hybridY (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) : E_y :=
  (hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist n).2

/-- Integer-indexed extension `ŷ_ext(k)` coinciding with `ŷ_k` for `k ≥ 0` and with `y₀_hist k`
for `k < 0`, avoiding truncated natural subtraction on negative-index startup stencils. -/
@[expose] def hybridYExt (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (k : ℤ) : E_y :=
  if 0 ≤ k then hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist k.toNat else y₀_hist k

/-- Unfolding formula for `hybridX`. -/
lemma hybridX_def (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) :
    hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n =
      (hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist n).1 := rfl

/-- Unfolding formula for `hybridY`. -/
lemma hybridY_def (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) :
    hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist n =
      (hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist n).2 := rfl

/-- Unfolding formula for `hybridYExt`. -/
lemma hybridYExt_def (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (k : ℤ) :
    hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k =
      if 0 ≤ k then hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist k.toNat else y₀_hist k := rfl

/-- Initial value `(x₀, y₀_hist 0)` of `hybridRollout`. -/
@[simp] theorem hybridRollout_zero (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) :
    hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist 0 = (x₀, y₀_hist 0) := by rw [hybridRollout]

/-- Initial resolved state `x₀` of `hybridX`. -/
@[simp] theorem hybridX_zero (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) :
    hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist 0 = x₀ := by simp [hybridX]

/-- Initial unresolved state `y₀_hist 0` of `hybridY`. -/
@[simp] theorem hybridY_zero (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) :
    hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist 0 = y₀_hist 0 := by simp [hybridY]

/-- Nonnegative-index evaluation of `hybridYExt`. -/
@[simp] theorem hybridYExt_of_nonneg (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) {k : ℤ} (hk : 0 ≤ k) :
    hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k =
      hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist k.toNat := by simp [hybridYExt, hk]

/-- Natural-number index evaluation of `hybridYExt`. -/
theorem hybridYExt_natCast (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) :
    hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist n =
      hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist n := by simp [hybridYExt]

/-- Negative-index history evaluation of `hybridYExt`. -/
@[simp] theorem hybridYExt_of_neg (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) {k : ℤ} (hk : k < 0) :
    hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k = y₀_hist k := by
  simp [hybridYExt, not_le.2 hk]

/-- One-step recurrence for the unresolved state `hybridY`. -/
@[simp] theorem hybridY_succ (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) :
    hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist (n + 1) =
      phiTildeY (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n)
        (hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist n) := by rw [hybridY_def, hybridRollout]; rfl

/-- One-step recurrence for the resolved state `hybridX`. -/
theorem hybridX_succ (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) :
    hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist (n + 1) =
      Φ_x n (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n)
        (I n fun j ↦
          hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1)) := by
  rw [hybridX_def]; conv_lhs => rw [hybridRollout]
  dsimp only; congr 2; ext j
  by_cases hjp : j.1 < p
  · simp only [dite_eq_left, hjp]
    split_ifs with hk
    · rw [hybridYExt_of_nonneg _ _ _ _ _ _ _ hk, hybridY_def]
    · rw [hybridYExt_of_neg _ _ _ _ _ _ _ (lt_of_not_ge hk)]
  · have hjp_eq : j.1 = p := Nat.eq_of_lt_succ_of_not_lt j.2 hjp
    have hk_eq : (n : ℤ) - (p : ℤ) + 1 + (j.1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
    simp only [hjp, ↓reduceDIte, hk_eq, hybridYExt_natCast, hybridY_succ, hybridX_def, hybridY_def]

/-- One-step recurrence for the coupled state `hybridRollout`. -/
theorem hybridRollout_succ (p : ℕ) (Δt : ℝ)
    (I : ∀ n : ℕ, (Fin (p + 1) → E_y) → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (Φ_x : ∀ n : ℕ, E_x → C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y) → E_x)
    (phiTildeY : E_x → E_y → E_y) (x₀ : E_x) (y₀_hist : ℤ → E_y) (n : ℕ) :
    hybridRollout p Δt I Φ_x phiTildeY x₀ y₀_hist (n + 1) =
      (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist (n + 1),
        hybridY p Δt I Φ_x phiTildeY x₀ y₀_hist (n + 1)) := rfl

end HybridRollout

/-! ### Part 3: One-step and discrete Grönwall error analysis -/

section ErrorAnalysis

variable {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
  [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]

private lemma stencil_mem_Icc {p n N_T : ℕ} (hn : n < N_T) (j : Fin (p + 1)) :
    (n : ℤ) - (p : ℤ) + 1 + (j.1 : ℤ) ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ) := by
  constructor <;> omega

omit [NormedAddCommGroup E_x] [NormedSpace ℝ E_x] [NormedSpace ℝ E_y] in
/-- Interpolation perturbation bound along the hybrid rollout stencil on `[n Δt, (n + 1) Δt]`:
if `I_n` is `C_I`-stable, has exact-trajectory error at most `C_3 * Δt ^ (p + 1)`, and the
coupled `y`-rollout error is at most `δ` on the stencil indices, then
`‖I_n(ŷ_{n-p+1}, …, ŷ_{n+1})(t) - y_sol(t)‖ ≤ C_I * δ + C_3 * Δt ^ (p + 1)`. -/
theorem interp_perturbation_bound
    {y_sol : ℝ → E_y} {Δt C_I C_3 δ : ℝ} {p n N_T : ℕ}
    {I : ∀ m : ℕ, (Fin (p + 1) → E_y) →
      C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y)}
    {Φ_x : ∀ m : ℕ, E_x →
      C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y) → E_x}
    {phiTildeY : E_x → E_y → E_y} {x₀ : E_x} {y₀_hist : ℤ → E_y}
    (hn : n < N_T) (hCI : 0 ≤ C_I) (hδ : 0 ≤ δ)
    (hI_stab : ∀ (u v : Fin (p + 1) → E_y)
      (t : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)),
      ‖I n u t - I n v t‖ ≤ C_I * ‖u - v‖)
    (hI_acc : ∀ t : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      ‖I n (fun j ↦ y_sol ((((n : ℤ) - (p : ℤ) + 1 + j.1 : ℤ) : ℝ) * Δt)) t - y_sol t.1‖ ≤
        C_3 * Δt ^ (p + 1))
    (hy_err : ∀ k ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ),
      ‖hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k - y_sol ((k : ℝ) * Δt)‖ ≤ δ)
    (t : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)) :
    ‖I n (fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1)) t -
        y_sol t.1‖ ≤
      C_I * δ + C_3 * Δt ^ (p + 1) := by
  let u : Fin (p + 1) → E_y :=
    fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1)
  let v : Fin (p + 1) → E_y :=
    fun j ↦ y_sol ((((n : ℤ) - (p : ℤ) + 1 + j.1 : ℤ) : ℝ) * Δt)
  have huv : ‖u - v‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ).2 fun j ↦ hy_err _ (stencil_mem_Icc hn j)
  calc
    ‖I n u t - y_sol t.1‖
        ≤ ‖I n u t - I n v t‖ + ‖I n v t - y_sol t.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C_I * ‖u - v‖ + C_3 * Δt ^ (p + 1) := add_le_add (hI_stab u v t) (hI_acc t)
    _ ≤ C_I * δ + C_3 * Δt ^ (p + 1) := by gcongr

/-- Continuous Grönwall divergence bound on `[n Δt, (n + 1) Δt]` between the locally forced exact
solution `x̃ = localExactSol` and the exact coupled trajectory `x_sol`. -/
theorem localExactSol_sub_exact_le [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y}
    {x_sol : ℝ → E_x} {y_sol : ℝ → E_y}
    {L_x L_y Δt C_I C_3 δ : ℝ} {p n N_T : ℕ}
    (hΔt : 0 < Δt) (hn : n < N_T) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y) (hCI : 0 ≤ C_I) (hC3 : 0 ≤ C_3)
    (hδ : 0 ≤ δ)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (hx_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt x_sol (f (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hy_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt y_sol (g (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (x_init : E_x) (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (hy_diff : ∀ t : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      ‖y_curve t - y_sol t.1‖ ≤ C_I * δ + C_3 * Δt ^ (p + 1)) :
    ‖localExactSol hLx hf_lip hΔt n x_init y_curve (((n + 1 : ℕ) : ℝ) * Δt) -
        x_sol (((n + 1 : ℕ) : ℝ) * Δt)‖ ≤
      (‖x_init - x_sol ((n : ℝ) * Δt)‖ + Δt * L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) *
        Real.exp (L_x * Δt) := by
  let a := (n : ℝ) * Δt
  let b := ((n + 1 : ℕ) : ℝ) * Δt
  let T := (N_T : ℝ) * Δt
  have hab : a ≤ b := step_interval_le n hΔt
  have hsub : Icc a b ⊆ Icc 0 T := by
    intro s hs
    refine ⟨(mul_nonneg (Nat.cast_nonneg n) hΔt.le).trans hs.1, hs.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hΔt.le
  let xTilde := localExactSol hLx hf_lip hΔt n x_init y_curve
  let w : ℝ → E_x := fun t ↦ xTilde t - x_sol t
  have hx_cont : ContinuousOn x_sol (Icc a b) :=
    (HasDerivWithinAt.continuousOn hx_sol).mono hsub
  have hy_cont : ContinuousOn y_sol (Icc a b) :=
    (HasDerivWithinAt.continuousOn hy_sol).mono hsub
  have hxTilde_cont : ContinuousOn xTilde (Icc a b) :=
    (localExactSol_continuous hLx hf_lip hΔt n x_init y_curve).continuousOn
  have hw_cont : ContinuousOn w (Icc a b) := hxTilde_cont.sub hx_cont
  have hw_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt w
        (f (xTilde t) (IccExtend hab y_curve t) - f (x_sol t) (y_sol t)) (Icc a b) t := by
    intro t ht
    have h1 := hasDerivWithinAt_localExactSol hLx hf_lip hΔt n x_init y_curve ht
    rw [← IccExtend_of_mem hab y_curve ht] at h1
    exact h1.sub ((hx_sol t (hsub ht)).mono hsub)
  have hf_xTilde_cont : ContinuousOn (fun s ↦ f (xTilde s) (IccExtend hab y_curve s)) (Icc a b) :=
    ((lipschitz_continuous_uncurry hf_lip).comp
      ((localExactSol_continuous hLx hf_lip hΔt n x_init y_curve).prodMk
        y_curve.continuous.Icc_extend')).continuousOn
  have hf_sol_cont : ContinuousOn (fun s ↦ f (x_sol s) (y_sol s)) (Icc a b) :=
    (lipschitz_continuous_uncurry hf_lip).comp_continuousOn (hx_cont.prodMk hy_cont)
  let c : ℝ := ‖x_init - x_sol a‖ + Δt * L_y * (C_I * δ + C_3 * Δt ^ (p + 1))
  have hgronwall_hyp : ∀ t ∈ Icc a b, ‖w t‖ ≤ c + L_x * ∫ s in a..t, ‖w s‖ := by
    intro t ht
    have hsub_t : uIcc a t ⊆ Icc a b := uIcc_subset_Icc (left_mem_Icc.2 hab) ht
    have hint_diff : IntervalIntegrable
        (fun s ↦ f (xTilde s) (IccExtend hab y_curve s) - f (x_sol s) (y_sol s)) volume a t :=
      ((hf_xTilde_cont.sub hf_sol_cont).mono hsub_t).intervalIntegrable
    have hftc : ∫ s in a..t, (f (xTilde s) (IccExtend hab y_curve s) - f (x_sol s) (y_sol s)) =
        w t - w a := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hw_cont.mono hsub_t) ?_ hint_diff
      intro s hs
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      exact (hw_deriv s hsI).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)) |>.hasDerivWithinAt
    have hwt : w t = w a +
        ∫ s in a..t, (f (xTilde s) (IccExtend hab y_curve s) - f (x_sol s) (y_sol s)) := by
      rw [hftc, add_sub_cancel]
    have hwa : ‖w a‖ = ‖x_init - x_sol a‖ := by simp [w, xTilde, a]
    have hint_w : IntervalIntegrable (fun s ↦ L_x * ‖w s‖ + L_y * (C_I * δ + C_3 * Δt ^ (p + 1)))
        volume a t :=
      (((hw_cont.norm.const_mul L_x).add continuousOn_const).mono hsub_t).intervalIntegrable
    have hint_norm : IntervalIntegrable (fun s ↦ ‖w s‖) volume a t :=
      (hw_cont.norm.mono hsub_t).intervalIntegrable
    have hle_int : ‖∫ s in a..t, (f (xTilde s) (IccExtend hab y_curve s) - f (x_sol s) (y_sol s))‖ ≤
        ∫ s in a..t, (L_x * ‖w s‖ + L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs ↦ ?_)
        hint_w
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [IccExtend_of_mem hab y_curve hs']
      calc
        ‖f (xTilde s) (y_curve ⟨s, hs'⟩) - f (x_sol s) (y_sol s)‖
            ≤ L_x * ‖xTilde s - x_sol s‖ + L_y * ‖y_curve ⟨s, hs'⟩ - y_sol s‖ :=
              hf_lip (xTilde s) (x_sol s) (y_curve ⟨s, hs'⟩) (y_sol s)
        _ ≤ L_x * ‖w s‖ + L_y * (C_I * δ + C_3 * Δt ^ (p + 1)) := by
              gcongr
              exact hy_diff ⟨s, hs'⟩
    have hsplit : ∫ s in a..t, (L_x * ‖w s‖ + L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) =
        L_x * (∫ s in a..t, ‖w s‖) + (t - a) * (L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) := by
      rw [intervalIntegral.integral_add (hint_norm.const_mul L_x) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hta : t - a ≤ Δt := by
      have hb_eq : b - a = Δt := by dsimp [a, b]; push_cast; ring
      linarith [ht.2]
    have hnonneg_err : 0 ≤ L_y * (C_I * δ + C_3 * Δt ^ (p + 1)) :=
      mul_nonneg hLy (add_nonneg (mul_nonneg hCI hδ) (mul_nonneg hC3 (pow_nonneg hΔt.le _)))
    calc
      ‖w t‖ ≤ ‖w a‖ +
          ‖∫ s in a..t, (f (xTilde s) (IccExtend hab y_curve s) - f (x_sol s) (y_sol s))‖ :=
            hwt ▸ norm_add_le _ _
      _ ≤ ‖x_init - x_sol a‖ +
            (L_x * (∫ s in a..t, ‖w s‖) + (t - a) * (L_y * (C_I * δ + C_3 * Δt ^ (p + 1)))) := by
            rw [hwa, ← hsplit]
            exact add_le_add_right hle_int _
      _ ≤ ‖x_init - x_sol a‖ +
            (L_x * (∫ s in a..t, ‖w s‖) + Δt * (L_y * (C_I * δ + C_3 * Δt ^ (p + 1)))) := by
            gcongr
      _ = c + L_x * ∫ s in a..t, ‖w s‖ := by dsimp [c]; ring
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hw_cont.norm hLx hgronwall_hyp b
    (right_mem_Icc.2 hab)
  have hb_eq : ((n + 1 : ℕ) : ℝ) * Δt - (n : ℝ) * Δt = Δt := by push_cast; ring
  dsimp [w, xTilde, b, c] at hgron
  rw [hb_eq] at hgron
  exact hgron

/-- One-step error recurrence for the hybrid closure rollout:
`‖x̂_{n+1} - x_sol(t_{n+1})‖ ≤ exp(L_x Δt) ‖x̂_n - x_sol(t_n)‖ +`
`Δt (C_0 Δt^q + exp(L_x Δt) L_y (C_I δ + C_3 Δt^{p+1}))`. -/
theorem oneStep_error_recurrence [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y}
    {x_sol : ℝ → E_x} {y_sol : ℝ → E_y}
    {L_x L_y Δt C_0 C_I C_3 δ : ℝ} {p q n N_T : ℕ}
    {I : ∀ m : ℕ, (Fin (p + 1) → E_y) →
      C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y)}
    {Φ_x : ∀ m : ℕ, E_x →
      C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y) → E_x}
    {phiTildeY : E_x → E_y → E_y} {x₀ : E_x} {y₀_hist : ℤ → E_y}
    (hΔt : 0 < Δt) (hn : n < N_T) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y)
    (hCI : 0 ≤ C_I) (hC3 : 0 ≤ C_3) (hδ : 0 ≤ δ)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (hx_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt x_sol (f (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hy_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt y_sol (g (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hΦ_x : ‖Φ_x n (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n)
        (I n fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1)) -
      localExactSol hLx hf_lip hΔt n (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n)
        (I n fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1))
        (((n + 1 : ℕ) : ℝ) * Δt)‖ ≤ C_0 * Δt ^ (q + 1))
    (hI_stab : ∀ (u v : Fin (p + 1) → E_y)
      (t : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt)),
      ‖I n u t - I n v t‖ ≤ C_I * ‖u - v‖)
    (hI_acc : ∀ t : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      ‖I n (fun j ↦ y_sol ((((n : ℤ) - (p : ℤ) + 1 + j.1 : ℤ) : ℝ) * Δt)) t - y_sol t.1‖ ≤
        C_3 * Δt ^ (p + 1))
    (hy_err : ∀ k ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ),
      ‖hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k - y_sol ((k : ℝ) * Δt)‖ ≤ δ) :
    ‖hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist (n + 1) - x_sol (((n + 1 : ℕ) : ℝ) * Δt)‖ ≤
      Real.exp (L_x * Δt) * ‖hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n - x_sol ((n : ℝ) * Δt)‖ +
        Δt * (C_0 * Δt ^ q + Real.exp (L_x * Δt) * L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) := by
  let yHatCurve :=
    I n fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1)
  let xHat_n := hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n
  let xTilde := localExactSol hLx hf_lip hΔt n xHat_n yHatCurve
  have hy_diff : ∀ t : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      ‖yHatCurve t - y_sol t.1‖ ≤ C_I * δ + C_3 * Δt ^ (p + 1) :=
    interp_perturbation_bound hn hCI hδ hI_stab hI_acc hy_err
  have hcont := localExactSol_sub_exact_le hΔt hn hLx hLy hCI hC3 hδ hf_lip hx_sol hy_sol
    xHat_n yHatCurve hy_diff
  calc
    ‖hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist (n + 1) - x_sol (((n + 1 : ℕ) : ℝ) * Δt)‖
        = ‖Φ_x n xHat_n yHatCurve - x_sol (((n + 1 : ℕ) : ℝ) * Δt)‖ := by
            rw [hybridX_succ]
    _ ≤ ‖Φ_x n xHat_n yHatCurve - xTilde (((n + 1 : ℕ) : ℝ) * Δt)‖ +
          ‖xTilde (((n + 1 : ℕ) : ℝ) * Δt) - x_sol (((n + 1 : ℕ) : ℝ) * Δt)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C_0 * Δt ^ (q + 1) +
          (‖xHat_n - x_sol ((n : ℝ) * Δt)‖ + Δt * L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) *
            Real.exp (L_x * Δt) := add_le_add hΦ_x hcont
    _ = Real.exp (L_x * Δt) * ‖xHat_n - x_sol ((n : ℝ) * Δt)‖ +
          Δt * (C_0 * Δt ^ q + Real.exp (L_x * Δt) * L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) := by
            rw [pow_succ']
            ring

/-- Geometric rollout lemma for scalar recurrences `e (m + 1) ≤ r * e m + b`. -/
theorem discrete_gronwall_geometric_bound {e : ℕ → ℝ} {r b : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (hstep : ∀ m < N, e (m + 1) ≤ r * e m + b) :
    ∀ n ≤ N, e n ≤ r ^ n * e 0 + b * ∑ j ∈ Finset.range n, r ^ j := by
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_ih := ih (Nat.le_of_succ_le hn)
    calc
      e (m + 1) ≤ r * e m + b := hstep m hn
      _ ≤ r * (r ^ m * e 0 + b * ∑ j ∈ Finset.range m, r ^ j) + b :=
            add_le_add (mul_le_mul_of_nonneg_left hm_ih hr) le_rfl
      _ = r ^ (m + 1) * e 0 + b * ∑ j ∈ Finset.range (m + 1), r ^ j := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
            ring

/-- Explicit `Δt`-independent global error constant `C_T` depending only on
`(T, L_x, L_y, C_0, C_I, C_3)` for fixed horizon `T = N_T Δt`. -/
@[expose] noncomputable def errorConst (T L_x L_y C_0 C_I C_3 : ℝ) : ℝ :=
  T * Real.exp (L_x * T) * (C_0 + Real.exp (L_x * T) * L_y * (C_I + C_3))

/-- Unfolding formula for `errorConst`. -/
lemma errorConst_def (T L_x L_y C_0 C_I C_3 : ℝ) :
    errorConst T L_x L_y C_0 C_I C_3 =
      T * Real.exp (L_x * T) * (C_0 + Real.exp (L_x * T) * L_y * (C_I + C_3)) := rfl

/-- Nonnegativity of `errorConst` under nonnegative parameters. -/
lemma errorConst_nonneg {T L_x L_y C_0 C_I C_3 : ℝ}
    (hT : 0 ≤ T) (hLy : 0 ≤ L_y) (hC0 : 0 ≤ C_0) (hCI : 0 ≤ C_I) (hC3 : 0 ≤ C_3) :
    0 ≤ errorConst T L_x L_y C_0 C_I C_3 := by
  dsimp [errorConst]
  positivity

omit [NormedAddCommGroup E_x] [NormedSpace ℝ E_x] [NormedSpace ℝ E_y] in
private lemma delta_nonneg_of_err {p N_T : ℕ} {Δt δ : ℝ} {y_sol : ℝ → E_y}
    {I : ∀ m : ℕ, (Fin (p + 1) → E_y) → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y)}
    {Φ_x : ∀ m : ℕ, E_x → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y) → E_x}
    {phiTildeY : E_x → E_y → E_y} {x₀ : E_x} {y₀_hist : ℤ → E_y} (hN_T : 0 < N_T)
    (hy_err : ∀ k ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ),
      ‖hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k - y_sol ((k : ℝ) * Δt)‖ ≤ δ) : 0 ≤ δ :=
  (norm_nonneg _).trans (hy_err 1 ⟨by omega, by omega⟩)

/-- Global closure error bound with possibly nonzero initial error `‖x_sol 0 - x₀‖`, corresponding
to the final display of Appendix B. -/
theorem closure_rollout_error_bound_with_init [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y} {x_sol : ℝ → E_x} {y_sol : ℝ → E_y}
    {L_x L_y Δt C_0 C_I C_3 δ : ℝ} {p q N_T : ℕ}
    {I : ∀ m : ℕ, (Fin (p + 1) → E_y) → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y)}
    {Φ_x : ∀ m : ℕ, E_x → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y) → E_x}
    {phiTildeY : E_x → E_y → E_y} {x₀ : E_x} {y₀_hist : ℤ → E_y}
    (hΔt : 0 < Δt) (hN_T : 0 < N_T) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y)
    (hC0 : 0 ≤ C_0) (hCI : 0 ≤ C_I) (hC3 : 0 ≤ C_3)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (hx_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt x_sol (f (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hy_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt y_sol (g (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hΦ_x : ∀ m < N_T, ‖Φ_x m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1)) -
      localExactSol hLx hf_lip hΔt m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1))
        (((m + 1 : ℕ) : ℝ) * Δt)‖ ≤ C_0 * Δt ^ (q + 1))
    (hI_stab : ∀ m < N_T, ∀ (u v : Fin (p + 1) → E_y)
      (t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt)), ‖I m u t - I m v t‖ ≤ C_I * ‖u - v‖)
    (hI_acc : ∀ m < N_T, ∀ t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt),
      ‖I m (fun j ↦ y_sol ((((m : ℤ) - (p : ℤ) + 1 + j.1 : ℤ) : ℝ) * Δt)) t - y_sol t.1‖ ≤
        C_3 * Δt ^ (p + 1))
    (hy_err : ∀ k ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ),
      ‖hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k - y_sol ((k : ℝ) * Δt)‖ ≤ δ)
    {n : ℕ} (hn : n ≤ N_T) :
    ‖x_sol ((n : ℝ) * Δt) - hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n‖ ≤
      Real.exp (L_x * ((N_T : ℝ) * Δt)) * ‖x_sol 0 - x₀‖ +
        errorConst ((N_T : ℝ) * Δt) L_x L_y C_0 C_I C_3 * (δ + Δt ^ (p + 1) + Δt ^ q) := by
  have hδ : 0 ≤ δ := delta_nonneg_of_err hN_T hy_err
  let T := (N_T : ℝ) * Δt; let r := Real.exp (L_x * Δt)
  let b := Δt * (C_0 * Δt ^ q + r * L_y * (C_I * δ + C_3 * Δt ^ (p + 1)))
  let e : ℕ → ℝ := fun m ↦ ‖hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m - x_sol ((m : ℝ) * Δt)‖
  have hrec : ∀ m < N_T, e (m + 1) ≤ r * e m + b := fun m hm ↦
    oneStep_error_recurrence hΔt hm hLx hLy hCI hC3 hδ hf_lip hx_sol hy_sol
      (hΦ_x m hm) (hI_stab m hm) (hI_acc m hm) hy_err
  have hgeom := discrete_gronwall_geometric_bound (r := r) (b := b) (Real.exp_pos _).le hrec n hn
  have hr_pow_n : r ^ n ≤ Real.exp (L_x * T) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
    have hn_cast : (n : ℝ) ≤ N_T := by exact_mod_cast hn
    have hmul : (n : ℝ) * (L_x * Δt) ≤ N_T * (L_x * Δt) :=
      mul_le_mul_of_nonneg_right hn_cast (mul_nonneg hLx hΔt.le)
    linarith
  have hsum_le : Δt * ∑ j ∈ Finset.range n, r ^ j ≤ T * Real.exp (L_x * T) := by
    have hterm : ∀ j ∈ Finset.range n, r ^ j ≤ Real.exp (L_x * T) := fun j hj ↦ by
      have hj_le : (j : ℝ) ≤ N_T := by exact_mod_cast (Finset.mem_range.1 hj).le.trans hn
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have hmul : (j : ℝ) * (L_x * Δt) ≤ N_T * (L_x * Δt) :=
        mul_le_mul_of_nonneg_right hj_le (mul_nonneg hLx hΔt.le)
      linarith
    calc Δt * ∑ j ∈ Finset.range n, r ^ j
        ≤ Δt * ∑ _j ∈ Finset.range n, Real.exp (L_x * T) := by gcongr with j hj; exact hterm j hj
      _ = Δt * ((n : ℝ) * Real.exp (L_x * T)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δt * ((N_T : ℝ) * Real.exp (L_x * T)) := by gcongr
      _ = T * Real.exp (L_x * T) := by dsimp [T]; ring
  have hr_le : r ≤ Real.exp (L_x * T) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (1 : ℝ) ≤ N_T := by exact_mod_cast hN_T
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hLx h1) hΔt.le
  let S := δ + Δt ^ (p + 1) + Δt ^ q
  have hS_nonneg : 0 ≤ S := by positivity
  have hB_le : C_0 * Δt ^ q + r * L_y * (C_I * δ + C_3 * Δt ^ (p + 1)) ≤
      (C_0 + Real.exp (L_x * T) * L_y * (C_I + C_3)) * S := by
    have h1 : C_0 * Δt ^ q ≤ C_0 * S :=
      mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hΔt.le (p + 1)]) hC0
    have hCI_le : C_I * δ ≤ C_I * S :=
      mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hΔt.le (p + 1), pow_nonneg hΔt.le q]) hCI
    have hC3_le : C_3 * Δt ^ (p + 1) ≤ C_3 * S :=
      mul_le_mul_of_nonneg_left (by linarith [hδ, pow_nonneg hΔt.le q]) hC3
    have hsum : C_I * δ + C_3 * Δt ^ (p + 1) ≤ (C_I + C_3) * S := by linarith
    have h2 : r * L_y * (C_I * δ + C_3 * Δt ^ (p + 1)) ≤
        Real.exp (L_x * T) * L_y * ((C_I + C_3) * S) := by
      calc r * L_y * (C_I * δ + C_3 * Δt ^ (p + 1))
          ≤ Real.exp (L_x * T) * L_y * (C_I * δ + C_3 * Δt ^ (p + 1)) := by gcongr
        _ ≤ Real.exp (L_x * T) * L_y * ((C_I + C_3) * S) := by gcongr
    linarith
  have he0 : e 0 = ‖x_sol 0 - x₀‖ := by simp [e, norm_sub_rev]
  have hb_sum : b * ∑ j ∈ Finset.range n, r ^ j ≤ errorConst T L_x L_y C_0 C_I C_3 * S := by
    have hB_nonneg : 0 ≤ C_0 * Δt ^ q + r * L_y * (C_I * δ + C_3 * Δt ^ (p + 1)) := by positivity
    calc b * ∑ j ∈ Finset.range n, r ^ j
        = (C_0 * Δt ^ q + r * L_y * (C_I * δ + C_3 * Δt ^ (p + 1))) *
            (Δt * ∑ j ∈ Finset.range n, r ^ j) := by dsimp [b]; ring
      _ ≤ ((C_0 + Real.exp (L_x * T) * L_y * (C_I + C_3)) * S) * (T * Real.exp (L_x * T)) :=
          mul_le_mul hB_le hsum_le (mul_nonneg hΔt.le (Finset.sum_nonneg fun _ _ ↦ pow_nonneg
            (Real.exp_pos _).le _)) (by positivity)
      _ = errorConst T L_x L_y C_0 C_I C_3 * S := by dsimp [errorConst]; ring
  rw [norm_sub_rev]
  calc e n ≤ r ^ n * e 0 + b * ∑ j ∈ Finset.range n, r ^ j := hgeom
    _ ≤ Real.exp (L_x * T) * ‖x_sol 0 - x₀‖ + errorConst T L_x L_y C_0 C_I C_3 * S := by
        rw [he0]; exact add_le_add (mul_le_mul_of_nonneg_right hr_pow_n (norm_nonneg _)) hb_sum

/-- Global closure error bound for `0 ≤ n ≤ N_T`: when `x̂_0 = x_sol 0`, the resolved state error
is bounded by `C_T (δ + Δt ^ (p + 1) + Δt ^ q)` with explicit `Δt`-independent constant
`C_T = errorConst (N_T Δt) L_x L_y C_0 C_I C_3`. -/
theorem closure_rollout_error_bound [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y} {x_sol : ℝ → E_x} {y_sol : ℝ → E_y}
    {L_x L_y Δt C_0 C_I C_3 δ : ℝ} {p q N_T : ℕ}
    {I : ∀ m : ℕ, (Fin (p + 1) → E_y) → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y)}
    {Φ_x : ∀ m : ℕ, E_x → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y) → E_x}
    {phiTildeY : E_x → E_y → E_y} {x₀ : E_x} {y₀_hist : ℤ → E_y}
    (hΔt : 0 < Δt) (hN_T : 0 < N_T) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y)
    (hC0 : 0 ≤ C_0) (hCI : 0 ≤ C_I) (hC3 : 0 ≤ C_3)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (hx_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt x_sol (f (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hy_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt y_sol (g (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hΦ_x : ∀ m < N_T, ‖Φ_x m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1)) -
      localExactSol hLx hf_lip hΔt m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1))
        (((m + 1 : ℕ) : ℝ) * Δt)‖ ≤ C_0 * Δt ^ (q + 1))
    (hI_stab : ∀ m < N_T, ∀ (u v : Fin (p + 1) → E_y)
      (t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt)), ‖I m u t - I m v t‖ ≤ C_I * ‖u - v‖)
    (hI_acc : ∀ m < N_T, ∀ t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt),
      ‖I m (fun j ↦ y_sol ((((m : ℤ) - (p : ℤ) + 1 + j.1 : ℤ) : ℝ) * Δt)) t - y_sol t.1‖ ≤
        C_3 * Δt ^ (p + 1))
    (hy_err : ∀ k ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ),
      ‖hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k - y_sol ((k : ℝ) * Δt)‖ ≤ δ)
    (hx₀ : x₀ = x_sol 0) {n : ℕ} (hn : n ≤ N_T) :
    ‖x_sol ((n : ℝ) * Δt) - hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n‖ ≤
      errorConst ((N_T : ℝ) * Δt) L_x L_y C_0 C_I C_3 * (δ + Δt ^ (p + 1) + Δt ^ q) := by
  have h := closure_rollout_error_bound_with_init hΔt hN_T hLx hLy hC0 hCI hC3 hf_lip hx_sol hy_sol
    hΦ_x hI_stab hI_acc hy_err hn
  simpa [hx₀] using h

/-- Maximum-over-horizon form of the global closure error bound (`Finset.sup'` over
`Fin (N_T + 1)`). -/
theorem closure_rollout_max_error_bound [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y} {x_sol : ℝ → E_x} {y_sol : ℝ → E_y}
    {L_x L_y Δt C_0 C_I C_3 δ : ℝ} {p q N_T : ℕ}
    {I : ∀ m : ℕ, (Fin (p + 1) → E_y) → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y)}
    {Φ_x : ∀ m : ℕ, E_x → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y) → E_x}
    {phiTildeY : E_x → E_y → E_y} {x₀ : E_x} {y₀_hist : ℤ → E_y}
    (hΔt : 0 < Δt) (hN_T : 0 < N_T) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y)
    (hC0 : 0 ≤ C_0) (hCI : 0 ≤ C_I) (hC3 : 0 ≤ C_3)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (hx_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt x_sol (f (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hy_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt y_sol (g (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hΦ_x : ∀ m < N_T, ‖Φ_x m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1)) -
      localExactSol hLx hf_lip hΔt m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1))
        (((m + 1 : ℕ) : ℝ) * Δt)‖ ≤ C_0 * Δt ^ (q + 1))
    (hI_stab : ∀ m < N_T, ∀ (u v : Fin (p + 1) → E_y)
      (t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt)), ‖I m u t - I m v t‖ ≤ C_I * ‖u - v‖)
    (hI_acc : ∀ m < N_T, ∀ t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt),
      ‖I m (fun j ↦ y_sol ((((m : ℤ) - (p : ℤ) + 1 + j.1 : ℤ) : ℝ) * Δt)) t - y_sol t.1‖ ≤
        C_3 * Δt ^ (p + 1))
    (hy_err : ∀ k ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ),
      ‖hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k - y_sol ((k : ℝ) * Δt)‖ ≤ δ)
    (hx₀ : x₀ = x_sol 0) :
    (Finset.univ : Finset (Fin (N_T + 1))).sup' Finset.univ_nonempty
        (fun n ↦ ‖x_sol ((n.1 : ℝ) * Δt) - hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n.1‖) ≤
      errorConst ((N_T : ℝ) * Δt) L_x L_y C_0 C_I C_3 * (δ + Δt ^ (p + 1) + Δt ^ q) :=
  Finset.sup'_le _ _ fun n _ ↦ closure_rollout_error_bound hΔt hN_T hLx hLy hC0 hCI hC3 hf_lip
    hx_sol hy_sol hΦ_x hI_stab hI_acc hy_err hx₀ (Nat.lt_succ_iff.1 n.2)

/-- Supremum-over-horizon form (`sSup` of the range over `Fin (N_T + 1)`) of the global closure
error bound. -/
theorem closure_rollout_sSup_error_bound [CompleteSpace E_x]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y} {x_sol : ℝ → E_x} {y_sol : ℝ → E_y}
    {L_x L_y Δt C_0 C_I C_3 δ : ℝ} {p q N_T : ℕ}
    {I : ∀ m : ℕ, (Fin (p + 1) → E_y) → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y)}
    {Φ_x : ∀ m : ℕ, E_x → C(Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt), E_y) → E_x}
    {phiTildeY : E_x → E_y → E_y} {x₀ : E_x} {y₀_hist : ℤ → E_y}
    (hΔt : 0 < Δt) (hN_T : 0 < N_T) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y)
    (hC0 : 0 ≤ C_0) (hCI : 0 ≤ C_I) (hC3 : 0 ≤ C_3)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (hx_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt x_sol (f (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hy_sol : ∀ t ∈ Icc 0 ((N_T : ℝ) * Δt),
      HasDerivWithinAt y_sol (g (x_sol t) (y_sol t)) (Icc 0 ((N_T : ℝ) * Δt)) t)
    (hΦ_x : ∀ m < N_T, ‖Φ_x m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1)) -
      localExactSol hLx hf_lip hΔt m (hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist m)
        (I m fun j ↦ hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist ((m : ℤ) - (p : ℤ) + 1 + j.1))
        (((m + 1 : ℕ) : ℝ) * Δt)‖ ≤ C_0 * Δt ^ (q + 1))
    (hI_stab : ∀ m < N_T, ∀ (u v : Fin (p + 1) → E_y)
      (t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt)), ‖I m u t - I m v t‖ ≤ C_I * ‖u - v‖)
    (hI_acc : ∀ m < N_T, ∀ t : Icc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt),
      ‖I m (fun j ↦ y_sol ((((m : ℤ) - (p : ℤ) + 1 + j.1 : ℤ) : ℝ) * Δt)) t - y_sol t.1‖ ≤
        C_3 * Δt ^ (p + 1))
    (hy_err : ∀ k ∈ Icc (-(p : ℤ) + 1) (N_T : ℤ),
      ‖hybridYExt p Δt I Φ_x phiTildeY x₀ y₀_hist k - y_sol ((k : ℝ) * Δt)‖ ≤ δ)
    (hx₀ : x₀ = x_sol 0) :
    sSup (Set.range fun n : Fin (N_T + 1) ↦
        ‖x_sol ((n.1 : ℝ) * Δt) - hybridX p Δt I Φ_x phiTildeY x₀ y₀_hist n.1‖) ≤
      errorConst ((N_T : ℝ) * Δt) L_x L_y C_0 C_I C_3 * (δ + Δt ^ (p + 1) + Δt ^ q) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact closure_rollout_error_bound hΔt hN_T hLx hLy hC0 hCI hC3 hf_lip hx_sol hy_sol
    hΦ_x hI_stab hI_acc hy_err hx₀ (Nat.lt_succ_iff.1 n.2)

end ErrorAnalysis

end Papers.arxiv_2610_02564

end
