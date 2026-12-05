module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.TwoBasisHurwitz

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Matrix.Normed

/-!
# Exponential Concentration and Ball-Smoothness for Tamed Gibbs Q-Learning

Exponential off-greedy action bounds, uniform $O(\kappa e^{-c_1 \kappa})$ derivative bounds for
`tamedGibbsPolicy` and `tamedJointStationary`, unichain stationary perturbation estimates, and
Fréchet derivative / mean-flow perturbation bounds for `tamedPbeMeanFlow` and `tamedMsbeMeanFlow`
on policy-continuity balls for `arXiv:2602.06146v1`, Sections 3.1 and 3.3, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_06146.tamedGibbsCore_le_exp_of_gap`,
  `Papers.arxiv_2602_06146.abs_tamedGibbsPolicy_sub_deterministic_le`: exponential concentration
  near deterministic greedy actions on strict-gap closed balls.
* `Papers.arxiv_2602_06146.exists_hasFDerivAt_tamedGibbsPolicy_on_closedBall`,
  `Papers.arxiv_2602_06146.exists_jointStationary_perturbation_bound`,
  `Papers.arxiv_2602_06146.exists_hasFDerivAt_tamedJointStationary_on_closedBall`:
  Fréchet derivatives and stationary perturbation bounds on strict-gap closed balls.
* `Papers.arxiv_2602_06146.exists_hasFDerivAt_tamedPbeMeanFlow_on_ball`,
  `Papers.arxiv_2602_06146.exists_hasFDerivAt_tamedMsbeMeanFlow_on_ball`: perturbation and
  Jacobian proximity estimates for `tamedPbeMeanFlow` and `tamedMsbeMeanFlow`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_06146

/-! ### Exponential Concentration and Smoothness on Policy-Continuity Balls -/

section PolicyContinuitySmoothness

variable {S A : Type*} {d : ℕ}

/-- Exponential concentration of off-greedy actions under `tamedGibbsCore` on any closed ball with
uniform strict action gap $\Delta > 0$. -/
theorem tamedGibbsCore_le_exp_of_gap [Fintype A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r₀ Δ : ℝ} (hΔ : 0 < Δ) {φ₀ : S → A}
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    {κ : ℝ} (hκ : 0 < κ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Metric.closedBall θ₀ r₀)
    (x : S) {u : A} (hu : u ≠ φ₀ x) :
    tamedGibbsCore ψ κ θ x u ≤ Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ) := by
  have hθ_norm : ‖θ‖ ≤ ‖θ₀‖ + r₀ := by
    have hd : ‖θ - θ₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
    linarith [norm_sub_norm_le θ θ₀]
  have hs_le : Real.sqrt (1 + ‖θ‖ ^ 2) ≤ Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg θ, norm_nonneg θ₀])
  have htemp_ge : κ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2) ≤ tamedInvTemp κ θ := by
    rw [tamedInvTemp_def]
    exact div_le_div_of_nonneg_left hκ.le (Real.sqrt_pos.mpr (by positivity)) hs_le
  have hden_ge : Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x (φ₀ x))) ≤
      ∑ u' : A, Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u')) :=
    Finset.single_le_sum (f := fun u' : A ↦ Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u')))
      (fun u' _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (φ₀ x))
  rw [tamedGibbsCore_apply]
  calc Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u)) /
          ∑ u' : A, Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u'))
      ≤ Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x u)) /
          Real.exp (-(tamedInvTemp κ θ * linearQ ψ θ x (φ₀ x))) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
    _ = Real.exp (-(tamedInvTemp κ θ * (linearQ ψ θ x u - linearQ ψ θ x (φ₀ x)))) := by
        rw [← Real.exp_sub]; ring_nf
    _ ≤ Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ) := by
        apply Real.exp_le_exp.mpr
        have hprod := mul_le_mul htemp_ge (hgap θ hθ x u hu) hΔ.le (tamedInvTemp_pos hκ θ).le
        have heq : (κ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * Δ =
            (Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ := by ring
        linarith

/-- Uniform entrywise approximation of `deterministicPolicyMatrix φ₀` by `tamedGibbsPolicy` on a
strict-gap closed ball. -/
theorem abs_tamedGibbsPolicy_sub_deterministic_le [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r₀ Δ : ℝ} (hΔ : 0 < Δ) {φ₀ : S → A}
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    {ε κ : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hκ : 0 < κ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Metric.closedBall θ₀ r₀) (x : S) (u : A) :
    |tamedGibbsPolicy ψ ν ε κ θ x u - deterministicPolicyMatrix φ₀ x u| ≤
      (Fintype.card A : ℝ) *
        (ε + Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) := by
  classical
  set c₁ := Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)
  have hcard : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hcore_err : |tamedGibbsCore ψ κ θ x u - deterministicPolicyMatrix φ₀ x u| ≤
      (Fintype.card A : ℝ) * Real.exp (-c₁ * κ) := by
    by_cases hu : φ₀ x = u
    · subst hu
      rw [deterministicPolicyMatrix_apply_self]
      have hst := isStochasticMatrix_tamedGibbsCore ψ κ θ
      have hle1 : tamedGibbsCore ψ κ θ x (φ₀ x) ≤ 1 := by
        rw [← hst.row_sum x]
        exact Finset.single_le_sum (fun v _ ↦ hst.nonneg x v) (Finset.mem_univ _)
      rw [abs_of_nonpos (by linarith), neg_sub]
      have hcomp : 1 - tamedGibbsCore ψ κ θ x (φ₀ x) =
          ∑ v ∈ Finset.univ.erase (φ₀ x), tamedGibbsCore ψ κ θ x v := by
        linarith [hst.row_sum x, Finset.add_sum_erase Finset.univ
          (fun v ↦ tamedGibbsCore ψ κ θ x v) (Finset.mem_univ (φ₀ x))]
      rw [hcomp]
      calc ∑ v ∈ Finset.univ.erase (φ₀ x), tamedGibbsCore ψ κ θ x v
          ≤ ∑ _v ∈ Finset.univ.erase (φ₀ x), Real.exp (-c₁ * κ) :=
            Finset.sum_le_sum fun v hv ↦ tamedGibbsCore_le_exp_of_gap ψ hΔ hgap hκ hθ x
              (Finset.ne_of_mem_erase hv)
        _ = ((Finset.univ.erase (φ₀ x)).card : ℝ) * Real.exp (-c₁ * κ) := by simp
        _ ≤ (Fintype.card A : ℝ) * Real.exp (-c₁ * κ) := by
            gcongr; exact_mod_cast Finset.card_le_univ _
    · rw [deterministicPolicyMatrix_apply_of_ne φ₀ hu, sub_zero,
        abs_of_pos (tamedGibbsCore_pos ψ κ θ x u)]
      calc tamedGibbsCore ψ κ θ x u ≤ 1 * Real.exp (-c₁ * κ) := by
            simpa using tamedGibbsCore_le_exp_of_gap ψ hΔ hgap hκ hθ x (Ne.symm hu)
        _ ≤ (Fintype.card A : ℝ) * Real.exp (-c₁ * κ) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have hν_le1 : ν u ≤ 1 := by
    rw [← hν.sum_eq_one]; exact Finset.single_le_sum (fun v _ ↦ hν.nonneg v) (Finset.mem_univ u)
  have hdet_01 : 0 ≤ deterministicPolicyMatrix φ₀ x u ∧ deterministicPolicyMatrix φ₀ x u ≤ 1 := by
    rw [deterministicPolicyMatrix_apply]; split_ifs <;> norm_num
  have hν_err : |ν u - deterministicPolicyMatrix φ₀ x u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hν.nonneg u, hdet_01.2], by linarith [hν_le1, hdet_01.1]⟩
  have hsplit : tamedGibbsPolicy ψ ν ε κ θ x u - deterministicPolicyMatrix φ₀ x u =
      (1 - ε) * (tamedGibbsCore ψ κ θ x u - deterministicPolicyMatrix φ₀ x u) +
        ε * (ν u - deterministicPolicyMatrix φ₀ x u) := by
    rw [tamedGibbsPolicy_apply]; ring
  rw [hsplit]
  calc |(1 - ε) * (tamedGibbsCore ψ κ θ x u - deterministicPolicyMatrix φ₀ x u) +
          ε * (ν u - deterministicPolicyMatrix φ₀ x u)|
      ≤ (1 - ε) * |tamedGibbsCore ψ κ θ x u - deterministicPolicyMatrix φ₀ x u| +
          ε * |ν u - deterministicPolicyMatrix φ₀ x u| := by
        simpa [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ε), abs_of_nonneg hε₀] using
          abs_add_le ((1 - ε) * (tamedGibbsCore ψ κ θ x u - deterministicPolicyMatrix φ₀ x u))
            (ε * (ν u - deterministicPolicyMatrix φ₀ x u))
    _ ≤ 1 * ((Fintype.card A : ℝ) * Real.exp (-c₁ * κ)) + ε * 1 := by gcongr; linarith
    _ ≤ (Fintype.card A : ℝ) * (ε + Real.exp (-c₁ * κ)) := by nlinarith

private lemma hasFDerivAt_tamedInvTemp (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (tamedInvTemp κ) L θ ∧ ‖L‖ ≤ |κ| := by
  set s := 1 + ‖θ‖ ^ 2
  have hs_pos : 0 < s := by positivity
  have hsq : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ ‖θ'‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ θ) θ := by
    simpa [two_nsmul, two_smul] using
      TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) θ
  have hsqrt : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖θ'‖ ^ 2))
      ((1 / (2 * Real.sqrt s)) • ((2 : ℝ) • innerSL ℝ θ)) θ :=
    (Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt θ (by simpa using hsq.const_add (1 : ℝ))
  have hdiv : HasDerivAt (fun t : ℝ ↦ κ / t) (-κ / Real.sqrt s ^ 2) (Real.sqrt s) := by
    simpa [div_eq_mul_inv, neg_div] using
      (hasDerivAt_inv (Real.sqrt_pos.mpr hs_pos).ne').const_mul κ
  refine ⟨(-κ / Real.sqrt s ^ 2) • ((1 / (2 * Real.sqrt s)) • ((2 : ℝ) • innerSL ℝ θ)),
    hdiv.comp_hasFDerivAt θ hsqrt, ?_⟩
  rw [norm_smul, norm_smul, norm_smul, innerSL_apply_norm]
  have hsqrt_ge1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖θ‖])
  have hθ_le : ‖θ‖ ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (norm_nonneg θ)]; exact Real.sqrt_le_sqrt (by linarith)
  simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < Real.sqrt s ^ 2),
    abs_of_pos (by positivity : 0 < Real.sqrt s), abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one]
  have hsimpl : |κ| / Real.sqrt s ^ 2 * (1 / (2 * Real.sqrt s) * (2 * ‖θ‖)) =
      |κ| * (‖θ‖ / (Real.sqrt s * Real.sqrt s ^ 2)) := by ring
  rw [hsimpl]
  exact mul_le_of_le_one_right (abs_nonneg κ) ((div_le_one (by positivity)).mpr (by nlinarith))

/-- Fréchet differentiability and uniform $O(\kappa e^{-c_1 \kappa})$ derivative bound for
`tamedGibbsPolicy` on a strict-gap closed ball, uniformly in $\varepsilon \in [0, 1]$. -/
theorem exists_hasFDerivAt_tamedGibbsPolicy_on_closedBall [Finite S] [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r₀ Δ : ℝ} (hr₀ : 0 < r₀) (hΔ : 0 < Δ) {φ₀ : S → A}
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x)) :
    ∃ C_pol > (0 : ℝ), ∀ {ε κ : ℝ}, 0 ≤ ε → ε ≤ 1 → 0 < κ →
      ∀ {θ : EuclideanSpace ℝ (Fin d)}, θ ∈ Metric.closedBall θ₀ r₀ →
      ∀ (x : S) (u : A),
        ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
          HasFDerivAt (fun θ' ↦ tamedGibbsPolicy ψ ν ε κ θ' x u) L θ ∧
          ‖L‖ ≤ C_pol * κ * Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  set c₁ := Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)
  set Mψ : ℝ := ∑ z : S × A, ‖ψ z‖ + 1
  have hMψ_pos : 0 < Mψ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun z _ ↦ norm_nonneg _) one_pos
  set Cg : ℝ := (‖θ₀‖ + r₀ + 1) * Mψ
  have hCg_pos : 0 < Cg := mul_pos (by positivity) hMψ_pos
  refine ⟨2 * (Fintype.card A : ℝ) * Cg,
    mul_pos (mul_pos two_pos (by exact_mod_cast Fintype.card_pos (α := A))) hCg_pos, ?_⟩
  intro ε κ hε₀ hε₁ hκ θ hθ x u
  have hθ_norm : ‖θ‖ ≤ ‖θ₀‖ + r₀ := by
    have hd : ‖θ - θ₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
    linarith [norm_sub_norm_le θ θ₀]
  obtain ⟨Ltemp, hLtemp, hLtemp_norm⟩ := hasFDerivAt_tamedInvTemp κ θ
  rw [abs_of_pos hκ] at hLtemp_norm
  have hψ_le : ∀ v : A, ‖ψ (x, v)‖ ≤ Mψ := fun v ↦ by
    linarith [Finset.single_le_sum (fun z _ ↦ norm_nonneg (ψ z)) (Finset.mem_univ (x, v))]
  let g : A → EuclideanSpace ℝ (Fin d) → ℝ := fun v θ' ↦ tamedInvTemp κ θ' * linearQ ψ θ' x v
  let Dg : A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun v ↦
    linearQ ψ θ x v • Ltemp + tamedInvTemp κ θ • innerSL ℝ (ψ (x, v))
  have hDg_deriv : ∀ v : A, HasFDerivAt (g v) (Dg v) θ := fun v ↦ by
    have hlin : HasFDerivAt (fun θ' ↦ linearQ ψ θ' x v) (innerSL ℝ (ψ (x, v))) θ := by
      have heq : (fun θ' ↦ linearQ ψ θ' x v) = innerSL ℝ (ψ (x, v)) := by
        ext θ'; simp [linearQ_def, real_inner_comm]
      rw [heq]; exact (innerSL ℝ (ψ (x, v))).hasFDerivAt
    simpa [g, Dg, add_comm] using HasFDerivAt.fun_mul hLtemp hlin
  have hDg_norm : ∀ v : A, ‖Dg v‖ ≤ Cg * κ := fun v ↦ by
    have hQ : |linearQ ψ θ x v| ≤ (‖θ₀‖ + r₀) * Mψ := by
      rw [linearQ_def]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hθ_norm (hψ_le v) (norm_nonneg _) (by positivity))
    have htemp_le : |tamedInvTemp κ θ| ≤ κ := by
      rw [abs_of_pos (tamedInvTemp_pos hκ θ), tamedInvTemp_def]
      exact div_le_self hκ.le (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖θ‖]))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm]
    have h1 := mul_le_mul hQ hLtemp_norm (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul htemp_le (hψ_le v) (norm_nonneg _) hκ.le
    dsimp [Cg]; linarith
  let E : A → EuclideanSpace ℝ (Fin d) → ℝ := fun v θ' ↦ Real.exp (-g v θ')
  let DE : A → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun v ↦ -(E v θ) • Dg v
  have hDE : ∀ v : A, HasFDerivAt (E v) (DE v) θ := fun v ↦ by
    have h1 := (Real.hasDerivAt_exp (-g v θ)).comp_hasFDerivAt θ (hDg_deriv v).neg
    have heq : E v θ • (-Dg v) = DE v := by simp [DE, smul_neg]
    exact heq ▸ h1
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun θ' ↦ ∑ v : A, E v θ'
  let DZ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ v : A, DE v
  have hDZ : HasFDerivAt Z DZ θ := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun v _ ↦ hDE v
    have hfun : (∑ v : A, E v) = Z := by ext θ'; simp [Z]
    rwa [hfun] at hs
  have hZ_pos : 0 < Z θ := Finset.sum_pos (fun v _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let Lcore : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    tamedGibbsCore ψ κ θ x u • ∑ v : A, tamedGibbsCore ψ κ θ x v • (Dg v - Dg u)
  have hcore_deriv : HasFDerivAt (fun θ' ↦ tamedGibbsCore ψ κ θ' x u) Lcore θ := by
    have hinv : HasFDerivAt (fun θ' ↦ (Z θ')⁻¹) (-(Z θ ^ 2)⁻¹ • DZ) θ :=
      (hasDerivAt_inv hZ_pos.ne').comp_hasFDerivAt θ hDZ
    have hmul := (hDE u).fun_mul hinv
    have hfun : (fun θ' ↦ E u θ' * (Z θ')⁻¹) = (fun θ' ↦ tamedGibbsCore ψ κ θ' x u) := by
      ext θ'; simp [tamedGibbsCore_apply, E, Z, g, div_eq_mul_inv]
    have hL_eq : E u θ • (-(Z θ ^ 2)⁻¹ • DZ) + (Z θ)⁻¹ • DE u = Lcore := by
      ext h
      have hp : ∀ v : A, tamedGibbsCore ψ κ θ x v = E v θ / Z θ := fun _ ↦ rfl
      simp only [Lcore, DZ, DE, add_apply, smul_apply, sub_apply, sum_apply, smul_eq_mul, hp]
      have hZne : Z θ ≠ 0 := hZ_pos.ne'
      rw [show ∑ v : A, -(E v θ) * Dg v h = -∑ v : A, E v θ * Dg v h by
        simp_rw [neg_mul, Finset.sum_neg_distrib]]
      rw [show ∑ v : A, E v θ / Z θ * (Dg v h - Dg u h) =
          (∑ v : A, E v θ * Dg v h - Z θ * Dg u h) / Z θ by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul]; rfl]
      field_simp [hZne]; ring
    rw [hfun, hL_eq] at hmul; exact hmul
  have hLcore_norm : ‖Lcore‖ ≤ 2 * (Fintype.card A : ℝ) * Cg * κ * Real.exp (-c₁ * κ) := by
    have hst := isStochasticMatrix_tamedGibbsCore ψ κ θ
    have hp_le1 : ∀ v : A, tamedGibbsCore ψ κ θ x v ≤ 1 := fun v ↦ by
      rw [← hst.row_sum x]
      exact Finset.single_le_sum (fun w _ ↦ hst.nonneg x w) (Finset.mem_univ v)
    have hdiff_le : ∀ v : A, ‖Dg v - Dg u‖ ≤ 2 * Cg * κ := fun v ↦ by
      linarith [norm_sub_le (Dg v) (Dg u), hDg_norm v, hDg_norm u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tamedGibbsCore_pos ψ κ θ x u)]
    by_cases hu : u = φ₀ x
    · subst hu
      refine (mul_le_mul (hp_le1 _) ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
        2 * Cg * κ * Real.exp (-c₁ * κ)) fun v _ ↦ ?_).trans_eq (by simp; ring)))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      by_cases hv : v = φ₀ x
      · subst hv; simp only [sub_self, smul_zero, norm_zero]; positivity
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tamedGibbsCore_pos ψ κ θ x v)]
        exact (mul_le_mul (tamedGibbsCore_le_exp_of_gap ψ hΔ hgap hκ hθ x hv)
          (hdiff_le v) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    · have hsum_le : ‖∑ v : A, tamedGibbsCore ψ κ θ x v • (Dg v - Dg u)‖ ≤
          2 * (Fintype.card A : ℝ) * Cg * κ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * Cg * κ) fun v _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tamedGibbsCore_pos ψ κ θ x v)]
          exact (mul_le_mul (hp_le1 v) (hdiff_le v) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)).trans_eq (by simp; ring))
      exact (mul_le_mul (tamedGibbsCore_le_exp_of_gap ψ hΔ hgap hκ hθ x hu) hsum_le
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  refine ⟨(1 - ε) • Lcore, (hcore_deriv.const_mul (1 - ε)).add_const (ε * ν u), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
    ((one_mul _).trans_le hLcore_norm)

section StationarySmoothness

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma norm_matrix_le_sum_abs [Fintype S] (M : Matrix S S ℝ) :
    ‖M‖ ≤ ∑ i : S, ∑ j : S, |M i j| := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : (Finset.univ.sup fun i : S ↦ ∑ j : S, ‖M i j‖₊ : ℝ≥0) ≤
      ∑ i' : S, ∑ j : S, ‖M i' j‖₊ :=
    Finset.sup_le fun i _ ↦
      Finset.single_le_sum (f := fun i' : S ↦ ∑ j : S, ‖M i' j‖₊)
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have h2 : ((Finset.univ.sup fun i : S ↦ ∑ j : S, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
      ((∑ i' : S, ∑ j : S, ‖M i' j‖₊ : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h1
  simpa [coe_nnNorm, Real.norm_eq_abs] using h2

private lemma abs_entry_le_norm_matrix [Fintype S] (M : Matrix S S ℝ) (i j : S) :
    |M i j| ≤ ‖M‖ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i j

private lemma matrix_inv_sub_inv [Fintype S] [DecidableEq S]
    {A B : Matrix S S ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ := by
  have hAd := A.isUnit_iff_isUnit_det.mp hA
  have hBd := B.isUnit_iff_isUnit_det.mp hB
  calc B⁻¹ - A⁻¹ = B⁻¹ * (A * A⁻¹) - (B⁻¹ * B) * A⁻¹ := by
        rw [Matrix.mul_nonsing_inv A hAd, Matrix.nonsing_inv_mul B hBd,
          Matrix.mul_one, Matrix.one_mul]
    _ = B⁻¹ * (A - B) * A⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_assoc]

private lemma hasFDerivAt_matrix_inv_entry [Fintype S] [DecidableEq S]
    {F : EuclideanSpace ℝ (Fin d) → Matrix S S ℝ}
    {DF : S → S → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hU : IsUnit (F θ)) (hF : ∀ i j : S, HasFDerivAt (fun θ' ↦ F θ' i j) (DF i j) θ) :
    ∀ p q : S, ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (fun θ' ↦ (F θ')⁻¹ p q) L θ ∧
      ‖L‖ ≤ ‖(F θ)⁻¹‖ ^ 2 * ∑ i : S, ∑ j : S, ‖DF i j‖ := by
  let DF_M : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix S S ℝ :=
    ∑ i : S, ∑ j : S, (DF i j).smulRight (Matrix.single i j (1 : ℝ))
  have hF_sum : F = ∑ i : S, ∑ j : S, fun θ' ↦ F θ' i j • Matrix.single i j (1 : ℝ) := by
    ext θ' r s
    simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single,
      Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h <;> [exact absurd h.1 hi; ring])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    rw [Finset.sum_eq_single s (fun j _ hj ↦ by
      split_ifs with h <;> [exact absurd h.2 hj; ring])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp
  have hF_deriv : HasFDerivAt F DF_M θ := by
    rw [hF_sum]
    exact HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦
      (hF i j).smul_const (Matrix.single i j (1 : ℝ))
  obtain ⟨u, hu⟩ := hU
  have hinv_deriv : HasFDerivAt (Inv.inv : Matrix S S ℝ → Matrix S S ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix S S ℝ) (F θ)⁻¹ (F θ)⁻¹) (F θ) := by
    have hinv_eq : (Inv.inv : Matrix S S ℝ → Matrix S S ℝ) = Ring.inverse :=
      funext Matrix.nonsing_inv_eq_ringInverse
    rw [hinv_eq, ← hu, Ring.inverse_unit]
    simpa [hu] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcomp := hinv_deriv.comp θ hF_deriv
  intro p q
  let evalLin : Matrix S S ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eval_pq : Matrix S S ℝ →L[ℝ] ℝ :=
    evalLin.mkContinuous 1 fun M ↦ by
      rw [Real.norm_eq_abs, one_mul]; exact abs_entry_le_norm_matrix M p q
  let L := eval_pq.comp
    ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix S S ℝ) (F θ)⁻¹ (F θ)⁻¹).comp DF_M)
  refine ⟨L, eval_pq.hasFDerivAt.comp θ hcomp, ?_⟩
  have hDF_norm : ‖DF_M‖ ≤ ∑ i : S, ∑ j : S, ‖DF i j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_))
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
    have hsing : ‖Matrix.single i j (1 : ℝ)‖ ≤ 1 := by
      refine (norm_matrix_le_sum_abs _).trans ?_
      rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by
        simp only [Matrix.single, Matrix.of_apply]
        split_ifs with h1 <;> [exact absurd h1.1.symm hr; simp])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single j (fun s _ hs ↦ by
        simp only [Matrix.single, Matrix.of_apply]
        split_ifs with h1 <;> [exact absurd h1.2.symm hs; simp])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [Matrix.single]
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ((DF i j).le_opNorm h) hsing (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  refine ContinuousLinearMap.opNorm_le_bound L
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun h ↦ ?_
  calc ‖L h‖ = |(-((F θ)⁻¹ * DF_M h * (F θ)⁻¹)) p q| := rfl
    _ ≤ ‖-((F θ)⁻¹ * DF_M h * (F θ)⁻¹)‖ := abs_entry_le_norm_matrix _ p q
    _ ≤ ‖(F θ)⁻¹‖ * ‖DF_M h‖ * ‖(F θ)⁻¹‖ := by
        rw [norm_neg]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖(F θ)⁻¹‖ * ((∑ i : S, ∑ j : S, ‖DF i j‖) * ‖h‖) * ‖(F θ)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((DF_M.le_opNorm h).trans (mul_le_mul_of_nonneg_right hDF_norm (norm_nonneg h)))
          (norm_nonneg _)) (norm_nonneg _)
    _ = ‖(F θ)⁻¹‖ ^ 2 * (∑ i : S, ∑ j : S, ‖DF i j‖) * ‖h‖ := by ring

private lemma abs_jointStationary_sub_det_le
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (φ₀ : S → A)
    (hU₀ : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ₀)).IsUnichain) :
    ∃ δ_max > (0 : ℝ), ∃ C_inv > (0 : ℝ), ∃ C_js > (0 : ℝ),
      ∀ {π : Matrix S A ℝ}, IsStochasticMatrix π →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ_max →
      (∀ x u, |π x u - deterministicPolicyMatrix φ₀ x u| ≤ δ) →
      let Mπ := 1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ)
      IsUnit Mπ ∧ ‖Mπ⁻¹‖ ≤ C_inv ∧
      ∀ z : S × A,
        |jointStationaryOfState (unichainStationaryVec (mdpPolicyTransitionMatrix P π)) π z -
            jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀) z| ≤
          C_js * δ := by
  let M₀ : Matrix S S ℝ := 1 - mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ₀) +
    Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hM₀_unit : IsUnit M₀ := hU₀.isUnit_one_sub_add_ones
  set C_mat : ℝ := (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) + 1
  have hC_mat_pos : 0 < C_mat := by positivity
  set δ_max : ℝ := 1 / (2 * (‖M₀⁻¹‖ + 1) * C_mat)
  set C_inv : ℝ := 2 * (‖M₀⁻¹‖ + 1)
  set C_st : ℝ := (Fintype.card S : ℝ) * C_inv * (‖M₀⁻¹‖ + 1) * C_mat
  refine ⟨δ_max, by positivity, C_inv, by positivity, C_st + 1, by positivity, ?_⟩
  intro π hπ δ hδ₀ hδ_le hπ_err Mπ
  have hP_le1 : ∀ i u j, P i u j ≤ 1 := fun i u j ↦ by
    rw [← hP.sum_eq_one i u]
    exact Finset.single_le_sum (fun k _ ↦ hP.nonneg i u k) (Finset.mem_univ j)
  have hM_diff_entry : ∀ i j : S, |Mπ i j - M₀ i j| ≤ (Fintype.card A : ℝ) * δ := fun i j ↦ by
    have hsub : Mπ i j - M₀ i j = -(∑ u : A, P i u j *
        (π i u - deterministicPolicyMatrix φ₀ i u)) := by
      change ((1 : Matrix S S ℝ) i j - (∑ u : A, P i u j * π i u) + 1) -
        ((1 : Matrix S S ℝ) i j - (∑ u : A, P i u j * deterministicPolicyMatrix φ₀ i u) + 1) = _
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsub, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ δ) fun u _ ↦
      ?_).trans_eq (by simp))
    rw [abs_mul, abs_of_nonneg (hP.nonneg i u j)]
    exact (mul_le_mul (hP_le1 i u j) (hπ_err i u) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hM_diff_norm : ‖Mπ - M₀‖ ≤ C_mat * δ := by
    refine (norm_matrix_le_sum_abs _).trans ((Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ hM_diff_entry i j).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [C_mat]
    nlinarith
  have hM₀_small : ‖M₀⁻¹‖ * ‖Mπ - M₀‖ ≤ 1 / 2 := by
    calc ‖M₀⁻¹‖ * ‖Mπ - M₀‖
        ≤ (‖M₀⁻¹‖ + 1) * (C_mat * δ_max) := mul_le_mul (by linarith)
          (hM_diff_norm.trans (mul_le_mul_of_nonneg_left hδ_le hC_mat_pos.le))
          (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by
          dsimp [δ_max]; have hne1 : ‖M₀⁻¹‖ + 1 ≠ 0 := by positivity
          field_simp [hne1, hC_mat_pos.ne']
  have hAdd : M₀ + (Mπ - M₀) = Mπ := add_sub_cancel _ _
  obtain ⟨hMπ_unit, hMπ_inv_le⟩ :=
    isUnit_add_and_linfty_opNorm_inv_le hM₀_unit (by linarith : ‖M₀⁻¹‖ * ‖Mπ - M₀‖ < 1)
  rw [hAdd] at hMπ_unit hMπ_inv_le
  have hMπ_inv_2 : ‖Mπ⁻¹‖ ≤ C_inv := by
    calc ‖Mπ⁻¹‖ ≤ ‖M₀⁻¹‖ / (1 - ‖M₀⁻¹‖ * ‖Mπ - M₀‖) := hMπ_inv_le
      _ ≤ (‖M₀⁻¹‖ + 1) / (1 / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
      _ = C_inv := by dsimp [C_inv]; ring
  have hinv_diff : ‖Mπ⁻¹ - M₀⁻¹‖ ≤ C_inv * (‖M₀⁻¹‖ + 1) * C_mat * δ := by
    rw [matrix_inv_sub_inv hM₀_unit hMπ_unit]
    calc ‖Mπ⁻¹ * (M₀ - Mπ) * M₀⁻¹‖
        ≤ ‖Mπ⁻¹‖ * ‖M₀ - Mπ‖ * ‖M₀⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ C_inv * (C_mat * δ) * (‖M₀⁻¹‖ + 1) := by
          rw [norm_sub_rev]
          exact mul_le_mul (mul_le_mul hMπ_inv_2 hM_diff_norm (norm_nonneg _) (by positivity))
            (by linarith) (norm_nonneg _) (by positivity)
      _ = C_inv * (‖M₀⁻¹‖ + 1) * C_mat * δ := by ring
  refine ⟨hMπ_unit, hMπ_inv_2, fun z ↦ ?_⟩
  have hstate_err : |unichainStationaryVec (mdpPolicyTransitionMatrix P π) z.1 -
      hU₀.stationary z.1| ≤ C_st * δ := by
    rw [← unichainStationaryVec_eq_stationary hU₀]
    change |∑ i : S, Mπ⁻¹ i z.1 - ∑ i : S, M₀⁻¹ i z.1| ≤ C_st * δ
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      abs_entry_le_norm_matrix (Mπ⁻¹ - M₀⁻¹) i z.1).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hinv_diff (Nat.cast_nonneg _)).trans_eq (by dsimp [C_st]; ring)
  have hpol_01 : 0 ≤ π z.1 z.2 ∧ π z.1 z.2 ≤ 1 := ⟨hπ.nonneg z.1 z.2, by
    rw [← hπ.row_sum z.1]; exact Finset.single_le_sum (fun u _ ↦ hπ.nonneg z.1 u) (mem_univ _)⟩
  have hπ0_le1 : hU₀.stationary z.1 ≤ 1 := by
    rw [← hU₀.isProbDist_stationary.sum_eq_one]
    exact Finset.single_le_sum (fun x _ ↦ hU₀.isProbDist_stationary.nonneg x) (Finset.mem_univ z.1)
  have hsplit : jointStationaryOfState (unichainStationaryVec (mdpPolicyTransitionMatrix P π)) π z -
        jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀) z =
      (unichainStationaryVec (mdpPolicyTransitionMatrix P π) z.1 - hU₀.stationary z.1) * π z.1 z.2 +
      hU₀.stationary z.1 * (π z.1 z.2 - deterministicPolicyMatrix φ₀ z.1 z.2) := by
    rw [show z = (z.1, z.2) from rfl, jointStationaryOfState_apply, jointStationaryOfState_apply]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hpol_01.1,
    abs_of_nonneg (hU₀.isProbDist_stationary.nonneg z.1)]
  refine (add_le_add (mul_le_mul hstate_err hpol_01.2 hpol_01.1 (by positivity))
    (mul_le_mul hπ0_le1 (hπ_err z.1 z.2) (abs_nonneg _) zero_le_one)).trans
    (by nlinarith)

/-- Stationary joint distribution perturbation bound near a unichain deterministic policy. -/
lemma exists_jointStationary_perturbation_bound
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (φ₀ : S → A)
    (hU₀ : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ₀)).IsUnichain) :
    ∃ δ_max > (0 : ℝ), ∃ C_js > (0 : ℝ),
      ∀ {π : Matrix S A ℝ}, IsStochasticMatrix π →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ_max →
      (∀ x u, |π x u - deterministicPolicyMatrix φ₀ x u| ≤ δ) →
      ∀ z : S × A,
        |jointStationaryOfState (unichainStationaryVec (mdpPolicyTransitionMatrix P π)) π z -
            jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀) z| ≤
          C_js * δ := by
  obtain ⟨δ_max, hδ, _, _, C_js, hC, h⟩ := abs_jointStationary_sub_det_le hP φ₀ hU₀
  exact ⟨δ_max, hδ, C_js, hC, fun {π} hπ {δ} hδ₀ hδ_le hπ_err z ↦ (h hπ hδ₀ hδ_le hπ_err).2.2 z⟩

/-- Perturbation and Fréchet derivative bounds for `tamedJointStationary` on a strict-gap closed
ball when the greedy policy induces a unichain Markov chain. -/
theorem exists_hasFDerivAt_tamedJointStationary_on_closedBall
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {r₀ Δ : ℝ} (hr₀ : 0 < r₀) (hΔ : 0 < Δ) {φ₀ : S → A}
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    (hU₀ : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ₀)).IsUnichain) :
    ∃ ε₁ > (0 : ℝ), ε₁ ≤ 1 ∧ ∃ κ₁ > (0 : ℝ), ∃ C₃ > (0 : ℝ), ∃ C₄ > (0 : ℝ),
      ∀ {ε κ : ℝ}, 0 ≤ ε → ε ≤ ε₁ → κ₁ ≤ κ →
      ∀ {θ : EuclideanSpace ℝ (Fin d)}, θ ∈ Metric.closedBall θ₀ r₀ →
      ∀ z : S × A,
        |tamedJointStationary P ψ ν ε κ θ z -
            jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀) z| ≤
          C₃ * (ε + Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) ∧
        ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
          HasFDerivAt (fun θ' ↦ tamedJointStationary P ψ ν ε κ θ' z) L θ ∧
          ‖L‖ ≤ C₄ * κ * Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ) := by
  classical
  set c₁ := Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)
  have hc₁ : 0 < c₁ := div_pos hΔ (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨C_pol, hC_pol, hpol_deriv⟩ :=
    exists_hasFDerivAt_tamedGibbsPolicy_on_closedBall ψ ν hr₀ hΔ hgap
  obtain ⟨δ_max, hδ_max, C_inv, hC_inv, C_js, hC_js, hpert⟩ :=
    abs_jointStationary_sub_det_le hP φ₀ hU₀
  set cardA : ℝ := (Fintype.card A : ℝ)
  have hcardA_pos : 0 < cardA := Nat.cast_pos.mpr (Fintype.card_pos (α := A))
  set δ_thresh : ℝ := δ_max / (2 * cardA)
  have hδ_pos : 0 < δ_thresh := by positivity
  set C₃ : ℝ := C_js * cardA
  set C₄ : ℝ := ((Fintype.card S : ℝ) ^ 3 * cardA * C_inv ^ 2 +
    (Fintype.card S : ℝ) * C_inv + 1) * C_pol
  refine ⟨min 1 δ_thresh, lt_min one_pos hδ_pos, min_le_left _ _, max 1 (1 / (c₁ * δ_thresh)),
    lt_of_lt_of_le one_pos (le_max_left _ _), C₃, by positivity, C₄, by positivity, ?_⟩
  intro ε κ hε₀ hε_le hκ_ge θ hθ z
  have hε_le1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hκ_ge
  have hexp_le_δ : Real.exp (-c₁ * κ) ≤ δ_thresh := by
    have hk : 1 / (c₁ * δ_thresh) ≤ κ := (le_max_right _ _).trans hκ_ge
    have h1 : 1 / δ_thresh ≤ c₁ * κ := by
      have heq : c₁ * (1 / (c₁ * δ_thresh)) = 1 / δ_thresh := by field_simp [hc₁.ne']
      linarith [mul_le_mul_of_nonneg_left hk hc₁.le]
    have h2 := h1.trans ((by linarith : c₁ * κ ≤ c₁ * κ + 1).trans (Real.add_one_le_exp (c₁ * κ)))
    rw [show -c₁ * κ = -(c₁ * κ) by ring, Real.exp_neg]
    simpa using inv_anti₀ (by positivity) h2
  have hδ_bound : cardA * (ε + Real.exp (-c₁ * κ)) ≤ δ_max := by
    calc cardA * (ε + Real.exp (-c₁ * κ))
        ≤ cardA * (δ_thresh + δ_thresh) :=
          mul_le_mul_of_nonneg_left (add_le_add (hε_le.trans (min_le_right _ _)) hexp_le_δ)
            hcardA_pos.le
      _ = δ_max := by dsimp [δ_thresh]; field_simp [hcardA_pos.ne']; ring
  have hst := isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε_le1 κ θ
  obtain ⟨hMθ_unit, hMθ_inv_2, hjoint_err⟩ := hpert hst (by positivity) hδ_bound
    (abs_tamedGibbsPolicy_sub_deterministic_le ψ hν hΔ hgap hε₀ hε_le1 hκ_pos hθ)
  let Mθ : EuclideanSpace ℝ (Fin d) → Matrix S S ℝ := fun θ' ↦
    1 - tamedStateMatrix P ψ ν ε κ θ' + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hP_le1 : ∀ i u j, P i u j ≤ 1 := fun i u j ↦ by
    rw [← hP.sum_eq_one i u]
    exact Finset.single_le_sum (fun k _ ↦ hP.nonneg i u k) (Finset.mem_univ j)
  have hpol_01 : 0 ≤ tamedGibbsPolicy ψ ν ε κ θ z.1 z.2 ∧
      tamedGibbsPolicy ψ ν ε κ θ z.1 z.2 ≤ 1 := ⟨hst.nonneg z.1 z.2, by
    rw [← hst.row_sum z.1]; exact Finset.single_le_sum (fun u _ ↦ hst.nonneg z.1 u) (mem_univ _)⟩
  refine ⟨(hjoint_err z).trans_eq (by dsimp [C₃]; ring), ?_⟩
  choose Lpol hLpol_deriv hLpol_norm using
    fun (x : S) (u : A) ↦ hpol_deriv hε₀ hε_le1 hκ_pos hθ x u
  let DM_entry : S → S → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i j ↦
    -∑ u : A, P i u j • Lpol i u
  have hDM_entry : ∀ i j : S, HasFDerivAt (fun θ' ↦ Mθ θ' i j) (DM_entry i j) θ := fun i j ↦ by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun u _ ↦
      (hLpol_deriv i u).const_mul (P i u j)
    have hfun : (∑ u : A, fun θ' ↦ P i u j * tamedGibbsPolicy ψ ν ε κ θ' i u) =
        fun θ' ↦ tamedStateMatrix P ψ ν ε κ θ' i j := by
      ext θ'
      change (∑ u : A, fun θ'' ↦ P i u j * tamedGibbsPolicy ψ ν ε κ θ'' i u) θ' =
        mdpPolicyTransitionMatrix P (tamedGibbsPolicy ψ ν ε κ θ') i j
      rw [Finset.sum_apply, mdpPolicyTransitionMatrix_apply]
    rw [hfun] at hs
    exact (hs.const_sub ((1 : Matrix S S ℝ) i j)).add_const (1 : ℝ)
  have hDM_entry_norm : ∀ i j : S,
      ‖DM_entry i j‖ ≤ cardA * C_pol * κ * Real.exp (-c₁ * κ) := fun i j ↦ by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
      C_pol * κ * Real.exp (-c₁ * κ)) fun u _ ↦ ?_).trans_eq (by simp [cardA]; ring))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.nonneg i u j)]
    exact (mul_le_mul (hP_le1 i u j) (hLpol_norm i u) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  choose LinvE hLinvE_deriv hLinvE_norm using hasFDerivAt_matrix_inv_entry hMθ_unit hDM_entry
  let Lstate : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ i : S, LinvE i z.1
  have hstate_deriv : HasFDerivAt (fun θ' ↦ tamedStateStationary P ψ ν ε κ θ' z.1)
      Lstate θ := by
    have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hLinvE_deriv i z.1
    have hfun : (∑ i : S, fun θ' ↦ (Mθ θ')⁻¹ i z.1) =
        fun θ' ↦ tamedStateStationary P ψ ν ε κ θ' z.1 := by
      ext θ'
      simp only [Finset.sum_apply]
      rfl
    rwa [hfun] at hs
  have hLstate_norm : ‖Lstate‖ ≤
      (Fintype.card S : ℝ) ^ 3 * cardA * C_inv ^ 2 * C_pol * κ * Real.exp (-c₁ * κ) := by
    have hsum_DM : ∑ i : S, ∑ j : S, ‖DM_entry i j‖ ≤
        (Fintype.card S : ℝ) ^ 2 * cardA * C_pol * κ * Real.exp (-c₁ * κ) :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hDM_entry_norm i j).trans_eq
        (by simp; ring)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
      (Fintype.card S : ℝ) ^ 2 * cardA * C_inv ^ 2 * C_pol * κ * Real.exp (-c₁ * κ)) fun i _ ↦
      (hLinvE_norm i z.1).trans ?_).trans_eq (by simp; ring))
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hMθ_inv_2 2) hsum_DM
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hstate_abs : |tamedStateStationary P ψ ν ε κ θ z.1| ≤ (Fintype.card S : ℝ) * C_inv := by
    change |∑ i : S, (Mθ θ)⁻¹ i z.1| ≤ (Fintype.card S : ℝ) * C_inv
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      abs_entry_le_norm_matrix _ i z.1).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hMθ_inv_2 (Nat.cast_nonneg _)
  refine ⟨tamedStateStationary P ψ ν ε κ θ z.1 • Lpol z.1 z.2 +
      tamedGibbsPolicy ψ ν ε κ θ z.1 z.2 • Lstate,
    hstate_deriv.fun_mul (hLpol_deriv z.1 z.2), ?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpol_01.1]
  refine (add_le_add
    (mul_le_mul hstate_abs (hLpol_norm z.1 z.2) (norm_nonneg _) (by positivity))
    (mul_le_mul hpol_01.2 hLstate_norm (norm_nonneg _) zero_le_one)).trans ?_
  change ((Fintype.card S : ℝ) * C_inv) * (C_pol * κ * Real.exp (-c₁ * κ)) +
    1 * ((Fintype.card S : ℝ) ^ 3 * cardA * C_inv ^ 2 * C_pol * κ * Real.exp (-c₁ * κ)) ≤
    C₄ * κ * Real.exp (-c₁ * κ)
  dsimp only [C₄]; have : 0 < C_pol * κ * Real.exp (-c₁ * κ) := by positivity
  nlinarith

end StationarySmoothness

private lemma exists_hasFDerivAt_tamedWeightedMeanFlow_on_ball
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν) {θ₀ : EuclideanSpace ℝ (Fin d)}
    {r₀ Δ : ℝ} (hr₀ : 0 < r₀) (hΔ : 0 < Δ) {φ₀ : S → A}
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    (hU₀ : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ₀)).IsUnichain)
    (elig : S × A → EuclideanSpace ℝ (Fin d)) :
    ∃ ε₁ > (0 : ℝ), ε₁ ≤ 1 ∧ ∃ κ₁ > (0 : ℝ), ∃ C₅ > (0 : ℝ), ∃ C₆ > (0 : ℝ),
      ∀ {ε κ : ℝ}, 0 ≤ ε → ε ≤ ε₁ → κ₁ ≤ κ →
      ∀ {θ : EuclideanSpace ℝ (Fin d)}, θ ∈ Metric.ball θ₀ r₀ →
        ‖∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ z *
              bellmanResidual P c γ ψ θ z.1 z.2) • elig z -
            ∑ z : S × A, (jointStationaryOfState hU₀.stationary
              (deterministicPolicyMatrix φ₀) z *
              bellmanResidual P c γ ψ θ z.1 z.2) • elig z‖ ≤
          C₅ * (ε + Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) ∧
        ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
          HasFDerivAt (fun θ' ↦ ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ' z *
              bellmanResidual P c γ ψ θ' z.1 z.2) • elig z) L θ ∧
          ‖L - toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j : Fin d ↦
            -∑ z : S × A, jointStationaryOfState hU₀.stationary
              (deterministicPolicyMatrix φ₀) z * elig z i *
              (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ₀ x') j))‖ ≤
            C₆ * (ε + (1 + κ) * Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) := by
  classical
  set c₁ := Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)
  set ϖ₀ := jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀)
  obtain ⟨ε₁, hε₁0, hε₁1, κ₁, hκ₁0, C₃, hC₃, C₄, hC₄, hjs⟩ :=
    exists_hasFDerivAt_tamedJointStationary_on_closedBall hP ψ hν hr₀ hΔ hgap hU₀
  set Mψ : ℝ := ∑ z : S × A, ‖ψ z‖ + 1
  set Me : ℝ := ∑ z : S × A, ‖elig z‖ + 1
  set Mc : ℝ := ∑ z : S × A, |c z.1 z.2| + 1
  set B_res : ℝ := (1 + γ) * (‖θ₀‖ + r₀) * Mψ + Mc
  set M_dres : ℝ := (1 + γ) * Mψ
  set cardSA : ℝ := (Fintype.card (S × A) : ℝ)
  set C₅ : ℝ := cardSA * C₃ * B_res * Me + 1
  set C₆ : ℝ := cardSA * Me * (C₃ * M_dres + C₄ * B_res) + 1
  refine ⟨ε₁, hε₁0, hε₁1, κ₁, hκ₁0, C₅, by dsimp [C₅, cardSA]; positivity,
    C₆, by dsimp [C₆, cardSA]; positivity, ?_⟩
  intro ε κ hε₀ hε_le hκ_ge θ hθ_ball
  have hθ : θ ∈ Metric.closedBall θ₀ r₀ := Metric.ball_subset_closedBall hθ_ball
  have hθ_norm : ‖θ‖ ≤ ‖θ₀‖ + r₀ := by
    have hd : ‖θ - θ₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
    linarith [norm_sub_norm_le θ θ₀]
  have hψ_le : ∀ z : S × A, ‖ψ z‖ ≤ Mψ := fun z ↦ by
    linarith [Finset.single_le_sum (fun w _ ↦ norm_nonneg (ψ w)) (Finset.mem_univ z)]
  have he_le : ∀ z : S × A, ‖elig z‖ ≤ Me := fun z ↦ by
    linarith [Finset.single_le_sum (fun w _ ↦ norm_nonneg (elig w)) (Finset.mem_univ z)]
  have hc_le : ∀ z : S × A, |c z.1 z.2| ≤ Mc := fun z ↦ by
    linarith [Finset.single_le_sum (fun w _ ↦ abs_nonneg (c w.1 w.2)) (Finset.mem_univ z)]
  have hmin_eq : ∀ θ' ∈ Metric.closedBall θ₀ r₀, ∀ x' : S,
      minQ ψ θ' x' = linearQ ψ θ' x' (φ₀ x') := fun θ' hθ' x' ↦ by
    refine le_antisymm (minQ_le ψ θ' x' (φ₀ x')) ((le_minQ_iff ψ θ' x' _).mpr fun u ↦ ?_)
    by_cases hu : u = φ₀ x'
    · subst hu; exact le_rfl
    · linarith [hgap θ' hθ' x' u hu]
  have hres_le : ∀ z : S × A, |bellmanResidual P c γ ψ θ z.1 z.2| ≤ B_res := fun z ↦ by
    rw [bellmanResidual_def]
    simp_rw [hmin_eq θ hθ]
    have hq : ∀ x u, |linearQ ψ θ x u| ≤ (‖θ₀‖ + r₀) * Mψ := fun x u ↦ by
      rw [linearQ_def]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hθ_norm (hψ_le (x, u)) (norm_nonneg _) (by positivity))
    have hP_sum : |∑ x' : S, P z.1 z.2 x' * linearQ ψ θ x' (φ₀ x')| ≤ (‖θ₀‖ + r₀) * Mψ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x' _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hP.sum_eq_one z.1 z.2, one_mul]))
      rw [abs_mul, abs_of_nonneg (hP.nonneg z.1 z.2 x')]
      exact mul_le_mul_of_nonneg_left (hq x' (φ₀ x')) (hP.nonneg z.1 z.2 x')
    have h1 : |-linearQ ψ θ z.1 z.2 + c z.1 z.2 +
          γ * ∑ x' : S, P z.1 z.2 x' * linearQ ψ θ x' (φ₀ x')| ≤
        (‖θ₀‖ + r₀) * Mψ + Mc + γ * ((‖θ₀‖ + r₀) * Mψ) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ?_ (hc_le z))) ?_)
      · rw [abs_neg]; exact hq z.1 z.2
      · rw [abs_mul, abs_of_nonneg hγ₀]; exact mul_le_mul_of_nonneg_left hP_sum hγ₀
    have h2 : (‖θ₀‖ + r₀) * Mψ + Mc + γ * ((‖θ₀‖ + r₀) * Mψ) = B_res := by
      dsimp [B_res]; ring
    exact h1.trans_eq h2
  have hflow_err : ‖∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ z *
        bellmanResidual P c γ ψ θ z.1 z.2) • elig z -
      ∑ z : S × A, (ϖ₀ z * bellmanResidual P c γ ψ θ z.1 z.2) • elig z‖ ≤
      C₅ * (ε + Real.exp (-c₁ * κ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
      C₃ * (ε + Real.exp (-c₁ * κ)) * B_res * Me) fun z _ ↦ ?_).trans ?_)
    · rw [← sub_smul, ← sub_mul, norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul (hjs hε₀ hε_le hκ_ge hθ z).1 (hres_le z) (abs_nonneg _)
        (by positivity)) (he_le z) (norm_nonneg _) (by positivity)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnn : 0 ≤ ε + Real.exp (-c₁ * κ) := add_nonneg hε₀ (Real.exp_pos _).le
      calc (Fintype.card (S × A) : ℝ) * (C₃ * (ε + Real.exp (-c₁ * κ)) * B_res * Me)
          = (cardSA * C₃ * B_res * Me) * (ε + Real.exp (-c₁ * κ)) := by dsimp [cardSA]; ring
        _ ≤ C₅ * (ε + Real.exp (-c₁ * κ)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C₅]; linarith) hnn
  refine ⟨hflow_err, ?_⟩
  let Dres : S × A → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun z ↦
    -innerSL ℝ (ψ z) + γ • ∑ x' : S, P z.1 z.2 x' • innerSL ℝ (ψ (x', φ₀ x'))
  have hDres_apply : ∀ z h, Dres z h = -(∑ j : Fin d, (ψ z j -
      γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ₀ x') j) * h.ofLp j) := fun z h ↦ by
    simp only [Dres, add_apply, neg_apply, smul_apply, sum_apply, smul_eq_mul,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hswap : ∑ x' : S, P z.1 z.2 x' * ∑ j : Fin d, h.ofLp j * (ψ (x', φ₀ x')).ofLp j =
        ∑ j : Fin d, (∑ x' : S, P z.1 z.2 x' * (ψ (x', φ₀ x')).ofLp j) * h.ofLp j := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring
  have hDres_norm : ∀ z : S × A, ‖Dres z‖ ≤ M_dres := fun z ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ₀]
    have hsum : ‖∑ x' : S, P z.1 z.2 x' • innerSL ℝ (ψ (x', φ₀ x'))‖ ≤ Mψ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x' _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hP.sum_eq_one z.1 z.2, one_mul]))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.nonneg z.1 z.2 x'), innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (hψ_le (x', φ₀ x')) (hP.nonneg z.1 z.2 x')
    have h1 := add_le_add (hψ_le z) (mul_le_mul_of_nonneg_left hsum hγ₀)
    exact h1.trans_eq (by dsimp [M_dres]; ring)
  have hres_deriv : ∀ z : S × A,
      HasFDerivAt (fun θ' ↦ bellmanResidual P c γ ψ θ' z.1 z.2) (Dres z) θ := fun z ↦ by
    let resAff : EuclideanSpace ℝ (Fin d) → ℝ := fun θ' ↦
      -(innerSL ℝ (ψ z) θ') + c z.1 z.2 + γ * ∑ x' : S, P z.1 z.2 x' * innerSL ℝ (ψ (x', φ₀ x')) θ'
    have hresAff : HasFDerivAt resAff (Dres z) θ := by
      have hlin1 : HasFDerivAt (fun θ' ↦ -(innerSL ℝ (ψ z) θ') + c z.1 z.2)
          (-(innerSL ℝ (ψ z))) θ :=
        ((innerSL ℝ (ψ z)).hasFDerivAt (x := θ)).neg.add_const (c z.1 z.2)
      have hlin2 : HasFDerivAt
          (fun θ' ↦ ∑ x' : S, P z.1 z.2 x' * innerSL ℝ (ψ (x', φ₀ x')) θ')
          (∑ x' : S, P z.1 z.2 x' • innerSL ℝ (ψ (x', φ₀ x'))) θ :=
        HasFDerivAt.fun_sum fun x' _ ↦
          ((innerSL ℝ (ψ (x', φ₀ x'))).hasFDerivAt (x := θ)).const_mul (P z.1 z.2 x')
      exact hlin1.fun_add (hlin2.const_mul γ)
    refine hresAff.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hθ_ball] with θ' hθ'
    simp [resAff, bellmanResidual_def, hmin_eq θ' (Metric.ball_subset_closedBall hθ'),
      linearQ_def, real_inner_comm]
  choose Ljs hLjs_deriv hLjs_norm using fun z ↦ (hjs hε₀ hε_le hκ_ge hθ z).2
  let Lw : S × A → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun z ↦
    tamedJointStationary P ψ ν ε κ θ z • Dres z +
      bellmanResidual P c γ ψ θ z.1 z.2 • Ljs z
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ z : S × A, (Lw z).smulRight (elig z)
  have hL_deriv : HasFDerivAt (fun θ' ↦ ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ' z *
      bellmanResidual P c γ ψ θ' z.1 z.2) • elig z) L θ := by
    have hfun : (fun θ' ↦ ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ' z *
          bellmanResidual P c γ ψ θ' z.1 z.2) • elig z) =
        ∑ z : S × A, fun θ' ↦ (tamedJointStationary P ψ ν ε κ θ' z *
          bellmanResidual P c γ ψ θ' z.1 z.2) • elig z := by
      ext θ' i; simp [Finset.sum_apply, WithLp.ofLp_sum]
    rw [hfun]
    exact HasFDerivAt.sum fun z _ ↦
      (((hLjs_deriv z).fun_mul (hres_deriv z)).smul_const (elig z))
  let J₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d ↦
    -∑ z : S × A, ϖ₀ z * elig z i * (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ₀ x') j)
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ z : S × A, (ϖ₀ z • Dres z).smulRight (elig z)
  have hL₀_eq : L₀ = toEuclideanCLM (𝕜 := ℝ) J₀ := by
    ext h i
    simp only [L₀, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      hDres_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, J₀]
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply]
    simp_rw [PiLp.smul_apply, smul_eq_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  refine ⟨L, hL_deriv, ?_⟩
  rw [← hL₀_eq]
  have hsub : L - L₀ = ∑ z : S × A, ((tamedJointStationary P ψ ν ε κ θ z - ϖ₀ z) • Dres z +
      bellmanResidual P c γ ψ θ z.1 z.2 • Ljs z).smulRight (elig z) := by
    ext h i
    simp only [L, L₀, Lw, sub_apply, sum_apply, ContinuousLinearMap.smulRight_apply, add_apply,
      smul_apply, smul_eq_mul, PiLp.sub_apply]
    rw [WithLp.ofLp_sum, WithLp.ofLp_sum, WithLp.ofLp_sum]
    simp only [Finset.sum_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
    Me * (C₃ * (ε + Real.exp (-c₁ * κ)) * M_dres + C₄ * κ * Real.exp (-c₁ * κ) * B_res))
    fun z _ ↦ ?_).trans ?_)
  · rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm _ ‖elig z‖]
    refine mul_le_mul (he_le z) ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hjs hε₀ hε_le hκ_ge hθ z).1 (hDres_norm z) (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hres_le z) (hLjs_norm z) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₁0 hκ_ge
    have hexp_pos : 0 < Real.exp (-c₁ * κ) := Real.exp_pos _
    have hexp_le : Real.exp (-c₁ * κ) ≤ (1 + κ) * Real.exp (-c₁ * κ) :=
      le_mul_of_one_le_left hexp_pos.le (by linarith)
    have hκexp_le : κ * Real.exp (-c₁ * κ) ≤ ε + (1 + κ) * Real.exp (-c₁ * κ) :=
      le_add_of_nonneg_of_le hε₀ (mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le)
    have h1 : C₃ * (ε + Real.exp (-c₁ * κ)) * M_dres ≤
        C₃ * M_dres * (ε + (1 + κ) * Real.exp (-c₁ * κ)) := by
      have h0 : 0 ≤ C₃ * M_dres := by positivity
      calc C₃ * (ε + Real.exp (-c₁ * κ)) * M_dres
          = C₃ * M_dres * (ε + Real.exp (-c₁ * κ)) := by ring
        _ ≤ C₃ * M_dres * (ε + (1 + κ) * Real.exp (-c₁ * κ)) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hexp_le ε) h0
    have h2 : C₄ * κ * Real.exp (-c₁ * κ) * B_res ≤
        C₄ * B_res * (ε + (1 + κ) * Real.exp (-c₁ * κ)) := by
      have h0 : 0 ≤ C₄ * B_res := by positivity
      calc C₄ * κ * Real.exp (-c₁ * κ) * B_res
          = C₄ * B_res * (κ * Real.exp (-c₁ * κ)) := by ring
        _ ≤ C₄ * B_res * (ε + (1 + κ) * Real.exp (-c₁ * κ)) :=
            mul_le_mul_of_nonneg_left hκexp_le h0
    have hcm : 0 ≤ cardSA * Me := by positivity
    have hsum_nn : 0 ≤ ε + (1 + κ) * Real.exp (-c₁ * κ) := by positivity
    calc cardSA * (Me * (C₃ * (ε + Real.exp (-c₁ * κ)) * M_dres +
            C₄ * κ * Real.exp (-c₁ * κ) * B_res))
        = (cardSA * Me) * (C₃ * (ε + Real.exp (-c₁ * κ)) * M_dres +
            C₄ * κ * Real.exp (-c₁ * κ) * B_res) := by ring
      _ ≤ (cardSA * Me) * (C₃ * M_dres * (ε + (1 + κ) * Real.exp (-c₁ * κ)) +
            C₄ * B_res * (ε + (1 + κ) * Real.exp (-c₁ * κ))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcm
      _ = (cardSA * Me * (C₃ * M_dres + C₄ * B_res)) * (ε + (1 + κ) * Real.exp (-c₁ * κ)) := by
          ring
      _ ≤ C₆ * (ε + (1 + κ) * Real.exp (-c₁ * κ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C₆]; linarith) hsum_nn

/-- Perturbation and Fréchet derivative bounds for `tamedPbeMeanFlow` on a strict-gap open ball
when the greedy policy induces a unichain Markov chain. -/
theorem exists_hasFDerivAt_tamedPbeMeanFlow_on_ball
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν) {θ₀ : EuclideanSpace ℝ (Fin d)}
    {r₀ Δ : ℝ} (hr₀ : 0 < r₀) (hΔ : 0 < Δ) {φ₀ : S → A}
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    (hU₀ : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ₀)).IsUnichain) :
    ∃ ε₁ > (0 : ℝ), ε₁ ≤ 1 ∧ ∃ κ₁ > (0 : ℝ), ∃ C₅ > (0 : ℝ), ∃ C₆ > (0 : ℝ),
      ∀ {ε κ : ℝ}, 0 ≤ ε → ε ≤ ε₁ → κ₁ ≤ κ →
      ∀ {θ : EuclideanSpace ℝ (Fin d)}, θ ∈ Metric.ball θ₀ r₀ →
        ‖tamedPbeMeanFlow P c γ ψ ν ε κ θ -
            pbeMeanFlow P c γ ψ
              (jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀)) θ‖ ≤
          C₅ * (ε + Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) ∧
        ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
          HasFDerivAt (tamedPbeMeanFlow P c γ ψ ν ε κ) L θ ∧
          ‖L - toEuclideanCLM (𝕜 := ℝ) (pbePolicyJacobian P γ ψ
            (jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀)) φ₀)‖ ≤
            C₆ * (ε + (1 + κ) * Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) :=
  exists_hasFDerivAt_tamedWeightedMeanFlow_on_ball hP c hγ₀ ψ hν hr₀ hΔ hgap hU₀ ψ

/-- Perturbation and Fréchet derivative bounds for `tamedMsbeMeanFlow` on a strict-gap open ball
when the greedy policy induces a unichain Markov chain. -/
theorem exists_hasFDerivAt_tamedMsbeMeanFlow_on_ball
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    {ν : A → ℝ} (hν : IsProbDist ν) {θ₀ : EuclideanSpace ℝ (Fin d)}
    {r₀ Δ : ℝ} (hr₀ : 0 < r₀) (hΔ : 0 < Δ) {φ₀ : S → A}
    (hgap : ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ x : S, ∀ u : A,
      u ≠ φ₀ x → Δ ≤ linearQ ψ θ x u - linearQ ψ θ x (φ₀ x))
    (hU₀ : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix φ₀)).IsUnichain)
    (φRule : EuclideanSpace ℝ (Fin d) → S → A)
    (hφRule : ∀ θ, IsGreedyPolicy ψ θ (φRule θ)) :
    ∃ ε₁ > (0 : ℝ), ε₁ ≤ 1 ∧ ∃ κ₁ > (0 : ℝ), ∃ C₅ > (0 : ℝ), ∃ C₆ > (0 : ℝ),
      ∀ {ε κ : ℝ}, 0 ≤ ε → ε ≤ ε₁ → κ₁ ≤ κ →
      ∀ {θ : EuclideanSpace ℝ (Fin d)}, θ ∈ Metric.ball θ₀ r₀ →
        ‖tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ -
            msbeMeanFlow P c γ ψ
              (jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀)) φ₀ θ‖ ≤
          C₅ * (ε + Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) ∧
        ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
          HasFDerivAt (tamedMsbeMeanFlow P c γ ψ ν ε κ φRule) L θ ∧
          ‖L - toEuclideanCLM (𝕜 := ℝ) (msbePolicyJacobian P γ ψ
            (jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀)) φ₀)‖ ≤
            C₆ * (ε + (1 + κ) * Real.exp (-(Δ / Real.sqrt (1 + (‖θ₀‖ + r₀) ^ 2)) * κ)) := by
  classical
  have hrule_eq : ∀ θ' ∈ Metric.closedBall θ₀ r₀, φRule θ' = φ₀ := fun θ' hθ' ↦ by
    have hcont : θ' ∈ policyContinuityRegion ψ := fun x ↦ ⟨φ₀ x, fun u hu ↦ by
      linarith [hgap θ' hθ' x u hu]⟩
    refine eq_of_isGreedyPolicy_of_mem_policyContinuityRegion hcont (hφRule θ')
      ((isGreedyPolicy_iff_le ..).mpr fun x u ↦ ?_)
    by_cases hu : u = φ₀ x
    · subst hu; exact le_rfl
    · linarith [hgap θ' hθ' x u hu]
  obtain ⟨ε₁, hε₁0, hε₁1, κ₁, hκ₁0, C₅, hC₅, C₆, hC₆, hw⟩ :=
    exists_hasFDerivAt_tamedWeightedMeanFlow_on_ball hP c hγ₀ ψ hν hr₀ hΔ hgap hU₀
      (fun z ↦ msbeElig P γ ψ φ₀ z.1 z.2)
  refine ⟨ε₁, hε₁0, hε₁1, κ₁, hκ₁0, C₅, hC₅, C₆, hC₆, ?_⟩
  intro ε κ hε₀ hε_le hκ_ge θ hθ
  obtain ⟨hflow, L, hL_deriv, hL_err⟩ := hw hε₀ hε_le hκ_ge hθ
  have htamed_eq : ∀ θ' ∈ Metric.ball θ₀ r₀, tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ' =
      ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ' z *
        bellmanResidual P c γ ψ θ' z.1 z.2) • msbeElig P γ ψ φ₀ z.1 z.2 := fun θ' hθ' ↦ by
    change msbeMeanFlow P c γ ψ (tamedJointStationary P ψ ν ε κ θ') (φRule θ') θ' = _
    rw [hrule_eq θ' (Metric.ball_subset_closedBall hθ')]
    rfl
  have hJac_eq : toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j : Fin d ↦
      -∑ z : S × A, jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀) z *
        msbeElig P γ ψ φ₀ z.1 z.2 i *
        (ψ z j - γ * ∑ x' : S, P z.1 z.2 x' * ψ (x', φ₀ x') j)) =
      toEuclideanCLM (𝕜 := ℝ) (msbePolicyJacobian P γ ψ
        (jointStationaryOfState hU₀.stationary (deterministicPolicyMatrix φ₀)) φ₀) := by
    congr 1; ext i j
    simp only [Matrix.of_apply, msbePolicyJacobian_apply, msbeElig_def, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hsum_eval : ∀ (f : S → EuclideanSpace ℝ (Fin d)) (k : Fin d),
        (∑ x' : S, f x') k = ∑ x' : S, f x' k := fun f k ↦ by
      rw [WithLp.ofLp_sum]; simp [Finset.sum_apply]
    simp_rw [hsum_eval, PiLp.smul_apply, smul_eq_mul]
  rw [htamed_eq θ hθ]
  refine ⟨hflow, L, hL_deriv.congr_of_eventuallyEq ?_, hJac_eq ▸ hL_err⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hθ] with θ' hθ'
  exact htamed_eq θ' hθ'

end PolicyContinuitySmoothness

end Papers.arxiv_2602_06146
