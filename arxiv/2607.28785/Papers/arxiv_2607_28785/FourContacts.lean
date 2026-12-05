module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28785.CurveMultiplicity
public import Papers.arxiv_2607_28785.Defs
public import Papers.arxiv_2607_28785.GenericityProofs
public import Papers.arxiv_2607_28785.OvalFourContacts
public import Papers.arxiv_2607_28785.SaddleSeparation

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Analytic.Sign

/-!
# Periodic Oval Parametrization and the Four-Contact Proposition

This module completes the formalization of Section 4 and Proposition 2.1 of
Gabrielov--Novikov--Novikov--Shapiro (`arXiv:2607.28785`) under
standard Lean axioms:

1. Real-analyticity of `hamVecField` (`analyticOnNhd_hamVecField`) and of every nonsingular
   Hamiltonian trajectory on `{QEval θ = 0}` (`analyticOnNhd_ham_flow`).
2. Minimal-period periodic real-analytic parametrization of the saddle oval
   `O = saddleOval θ s₁ s₂` whenever `QGrad θ` is nowhere zero on `O`
   (`exists_periodic_oval_param`).
3. The derivative identity `\eqref{eq:R-on-oval}` (`R_on_ham_flow`) and equality of vanishing
   orders of `REval θ ∘ γ` and `(PhiForm θ ∘ γ)'` (`analyticOrderNatAt_REval_eq_deriv_PhiForm`).
4. The four-contact lemma (`four_contacts_on_saddle_oval`) proving that under the exact
   assumptions of Proposition 2.1, the total vanishing order of `REval θ ∘ γ` over `[0, T)` on
   `O` is at least `4`.
5. The four-solution proposition (`four_solutions_in_quadrant` and generic specialization
   `four_solutions_in_quadrant_of_genericParams`) proving that `QPoly = RPoly = 0` has total local
   intersection multiplicity at least `4` in every open quadrant.

## Main declarations

* `analyticOnNhd_hamVecField`, `analyticOnNhd_ham_flow`: real-analyticity of the Hamiltonian vector
  field and its nonsingular integral curves on `{Q = 0}`.
* `exists_periodic_oval_param`: periodic real-analytic parametrization of `saddleOval θ s₁ s₂` with
  minimal positive period `T > 0`.
* `R_on_ham_flow`, `analyticOrderNatAt_REval_eq_deriv_PhiForm`: identity relating `REval θ (γ t)`
  to `deriv (PhiForm θ ∘ γ) t` and equality of vanishing orders.
* `four_contacts_on_saddle_oval`: total multiplicity `≥ 4` of zeros of `R` along `O`.
* `four_solutions_in_quadrant`, `four_solutions_in_quadrant_of_genericParams`: total intersection
  multiplicity `≥ 4` in every open quadrant.

## Source correspondence

* Section `\label{sec:oval}` and Proposition `\label{prop:four-solutions}`:
  `Lemma \label{lem:oval}`, `\eqref{eq:R-on-oval}`, `Lemma \label{lem:four-contacts}`, and
  `Proposition \label{prop:four-solutions}`.

## Formalization Notes

None.
-/

public section

open Filter MvPolynomial Set
open scoped NNReal Topology Interval

namespace Papers.arxiv_2607_28785

/-! ### 1. Real-analyticity of the Hamiltonian vector field and nonsingular trajectories -/

private theorem analyticAt_eval_mvPoly2_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial (Fin 2) ℝ) {f₁ f₂ : E → ℝ} {x : E}
    (hf₁ : AnalyticAt ℝ f₁ x) (hf₂ : AnalyticAt ℝ f₂ x) :
    AnalyticAt ℝ (fun y ↦ MvPolynomial.eval ![f₁ y, f₂ y] P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    fin_cases i
    · exact hp.mul hf₁
    · exact hp.mul hf₂

private theorem analyticAt_eval_mvPoly2 (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ ↦ MvPolynomial.eval ![w.1, w.2] P) z :=
  analyticAt_eval_mvPoly2_comp P analyticAt_fst analyticAt_snd

/-- The polynomial Hamiltonian vector field `hamVecField θ` is real-analytic on `ℝ × ℝ`. -/
theorem analyticOnNhd_hamVecField (θ : ChargeParams ℝ) :
    AnalyticOnNhd ℝ (hamVecField θ) Set.univ := fun z _ ↦ by
  rw [funext (hamVecField_def θ)]
  exact (analyticAt_eval_mvPoly2 (pderiv 1 (QPoly θ)) z).neg.prod
    (analyticAt_eval_mvPoly2 (pderiv 0 (QPoly θ)) z)

private theorem analyticAt_primitive_1d {q : ℝ → ℝ} {x₀ : ℝ} (hq : AnalyticAt ℝ q x₀) :
    AnalyticAt ℝ (fun x ↦ ∫ y in x₀..x, q y) x₀ := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ s • ContinuousLinearMap.id ℝ ℝ
  have hL_cont : Continuous L := continuous_id.smul continuous_const
  have hL_meas : MeasureTheory.AEStronglyMeasurable L
      (MeasureTheory.volume.restrict (Ι (0 : ℝ) 1)) :=
    hL_cont.aestronglyMeasurable
  have hL_norm : ∀ᵐ s, s ∈ Ι (0 : ℝ) 1 → ‖L s‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, one_mul]
    rw [abs_of_pos hs.1]
    exact mul_le_of_le_one_left (norm_nonneg v) hs.2
  have hint_an : AnalyticAt ℝ (fun x ↦ ∫ s in (0 : ℝ)..1, q (x₀ + L s (x - x₀))) x₀ :=
    hq.intervalIntegral_comp hL_meas hL_norm
  have hmul_an : AnalyticAt ℝ
      (fun x ↦ (x - x₀) * ∫ s in (0 : ℝ)..1, q (x₀ + L s (x - x₀))) x₀ :=
    (analyticAt_id.sub analyticAt_const).mul hint_an
  refine hmul_an.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [L]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rcases eq_or_ne x x₀ with rfl | hne
  · simp
  · have hc : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hsub : ∀ s : ℝ, x₀ + s * (x - x₀) = (x - x₀) * s + x₀ := fun s ↦ by ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_mul_add q hc x₀]
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private theorem analyticAt_of_ode_1d {W u : ℝ → ℝ} {t₀ x₀ : ℝ}
    (hW : AnalyticAt ℝ W x₀) (hW0 : W x₀ ≠ 0) (hu0 : u t₀ = x₀)
    (hu_ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (W (u t)) t) :
    AnalyticAt ℝ u t₀ := by
  let q : ℝ → ℝ := fun x ↦ (W x)⁻¹
  have hq : AnalyticAt ℝ q x₀ := hW.inv hW0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hq.eventually_analyticAt.and (hW.continuousAt.eventually_ne hW0))
  let T : ℝ → ℝ := fun x ↦ t₀ + ∫ y in x₀..x, q y
  have hT_an : AnalyticAt ℝ T x₀ := analyticAt_const.add (analyticAt_primitive_1d hq)
  have hq_contOn : ContinuousOn q (Metric.ball x₀ r) :=
    fun x hx ↦ (hball x hx).1.continuousAt.continuousWithinAt
  have hT_deriv : ∀ x ∈ Metric.ball x₀ r, HasDerivAt T (q x) x := by
    intro x hx
    have huIcc : Set.uIcc x₀ x ⊆ Metric.ball x₀ r :=
      (convex_ball x₀ r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hx
    have hint : IntervalIntegrable q MeasureTheory.volume x₀ x :=
      (hq_contOn.mono huIcc).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter q (𝓝 x) MeasureTheory.volume :=
      hq_contOn.stronglyMeasurableAtFilter Metric.isOpen_ball x hx
    simpa [T] using
      (intervalIntegral.integral_hasDerivAt_right hint hmeas (hball x hx).1.continuousAt).const_add
        t₀
  have hT0 : T x₀ = t₀ := by simp [T]
  let F : ℝ × ℝ → ℝ := fun v ↦ T v.2 - v.1
  have hF_an : AnalyticAt ℝ F (t₀, x₀) :=
    (hT_an.comp_of_eq analyticAt_snd rfl).sub analyticAt_fst
  have hF0 : F (t₀, x₀) = 0 := by simp [F, hT0]
  have hF_der : deriv (fun x ↦ F (t₀, x)) x₀ ≠ 0 := by
    have hd : HasDerivAt (fun x ↦ T x - t₀) (q x₀) x₀ :=
      (hT_deriv x₀ (Metric.mem_ball_self hr)).sub_const t₀
    rw [hd.deriv]
    exact inv_ne_zero hW0
  obtain ⟨u_an, hu_an, _, _, hev_iff⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hF_der
  have hu_cont : ContinuousAt u t₀ := hu_ode.self_of_nhds.continuousAt
  have hprod_cont : ContinuousAt (fun t ↦ (t, u t)) t₀ :=
    continuousAt_id.prodMk hu_cont
  have hev_all : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt u (W (u t)) t ∧ u t ∈ Metric.ball x₀ r ∧
        (F (t, u t) = 0 ↔ u_an t = u t) := by
    refine hu_ode.and ((hu_cont.eventually (hu0 ▸ Metric.ball_mem_nhds x₀ hr)).and ?_)
    exact hprod_cont.eventually (by simpa [hu0] using hev_iff)
  obtain ⟨δ, hδ, hIoo⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  have hconst : ∀ t ∈ Metric.ball t₀ δ, F (t, u t) = 0 := by
    have hdiff : ∀ s ∈ Metric.ball t₀ δ, HasDerivAt (fun τ ↦ F (τ, u τ)) 0 s := by
      intro s hs
      obtain ⟨hdu, hub, _⟩ := hIoo s hs
      have hd_comp : HasDerivAt (fun τ ↦ T (u τ)) (q (u s) * W (u s)) s := by
        simpa [Function.comp_def] using (hT_deriv (u s) hub).comp s hdu
      have hdF : HasDerivAt (fun τ ↦ T (u τ) - τ) (q (u s) * W (u s) - 1) s :=
        hd_comp.sub (hasDerivAt_id s)
      have hval : q (u s) * W (u s) - 1 = 0 := by
        dsimp [q]
        rw [inv_mul_cancel₀ (hball (u s) hub).2, sub_self]
      exact hval ▸ hdF
    intro t ht
    have heq := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ δ).isPreconnected
      (fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdiff s hs).deriv) ht (Metric.mem_ball_self hδ)
    simpa [F, hu0, hT0] using heq
  refine hu_an.congr ?_
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  exact (hIoo t ht).2.2.mp (hconst t ht)

private theorem analyticAt_of_level_curve_ode {F G : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hF_an : AnalyticAt ℝ F (γ t₀)) (hF_all : ∀ t, F (γ t) = 0)
    (hF_der : deriv (fun y ↦ F ((γ t₀).1, y)) (γ t₀).2 ≠ 0)
    (hγ_cont : Continuous γ) (hG0 : G (γ t₀) ≠ 0)
    (hG_comp : ∀ {ψ : ℝ → ℝ}, AnalyticAt ℝ ψ (γ t₀).1 →
      AnalyticAt ℝ (fun x ↦ G (x, ψ x)) (γ t₀).1)
    (hγ1 : ∀ t, HasDerivAt (fun s ↦ (γ s).1) (G (γ t)) t) :
    AnalyticAt ℝ γ t₀ := by
  obtain ⟨ψ, hψ_an, hψ0, _, hev_iff⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff (hF_all t₀) hF_der
  have hev_graph : ∀ᶠ t in 𝓝 t₀, ψ (γ t).1 = (γ t).2 := by
    filter_upwards [hγ_cont.continuousAt.eventually hev_iff] with t ht
    exact ht.mp (hF_all t)
  let W : ℝ → ℝ := fun x ↦ G (x, ψ x)
  have hW0 : W (γ t₀).1 ≠ 0 := by dsimp [W]; rwa [hψ0]
  have hu_ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s ↦ (γ s).1) (W (γ t).1) t := by
    filter_upwards [hev_graph] with t ht
    dsimp [W]; rw [ht]; exact hγ1 t
  have hu_an : AnalyticAt ℝ (fun s ↦ (γ s).1) t₀ :=
    analyticAt_of_ode_1d (hG_comp hψ_an) hW0 rfl hu_ode
  refine (hu_an.prod (hψ_an.comp_of_eq hu_an rfl)).congr ?_
  filter_upwards [hev_graph] with t ht
  exact Prod.ext rfl ht

private theorem analyticOnNhd_poly_ham_flow (P : MvPolynomial (Fin 2) ℝ) {γ : ℝ → ℝ × ℝ}
    (hγ1 : ∀ t,
      HasDerivAt (fun s ↦ (γ s).1) (-MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 1 P)) t)
    (hγ2 : ∀ t,
      HasDerivAt (fun s ↦ (γ s).2) (MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 0 P)) t)
    (hP : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] P = 0)
    (hreg : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 0 P) ≠ 0 ∨
      MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 1 P) ≠ 0) :
    AnalyticOnNhd ℝ γ Set.univ := by
  intro t₀ _
  have hγ_cont : Continuous γ :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hγ1 t).continuousAt).prodMk
      (continuous_iff_continuousAt.mpr fun t ↦ (hγ2 t).continuousAt)
  rcases hreg t₀ with hPf | hPg
  · have hPS_der : deriv (fun f ↦ MvPolynomial.eval ![f, (γ t₀).2] P) (γ t₀).1 ≠ 0 := by
      have hp : HasDerivAt (fun f : ℝ ↦ (f, (γ t₀).2)) (1, 0) (γ t₀).1 :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      rw [(hasDerivAt_eval_mvPoly2 P hp).deriv]; simpa using hPf
    have hswap := analyticAt_of_level_curve_ode
      (F := fun w ↦ MvPolynomial.eval ![w.2, w.1] P)
      (G := fun w ↦ MvPolynomial.eval ![w.2, w.1] (pderiv 0 P))
      (γ := fun t ↦ ((γ t).2, (γ t).1))
      (analyticAt_eval_mvPoly2_comp P analyticAt_snd analyticAt_fst) hP hPS_der
      ((continuous_snd.comp hγ_cont).prodMk (continuous_fst.comp hγ_cont)) hPf
      (fun hψ ↦ analyticAt_eval_mvPoly2_comp (pderiv 0 P) hψ analyticAt_id) hγ2
    exact (analyticAt_snd.comp_of_eq hswap rfl).prod (analyticAt_fst.comp_of_eq hswap rfl)
  · have hP_der : deriv (fun g ↦ MvPolynomial.eval ![(γ t₀).1, g] P) (γ t₀).2 ≠ 0 := by
      have hp : HasDerivAt (fun g : ℝ ↦ ((γ t₀).1, g)) (0, 1) (γ t₀).2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      rw [(hasDerivAt_eval_mvPoly2 P hp).deriv]; simpa using hPg
    exact analyticAt_of_level_curve_ode
      (F := fun w ↦ MvPolynomial.eval ![w.1, w.2] P)
      (G := fun w ↦ -MvPolynomial.eval ![w.1, w.2] (pderiv 1 P))
      (analyticAt_eval_mvPoly2 P (γ t₀)) hP hP_der hγ_cont (neg_ne_zero.mpr hPg)
      (fun hψ ↦ (analyticAt_eval_mvPoly2_comp (pderiv 1 P) analyticAt_id hψ).neg) hγ1

/-- Every integral curve `γ : ℝ → ℝ × ℝ` of `hamVecField θ` lying in the nonsingular locus of
`{QEval θ = 0}` is globally real-analytic. -/
theorem analyticOnNhd_ham_flow {θ : ChargeParams ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (hamVecField θ (γ t)) t)
    (hQ : ∀ t, QEval θ (γ t) = 0)
    (hreg : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 0 (QPoly θ)) ≠ 0 ∨
      MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 1 (QPoly θ)) ≠ 0) :
    AnalyticOnNhd ℝ γ Set.univ :=
  analyticOnNhd_poly_ham_flow (QPoly θ)
    (fun t ↦ by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
      rwa [hamVecField_def] at hd)
    (fun t ↦ by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
      rwa [hamVecField_def] at hd)
    (fun t ↦ QEval_def θ (γ t) ▸ hQ t)
    hreg

/-! ### 2. Periodic parametrization of the saddle oval -/

private theorem QGrad_ne_zero_iff {θ : ChargeParams ℝ} {z : ℝ × ℝ} :
    QGrad θ z ≠ 0 ↔
      MvPolynomial.eval ![z.1, z.2] (pderiv 0 (QPoly θ)) ≠ 0 ∨
        MvPolynomial.eval ![z.1, z.2] (pderiv 1 (QPoly θ)) ≠ 0 := by
  rw [QGrad_def, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_and_or]

private theorem hamVecField_ne_zero_of_QGrad_ne_zero {θ : ChargeParams ℝ} {z : ℝ × ℝ}
    (h : QGrad θ z ≠ 0) : hamVecField θ z ≠ 0 := by
  rw [hamVecField_def, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, not_and_or]
  exact (QGrad_ne_zero_iff.mp h).symm

private theorem ham_flow_unique {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₁ s₂ : Bool}
    {α β : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hα : ∀ t, HasDerivAt α (hamVecField θ (α t)) t)
    (hαK : ∀ t, α t ∈ contactCurveQuad θ s₁ s₂)
    (hβ : ∀ t, HasDerivAt β (hamVecField θ (β t)) t)
    (hβK : ∀ t, β t ∈ contactCurveQuad θ s₁ s₂)
    (heq : α t₀ = β t₀) : α = β := by
  obtain ⟨R, hsub⟩ := (isCompact_contactCurveQuad hθ s₁ s₂).isBounded.subset_closedBall (0 : ℝ × ℝ)
  let B := Metric.closedBall (0 : ℝ × ℝ) R
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    ((contDiff_hamVecField θ).continuous_fderiv (by simp)).continuousOn
  let K_lip : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K_lip (hamVecField θ) B := by
    refine (convex_closedBall (0 : ℝ × ℝ) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (contDiff_hamVecField θ).differentiable (by simp) x) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC x hx).trans (le_max_left _ _)
  exact ODE_solution_unique_univ (s := fun _ ↦ B) (fun _ ↦ hlip)
    (fun t ↦ ⟨hα t, hsub (hαK t)⟩) (fun t ↦ ⟨hβ t, hsub (hβK t)⟩) heq

private theorem image_Ioo_mem_nhds_of_hasDerivAt_pos {u : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hd : HasDerivAt u c 0) (hcont : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    u '' Set.Ioo (-ε) ε ∈ 𝓝 (u 0) := by
  have hevR : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x⁻¹ • (u (0 + x) - u 0) :=
    hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hc)
  have hevL : ∀ᶠ x in 𝓝[<] (0 : ℝ), 0 < x⁻¹ • (u (0 + x) - u 0) :=
    hd.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hc)
  have hR_nhds : Set.Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε))
  have hL_nhds : Set.Ioo (-ε) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hε))) self_mem_nhdsWithin
  obtain ⟨xR, ⟨hxR0, hxRε⟩, hxR_pos⟩ := ((Filter.eventually_mem_set.mpr hR_nhds).and hevR).exists
  obtain ⟨xL, ⟨hxLε, hxL0⟩, hxL_pos⟩ := ((Filter.eventually_mem_set.mpr hL_nhds).and hevL).exists
  simp only [zero_add, smul_eq_mul] at hxR_pos hxL_pos
  have huR : u 0 < u xR := by
    have := mul_pos hxR0 hxR_pos
    rw [← mul_assoc, mul_inv_cancel₀ hxR0.ne', one_mul] at this
    linarith
  have huL : u xL < u 0 := by
    have := mul_neg_of_neg_of_pos hxL0 hxL_pos
    rw [← mul_assoc, mul_inv_cancel₀ hxL0.ne, one_mul] at this
    linarith
  refine Filter.mem_of_superset (Ioo_mem_nhds huL huR) fun y hy ↦ ?_
  have hivt := intermediate_value_uIcc (a := xL) (b := xR) hcont.continuousOn
  have hy_mem : y ∈ Set.uIcc (u xL) (u xR) := by
    rw [Set.uIcc_of_le (huL.trans huR).le]
    exact ⟨hy.1.le, hy.2.le⟩
  obtain ⟨t, ht, hty⟩ := hivt hy_mem
  rw [Set.uIcc_of_le (hxL0.trans hxR0).le] at ht
  exact ⟨t, ⟨lt_of_lt_of_le hxLε ht.1, lt_of_le_of_lt ht.2 hxRε⟩, hty⟩

private theorem image_Ioo_mem_nhds_of_hasDerivAt_ne_zero {u : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hd : HasDerivAt u c 0) (hcont : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    u '' Set.Ioo (-ε) ε ∈ 𝓝 (u 0) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hd' : HasDerivAt (fun t ↦ -u t) (-c) 0 := hd.neg
    have hnhds := image_Ioo_mem_nhds_of_hasDerivAt_pos (neg_pos.mpr hneg) hd' hcont.neg hε
    obtain ⟨V, hV_sub, hV_open, hV0⟩ := mem_nhds_iff.mp hnhds
    refine Filter.mem_of_superset ((hV_open.preimage continuous_neg).mem_nhds hV0) fun y hy ↦ ?_
    obtain ⟨t, ht, hty⟩ := hV_sub hy
    exact ⟨t, ht, neg_injective hty⟩
  · exact image_Ioo_mem_nhds_of_hasDerivAt_pos hpos hd hcont hε

private theorem local_level_curve_open_nhds {F : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    (hF_an : AnalyticAt ℝ F z₀) (hF0 : F z₀ = 0)
    (hF_der : deriv (fun y ↦ F (z₀.1, y)) z₀.2 ≠ 0)
    {α : ℝ → ℝ × ℝ} (hα0 : α 0 = z₀) (hα_cont : Continuous α)
    (hFK : ∀ w ∈ K, F w = 0) (hαK : ∀ t, α t ∈ K)
    {c : ℝ} (hc : c ≠ 0) (hd1 : HasDerivAt (fun t ↦ (α t).1) c 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧ U ∩ K ⊆ α '' Set.Ioo (-ε) ε := by
  obtain ⟨ψ, _, _, _, hev_iff⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hF_der
  obtain ⟨V, hV_iff, hV_open, hz₀V⟩ := mem_nhds_iff.mp hev_iff
  obtain ⟨δ₁, hδ₁, hballV⟩ := Metric.mem_nhds_iff.mp
    (hα_cont.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hα0.symm ▸ hz₀V)))
  obtain ⟨W, hW_sub, hW_open, hW0⟩ := mem_nhds_iff.mp
    (image_Ioo_mem_nhds_of_hasDerivAt_ne_zero hc hd1 (continuous_fst.comp hα_cont)
      (lt_min hε hδ₁))
  rw [hα0] at hW0
  refine ⟨V ∩ Prod.fst ⁻¹' W, hV_open.inter (hW_open.preimage continuous_fst),
    ⟨hz₀V, hW0⟩, ?_⟩
  rintro w ⟨⟨hwV, hwW⟩, hwK⟩
  obtain ⟨t, ht, htw⟩ := hW_sub hwW
  dsimp only at htw
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨(neg_le_neg (min_le_right ε δ₁)).trans_lt ht.1, ht.2.trans_le (min_le_right ε δ₁)⟩
  have hαt_eq : ψ (α t).1 = (α t).2 := (hV_iff (hballV ht_ball)).mp (hFK (α t) (hαK t))
  have hw_eq : ψ w.1 = w.2 := (hV_iff hwV).mp (hFK w hwK)
  exact ⟨t, ⟨(neg_le_neg (min_le_left ε δ₁)).trans_lt ht.1, ht.2.trans_le (min_le_left ε δ₁)⟩,
    Prod.ext htw (by rw [← hαt_eq, htw, hw_eq])⟩

private theorem local_ham_flow_open_nhds {θ : ChargeParams ℝ} {s₁ s₂ : Bool}
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ contactCurveQuad θ s₁ s₂) (hgrad : QGrad θ z₀ ≠ 0)
    {α : ℝ → ℝ × ℝ} (hα0 : α 0 = z₀)
    (hα : ∀ t, HasDerivAt α (hamVecField θ (α t)) t)
    (hαK : ∀ t, α t ∈ contactCurveQuad θ s₁ s₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧
      U ∩ contactCurveQuad θ s₁ s₂ ⊆ α '' Set.Ioo (-ε) ε := by
  have hQ_an : ∀ z : ℝ × ℝ, AnalyticAt ℝ (QEval θ) z := fun z ↦ by
    rw [funext (QEval_def θ)]
    exact analyticAt_eval_mvPoly2 (QPoly θ) z
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun t ↦ (hα t).continuousAt
  rcases QGrad_ne_zero_iff.mp hgrad with hQf | hQg
  · have hQS_der : deriv (fun f ↦ QEval θ (f, z₀.2)) z₀.1 ≠ 0 := by
      have hp : HasDerivAt (fun f : ℝ ↦ (f, z₀.2)) (1, 0) z₀.1 :=
        (hasDerivAt_id z₀.1).prodMk (hasDerivAt_const z₀.1 z₀.2)
      have heq : (fun f ↦ QEval θ (f, z₀.2)) = fun f ↦ MvPolynomial.eval ![f, z₀.2] (QPoly θ) :=
        funext fun f ↦ QEval_def θ (f, z₀.2)
      rw [heq, (hasDerivAt_eval_mvPoly2 (QPoly θ) hp).deriv]; simpa using hQf
    have hd2 : HasDerivAt (fun t ↦ (α t).2)
        (MvPolynomial.eval ![z₀.1, z₀.2] (pderiv 0 (QPoly θ))) 0 := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := α 0)).comp_hasDerivAt 0 (hα 0)
      rwa [hα0, hamVecField_def] at hd
    obtain ⟨U₀, hU₀_open, hz₀U₀, hU₀_sub⟩ :=
      local_level_curve_open_nhds (F := fun w ↦ QEval θ (w.2, w.1))
        (K := {w : ℝ × ℝ | (w.2, w.1) ∈ contactCurveQuad θ s₁ s₂})
        (z₀ := (z₀.2, z₀.1)) (α := fun t ↦ ((α t).2, (α t).1))
        ((hQ_an z₀).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl)
        (mem_contactCurveQuad_iff.mp hz₀).2 hQS_der (by simp [hα0])
        ((continuous_snd.comp hα_cont).prodMk (continuous_fst.comp hα_cont))
        (fun w hw ↦ (mem_contactCurveQuad_iff.mp hw).2) hαK hQf hd2 hε
    refine ⟨Prod.swap ⁻¹' U₀, hU₀_open.preimage continuous_swap, hz₀U₀, ?_⟩
    rintro w ⟨hwU, hwK⟩
    obtain ⟨t, ht, htw⟩ := hU₀_sub ⟨hwU, hwK⟩
    exact ⟨t, ht, Prod.ext (congr_arg Prod.snd htw) (congr_arg Prod.fst htw)⟩
  · have hQ_der : deriv (fun g ↦ QEval θ (z₀.1, g)) z₀.2 ≠ 0 := by
      have hp : HasDerivAt (fun g : ℝ ↦ (z₀.1, g)) (0, 1) z₀.2 :=
        (hasDerivAt_const z₀.2 z₀.1).prodMk (hasDerivAt_id z₀.2)
      have heq : (fun g ↦ QEval θ (z₀.1, g)) = fun g ↦ MvPolynomial.eval ![z₀.1, g] (QPoly θ) :=
        funext fun g ↦ QEval_def θ (z₀.1, g)
      rw [heq, (hasDerivAt_eval_mvPoly2 (QPoly θ) hp).deriv]; simpa using hQg
    have hd1 : HasDerivAt (fun t ↦ (α t).1)
        (-MvPolynomial.eval ![z₀.1, z₀.2] (pderiv 1 (QPoly θ))) 0 := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := α 0)).comp_hasDerivAt 0 (hα 0)
      rwa [hα0, hamVecField_def] at hd
    exact local_level_curve_open_nhds (hQ_an z₀) (mem_contactCurveQuad_iff.mp hz₀).2 hQ_der
      hα0 hα_cont (fun w hw ↦ (mem_contactCurveQuad_iff.mp hw).2) hαK
      (neg_ne_zero.mpr hQg) hd1 hε

private theorem periodic_range_eq_image_Ico {α : Type*} {f : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T) :
    Set.range f = f '' Set.Ico 0 T := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  let k : ℤ := Int.floor (t / T)
  let s : ℝ := t - k * T
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hk_lt : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  refine ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, ?_⟩
  have hshift := hper.int_mul k s
  have heq : s + k * T = t := by dsimp [s]; ring
  exact (heq ▸ hshift).symm

/-- When `QGrad θ` is nowhere zero on `saddleOval θ s₁ s₂`, the global Hamiltonian flow `γ`
starting at the saddle point `p = (saddleF θ s₁, saddleG θ s₂)` is real-analytic, has minimal
positive period `T > 0` (so `γ` is injective on `[0, T)`), has nowhere-vanishing velocity, and
parametrizes `saddleOval θ s₁ s₂`. -/
theorem exists_periodic_oval_param {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool)
    (hreg : ∀ z ∈ saddleOval θ s₁ s₂, QGrad θ z ≠ 0) :
    ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ),
      0 < T ∧
      γ 0 = (saddleF θ s₁, saddleG θ s₂) ∧
      (∀ t, HasDerivAt γ (hamVecField θ (γ t)) t) ∧
      (∀ t, γ t ∈ contactCurveQuad θ s₁ s₂) ∧
      (∀ t, γ (t + T) = γ t) ∧
      Set.InjOn γ (Set.Ico 0 T) ∧
      AnalyticOnNhd ℝ γ Set.univ ∧
      (∀ t, deriv γ t ≠ 0) ∧
      Set.range γ = saddleOval θ s₁ s₂ := by
  let K := contactCurveQuad θ s₁ s₂
  let O := saddleOval θ s₁ s₂
  let p := (saddleF θ s₁, saddleG θ s₂)
  have hpK : p ∈ K := saddlePt_mem_contactCurveQuad hθ s₁ s₂
  have hpO : p ∈ O := saddlePt_mem_saddleOval hθ s₁ s₂
  obtain ⟨γ, hγ0, hγ, hγK, _⟩ := exists_global_ham_flow hθ hpK
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hR_sub_O : Set.range γ ⊆ O :=
    (isConnected_range hγ_cont).isPreconnected.subset_connectedComponentIn
      ⟨0, hγ0⟩ (Set.range_subset_iff.mpr hγK)
  have hγO : ∀ t, γ t ∈ O := fun t ↦ hR_sub_O ⟨t, rfl⟩
  have hγ_shift (c t : ℝ) : HasDerivAt (fun s ↦ γ (s + c)) (hamVecField θ (γ (t + c))) t := by
    simpa [Function.comp_def] using (hγ (t + c)).scomp t ((hasDerivAt_id t).add_const c)
  -- Step 1: Cover `O` by finitely many local flow charts of time radius `1 / 3`.
  have hchart : ∀ z : O, ∃ (α : ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)),
      (∀ t, HasDerivAt α (hamVecField θ (α t)) t) ∧
      (∀ t, α t ∈ K) ∧
      IsOpen U ∧ z.1 ∈ U ∧ U ∩ K ⊆ α '' Set.Ioo (-(1 / 3 : ℝ)) (1 / 3) := by
    intro z
    have hzK : z.1 ∈ K := saddleOval_subset_contactCurveQuad θ s₁ s₂ z.2
    obtain ⟨α, hα0, hα, hαK, _⟩ := exists_global_ham_flow hθ hzK
    obtain ⟨U, hU_open, hzU, hU_sub⟩ := local_ham_flow_open_nhds hzK (hreg z.1 z.2)
      hα0 hα hαK (by norm_num : (0 : ℝ) < 1 / 3)
    exact ⟨α, U, hα, hαK, hU_open, hzU, hU_sub⟩
  choose α U hα hαK hU_open hzU hU_sub using hchart
  obtain ⟨F, hF_cov⟩ := (isCompact_saddleOval hθ s₁ s₂).elim_finite_subcover U
    (fun z ↦ hU_open z) (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hzU ⟨w, hw⟩⟩)
  have hex_idx : ∀ n : ℕ, ∃ z : F, γ n ∈ U z.1 := fun n ↦ by
    obtain ⟨z, hzF, hzn⟩ := Set.mem_iUnion₂.mp (hF_cov (hγO n))
    exact ⟨⟨z, hzF⟩, hzn⟩
  choose idx hidx using hex_idx
  obtain ⟨m₀, n₀, hne_mn, heq_idx⟩ := Finite.exists_ne_map_eq_of_infinite idx
  have hex_lt : ∃ m n : ℕ, m < n ∧ ∃ z : O, γ m ∈ U z ∧ γ n ∈ U z := by
    rcases lt_trichotomy m₀ n₀ with hlt | rfl | hgt
    · exact ⟨m₀, n₀, hlt, (idx m₀).1, hidx m₀, congr_arg Subtype.val heq_idx ▸ hidx n₀⟩
    · exact absurd rfl hne_mn
    · exact ⟨n₀, m₀, hgt, (idx m₀).1, congr_arg Subtype.val heq_idx ▸ hidx n₀, hidx m₀⟩
  obtain ⟨m, n, hmn, z, hγm_U, hγn_U⟩ := hex_lt
  obtain ⟨τ₁, hτ₁, hα_τ₁⟩ := hU_sub z ⟨hγm_U, hγK m⟩
  obtain ⟨τ₂, hτ₂, hα_τ₂⟩ := hU_sub z ⟨hγn_U, hγK n⟩
  have hshift_eq : (fun t ↦ γ (t + m)) = fun t ↦ α z (t + τ₁) :=
    ham_flow_unique hθ (t₀ := 0) (hγ_shift m) (fun t ↦ hγK (t + m))
      (fun t ↦ by
        simpa [Function.comp_def] using (hα z (t + τ₁)).scomp t ((hasDerivAt_id t).add_const _))
      (fun t ↦ hαK z (t + τ₁)) (by simpa using hα_τ₁.symm)
  let t_hit : ℝ := (τ₂ - τ₁) + m
  have hγ_hit : γ t_hit = γ n := by
    have hval := congr_fun hshift_eq (τ₂ - τ₁)
    dsimp [t_hit]; rw [hval, sub_add_cancel, hα_τ₂]
  let T₁ : ℝ := (n : ℝ) - t_hit
  have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
  have hT₁_pos : 0 < T₁ := by dsimp [T₁, t_hit]; linarith [hτ₁.1, hτ₁.2, hτ₂.1, hτ₂.2]
  have hper₁ : ∀ t, γ (t + T₁) = γ t :=
    congr_fun <| ham_flow_unique hθ (t₀ := t_hit) (hγ_shift T₁) (fun t ↦ hγK (t + T₁)) hγ hγK
      (by rw [show t_hit + T₁ = (n : ℝ) by dsimp [T₁]; ring, hγ_hit])
  -- Step 2: Extract the minimal positive period `T > 0` so `γ` is injective on `[0, T)`.
  have hv0_ne : hamVecField θ p ≠ 0 := hamVecField_ne_zero_of_QGrad_ne_zero (hreg p hpO)
  have hslope0 : Tendsto (fun τ : ℝ ↦ τ⁻¹ • (γ (0 + τ) - γ 0)) (𝓝[≠] 0)
      (𝓝 (hamVecField θ p)) := hγ0 ▸ (hγ 0).tendsto_slope_zero
  obtain ⟨δ₀, hδ₀, hball_ne⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope0.eventually (isOpen_ne.mem_nhds hv0_ne)))
  let δ := min (δ₀ / 2) T₁
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) hT₁_pos
  let S_per : Set ℝ := {τ ∈ Set.Icc δ T₁ | γ τ = p}
  have hS_comp : IsCompact S_per :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_eq hγ_cont continuous_const))
      (fun _ h ↦ h.1)
  obtain ⟨T, ⟨⟨hδT, hTT₁⟩, hγT⟩, hT_min⟩ :=
    hS_comp.exists_isMinOn ⟨T₁, ⟨min_le_right _ _, le_rfl⟩, by simpa [hγ0] using hper₁ 0⟩
      continuous_id.continuousOn
  have hT_pos : 0 < T := hδ_pos.trans_le hδT
  have hper : Function.Periodic γ T :=
    congr_fun <| ham_flow_unique hθ (t₀ := 0) (hγ_shift T) (fun t ↦ hγK (t + T)) hγ hγK
      (by simpa [hγ0] using hγT)
  have hno_ret : ∀ τ ∈ Set.Ioo 0 T, γ τ ≠ p := by
    intro τ hτ hγτ
    rcases lt_or_ge τ δ with hltδ | hgeδ
    · have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ.1]
        linarith [min_le_left (δ₀ / 2) T₁]
      have hne_slope := hball_ne hτ_ball hτ.1.ne'
      simp [zero_add, hγτ, hγ0] at hne_slope
    · exact absurd (hT_min ⟨⟨hgeδ, hτ.2.le.trans hTT₁⟩, hγτ⟩) (not_le.mpr hτ.2)
  have hlt_imp {a b : ℝ} (ha : a ∈ Set.Ico 0 T) (hb : b ∈ Set.Ico 0 T) (hab : a < b) :
      γ a ≠ γ b := fun heq_ab ↦ by
    have hret := congr_fun (ham_flow_unique hθ (t₀ := 0) (hγ_shift b) (fun s ↦ hγK (s + b))
      (hγ_shift a) (fun s ↦ hγK (s + a)) (by simpa using heq_ab.symm)) (-a)
    rw [show -a + b = b - a by ring, neg_add_cancel, hγ0] at hret
    exact hno_ret (b - a) ⟨sub_pos.mpr hab, by linarith [ha.1, hb.2]⟩ hret
  have hinj : Set.InjOn γ (Set.Ico 0 T) := fun t₁ ht₁ t₂ ht₂ heq12 ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq12 (hlt_imp ht₁ ht₂ hlt)
    · rfl
    · exact absurd heq12.symm (hlt_imp ht₂ ht₁ hgt)
  -- Step 3: Global real-analyticity, regularity, and equality with `saddleOval θ s₁ s₂`.
  have hγ_an : AnalyticOnNhd ℝ γ Set.univ :=
    analyticOnNhd_ham_flow hγ (fun t ↦ (mem_contactCurveQuad_iff.mp (hγK t)).2)
      (fun t ↦ QGrad_ne_zero_iff.mp (hreg (γ t) (hγO t)))
  have hγ_der_ne : ∀ t, deriv γ t ≠ 0 := fun t ↦ by
    rw [(hγ t).deriv]
    exact hamVecField_ne_zero_of_QGrad_ne_zero (hreg (γ t) (hγO t))
  have hrange_Icc : Set.range γ = γ '' Set.Icc 0 T := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rw [periodic_range_eq_image_Ico hT_pos hper]
    exact Set.image_mono Set.Ico_subset_Icc_self
  have hR_closed : IsClosed (Set.range γ) :=
    (hrange_Icc ▸ isCompact_Icc.image hγ_cont).isClosed
  have hex_Ut : ∀ t : ℝ, ∃ Ut : Set (ℝ × ℝ), IsOpen Ut ∧ γ t ∈ Ut ∧ Ut ∩ K ⊆ Set.range γ := by
    intro t
    have hshift_der : ∀ s : ℝ, HasDerivAt (fun τ ↦ γ (t + τ)) (hamVecField θ (γ (t + s))) s :=
      fun s ↦ by
        simpa [Function.comp_def] using (hγ (t + s)).scomp s ((hasDerivAt_id s).const_add t)
    obtain ⟨Ut, hUt_open, hγt_Ut, hUt_sub⟩ :=
      local_ham_flow_open_nhds (hγK t) (hreg (γ t) (hγO t)) (α := fun s ↦ γ (t + s))
        (by simp) hshift_der (fun s ↦ hγK (t + s)) zero_lt_one
    exact ⟨Ut, hUt_open, hγt_Ut, hUt_sub.trans fun _ ⟨s, _, hs⟩ ↦ ⟨t + s, hs⟩⟩
  choose Ut hUt_open hγt_Ut hUt_sub using hex_Ut
  let W : Set (ℝ × ℝ) := ⋃ t : ℝ, Ut t
  have hO_sub_R : O ⊆ Set.range γ := by
    intro q hqO
    by_contra hq_not
    have hO_pre : IsPreconnected O :=
      (isConnected_connectedComponentIn_iff.mpr hpK).isPreconnected
    have hcov : O ⊆ W ∪ (Set.range γ)ᶜ := fun x _ ↦ by
      by_cases hxR : x ∈ Set.range γ
      · obtain ⟨t, rfl⟩ := hxR
        exact Or.inl (Set.mem_iUnion.mpr ⟨t, hγt_Ut t⟩)
      · exact Or.inr hxR
    obtain ⟨x, hxO, hxW, hx_not⟩ := hO_pre W (Set.range γ)ᶜ (isOpen_iUnion hUt_open)
      hR_closed.isOpen_compl hcov
      ⟨p, hpO, Set.mem_iUnion.mpr ⟨0, hγ0 ▸ hγt_Ut 0⟩⟩ ⟨q, hqO, hq_not⟩
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hxW
    exact hx_not (hUt_sub t ⟨hxt, connectedComponentIn_subset K p hxO⟩)
  exact ⟨γ, T, hT_pos, hγ0, hγ, hγK, hper, hinj, hγ_an, hγ_der_ne,
    Set.Subset.antisymm hR_sub_O hO_sub_R⟩

/-! ### 3. Derivative of `PhiForm` and the identity for `REval` along Hamiltonian trajectories -/

private theorem hasDerivAt_PhiForm_ham_flow {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {s₁ s₂ : Bool} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (hamVecField θ (γ t)) t)
    (hq : γ t ∈ quadrant s₁ s₂) :
    HasDerivAt (fun s ↦ PhiForm θ (γ s))
      (PForm θ (γ t).1 * (hamVecField θ (γ t)).1 +
        SForm θ (γ t).2 * (hamVecField θ (γ t)).2) t := by
  have hu : HasDerivAt (uFunc θ) (PForm θ (γ t).1) (γ t).1 :=
    deriv_uFunc_eq hθ s₁ _ hq.1 ▸ (analyticOnNhd_uFunc hθ s₁ _ hq.1).differentiableAt.hasDerivAt
  have hs : HasDerivAt (sFunc θ) (SForm θ (γ t).2) (γ t).2 :=
    deriv_sFunc_eq hθ s₂ _ hq.2 ▸ (analyticOnNhd_sFunc hθ s₂ _ hq.2).differentiableAt.hasDerivAt
  have hγ1 : HasDerivAt (fun s ↦ (γ s).1) (hamVecField θ (γ t)).1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ
  have hγ2 : HasDerivAt (fun s ↦ (γ s).2) (hamVecField θ (γ t)).2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ
  exact ((hu.comp t hγ1).add (hs.comp t hγ2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Along any Hamiltonian trajectory `γ` inside an open quadrant `quadrant s₁ s₂`, `REval θ (γ t)`
equals `(θ.alpha + 1) * (γ t).1 * (γ t).2 * xi2Eval θ (γ t).2 * xi3Eval θ (γ t).1` times the
derivative of `s ↦ PhiForm θ (γ s)` at `t`. -/
theorem R_on_ham_flow {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₁ s₂ : Bool}
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t, HasDerivAt γ (hamVecField θ (γ t)) t)
    (hq : ∀ t, γ t ∈ quadrant s₁ s₂) (t : ℝ) :
    REval θ (γ t) =
      (θ.alpha + 1) * (γ t).1 * (γ t).2 * xi2Eval θ (γ t).2 * xi3Eval θ (γ t).1 *
        deriv (fun s ↦ PhiForm θ (γ s)) t := by
  rw [(hasDerivAt_PhiForm_ham_flow hθ (hγ t) (hq t)).deriv]
  have hf_ne : (γ t).1 ≠ 0 := fst_ne_zero_of_mem_quadrant (hq t)
  have hg_ne : (γ t).2 ≠ 0 := snd_ne_zero_of_mem_quadrant (hq t)
  have hα_ne : θ.alpha + 1 ≠ 0 := by linarith [hθ.2.2.2]
  have hxi2_ne : xi2Eval θ (γ t).2 ≠ 0 := (xi2Eval_pos hθ (γ t).2).ne'
  have hxi3_ne : xi3Eval θ (γ t).1 ≠ 0 := (xi3Eval_pos hθ (γ t).1).ne'
  rw [PForm_eq_piEval hθ (γ t).1 hf_ne, SForm_eq_sigmaEval hθ (γ t).2 hg_ne,
    REval_def, RPoly_def, hamVecField_def]
  simp only [map_sub, map_mul, map_neg, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_piPoly, eval_sigmaPoly, eval_xi2Poly, eval_xi3Poly]
  field_simp
  ring

private theorem rho_ne_zero_of_mem_quadrant {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {s₁ s₂ : Bool} {z : ℝ × ℝ} (hz : z ∈ quadrant s₁ s₂) :
    (θ.alpha + 1) * z.1 * z.2 * xi2Eval θ z.2 * xi3Eval θ z.1 ≠ 0 := by
  have hα : θ.alpha + 1 ≠ 0 := by linarith [hθ.2.2.2]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hα (fst_ne_zero_of_mem_quadrant hz))
        (snd_ne_zero_of_mem_quadrant hz))
      (xi2Eval_pos hθ z.2).ne')
    (xi3Eval_pos hθ z.1).ne'

/-- Along any real-analytic Hamiltonian trajectory `γ` in `quadrant s₁ s₂`, the vanishing order
of `REval θ ∘ γ` at any `t` equals the vanishing order of `deriv (PhiForm θ ∘ γ)` at `t`. -/
theorem analyticOrderNatAt_REval_eq_deriv_PhiForm {θ : ChargeParams ℝ}
    (hθ : IsAdmissible θ) {s₁ s₂ : Bool} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (hamVecField θ (γ t)) t)
    (hq : ∀ t, γ t ∈ quadrant s₁ s₂)
    (hγ_an : AnalyticOnNhd ℝ γ Set.univ) (t : ℝ) :
    analyticOrderNatAt (fun s ↦ REval θ (γ s)) t =
      analyticOrderNatAt (deriv (fun s ↦ PhiForm θ (γ s))) t := by
  let ρ : ℝ → ℝ := fun s ↦
    (θ.alpha + 1) * (γ s).1 * (γ s).2 * xi2Eval θ (γ s).2 * xi3Eval θ (γ s).1
  let h : ℝ → ℝ := fun s ↦ PhiForm θ (γ s)
  have hγt : AnalyticAt ℝ γ t := hγ_an t trivial
  have hf_an : AnalyticAt ℝ (fun s ↦ (γ s).1) t := analyticAt_fst.comp_of_eq hγt rfl
  have hg_an : AnalyticAt ℝ (fun s ↦ (γ s).2) t := analyticAt_snd.comp_of_eq hγt rfl
  have hxi2_an : AnalyticAt ℝ (fun s ↦ xi2Eval θ (γ s).2) t := by
    have heq : (fun s ↦ xi2Eval θ (γ s).2) =
        fun s ↦ ((θ.a - 1) * (γ s).2 - θ.zeta1) ^ 2 + θ.b ^ 2 * (γ s).2 ^ 2 := by
      ext s; exact xi2Eval_def θ (γ s).2
    rw [heq]; fun_prop
  have hxi3_an : AnalyticAt ℝ (fun s ↦ xi3Eval θ (γ s).1) t := by
    have heq : (fun s ↦ xi3Eval θ (γ s).1) =
        fun s ↦ ((θ.a - 1) * θ.zeta2 * (γ s).1 + θ.a * θ.zeta1) ^ 2 +
          θ.b ^ 2 * (θ.zeta2 * (γ s).1 + θ.zeta1) ^ 2 := by
      ext s; exact xi3Eval_def θ (γ s).1
    rw [heq]; fun_prop
  have hρ_an : AnalyticAt ℝ ρ t :=
    ((((analyticAt_const.mul hf_an).mul hg_an).mul hxi2_an).mul hxi3_an)
  have hh_an : AnalyticAt ℝ h t :=
    (analyticOnNhd_PhiForm hθ s₁ s₂ (γ t) (hq t)).comp_of_eq hγt rfl
  have hder_an : AnalyticAt ℝ (deriv h) t := hh_an.deriv
  have hfun : (fun s ↦ REval θ (γ s)) = ρ * deriv h := by
    ext s; exact R_on_ham_flow hθ hγ hq s
  have hρ0 : analyticOrderAt ρ t = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (rho_ne_zero_of_mem_quadrant hθ (hq t)))
  rw [analyticOrderNatAt, analyticOrderNatAt, hfun, analyticOrderAt_mul hρ_an hder_an, hρ0,
    zero_add]

/-! ### 4. Parity of odd-order zeros, saddle Hessian sign, and the four-contact lemma -/

private theorem map_RPoly {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (θ : ChargeParams K) :
    (RPoly θ).map φ = RPoly (θ.map φ) := by
  rw [RPoly_def, RPoly_def]
  simp only [map_sub, map_mul, map_neg, map_X, map_sigmaPoly, map_xi3Poly,
    map_piPoly, map_xi2Poly]
  rw [← pderiv_map, ← pderiv_map, map_QPoly]

private theorem eval_toComplex_real (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (P.map (algebraMap ℝ ℂ)) =
      ((MvPolynomial.eval ![z.1, z.2] P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private theorem mul3_pos_iff_even_add {x y w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    {m₁ m₂ : ℕ} {b : Prop} [Decidable b]
    (h1 : 0 < x ↔ Even m₁) (h2 : 0 < y ↔ ¬ b) (h3 : 0 < w ↔ Even m₂) :
    0 < x * y * w ↔ Even (m₁ + m₂ + if b then 1 else 0) := by
  have hm {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) : 0 < u * v ↔ (0 < u ↔ 0 < v) := by
    rcases lt_or_gt_of_ne hu with hun | hup <;> rcases lt_or_gt_of_ne hv with hvn | hvp
    · exact ⟨fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
        fun _ ↦ mul_pos_of_neg_of_neg hun hvn⟩
    · exact ⟨fun h ↦ absurd h (not_lt.mpr (mul_neg_of_neg_of_pos hun hvp).le),
        fun h ↦ absurd (h.mpr hvp) (not_lt.mpr hun.le)⟩
    · exact ⟨fun h ↦ absurd h (not_lt.mpr (mul_neg_of_pos_of_neg hup hvn).le),
        fun h ↦ absurd (h.mp hup) (not_lt.mpr hvn.le)⟩
    · exact ⟨fun _ ↦ ⟨fun _ ↦ hvp, fun _ ↦ hup⟩, fun _ ↦ mul_pos hup hvp⟩
  rw [hm (mul_ne_zero hx hy) hw, hm hx hy, h1, h2, h3]
  simp only [Nat.even_iff]
  by_cases hb : b <;> simp [hb] <;> omega

private theorem sign_change_iff_even_odd_zeros_Ioo {g : ℝ → ℝ}
    (hg_an : AnalyticOnNhd ℝ g Set.univ) (hne_zero : ∃ x : ℝ, g x ≠ 0) :
    ∀ (n : ℕ) (Z : Finset ℝ), Z.card = n → ∀ {u v : ℝ}, u < v → g u ≠ 0 → g v ≠ 0 →
      (↑Z : Set ℝ) = {w ∈ Set.Ioo u v | g w = 0} →
      (0 < g u * g v ↔ Even (Z.filter (fun w ↦ Odd (analyticOrderNatAt g w))).card) := by
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg_an x trivial).continuousAt
  have hord_ne_top : ∀ z : ℝ, analyticOrderAt g z ≠ ⊤ := fun z htop ↦ by
    obtain ⟨x₀, hx₀⟩ := hne_zero
    exact hx₀ (hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ trivial (analyticOrderAt_eq_top.mp htop) trivial)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Z hZ_card u v huv hgu hgv hZ_set
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hzZ⟩
    · simp only [Finset.filter_empty, Finset.card_empty, Nat.even_iff, Nat.zero_mod, iff_true]
      by_contra hle
      push Not at hle
      have hneg : g u * g v < 0 := lt_of_le_of_ne hle (mul_ne_zero hgu hgv)
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (g u) (g v) := by
        rw [Set.mem_uIcc]
        rcases lt_or_gt_of_ne hgu with hu_lt | hu_gt
        · exact Or.inl ⟨hu_lt.le, by nlinarith⟩
        · exact Or.inr ⟨by nlinarith, hu_gt.le⟩
      obtain ⟨w, hw_mem, hgw⟩ := intermediate_value_uIcc (a := u) (b := v) hg_cont.continuousOn
        h0_mem
      rw [Set.uIcc_of_le huv.le] at hw_mem
      have hwu : w ≠ u := fun h ↦ hgu (h ▸ hgw)
      have hwv : w ≠ v := fun h ↦ hgv (h ▸ hgw)
      have hw_in : w ∈ ({x ∈ Set.Ioo u v | g x = 0} : Set ℝ) :=
        ⟨⟨lt_of_le_of_ne hw_mem.1 hwu.symm, lt_of_le_of_ne hw_mem.2 hwv⟩, hgw⟩
      rw [← hZ_set] at hw_in
      simp at hw_in
    · have hz_in : z ∈ Set.Ioo u v ∧ g z = 0 := by
        have hmem : z ∈ (↑Z : Set ℝ) := hzZ
        rwa [hZ_set] at hmem
      cases h_ord : analyticOrderAt g z with
      | top => exact absurd h_ord (hord_ne_top z)
      | coe m =>
        have hm_eq : analyticOrderNatAt g z = m := by simp [analyticOrderNatAt, h_ord]
        obtain ⟨φ, hφ_an, hφ0, hev_φ⟩ := (hg_an z trivial).analyticOrderAt_eq_natCast.mp h_ord
        have hev_pos : ∀ᶠ x in 𝓝 z, 0 < φ x * φ z :=
          (hφ_an.continuousAt.mul continuousAt_const).eventually
            (Ioi_mem_nhds (mul_self_pos.mpr hφ0))
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hev_φ.and hev_pos)
        let δ := min (r / 2) (min ((z - u) / 2) ((v - z) / 2))
        have hδ : 0 < δ :=
          lt_min (half_pos hr)
            (lt_min (half_pos (sub_pos.mpr hz_in.1.1)) (half_pos (sub_pos.mpr hz_in.1.2)))
        have hδ_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
        have hu_lt : u < z - δ := by
          have : δ ≤ (z - u) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hz_in.1.1]
        have hv_gt : z + δ < v := by
          have : δ ≤ (v - z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith [hz_in.1.2]
        have hloc : ∀ x ∈ Set.Icc (z - δ) (z + δ),
            g x = (x - z) ^ m * φ x ∧ 0 < φ x * φ z := fun x hx ↦ by
          have hxb : x ∈ Metric.ball z r := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          simpa [smul_eq_mul] using hball hxb
        have hloc_ne : ∀ x ∈ Set.Icc (z - δ) (z + δ), x ≠ z → g x ≠ 0 := fun x hx hxz ↦ by
          obtain ⟨hgx, hφx⟩ := hloc x hx
          rw [hgx]
          exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hxz))
            (fun h0 ↦ by simp [h0] at hφx)
        have hgL_ne : g (z - δ) ≠ 0 := hloc_ne (z - δ) ⟨le_rfl, by linarith⟩ (by linarith)
        have hgR_ne : g (z + δ) ≠ 0 := hloc_ne (z + δ) ⟨by linarith, le_rfl⟩ (by linarith)
        let ZL := Z.filter (· < z)
        let ZR := Z.filter (z < ·)
        have hZL_card : ZL.card < n :=
          hZ_card ▸ Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z, hzZ, lt_irrefl z⟩)
        have hZR_card : ZR.card < n :=
          hZ_card ▸ Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨z, hzZ, lt_irrefl z⟩)
        have hZL_set : (↑ZL : Set ℝ) = {w ∈ Set.Ioo u (z - δ) | g w = 0} := by
          ext w; rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hZ_set]
          refine ⟨fun ⟨⟨⟨hwu, _⟩, hgw⟩, hwz⟩ ↦ ⟨⟨hwu, ?_⟩, hgw⟩,
            fun ⟨⟨hwu, hw_lt⟩, hgw⟩ ↦ ⟨⟨⟨hwu, by linarith⟩, hgw⟩, by linarith⟩⟩
          by_contra hge; push Not at hge; exact hloc_ne w ⟨hge, by linarith⟩ hwz.ne hgw
        have hZR_set : (↑ZR : Set ℝ) = {w ∈ Set.Ioo (z + δ) v | g w = 0} := by
          ext w; rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hZ_set]
          refine ⟨fun ⟨⟨⟨_, hwv⟩, hgw⟩, hwz⟩ ↦ ⟨⟨?_, hwv⟩, hgw⟩,
            fun ⟨⟨hw_gt, hwv⟩, hgw⟩ ↦ ⟨⟨⟨by linarith, hwv⟩, hgw⟩, by linarith⟩⟩
          by_contra hle; push Not at hle; exact hloc_ne w ⟨by linarith, hle⟩ hwz.ne' hgw
        have ihL := ih ZL.card hZL_card ZL rfl hu_lt hgu hgL_ne hZL_set
        have ihR := ih ZR.card hZR_card ZR rfl hv_gt hgR_ne hgv hZR_set
        obtain ⟨hgL_eq, hφL⟩ := hloc (z - δ) ⟨le_rfl, by linarith⟩
        obtain ⟨hgR_eq, hφR⟩ := hloc (z + δ) ⟨by linarith, le_rfl⟩
        have hφ_prod : 0 < φ (z - δ) * φ (z + δ) := by
          have h1 := mul_pos hφL hφR
          rw [show (φ (z - δ) * φ z) * (φ (z + δ) * φ z) =
            (φ (z - δ) * φ (z + δ)) * (φ z) ^ 2 by ring] at h1
          by_contra hle; push Not at hle; nlinarith [sq_nonneg (φ z)]
        have hmid_iff : 0 < g (z - δ) * g (z + δ) ↔ ¬ Odd (analyticOrderNatAt g z) := by
          rw [hm_eq, hgL_eq, hgR_eq, show z - δ - z = -δ by ring, show z + δ - z = δ by ring]
          have hδm : 0 < δ ^ m := pow_pos hδ m
          by_cases hm_odd : Odd m
          · rw [hm_odd.neg_pow, show -(δ ^ m) * φ (z - δ) * (δ ^ m * φ (z + δ)) =
                -(δ ^ m * δ ^ m * (φ (z - δ) * φ (z + δ))) by ring]
            exact ⟨fun hp ↦ absurd hp (not_lt.mpr
              (neg_nonpos.mpr (mul_pos (mul_pos hδm hδm) hφ_prod).le)),
              fun hno ↦ absurd hm_odd hno⟩
          · rw [(Nat.not_odd_iff_even.mp hm_odd).neg_pow,
              show δ ^ m * φ (z - δ) * (δ ^ m * φ (z + δ)) =
                δ ^ m * δ ^ m * (φ (z - δ) * φ (z + δ)) by ring]
            exact ⟨fun _ ↦ hm_odd, fun _ ↦ mul_pos (mul_pos hδm hδm) hφ_prod⟩
        let P : ℝ → Prop := fun w ↦ Odd (analyticOrderNatAt g w)
        classical
        have hcard_split :
            (Z.filter P).card =
              (ZL.filter P).card + (ZR.filter P).card + if P z then 1 else 0 := by
          have hdisj1 : Disjoint (ZL.filter P) (ZR.filter P) :=
            Finset.disjoint_left.mpr fun w hwL hwR ↦ by
              simp only [ZL, ZR, Finset.mem_filter] at hwL hwR; linarith [hwL.1.2, hwR.1.2]
          let Zrem : Finset ℝ := if P z then {z} else ∅
          have hdisj2 : Disjoint (ZL.filter P ∪ ZR.filter P) Zrem := by
            refine Finset.disjoint_left.mpr fun w hwU hwZ ↦ ?_
            simp only [Zrem] at hwZ; split_ifs at hwZ with hpz
            · rw [Finset.mem_singleton] at hwZ; subst hwZ; simp [ZL, ZR] at hwU
            · simp at hwZ
          have hunion : Z.filter P = (ZL.filter P ∪ ZR.filter P) ∪ Zrem := by
            ext w; simp only [ZL, ZR, Zrem, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun ⟨hwZ, hPw⟩ ↦ ?_, ?_⟩
            · rcases lt_trichotomy w z with hlt | rfl | hgt
              · exact Or.inl (Or.inl ⟨⟨hwZ, hlt⟩, hPw⟩)
              · right; simp [hPw]
              · exact Or.inl (Or.inr ⟨⟨hwZ, hgt⟩, hPw⟩)
            · rintro ((⟨⟨hwZ, _⟩, hPw⟩ | ⟨⟨hwZ, _⟩, hPw⟩) | hw_rem)
              · exact ⟨hwZ, hPw⟩
              · exact ⟨hwZ, hPw⟩
              · split_ifs at hw_rem with hpz
                · rw [Finset.mem_singleton] at hw_rem; subst hw_rem; exact ⟨hzZ, hpz⟩
                · simp at hw_rem
          rw [hunion, Finset.card_union_of_disjoint hdisj2,
            Finset.card_union_of_disjoint hdisj1,
            show Zrem.card = if P z then 1 else 0 by dsimp [Zrem]; split_ifs <;> simp]
        have hcomb := mul3_pos_iff_even_add (mul_ne_zero hgu hgL_ne)
          (mul_ne_zero hgL_ne hgR_ne) (mul_ne_zero hgR_ne hgv) ihL hmid_iff ihR
        have hsq_pos : 0 < (g (z - δ) * g (z + δ)) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero hgL_ne hgR_ne)
        have hsign_eq : 0 < g u * g v ↔
            0 < (g u * g (z - δ)) * (g (z - δ) * g (z + δ)) * (g (z + δ) * g v) := by
          rw [show (g u * g (z - δ)) * (g (z - δ) * g (z + δ)) * (g (z + δ) * g v) =
            (g u * g v) * (g (z - δ) * g (z + δ)) ^ 2 by ring]
          exact ⟨fun h ↦ mul_pos h hsq_pos, fun h ↦ by by_contra hle; push Not at hle; nlinarith⟩
        rw [hsign_eq, hcomb, hcard_split]

private theorem analyticOrderNatAt_periodic {g : ℝ → ℝ} {T : ℝ}
    (hg_an : AnalyticOnNhd ℝ g Set.univ) (hper : Function.Periodic g T) (t : ℝ) :
    analyticOrderNatAt g (t + T) = analyticOrderNatAt g t := by
  suffices analyticOrderAt g (t + T) = analyticOrderAt g t by simp [analyticOrderNatAt, this]
  have hsub_tend : Tendsto (fun s : ℝ ↦ s - T) (𝓝 (t + T)) (𝓝 t) := by
    simpa [Pi.sub_def] using
      ((continuous_id.sub (continuous_const (y := T))).continuousAt (x := t + T)).tendsto
  cases h_ord : analyticOrderAt g t with
  | top =>
    rw [analyticOrderAt_eq_top] at h_ord ⊢
    filter_upwards [hsub_tend.eventually h_ord] with s hs
    rw [show g s = g (s - T) by rw [← hper (s - T), sub_add_cancel], hs]
  | coe m =>
    obtain ⟨φ, hφ_an, hφ0, hev⟩ := (hg_an t trivial).analyticOrderAt_eq_natCast.mp h_ord
    refine (hg_an (t + T) trivial).analyticOrderAt_eq_natCast.mpr
      ⟨fun s ↦ φ (s - T), hφ_an.comp_of_eq (analyticAt_id.sub analyticAt_const) (by ring),
        by simpa using hφ0, ?_⟩
    filter_upwards [hsub_tend.eventually hev] with s hs
    rw [show g s = g (s - T) by rw [← hper (s - T), sub_add_cancel], hs,
      show s - T - t = s - (t + T) by ring]

private theorem finite_zeros_on_Icc {g : ℝ → ℝ} (hg_an : AnalyticOnNhd ℝ g Set.univ)
    (hne_zero : ∃ x : ℝ, g x ≠ 0) (a b : ℝ) :
    {t ∈ Set.Icc a b | g t = 0}.Finite := by
  have hisol : ∀ x : ℝ, ∃ r > 0, ∀ y ∈ Metric.ball x r, y ≠ x → g y ≠ 0 := fun x ↦ by
    rcases (hg_an x trivial).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · obtain ⟨x₀, hx₀⟩ := hne_zero
      exact absurd (hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isPreconnected_univ trivial h0 trivial) hx₀
    · exact Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
  choose r hr hball using hisol
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover (fun x : ℝ ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball) (fun x (_ : x ∈ Set.Icc a b) ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
  refine F.finite_toSet.subset fun y ⟨hy_Icc, hgy⟩ ↦ ?_
  obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF_cov hy_Icc)
  exact if heq : y = x then heq ▸ hxF else absurd hgy (hball x y hyx heq)

private theorem even_odd_order_zeros_Ico {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_an : AnalyticOnNhd ℝ g Set.univ) (hper : Function.Periodic g T)
    (hne_zero : ∃ x : ℝ, g x ≠ 0) {Z : Finset ℝ}
    (hZ : (↑Z : Set ℝ) = {t ∈ Set.Ico 0 T | g t = 0}) :
    Even (Z.filter (fun t ↦ Odd (analyticOrderNatAt g t))).card := by
  have hex_a : ∃ a ∈ Set.Ico 0 T, g a ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨x₀, hx₀⟩ := hne_zero
    have hmem : g x₀ ∈ Set.range g := ⟨x₀, rfl⟩
    rw [periodic_range_eq_image_Ico hT hper] at hmem
    obtain ⟨s, hs, hgs⟩ := hmem
    exact hx₀ (hgs ▸ hall s hs)
  obtain ⟨a, ha_mem, hga⟩ := hex_a
  have hfin_ab : {w ∈ Set.Ioo a (a + T) | g w = 0}.Finite :=
    (finite_zeros_on_Icc hg_an hne_zero a (a + T)).subset
      (fun w ⟨hw1, hw2⟩ ↦ ⟨Set.Ioo_subset_Icc_self hw1, hw2⟩)
  let Zab := hfin_ab.toFinset
  have hZab_set : (↑Zab : Set ℝ) = {w ∈ Set.Ioo a (a + T) | g w = 0} :=
    Set.Finite.coe_toFinset hfin_ab
  have hg_aT : g (a + T) = g a := hper a
  have heven_ab : Even (Zab.filter (fun w ↦ Odd (analyticOrderNatAt g w))).card := by
    have hiff := sign_change_iff_even_odd_zeros_Ioo hg_an hne_zero Zab.card Zab rfl
      (by linarith : a < a + T) hga (hg_aT ▸ hga) hZab_set
    exact hiff.mp (by rw [hg_aT]; exact mul_self_pos.mpr hga)
  let P : ℝ → Prop := fun t ↦ Odd (analyticOrderNatAt g t)
  have hcard_eq : (Z.filter P).card = (Zab.filter P).card := by
    refine Finset.card_bij (fun t _ ↦ if t < a then t + T else t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      have ht_in : t ∈ Set.Ico 0 T ∧ g t = 0 := by
        have hmem : t ∈ (↑Z : Set ℝ) := ht.1
        rwa [hZ] at hmem
      have hta : t ≠ a := fun h ↦ hga (h ▸ ht_in.2)
      split_ifs with hlt
      · refine ⟨(Set.Finite.mem_toFinset hfin_ab).mpr ⟨⟨by linarith [ht_in.1.1, ha_mem.2],
          by linarith⟩, by rw [hper t, ht_in.2]⟩, ?_⟩
        dsimp [P] at ht ⊢
        rw [analyticOrderNatAt_periodic hg_an hper t]
        exact ht.2
      · have hgt_a : a < t := lt_of_le_of_ne (not_lt.mp hlt) hta.symm
        exact ⟨(Set.Finite.mem_toFinset hfin_ab).mpr ⟨⟨hgt_a, by linarith [ht_in.1.2, ha_mem.1]⟩,
          ht_in.2⟩, ht.2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁ ∈ Set.Ico 0 T := by
        have hmem : t₁ ∈ (↑Z : Set ℝ) := (Finset.mem_filter.mp ht₁).1
        rw [hZ] at hmem; exact hmem.1
      have h2 : t₂ ∈ Set.Ico 0 T := by
        have hmem : t₂ ∈ (↑Z : Set ℝ) := (Finset.mem_filter.mp ht₂).1
        rw [hZ] at hmem; exact hmem.1
      split_ifs at heq with hc1 hc2 hc2
      · linarith
      · linarith [h1.1, h2.2]
      · linarith [h2.1, h1.2]
      · exact heq
    · intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨⟨hwa, hw_aT⟩, hgw⟩ := (Set.Finite.mem_toFinset hfin_ab).mp hw.1
      by_cases hwT : w < T
      · refine ⟨w, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have hwZ : w ∈ Z := by
            rw [← Finset.mem_coe, hZ]
            exact ⟨⟨by linarith [ha_mem.1], hwT⟩, hgw⟩
          exact ⟨hwZ, hw.2⟩
        · split_ifs with hlt
          · linarith
          · rfl
      · push Not at hwT
        refine ⟨w - T, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have hgw_sub : g (w - T) = 0 := by
            have hsub := hper (w - T)
            rw [sub_add_cancel] at hsub
            exact hsub.symm.trans hgw
          have hwZ : w - T ∈ Z := by
            rw [← Finset.mem_coe, hZ]
            exact ⟨⟨by linarith, by linarith [ha_mem.2]⟩, hgw_sub⟩
          refine ⟨hwZ, ?_⟩
          dsimp [P] at hw ⊢
          have hord := analyticOrderNatAt_periodic hg_an hper (w - T)
          rw [sub_add_cancel] at hord
          exact hord ▸ hw.2
        · split_ifs with hlt
          · ring
          · linarith [ha_mem.2]
  rwa [hcard_eq]

private theorem deriv_deriv_PhiForm_at_saddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (s₁ s₂ : Bool) {γ : ℝ → ℝ × ℝ}
    (hγ0 : γ 0 = (saddleF θ s₁, saddleG θ s₂))
    (hγ : ∀ t, HasDerivAt γ (hamVecField θ (γ t)) t)
    (hq : ∀ t, γ t ∈ quadrant s₁ s₂)
    (hγ_an : AnalyticOnNhd ℝ γ Set.univ) :
    deriv (deriv (fun s ↦ PhiForm θ (γ s))) 0 =
      deriv (deriv (uFunc θ)) (saddleF θ s₁) * (deriv γ 0).1 ^ 2 +
        deriv (deriv (sFunc θ)) (saddleG θ s₂) * (deriv γ 0).2 ^ 2 := by
  let f₀ := saddleF θ s₁
  let g₀ := saddleG θ s₂
  have hf₀ : f₀ ∈ quadrantInterval s₁ := saddleF_mem_quadrantInterval hθ s₁
  have hg₀ : g₀ ∈ quadrantInterval s₂ := saddleG_mem_quadrantInterval hθ s₂
  have hγ0_fst : (γ 0).1 = f₀ := congr_arg Prod.fst hγ0
  have hγ0_snd : (γ 0).2 = g₀ := congr_arg Prod.snd hγ0
  have hdγ0 : deriv γ 0 = hamVecField θ (γ 0) := (hγ 0).deriv
  have hder_eq : deriv (fun s ↦ PhiForm θ (γ s)) =
      fun t ↦ deriv (uFunc θ) (γ t).1 * (hamVecField θ (γ t)).1 +
        deriv (sFunc θ) (γ t).2 * (hamVecField θ (γ t)).2 := by
    ext t
    rw [(hasDerivAt_PhiForm_ham_flow hθ (hγ t) (hq t)).deriv,
      deriv_uFunc_eq hθ s₁ _ (hq t).1, deriv_sFunc_eq hθ s₂ _ (hq t).2]
  rw [hder_eq]
  have hu' : HasDerivAt (deriv (uFunc θ)) (deriv (deriv (uFunc θ)) f₀) (γ 0).1 :=
    hγ0_fst.symm ▸ (analyticOnNhd_uFunc hθ s₁ f₀ hf₀).deriv.differentiableAt.hasDerivAt
  have hs' : HasDerivAt (deriv (sFunc θ)) (deriv (deriv (sFunc θ)) g₀) (γ 0).2 :=
    hγ0_snd.symm ▸ (analyticOnNhd_sFunc hθ s₂ g₀ hg₀).deriv.differentiableAt.hasDerivAt
  have hγ1 : HasDerivAt (fun t ↦ (γ t).1) (deriv γ 0).1 0 := by
    rw [hdγ0]
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0 (hγ 0)
  have hγ2 : HasDerivAt (fun t ↦ (γ t).2) (deriv γ 0).2 0 := by
    rw [hdγ0]
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0 (hγ 0)
  have hu'_comp : HasDerivAt (fun t ↦ deriv (uFunc θ) (γ t).1)
      (deriv (deriv (uFunc θ)) f₀ * (deriv γ 0).1) 0 :=
    (hu'.comp 0 hγ1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hs'_comp : HasDerivAt (fun t ↦ deriv (sFunc θ) (γ t).2)
      (deriv (deriv (sFunc θ)) g₀ * (deriv γ 0).2) 0 :=
    (hs'.comp 0 hγ2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hv_an : AnalyticAt ℝ (fun t ↦ hamVecField θ (γ t)) 0 :=
    (analyticOnNhd_hamVecField θ (γ 0) trivial).comp_of_eq (hγ_an 0 trivial) rfl
  have hv1 : DifferentiableAt ℝ (fun t ↦ (hamVecField θ (γ t)).1) 0 :=
    (analyticAt_fst.comp_of_eq hv_an rfl).differentiableAt
  have hv2 : DifferentiableAt ℝ (fun t ↦ (hamVecField θ (γ t)).2) 0 :=
    (analyticAt_snd.comp_of_eq hv_an rfl).differentiableAt
  have hdu0 : deriv (uFunc θ) (γ 0).1 = 0 := by
    rw [hγ0_fst, deriv_uFunc_eq hθ s₁ f₀ hf₀, PForm_saddleF hθ s₁]
  have hds0 : deriv (sFunc θ) (γ 0).2 = 0 := by
    rw [hγ0_snd, deriv_sFunc_eq hθ s₂ g₀ hg₀, SForm_saddleG hθ s₂]
  have hsum : HasDerivAt
      (fun t ↦ deriv (uFunc θ) (γ t).1 * (hamVecField θ (γ t)).1 +
        deriv (sFunc θ) (γ t).2 * (hamVecField θ (γ t)).2)
      ((deriv (deriv (uFunc θ)) f₀ * (deriv γ 0).1 * (hamVecField θ (γ 0)).1 +
          deriv (uFunc θ) (γ 0).1 * deriv (fun t ↦ (hamVecField θ (γ t)).1) 0) +
        (deriv (deriv (sFunc θ)) g₀ * (deriv γ 0).2 * (hamVecField θ (γ 0)).2 +
          deriv (sFunc θ) (γ 0).2 * deriv (fun t ↦ (hamVecField θ (γ t)).2) 0)) 0 :=
    ((hu'_comp.mul hv1.hasDerivAt).add (hs'_comp.mul hv2.hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hsum.deriv, hdu0, hds0, ← hdγ0]
  ring

private theorem not_forall_le_of_deriv_deriv_neg {h : ℝ → ℝ}
    (hh_an : AnalyticOnNhd ℝ h Set.univ) (hd0 : deriv h 0 = 0)
    (hdd_neg : deriv (deriv h) 0 < 0) :
    ¬ ∀ t : ℝ, h 0 ≤ h t := by
  intro hmin
  have hdd : HasDerivAt (deriv h) (deriv (deriv h) 0) 0 :=
    (hh_an 0 trivial).deriv.differentiableAt.hasDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hdd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hdd_neg)))
  have hanti : StrictAntiOn h (Set.Icc 0 (δ / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
      (continuous_iff_continuousAt.mpr fun t ↦ (hh_an t trivial).continuousAt).continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have hslope := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans (half_lt_self hδ)) ht.1
    simp only [zero_add, hd0, sub_zero, smul_eq_mul] at hslope
    have := mul_neg_of_pos_of_neg ht.1 hslope
    rwa [← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul] at this
  linarith [hanti ⟨le_rfl, (half_pos hδ).le⟩ ⟨(half_pos hδ).le, le_rfl⟩ (half_pos hδ), hmin (δ / 2)]

private theorem deriv_zero_of_Ioo_lt_or_gt {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic u T)
    (hside : (∀ t ∈ Set.Ioo 0 T, u t < u 0) ∨ (∀ t ∈ Set.Ioo 0 T, u 0 < u t)) :
    deriv u 0 = 0 := by
  have hmem := Ioo_mem_nhds (by linarith : -(T / 2) < 0) (half_pos hT)
  rcases hside with hlt | hgt
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.mono hmem fun t ht ↦ ?_)
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact (hper t ▸ hlt (t + T) ⟨by linarith [ht.1], by linarith⟩).le
    · exact le_rfl
    · exact (hlt t ⟨h, by linarith [ht.2]⟩).le
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.mono hmem fun t ht ↦ ?_)
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact (hper t ▸ hgt (t + T) ⟨by linarith [ht.1], by linarith⟩).le
    · exact le_rfl
    · exact (hgt t ⟨h, by linarith [ht.2]⟩).le

private theorem exists_global_min_Ico {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h T) :
    ∃ t₀ ∈ Set.Ico 0 T, (∀ s : ℝ, h t₀ ≤ h s) ∧ deriv h t₀ = 0 := by
  obtain ⟨t_raw, ht_raw, hmin_Icc⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT.le⟩ hh_cont.continuousOn
  let t₀ : ℝ := if t_raw = T then 0 else t_raw
  have ht₀_Ico : t₀ ∈ Set.Ico 0 T := by
    dsimp [t₀]; split_ifs with heq
    exacts [⟨le_rfl, hT⟩, ⟨ht_raw.1, lt_of_le_of_ne ht_raw.2 heq⟩]
  have hval : h t₀ = h t_raw := by
    dsimp [t₀]; split_ifs with heq
    · rw [heq, ← zero_add T, hh_per 0]
    · rfl
  have hmin_all : ∀ s : ℝ, h t₀ ≤ h s := fun s ↦ by
    have hmem : h s ∈ Set.range h := ⟨s, rfl⟩
    rw [periodic_range_eq_image_Ico hT hh_per] at hmem
    obtain ⟨u, hu, hus⟩ := hmem
    exact hus ▸ hval.symm ▸ hmin_Icc (Set.Ico_subset_Icc_self hu)
  exact ⟨t₀, ht₀_Ico, hmin_all, IsLocalMin.deriv_eq_zero (Eventually.of_forall hmin_all)⟩

/-- **Four-contact lemma**: For admissible `θ`, if `QPoly θ.toComplex = RPoly θ.toComplex = 0`
has finitely many solutions in `(ℂ*)²` and `QGrad θ` is nowhere zero on `saddleOval θ s₁ s₂`,
then along the minimal-period periodic Hamiltonian parametrization `(γ, T)` of
`saddleOval θ s₁ s₂` with `γ 0 = (saddleF θ s₁, saddleG θ s₂)`, `PhiForm θ ∘ γ` is nonconstant,
its derivative has finitely many zeros in `[0, T)` (coinciding with the zeros of `REval θ ∘ γ`),
and the total vanishing order of `REval θ ∘ γ` over `[0, T)` is at least `4`. -/
theorem four_contacts_on_saddle_oval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hfin : {w : Fin 2 → ℂ | w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
      MvPolynomial.eval w (QPoly θ.toComplex) = 0 ∧
      MvPolynomial.eval w (RPoly θ.toComplex) = 0}.Finite)
    (s₁ s₂ : Bool) (hreg : ∀ z ∈ saddleOval θ s₁ s₂, QGrad θ z ≠ 0)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hγ0 : γ 0 = (saddleF θ s₁, saddleG θ s₂))
    (hγ : ∀ t, HasDerivAt γ (hamVecField θ (γ t)) t)
    (hγK : ∀ t, γ t ∈ contactCurveQuad θ s₁ s₂)
    (hper : ∀ t, γ (t + T) = γ t)
    (hinj : Set.InjOn γ (Set.Ico 0 T)) :
    (¬ ∃ c : ℝ, ∀ t : ℝ, PhiForm θ (γ t) = c) ∧
    ∃ Z : Finset ℝ,
      (↑Z : Set ℝ) = {t ∈ Set.Ico 0 T | deriv (fun s ↦ PhiForm θ (γ s)) t = 0} ∧
      (↑Z : Set ℝ) = {t ∈ Set.Ico 0 T | REval θ (γ t) = 0} ∧
      (∀ t ∈ Z, 1 ≤ analyticOrderNatAt (fun s ↦ REval θ (γ s)) t) ∧
      4 ≤ ∑ t ∈ Z, analyticOrderNatAt (fun s ↦ REval θ (γ s)) t := by
  have hq : ∀ t, γ t ∈ quadrant s₁ s₂ := fun t ↦ (mem_contactCurveQuad_iff.mp (hγK t)).1
  have hQ : ∀ t, QEval θ (γ t) = 0 := fun t ↦ (mem_contactCurveQuad_iff.mp (hγK t)).2
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hγO : ∀ t, γ t ∈ saddleOval θ s₁ s₂ := fun t ↦
    (isConnected_range hγ_cont).isPreconnected.subset_connectedComponentIn
      ⟨0, hγ0⟩ (Set.range_subset_iff.mpr hγK) ⟨t, rfl⟩
  have hγ_an : AnalyticOnNhd ℝ γ Set.univ :=
    analyticOnNhd_ham_flow hγ hQ (fun t ↦ QGrad_ne_zero_iff.mp (hreg (γ t) (hγO t)))
  have hγ_der_ne : ∀ t, deriv γ t ≠ 0 := fun t ↦ by
    rw [(hγ t).deriv]
    exact hamVecField_ne_zero_of_QGrad_ne_zero (hreg (γ t) (hγO t))
  let h : ℝ → ℝ := fun t ↦ PhiForm θ (γ t)
  have hh_an : AnalyticOnNhd ℝ h Set.univ := fun t _ ↦
    (analyticOnNhd_PhiForm hθ s₁ s₂ (γ t) (hq t)).comp_of_eq (hγ_an t trivial) rfl
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun t ↦ (hh_an t trivial).continuousAt
  have hh_per : Function.Periodic h T := fun t ↦ by dsimp [h]; rw [hper t]
  have hdh_an : AnalyticOnNhd ℝ (deriv h) Set.univ := fun t _ ↦ (hh_an t trivial).deriv
  have hdh_per : Function.Periodic (deriv h) T := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ h (s + T)) (deriv h (t + T)) t := by
      simpa [Function.comp_def] using
        (hh_an (t + T) trivial).differentiableAt.hasDerivAt.scomp t ((hasDerivAt_id t).add_const T)
    have hd2 : HasDerivAt (fun s ↦ h (s + T)) (deriv h t) t := by
      rw [show (fun s ↦ h (s + T)) = h from funext hh_per]
      exact (hh_an t trivial).differentiableAt.hasDerivAt
    exact hd1.unique hd2
  -- Step 1: `h = PhiForm θ ∘ γ` is nonconstant by `hfin`.
  have hh_nonconst : ¬ ∃ c : ℝ, ∀ t : ℝ, h t = c := by
    rintro ⟨c, hc⟩
    have hdh_zero : ∀ t, deriv h t = 0 := fun t ↦ by
      rw [show h = fun _ ↦ c from funext hc, deriv_const]
    have hR_zero : ∀ t, REval θ (γ t) = 0 := fun t ↦ by
      rw [R_on_ham_flow hθ hγ hq t, hdh_zero t, mul_zero]
    let toC : ℝ × ℝ → (Fin 2 → ℂ) := fun z i ↦ ((![z.1, z.2] i : ℝ) : ℂ)
    have htoC_inj : Function.Injective toC := fun z₁ z₂ heq ↦
      Prod.ext (by simpa using Complex.ofReal_injective (congr_fun heq 0))
        (by simpa using Complex.ofReal_injective (congr_fun heq 1))
    have hinf : ((toC ∘ γ) '' Set.Ico 0 T).Infinite :=
      Set.Infinite.image (htoC_inj.comp_injOn hinj) (Set.Ico_infinite hT)
    refine hinf (hfin.subset ?_)
    rintro _ ⟨t, _, rfl⟩
    dsimp only [Function.comp_apply, toC]
    refine ⟨by simp [Complex.ofReal_eq_zero, fst_ne_zero_of_mem_quadrant (hq t)],
      by simp [Complex.ofReal_eq_zero, snd_ne_zero_of_mem_quadrant (hq t)], ?_, ?_⟩
    · rw [ChargeParams.toComplex_def, ← map_QPoly, eval_toComplex_real, ← QEval_def, hQ t,
        Complex.ofReal_zero]
    · rw [ChargeParams.toComplex_def, ← map_RPoly, eval_toComplex_real, ← REval_def, hR_zero t,
        Complex.ofReal_zero]
  refine ⟨hh_nonconst, ?_⟩
  -- Step 2: `deriv h` is not identically zero and has finitely many zeros in `[0, T)`.
  have hdh_ne_zero : ∃ t : ℝ, deriv h t ≠ 0 := by
    by_contra hall; push Not at hall
    exact hh_nonconst ⟨h 0, fun t ↦ isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun s _ ↦ (hh_an s trivial).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ hall s) trivial trivial⟩
  have hR_zero_iff : ∀ t, REval θ (γ t) = 0 ↔ deriv h t = 0 := fun t ↦ by
    rw [R_on_ham_flow hθ hγ hq t, mul_eq_zero]
    exact or_iff_right (rho_ne_zero_of_mem_quadrant hθ (hq t))
  have hfin_Ico : {t ∈ Set.Ico 0 T | deriv h t = 0}.Finite :=
    (finite_zeros_on_Icc hdh_an hdh_ne_zero 0 T).subset
      (fun t ⟨ht1, ht2⟩ ↦ ⟨Set.Ico_subset_Icc_self ht1, ht2⟩)
  let Z := hfin_Ico.toFinset
  have hZ_dh : (↑Z : Set ℝ) = {t ∈ Set.Ico 0 T | deriv h t = 0} :=
    Set.Finite.coe_toFinset hfin_Ico
  have hZ_R : (↑Z : Set ℝ) = {t ∈ Set.Ico 0 T | REval θ (γ t) = 0} := by
    rw [hZ_dh]; ext t; simp [hR_zero_iff]
  have hord_eq : ∀ t, analyticOrderNatAt (fun s ↦ REval θ (γ s)) t =
      analyticOrderNatAt (deriv h) t :=
    analyticOrderNatAt_REval_eq_deriv_PhiForm hθ hγ hq hγ_an
  have hord_pos : ∀ t ∈ Z, 1 ≤ analyticOrderNatAt (deriv h) t := by
    intro t ht
    have ht_zero : deriv h t = 0 := by
      have hmem : t ∈ (↑Z : Set ℝ) := ht
      rw [hZ_dh] at hmem; exact hmem.2
    cases h_ord : analyticOrderAt (deriv h) t with
    | top =>
      exfalso
      obtain ⟨x₀, hx₀⟩ := hdh_ne_zero
      exact hx₀ (hdh_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isPreconnected_univ trivial (analyticOrderAt_eq_top.mp h_ord) trivial)
    | coe m =>
      have hm_ne0 : m ≠ 0 := by
        rintro rfl
        rcases analyticOrderAt_eq_zero.mp h_ord with hnot | hne
        · exact hnot (hdh_an t trivial)
        · exact hne ht_zero
      simp only [analyticOrderNatAt, h_ord, ENat.toNat_natCast]
      omega
  refine ⟨Z, hZ_dh, hZ_R, fun t ht ↦ hord_eq t ▸ hord_pos t ht, ?_⟩
  -- Step 3: Saddle zero at `0`, distinct global min/max in `[0, T)`, and parity exclusion.
  have hd0 : deriv h 0 = 0 := by
    rw [(hasDerivAt_PhiForm_ham_flow hθ (hγ 0) (hq 0)).deriv,
      congr_arg Prod.fst hγ0, congr_arg Prod.snd hγ0,
      PForm_saddleF hθ s₁, SForm_saddleG hθ s₂, zero_mul, zero_mul, add_zero]
  have h0Z : (0 : ℝ) ∈ Z := by rw [← Finset.mem_coe, hZ_dh]; exact ⟨⟨le_rfl, hT⟩, hd0⟩
  obtain ⟨t_min, ht_min_Ico, hmin_all, hd_min⟩ := exists_global_min_Ico hT hh_cont hh_per
  obtain ⟨t_max, ht_max_Ico, hneg_min_all, _⟩ :=
    exists_global_min_Ico hT hh_cont.neg (fun t ↦ congr_arg Neg.neg (hh_per t))
  have hmax_all : ∀ s : ℝ, h s ≤ h t_max := fun s ↦ neg_le_neg_iff.mp (hneg_min_all s)
  have ht_min_Z : t_min ∈ Z := by rw [← Finset.mem_coe, hZ_dh]; exact ⟨ht_min_Ico, hd_min⟩
  have ht_max_Z : t_max ∈ Z := by
    rw [← Finset.mem_coe, hZ_dh]
    exact ⟨ht_max_Ico, IsLocalMax.deriv_eq_zero (Eventually.of_forall hmax_all)⟩
  have hlt_minmax : h t_min < h t_max :=
    lt_of_le_of_ne (hmin_all t_max) fun heq ↦
      hh_nonconst ⟨h t_min, fun s ↦ by linarith [hmin_all s, hmax_all s]⟩
  have ht_ne : t_min ≠ t_max := fun h_eq ↦ hlt_minmax.ne (congr_arg h h_eq)
  have heven_odd : Even (Z.filter (fun t ↦ Odd (analyticOrderNatAt (deriv h) t))).card :=
    even_odd_order_zeros_Ico hT hdh_an hdh_per hdh_ne_zero hZ_dh
  simp_rw [hord_eq]
  by_contra hlt4; push Not at hlt4
  have hsum_le3 : ∑ t ∈ Z, analyticOrderNatAt (deriv h) t ≤ 3 := by omega
  have hpair_sub : ({t_min, t_max} : Finset ℝ) ⊆ Z := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ht_min_Z
    · exact (Finset.mem_singleton.mp hx2) ▸ ht_max_Z
  have hcard_ge2 : 2 ≤ Z.card := Finset.card_pair ht_ne ▸ Finset.card_le_card hpair_sub
  have hcard_le3 : Z.card ≤ 3 :=
    calc Z.card = ∑ _t ∈ Z, 1 := by simp
      _ ≤ ∑ t ∈ Z, analyticOrderNatAt (deriv h) t := Finset.sum_le_sum hord_pos
      _ ≤ 3 := hsum_le3
  have hcard_eq2 : Z.card = 2 := by
    rcases (by omega : Z.card = 2 ∨ Z.card = 3) with hc2 | hc3
    · exact hc2
    · exfalso
      have hall1 : ∀ t ∈ Z, analyticOrderNatAt (deriv h) t = 1 := fun t ht ↦ by
        by_contra hne1
        have hge2 : 2 ≤ analyticOrderNatAt (deriv h) t := by have := hord_pos t ht; omega
        have herase : Z.card - 1 ≤ ∑ s ∈ Z.erase t, analyticOrderNatAt (deriv h) s :=
          calc Z.card - 1 = (Z.erase t).card := (Finset.card_erase_of_mem ht).symm
            _ = ∑ _s ∈ Z.erase t, 1 := by simp
            _ ≤ ∑ s ∈ Z.erase t, analyticOrderNatAt (deriv h) s :=
                Finset.sum_le_sum fun s hs ↦ hord_pos s (Finset.mem_of_mem_erase hs)
        have htot := Finset.add_sum_erase Z (fun s ↦ analyticOrderNatAt (deriv h) s) ht
        omega
      have hfilt : Z.filter (fun t ↦ Odd (analyticOrderNatAt (deriv h) t)) = Z :=
        Finset.filter_eq_self.mpr fun t ht ↦ by rw [hall1 t ht]; exact odd_one
      rw [hfilt, hc3, Nat.even_iff] at heven_odd
      omega
  have hZ_pair : Z = {t_min, t_max} :=
    (Finset.eq_of_subset_of_card_le hpair_sub
      (by rw [hcard_eq2, Finset.card_pair ht_ne])).symm
  have h0_cases : (0 : ℝ) = t_min ∨ (0 : ℝ) = t_max := by
    have h0_in := h0Z
    rwa [hZ_pair, Finset.mem_insert, Finset.mem_singleton] at h0_in
  have hh0_val : h 0 = saddleVal θ s₁ s₂ := by dsimp [h]; rw [hγ0]
  have hdd0 := deriv_deriv_PhiForm_at_saddle hθ s₁ s₂ hγ0 hγ hq hγ_an
  have hconn_arc : IsConnected (γ '' Set.Ioo 0 T) :=
    (isConnected_Ioo hT).image γ hγ_cont.continuousOn
  -- Step 4: Exclude both `0 = t_min` and `0 = t_max` via `SaddleSeparation` and `h''(0)`.
  rcases h0_cases with h0_min | h0_max
  · have hmin0 : ∀ s : ℝ, h 0 ≤ h s := fun s ↦ h0_min ▸ hmin_all s
    have hstrict_above : ∀ t ∈ Set.Ioo 0 T, saddleVal θ s₁ s₂ < h t := fun t ht ↦ by
      rw [← hh0_val]
      refine lt_of_le_of_ne (hmin0 t) fun heq ↦ ?_
      have htZ : t ∈ Z := by
        rw [← Finset.mem_coe, hZ_dh]
        exact ⟨⟨ht.1.le, ht.2⟩,
          IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s ↦ heq ▸ hmin0 s)⟩
      rw [hZ_pair, ← h0_min, Finset.mem_insert, Finset.mem_singleton] at htZ
      rcases htZ with rfl | rfl
      · exact lt_irrefl 0 ht.1
      · exact hlt_minmax.ne (h0_min ▸ heq)
    have hv1_zero : (deriv γ 0).1 = 0 := by
      have hd1 : deriv (fun t ↦ (γ t).1) 0 = (deriv γ 0).1 := by
        simpa [Function.comp_def] using ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0
          (hγ_an 0 trivial).differentiableAt.hasDerivAt).deriv
      rw [← hd1]
      refine deriv_zero_of_Ioo_lt_or_gt hT (fun t ↦ congr_arg Prod.fst (hper t)) ?_
      rcases connected_subset_leftAbove_or_rightAbove hθ s₁ s₂ hconn_arc
          (fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ⟨hq t, hstrict_above t ht⟩) with hL | hR
      · left; intro t ht; rw [congr_arg Prod.fst hγ0]
        exact ((mem_leftAbove_iff θ s₁ s₂ _).mp (hL ⟨t, ht, rfl⟩)).2.1
      · right; intro t ht; rw [congr_arg Prod.fst hγ0]
        exact ((mem_rightAbove_iff θ s₁ s₂ _).mp (hR ⟨t, ht, rfl⟩)).2.1
    have hv2_ne : (deriv γ 0).2 ≠ 0 := fun hv2 ↦ hγ_der_ne 0 (Prod.ext hv1_zero hv2)
    have hdd_neg : deriv (deriv h) 0 < 0 := by
      rw [hdd0, hv1_zero]
      nlinarith [second_deriv_sFunc_saddleG_neg hθ s₂, sq_pos_of_ne_zero hv2_ne]
    exact not_forall_le_of_deriv_deriv_neg hh_an hd0 hdd_neg hmin0
  · have hmax0 : ∀ s : ℝ, h s ≤ h 0 := fun s ↦ h0_max ▸ hmax_all s
    have hstrict_below : ∀ t ∈ Set.Ioo 0 T, h t < saddleVal θ s₁ s₂ := fun t ht ↦ by
      rw [← hh0_val]
      refine lt_of_le_of_ne (hmax0 t) fun heq ↦ ?_
      have htZ : t ∈ Z := by
        rw [← Finset.mem_coe, hZ_dh]
        exact ⟨⟨ht.1.le, ht.2⟩,
          IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s ↦ (hmax0 s).trans_eq heq.symm)⟩
      rw [hZ_pair, ← h0_max, Finset.mem_insert, Finset.mem_singleton] at htZ
      rcases htZ with rfl | rfl
      · exact hlt_minmax.ne (h0_max ▸ heq)
      · exact lt_irrefl 0 ht.1
    have hv2_zero : (deriv γ 0).2 = 0 := by
      have hd2 : deriv (fun t ↦ (γ t).2) 0 = (deriv γ 0).2 := by
        simpa [Function.comp_def] using ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0
          (hγ_an 0 trivial).differentiableAt.hasDerivAt).deriv
      rw [← hd2]
      refine deriv_zero_of_Ioo_lt_or_gt hT (fun t ↦ congr_arg Prod.snd (hper t)) ?_
      rcases connected_subset_belowSaddle_or_aboveSaddle hθ s₁ s₂ hconn_arc
          (fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ⟨hq t, hstrict_below t ht⟩) with hB | hA
      · left; intro t ht; rw [congr_arg Prod.snd hγ0]
        exact ((mem_belowSaddle_iff θ s₁ s₂ _).mp (hB ⟨t, ht, rfl⟩)).2.1
      · right; intro t ht; rw [congr_arg Prod.snd hγ0]
        exact ((mem_aboveSaddle_iff θ s₁ s₂ _).mp (hA ⟨t, ht, rfl⟩)).2.1
    have hv1_ne : (deriv γ 0).1 ≠ 0 := fun hv1 ↦ hγ_der_ne 0 (Prod.ext hv1 hv2_zero)
    have hdd_pos : 0 < deriv (deriv h) 0 := by
      rw [hdd0, hv2_zero]
      nlinarith [second_deriv_uFunc_saddleF_pos hθ s₁, sq_pos_of_ne_zero hv1_ne]
    have hneg_an : AnalyticOnNhd ℝ (-h) Set.univ := fun s hs ↦ (hh_an s hs).neg
    have hneg_d : deriv (-h) = -deriv h :=
      funext fun s ↦ ((hh_an s trivial).differentiableAt.hasDerivAt.neg).deriv
    exact not_forall_le_of_deriv_deriv_neg hneg_an
      (by rw [congr_fun hneg_d 0, Pi.neg_apply, hd0, neg_zero])
      (by rw [hneg_d, ((hh_an 0 trivial).deriv.differentiableAt.hasDerivAt.neg).deriv]; linarith)
      (fun t ↦ neg_le_neg (hmax0 t))

/-! ### 5. The four-solution proposition in every open quadrant -/

private theorem analyticOrderNatAt_ofReal {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) (hpos : 1 ≤ analyticOrderNatAt f t₀) :
    analyticOrderNatAt (fun t ↦ ((f t : ℝ) : ℂ)) t₀ = analyticOrderNatAt f t₀ := by
  cases h_ord : analyticOrderAt f t₀ with
  | top => simp [analyticOrderNatAt, h_ord] at hpos
  | coe m =>
    obtain ⟨φ, hφ_an, hφ0, hev⟩ := hf.analyticOrderAt_eq_natCast.mp h_ord
    let fC : ℝ → ℂ := fun t ↦ ((f t : ℝ) : ℂ)
    let φC : ℝ → ℂ := fun t ↦ ((φ t : ℝ) : ℂ)
    have hfC : AnalyticAt ℝ fC t₀ :=
      (Complex.ofRealCLM.analyticAt (f t₀)).comp_of_eq hf rfl
    have hφC : AnalyticAt ℝ φC t₀ :=
      (Complex.ofRealCLM.analyticAt (φ t₀)).comp_of_eq hφ_an rfl
    have hevC : ∀ᶠ t in 𝓝 t₀, fC t = (t - t₀) ^ m • φC t := by
      filter_upwards [hev] with t ht
      simp [fC, φC, ht, Complex.real_smul]
    have h_ordC : analyticOrderAt fC t₀ = (m : ℕ∞) :=
      hfC.analyticOrderAt_eq_natCast.mpr ⟨φC, hφC, Complex.ofReal_ne_zero.mpr hφ0, hevC⟩
    simp [analyticOrderNatAt, fC, h_ord, h_ordC]

/-- **Four-solution proposition**: For admissible real parameters `θ`, if
`QPoly θ.toComplex = RPoly θ.toComplex = 0` has finitely many solutions in `(ℂ*)²` and
`QGrad θ` is nowhere zero along `saddleOval θ s₁ s₂`, then in the open quadrant `quadrant s₁ s₂`
there is a finite set `S` of real common zeros of `QPoly θ.toComplex` and `RPoly θ.toComplex`
whose local intersection multiplicities sum to at least `4`. -/
theorem four_solutions_in_quadrant {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hfin : {w : Fin 2 → ℂ | w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
      MvPolynomial.eval w (QPoly θ.toComplex) = 0 ∧
      MvPolynomial.eval w (RPoly θ.toComplex) = 0}.Finite)
    (s₁ s₂ : Bool) (hreg : ∀ z ∈ saddleOval θ s₁ s₂, QGrad θ z ≠ 0) :
    ∃ S : Finset (ℝ × ℝ),
      (∀ z ∈ S, z ∈ quadrant s₁ s₂ ∧
        MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (QPoly θ.toComplex) = 0 ∧
        MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (RPoly θ.toComplex) = 0) ∧
      4 ≤ ∑ z ∈ S, localMult (QPoly θ.toComplex) (RPoly θ.toComplex)
        (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) := by
  obtain ⟨γ, T, hT, hγ0, hγ, hγK, hper, hinj, hγ_an, hγ_der_ne, hrange⟩ :=
    exists_periodic_oval_param hθ s₁ s₂ hreg
  have hγO : ∀ t, γ t ∈ saddleOval θ s₁ s₂ := fun t ↦ hrange ▸ Set.mem_range_self t
  obtain ⟨_, Z, _, hZ_R, hZ_ord_pos, hZ_sum⟩ :=
    four_contacts_on_saddle_oval hθ hfin s₁ s₂ hreg hT hγ0 hγ hγK hper hinj
  classical
  let S : Finset (ℝ × ℝ) := Z.image γ
  have hZ_sub : (↑Z : Set ℝ) ⊆ Set.Ico 0 T := by rw [hZ_R]; exact fun _ ht ↦ ht.1
  have hinj_Z : Set.InjOn γ (↑Z : Set ℝ) := hinj.mono hZ_sub
  refine ⟨S, ?_, ?_⟩
  · intro z hzS
    obtain ⟨t, htZ, rfl⟩ := Finset.mem_image.mp hzS
    have ht_R : REval θ (γ t) = 0 := by
      have hmem : t ∈ (↑Z : Set ℝ) := htZ
      rw [hZ_R] at hmem; exact hmem.2
    obtain ⟨hq_t, hQ_t⟩ := mem_contactCurveQuad_iff.mp (hγK t)
    refine ⟨hq_t, ?_, ?_⟩
    · rw [ChargeParams.toComplex_def, ← map_QPoly, eval_toComplex_real, ← QEval_def, hQ_t,
        Complex.ofReal_zero]
    · rw [ChargeParams.toComplex_def, ← map_RPoly, eval_toComplex_real, ← REval_def, ht_R,
        Complex.ofReal_zero]
  · rw [Finset.sum_image hinj_Z]
    refine hZ_sum.trans (Finset.sum_le_sum fun t htZ ↦ ?_)
    have hR_an : AnalyticAt ℝ (fun s ↦ REval θ (γ s)) t := by
      rw [funext fun s ↦ REval_def θ (γ s)]
      exact analyticAt_eval_mvPoly2_comp (RPoly θ)
        (analyticAt_fst.comp_of_eq (hγ_an t trivial) rfl)
        (analyticAt_snd.comp_of_eq (hγ_an t trivial) rfl)
    have hRC_eq :
        (fun s ↦ MvPolynomial.eval (fun i : Fin 2 ↦ ((![(γ s).1, (γ s).2] i : ℝ) : ℂ))
          (RPoly θ.toComplex)) =
        fun s ↦ ((REval θ (γ s) : ℝ) : ℂ) := by
      ext s
      rw [ChargeParams.toComplex_def, ← map_RPoly, eval_toComplex_real, ← REval_def]
    have hordC :
        analyticOrderNatAt
          (fun s ↦ MvPolynomial.eval (fun i : Fin 2 ↦ ((![(γ s).1, (γ s).2] i : ℝ) : ℂ))
            (RPoly θ.toComplex)) t =
          analyticOrderNatAt (fun s ↦ REval θ (γ s)) t := by
      rw [hRC_eq]
      exact analyticOrderNatAt_ofReal hR_an (hZ_ord_pos t htZ)
    have hQC_all : ∀ s : ℝ,
        MvPolynomial.eval (fun i : Fin 2 ↦ ((![(γ s).1, (γ s).2] i : ℝ) : ℂ))
          (QPoly θ.toComplex) = 0 := fun s ↦ by
      rw [ChargeParams.toComplex_def, ← map_QPoly, eval_toComplex_real, ← QEval_def,
        (mem_contactCurveQuad_iff.mp (hγK s)).2, Complex.ofReal_zero]
    have hgradC :
        MvPolynomial.eval (fun i : Fin 2 ↦ ((![(γ t).1, (γ t).2] i : ℝ) : ℂ))
          (pderiv 0 (QPoly θ.toComplex)) ≠ 0 ∨
        MvPolynomial.eval (fun i : Fin 2 ↦ ((![(γ t).1, (γ t).2] i : ℝ) : ℂ))
          (pderiv 1 (QPoly θ.toComplex)) ≠ 0 := by
      rcases QGrad_ne_zero_iff.mp (hreg (γ t) (hγO t)) with h0 | h1
      · left
        rw [ChargeParams.toComplex_def, ← map_QPoly, pderiv_map, eval_toComplex_real]
        exact Complex.ofReal_ne_zero.mpr h0
      · right
        rw [ChargeParams.toComplex_def, ← map_QPoly, pderiv_map, eval_toComplex_real]
        exact Complex.ofReal_ne_zero.mpr h1
    have hmult := (localMult_eq_analyticOrderNatAt (hQC_all t) hgradC (hγ_an t trivial) rfl
      (hγ_der_ne t) (Eventually.of_forall hQC_all) (hordC ▸ hZ_ord_pos t htZ)).2
    rw [hmult, hordC]

/-- Specialization of `four_solutions_in_quadrant` to generic admissible parameters
`θ.toComplex ∈ genericParams`. -/
theorem four_solutions_in_quadrant_of_genericParams {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) (s₁ s₂ : Bool) :
    ∃ S : Finset (ℝ × ℝ),
      (∀ z ∈ S, z ∈ quadrant s₁ s₂ ∧
        MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (QPoly θ.toComplex) = 0 ∧
        MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (RPoly θ.toComplex) = 0) ∧
      4 ≤ ∑ z ∈ S, localMult (QPoly θ.toComplex) (RPoly θ.toComplex)
        (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) :=
  four_solutions_in_quadrant hθ (genericity_G1 hgen) s₁ s₂ fun _z hz ↦
    have hzK := saddleOval_subset_contactCurveQuad θ s₁ s₂ hz
    genericity_G2 hθ hgen
      ⟨fst_ne_zero_of_mem_quadrant (mem_contactCurveQuad_iff.mp hzK).1,
        snd_ne_zero_of_mem_quadrant (mem_contactCurveQuad_iff.mp hzK).1⟩
      (mem_contactCurveQuad_iff.mp hzK).2

end Papers.arxiv_2607_28785

end
