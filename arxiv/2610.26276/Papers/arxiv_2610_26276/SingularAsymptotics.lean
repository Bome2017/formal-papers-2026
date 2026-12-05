module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, Tapio Helin, Sean Holman,
   Shubham R. Jathar, Jesse Railo, "Singular Stability Estimates for Passive Gamma Emission
   Tomography of Spent Nuclear Fuel", arXiv:2610.26276, https://arxiv.org/abs/2610.26276.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26276.SingularDecomp
public import Papers.arxiv_2610_26276.SingularFunctionals

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Non-Cancellation Coefficient, Ray Splitting, and Singular Limit Asymptotics

Formalizes the non-cancellation coefficient $F_m^{(a,f)}(\tau)$ (`eq:F_m_def`), the local
ray-splitting formula around a simple tangency, the trigonometric square-root coordinate expansion,
Proposition `prop:HR` (`prop_HR`) evaluating $\Phi_D[H]$ and $\Phi_N[H]$, the attenuation and
source jump formulas (`eq:Delta_a:ND`, `Article.tex:1826`), and the concrete Section 5 non-vacuity
and sign-discrepancy witness (`Article.tex:1767`) from `arXiv:2610.26276` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.nonCancelCoeff`
- `Papers.arxiv_2610_26276.RodGeometry.rayTransform_eq_split_near_simpleTangency`
- `Papers.arxiv_2610_26276.RodGeometry.prop_HR`
- `Papers.arxiv_2610_26276.RodGeometry.eq_a₀_add_phiN_div_of_phiD_ne_zero`
- `Papers.arxiv_2610_26276.RodGeometry.eq_source_of_simpleTangency`
- `RodGeometry.tendsto_neg_quarter_second_deriv_varphiPlus_add_varphiMinus`
- `Papers.arxiv_2610_26276.sample_prop_HR_and_sec5_sign_discrepancy`

## Source correspondence

- `Article.tex:1058-1075` (`\eqref{eq:F_m_def}`): `nonCancelCoeff`, `abs_nonCancelCoeff_le`.
- `Article.tex:956-1057`, `1130-1174` (`\label{prop:HR}`, `\eqref{eq:Delta_a:ND}`):
  `rayTransform_eq_split_near_simpleTangency`, `r_sq_sub_nProjReal_sq_mul_singSide`, `prop_HR`,
  `eq_a₀_add_phiN_div_of_phiD_ne_zero`.
- `Article.tex:1766-1772`, `1824-1828` (`\eqref{eq:num_lim_PhiN}`): `eq_source_of_simpleTangency`,
  `tendsto_neg_quarter_second_deriv_varphiPlus_add_varphiMinus`,
  `sample_prop_HR_and_sec5_sign_discrepancy`.

## Formalization Notes

- `Article.tex:1767` (`\eqref{eq:num_lim_PhiN}`): In `\eqref{eq:PhiN-def}` (`Article.tex:1103`),
  $\Phi_N[H]$ carries an outer minus sign, whereas Section 5 (`Article.tex:1767`) omits the outer
  minus sign and equates $\lim_{\gamma \to 0^+}\bigl(\frac{1}{4}\varphi_+''(\gamma) +
  \frac{1}{4\gamma}\varphi_-'(\gamma)\bigr)$ to $+\Phi_N[H]$. Both the genuine-carrier discrepancy
  witness (`sample_prop_HR_and_sec5_sign_discrepancy`, where $\Phi_N[H] > 0$ so
  $-\Phi_N[H] \ne \Phi_N[H]$) and the repaired identity with the restored minus sign
  (`tendsto_neg_quarter_second_deriv_varphiPlus_add_varphiMinus`) are formalized here; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_26276

open Filter InnerProductSpace MeasureTheory Real Set Topology

section CalculusHelpers

private lemma analyticAt_sqrt_pos {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ Real.sqrt a := by
  let g : ℝ → ℝ := fun x ↦ Real.sqrt a * (1 + (x / a - 1)) ^ (1 / 2 : ℝ)
  have hlin : AnalyticAt ℝ (fun x : ℝ ↦ x / a - 1) a :=
    (analyticAt_id.div_const).fun_sub analyticAt_const
  have hpow : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t) ^ (1 / 2 : ℝ)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 / 2 : ℝ))).analyticAt
  have hg : AnalyticAt ℝ g a :=
    analyticAt_const.fun_mul (hpow.comp_of_eq hlin (by rw [div_self ha.ne', sub_self]))
  refine hg.congr (Filter.Eventually.mono (isOpen_Ioi.eventually_mem ha) fun x hx ↦ ?_)
  have hquot : 0 ≤ 1 + (x / a - 1) := by
    rw [show 1 + (x / a - 1) = x / a by ring]; exact div_nonneg hx.le ha.le
  dsimp [g]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.mul_rpow ha.le hquot,
    show a * (1 + (x / a - 1)) = x by field_simp [ha.ne']; ring]

private lemma analyticAt_sinc_zero : AnalyticAt ℝ Real.sinc 0 := by
  rw [Real.sinc_eq_dslope]
  exact Real.analyticAt_sin.dslope 0

private lemma contDiffAt_two_of_analyticAt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ContDiffAt ℝ 2 f x :=
  hf.contDiffAt.of_le le_top

private lemma eventually_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hB_cd : ContDiffOn ℝ 2 f (Metric.ball x r) := hU_cd.mono hr_sub
  have hd : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ f y := fun y hy ↦
    (hB_cd.differentiableOn (by decide) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have h1 : ContDiffOn ℝ 1 (deriv f) (Metric.ball x r) :=
    hB_cd.deriv_of_isOpen Metric.isOpen_ball one_add_one_eq_two.le
  have hd2 : DifferentiableAt ℝ (deriv f) x :=
    (h1.differentiableOn one_ne_zero x (Metric.mem_ball_self hr_pos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  exact ⟨Filter.Eventually.mono (Metric.ball_mem_nhds x hr_pos) hd, hd2⟩

private lemma deriv_even_at_zero {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0)
    (heven : (fun u : ℝ ↦ f (-u)) =ᶠ[𝓝 (0 : ℝ)] f) : deriv f 0 = 0 := by
  have hd' : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by rw [neg_zero]; exact hd.hasDerivAt
  have hcomp : HasDerivAt (fun u : ℝ ↦ f (-u)) (deriv f 0 * -1) 0 :=
    hd'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : deriv (fun u : ℝ ↦ f (-u)) 0 = deriv f 0 := heven.deriv_eq
  rw [hcomp.deriv] at heq
  linarith

private lemma deriv_deriv_odd_at_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hodd : ∀ u : ℝ, f (-u) = -f u) : deriv (deriv f) 0 = 0 := by
  obtain ⟨hev_d, hd2⟩ := eventually_deriv_of_contDiffAt_two hf
  have hneg0 : Tendsto (fun u : ℝ ↦ -u) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have hneg_d : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (-u) := hneg0.eventually hev_d
  have heven_d : (fun u : ℝ ↦ deriv f (-u)) =ᶠ[𝓝 (0 : ℝ)] deriv f := by
    filter_upwards [hev_d, hneg_d] with u hu hnu
    have h1 : HasDerivAt (fun t : ℝ ↦ f (-t)) (deriv f (-u) * -1) u :=
      hnu.hasDerivAt.comp u (hasDerivAt_neg u)
    have h2 : HasDerivAt (fun t : ℝ ↦ -f t) (-deriv f u) u := hu.hasDerivAt.fun_neg
    have hfun : (fun t : ℝ ↦ f (-t)) = fun t ↦ -f t := funext hodd
    have hval := h1.deriv.symm.trans ((congrArg (fun g ↦ deriv g u) hfun).trans h2.deriv)
    linarith
  exact deriv_even_at_zero hd2 heven_d

private lemma deriv_mul_at_zero_of_zero {A B : ℝ → ℝ}
    (hA : DifferentiableAt ℝ A 0) (hB : DifferentiableAt ℝ B 0) (hB0 : B 0 = 0) :
    deriv (fun u ↦ A u * B u) 0 = A 0 * deriv B 0 := by
  rw [(hA.hasDerivAt.fun_mul hB.hasDerivAt).deriv, hB0, mul_zero, zero_add]

private lemma deriv_deriv_mul_at_zero_of_even_zero {A B : ℝ → ℝ}
    (hA : ContDiffAt ℝ 2 A 0) (hB : ContDiffAt ℝ 2 B 0)
    (hA1 : deriv A 0 = 0) (hB0 : B 0 = 0) :
    deriv (deriv (fun u ↦ A u * B u)) 0 = A 0 * deriv (deriv B) 0 := by
  obtain ⟨hevA, hdA2⟩ := eventually_deriv_of_contDiffAt_two hA
  obtain ⟨hevB, hdB2⟩ := eventually_deriv_of_contDiffAt_two hB
  have hev_prod : deriv (fun u ↦ A u * B u) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ deriv A u * B u + A u * deriv B u := by
    filter_upwards [hevA, hevB] with u huA huB
    exact (huA.hasDerivAt.fun_mul huB.hasDerivAt).deriv
  have hd_t1 : HasDerivAt (fun u ↦ deriv A u * B u) 0 0 :=
    (hdA2.hasDerivAt.fun_mul hevB.self_of_nhds.hasDerivAt).congr_deriv (by simp [hA1, hB0])
  have hd_t2 : HasDerivAt (fun u ↦ A u * deriv B u) (A 0 * deriv (deriv B) 0) 0 :=
    (hevA.self_of_nhds.hasDerivAt.fun_mul hdB2.hasDerivAt).congr_deriv (by simp [hA1])
  have hsum := ((hd_t1.fun_add hd_t2).congr_of_eventuallyEq hev_prod).deriv
  simpa using hsum

private lemma deriv_comp_at_zero_of_zero {g S : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g 0) (hS : DifferentiableAt ℝ S 0) (hS0 : S 0 = 0) :
    deriv (fun u ↦ g (S u)) 0 = deriv g 0 * deriv S 0 := by
  have hg' : DifferentiableAt ℝ g (S 0) := by rwa [hS0]
  have hcomp : HasDerivAt (fun u ↦ g (S u)) (deriv g (S 0) * deriv S 0) 0 :=
    hg'.hasDerivAt.comp 0 hS.hasDerivAt
  rw [hcomp.deriv, hS0]

private lemma deriv_deriv_comp_at_zero_of_odd {g S : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (hS : ContDiffAt ℝ 2 S 0)
    (hS0 : S 0 = 0) (hS2 : deriv (deriv S) 0 = 0) :
    deriv (deriv (fun u ↦ g (S u))) 0 = deriv (deriv g) 0 * (deriv S 0) ^ 2 := by
  obtain ⟨hev_g, hdg2⟩ := eventually_deriv_of_contDiffAt_two hg
  obtain ⟨hev_S, hdS2⟩ := eventually_deriv_of_contDiffAt_two hS
  have hcS : ContinuousAt S 0 := (hev_S.self_of_nhds).continuousAt
  have hev_gs : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (S u) :=
    hcS.eventually (by rwa [hS0])
  have hev_comp : deriv (fun u ↦ g (S u)) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ deriv g (S u) * deriv S u := by
    filter_upwards [hev_gs, hev_S] with u hug huS
    exact (hug.hasDerivAt.comp u huS.hasDerivAt).deriv
  have hdgS : HasDerivAt (fun u ↦ deriv g (S u)) (deriv (deriv g) 0 * deriv S 0) 0 := by
    have hdg2' : HasDerivAt (deriv g) (deriv (deriv g) 0) (S 0) := by
      rw [hS0]; exact hdg2.hasDerivAt
    exact hdg2'.comp 0 hev_S.self_of_nhds.hasDerivAt
  have hprod := (hdgS.fun_mul hdS2.hasDerivAt).congr_deriv (by
    rw [hS2, mul_zero, add_zero, mul_assoc, ← sq])
  exact (hprod.congr_of_eventuallyEq hev_comp).deriv

end CalculusHelpers

section NonCancellationAndSplitting

namespace RodGeometry
variable (G : RodGeometry)

/-- Non-cancellation coefficient $F_m^{(a,f)}(\tau) := f_m - (a_m - a_0)\,u_{\mathrm{tan}}[a,f]
(y_\tau, \theta_\tau)$ (`eq:F_m_def`) at a tangency $\tau = (\psi, \omega_0)$. -/
noncomputable def nonCancelCoeff (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (ψ ω₀ : ℝ) : ℝ :=
  fVec m - (aVec m - a₀) * G.tangentialTrace a₀ aVec fVec m ψ ω₀

/-- Function-level unfolding of `RodGeometry.nonCancelCoeff`. -/
theorem nonCancelCoeff_def (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) :
    G.nonCancelCoeff a₀ aVec fVec = fun m ψ ω₀ ↦
      fVec m - (aVec m - a₀) * G.tangentialTrace a₀ aVec fVec m ψ ω₀ := by rfl

/-- Pointwise evaluation of `RodGeometry.nonCancelCoeff`. -/
@[simp, grind =]
theorem nonCancelCoeff_apply (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.nonCancelCoeff a₀ aVec fVec m ψ ω₀ =
      fVec m - (aVec m - a₀) * G.tangentialTrace a₀ aVec fVec m ψ ω₀ := by rfl

/-- Exact ray-splitting formula near a simple tangency $\tau = (\psi, \omega_0) \in \mathcal{S}_m$
on the rod-intersecting side $|n_m(\psi, \omega)| < r$. -/
theorem rayTransform_eq_split_near_simpleTangency (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m) :
    ∃ δ₁ > 0, ∀ ω : ℝ, |ω - ω₀| < δ₁ → |G.nProjReal m ψ ω| < G.r →
      G.rayTransform X.a₀ aVec fVec ψ ω =
        G.rayTransform X.a₀ (Function.update aVec m X.a₀) (Function.update fVec m 0) ψ ω +
          Real.exp (-G.bgForwardAtten X.a₀ aVec m ψ ω₀ ω) *
            (fVec m * Real.exp (X.a₀ * Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2)) *
              (1 - Real.exp (-2 * aVec m * Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2))) /
                aVec m +
              G.bgBackwardTrace X.a₀ aVec fVec m ψ ω₀ ω *
                (Real.exp (-2 * (aVec m - X.a₀) *
                  Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2)) - 1)) := by
  classical
  obtain ⟨hτ_tan, hsimple⟩ := (G.coe_mem_simpleTangencySet_iff_not_tangent m ψ ω₀).mp hτ
  have hm := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ_tan
  have hin₀ := G.inner_outerPt_dirVec_neg_of_tangency m hm.1 hm.2
  let a' := Function.update aVec m X.a₀
  let f' := Function.update fVec m 0
  let S₀ := Finset.univ.filter fun j : Fin G.K ↦
    j ≠ m ∧ ¬(aVec j = X.a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω₀| < G.r
  let S_fwd := S₀.filter fun j ↦ G.tProjReal m ψ ω₀ < G.tProjReal j ψ ω₀
  let S_bwd := S₀.filter fun q ↦ G.tProjReal q ψ ω₀ < G.tProjReal m ψ ω₀
  have hne_m_t : ∀ j ∈ S₀, G.tProjReal j ψ ω₀ ≠ G.tProjReal m ψ ω₀ := fun j hj heq ↦ by
    have hj' := Finset.mem_filter.mp hj
    rcases G.boundaryExitParam_lt_entryParam_or hj'.2.1 hj'.2.2.2.le hm.1.le with h1 | h2
    · exact ((G.boundaryExitParam_lt_iff_tProjReal_lt hj'.2.1 hj'.2.2.2.le hm.1.le).mp h1).ne
        heq
    · exact ((G.boundaryExitParam_lt_iff_tProjReal_lt hj'.2.1.symm hm.1.le
        hj'.2.2.2.le).mp h2).ne heq.symm
  have hev_in : ∀ᶠ ω in 𝓝 ω₀, ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0 :=
    (Continuous.inner (𝕜 := ℝ) continuous_const
      (contDiff_dirVec (n := 0)).continuous).continuousAt.eventually (isOpen_Iio.mem_nhds hin₀)
  have hev_j : ∀ j : Fin G.K, j ≠ m → ∀ᶠ ω in 𝓝 ω₀,
      |G.nProjReal j ψ ω| ≠ G.r ∧ (|G.nProjReal j ψ ω| < G.r ↔ |G.nProjReal j ψ ω₀| < G.r) := by
    intro j hjm
    have hc : ContinuousAt (fun ω ↦ |G.nProjReal j ψ ω|) ω₀ :=
      (G.analyticAt_nProjReal_omega j ψ ω₀).continuousAt.abs
    rcases lt_or_gt_of_ne (hsimple j hjm) with hlt | hgt
    · filter_upwards [hc.eventually (isOpen_Iio.mem_nhds hlt)] with ω hω
      exact ⟨hω.ne, iff_of_true hω hlt⟩
    · filter_upwards [hc.eventually (isOpen_Ioi.mem_nhds hgt)] with ω hω
      exact ⟨hω.ne', iff_of_false hω.not_gt hgt.not_gt⟩
  have hev_ord : ∀ p q : Fin G.K, ∀ᶠ ω in 𝓝 ω₀,
      (p = m ∨ p ∈ S₀) → (q = m ∨ q ∈ S₀) →
        (G.tProjReal p ψ ω < G.tProjReal q ψ ω ↔
          G.tProjReal p ψ ω₀ < G.tProjReal q ψ ω₀) := by
    intro p q
    by_cases hpq : (p = m ∨ p ∈ S₀) ∧ (q = m ∨ q ∈ S₀) ∧ p ≠ q
    · have hnp : |G.nProjReal p ψ ω₀| ≤ G.r := hpq.1.elim
        (fun h ↦ h ▸ hm.1.le) (fun h ↦ (Finset.mem_filter.mp h).2.2.2.le)
      have hnq : |G.nProjReal q ψ ω₀| ≤ G.r := hpq.2.1.elim
        (fun h ↦ h ▸ hm.1.le) (fun h ↦ (Finset.mem_filter.mp h).2.2.2.le)
      have hcp := (G.analyticAt_tProjReal_omega p ψ ω₀).continuousAt
      have hcq := (G.analyticAt_tProjReal_omega q ψ ω₀).continuousAt
      rcases G.boundaryExitParam_lt_entryParam_or hpq.2.2 hnp hnq with h1 | h2
      · have hlt₀ := (G.boundaryExitParam_lt_iff_tProjReal_lt hpq.2.2 hnp hnq).mp h1
        filter_upwards [(hcq.sub hcp).eventually (lt_mem_nhds (sub_pos.mpr hlt₀))] with ω hω _ _
        exact iff_of_true (sub_pos.mp hω) hlt₀
      · have hgt₀ := (G.boundaryExitParam_lt_iff_tProjReal_lt hpq.2.2.symm hnq hnp).mp h2
        filter_upwards [(hcp.sub hcq).eventually (lt_mem_nhds (sub_pos.mpr hgt₀))] with ω hω _ _
        exact iff_of_false (sub_pos.mp hω).not_gt hgt₀.not_gt
    · exact Filter.Eventually.of_forall fun _ hp_in hq_in ↦ by
        have hp_eq_q : p = q := by by_contra hne; exact hpq ⟨hp_in, hq_in, hne⟩
        subst hp_eq_q; simp only [lt_self_iff_false]
  have hev_all : ∀ᶠ ω in 𝓝 ω₀,
      ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0 ∧
      (∀ j : Fin G.K, j ≠ m →
        |G.nProjReal j ψ ω| ≠ G.r ∧
        (|G.nProjReal j ψ ω| < G.r ↔ |G.nProjReal j ψ ω₀| < G.r)) ∧
      (∀ p q : Fin G.K, (p = m ∨ p ∈ S₀) → (q = m ∨ q ∈ S₀) →
        (G.tProjReal p ψ ω < G.tProjReal q ψ ω ↔
          G.tProjReal p ψ ω₀ < G.tProjReal q ψ ω₀)) := by
    have hev_j' : ∀ᶠ ω in 𝓝 ω₀, ∀ j : Fin G.K, j ≠ m →
        |G.nProjReal j ψ ω| ≠ G.r ∧
        (|G.nProjReal j ψ ω| < G.r ↔ |G.nProjReal j ψ ω₀| < G.r) := by
      rw [Filter.eventually_all]
      intro j
      by_cases hjm : j = m
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hjm h
      · filter_upwards [hev_j j hjm] with ω hω _; exact hω
    filter_upwards [hev_in, hev_j',
      Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr (hev_ord p)] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.mem_nhds_iff.mp hev_all
  refine ⟨δ₁, hδ₁_pos, fun ω hω_lt hnm ↦ ?_⟩
  obtain ⟨hin, hnj_all, hord⟩ := hball (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hω_lt))
  have ha'_ne : ∀ j : Fin G.K, a' j ≠ 0 := fun j ↦ by
    by_cases hjm : j = m
    · subst hjm; simpa [a'] using X.a₀_pos.ne'
    · simpa [a', hjm] using X.aVec_ne_zero hp j
  by_cases hm_triv : aVec m = X.a₀ ∧ fVec m = 0
  · have ha'_eq : Function.update aVec m X.a₀ = aVec := by
      ext j; by_cases hjm : j = m <;> simp [hjm, hm_triv.1]
    have hf'_eq : Function.update fVec m 0 = fVec := by
      ext j; by_cases hjm : j = m <;> simp [hjm, hm_triv.2]
    rw [ha'_eq, hf'_eq, hm_triv.1, hm_triv.2]
    simp [sub_self]
  · have hskip : ∀ j : Fin G.K, (aVec j = X.a₀ ∧ fVec j = 0) ∨ |G.nProjReal j ψ ω| ≠ G.r :=
      fun j ↦ if hjm : j = m then Or.inr (hjm ▸ hnm.ne) else Or.inr (hnj_all j hjm).1
    have hskip' : ∀ j : Fin G.K, (a' j = X.a₀ ∧ f' j = 0) ∨ |G.nProjReal j ψ ω| ≠ G.r :=
      fun j ↦ if hjm : j = m then Or.inl ⟨by simp [a', hjm], by simp [f', hjm]⟩
        else Or.inr (hnj_all j hjm).1
    let S := Finset.univ.filter fun j : Fin G.K ↦
      ¬(aVec j = X.a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω| < G.r
    let S' := Finset.univ.filter fun j : Fin G.K ↦
      ¬(a' j = X.a₀ ∧ f' j = 0) ∧ |G.nProjReal j ψ ω| < G.r
    have hS'_eq : S' = S₀ := by
      ext j; simp only [S', S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjm : j = m
      · subst hjm; simp [a', f']
      · simp only [a', f', Function.update_of_ne hjm, (hnj_all j hjm).2]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hjm, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hm_nS₀ : m ∉ S₀ := fun hmS₀ ↦ (Finset.mem_filter.mp hmS₀).2.1 rfl
    have hS_eq : S = insert m S₀ := by
      ext j; simp only [S, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjm : j = m
      · subst hjm; simp [hm_triv, hnm]
      · simp only [hjm, false_or, ne_eq, not_false_eq_true, true_and, (hnj_all j hjm).2]
    let s₀ := Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2)
    have hℓm : G.boundaryChordLen m ψ ω = 2 * s₀ := by rw [G.boundaryChordLen_apply]
    have htm_exit : G.boundaryExitParam m ψ ω = G.tProjReal m ψ ω + s₀ := by
      rw [G.boundaryExitParam_apply]
    let term : Fin G.K → ℝ := fun q ↦
      (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
        Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
          ∑ j ∈ S_fwd, (aVec j - X.a₀) * G.boundaryChordLen j ψ ω +
            ∑ j ∈ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
              (aVec j - X.a₀) * G.boundaryChordLen j ψ ω))
    have hD_fwd :
        ∑ j ∈ Finset.univ.filter (fun j : Fin G.K ↦ j ≠ m ∧ aVec j ≠ X.a₀ ∧
          |G.nProjReal j ψ ω₀| < G.r ∧ G.tProjReal m ψ ω₀ < G.tProjReal j ψ ω₀),
          (aVec j - X.a₀) * G.boundaryChordLen j ψ ω =
        ∑ j ∈ S_fwd, (aVec j - X.a₀) * G.boundaryChordLen j ψ ω := by
      let Sf := Finset.univ.filter (fun j : Fin G.K ↦ j ≠ m ∧ aVec j ≠ X.a₀ ∧
        |G.nProjReal j ψ ω₀| < G.r ∧ G.tProjReal m ψ ω₀ < G.tProjReal j ψ ω₀)
      have hsub : Sf ⊆ S_fwd := fun j hj ↦ by
        have hj' := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hj'.2.1, fun h ↦ hj'.2.2.1 h.1, hj'.2.2.2.1⟩, hj'.2.2.2.2⟩
      refine Finset.sum_subset hsub fun j hj hjn ↦ ?_
      have hj1 := Finset.mem_filter.mp hj
      have hj0 := Finset.mem_filter.mp hj1.1
      have hja : aVec j = X.a₀ := by
        by_contra hne
        exact hjn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0.2.1, hne, hj0.2.2.2, hj1.2⟩)
      simp [hja]
    have hfilt_fwd : ∀ q ∈ S_fwd,
        S₀.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω) =
          S_fwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀) := by
      intro q hq
      have hq_S₀ := (Finset.mem_filter.mp hq).1
      have hq_gt_m := (Finset.mem_filter.mp hq).2
      ext j; simp only [S_fwd, Finset.mem_filter]
      refine ⟨fun ⟨hjS₀, hlt⟩ ↦ ?_, fun ⟨⟨hjS₀, hm_j⟩, hlt₀⟩ ↦ ?_⟩
      · have hlt₀ := (hord q j (Or.inr hq_S₀) (Or.inr hjS₀)).mp hlt
        exact ⟨⟨hjS₀, hq_gt_m.trans hlt₀⟩, hlt₀⟩
      · exact ⟨hjS₀, (hord q j (Or.inr hq_S₀) (Or.inr hjS₀)).mpr hlt₀⟩
    have hfilt_fwd_S : ∀ q ∈ S_fwd,
        S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω) =
          S₀.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω) := by
      intro q hq
      have hq_S₀ := (Finset.mem_filter.mp hq).1
      have hq_gt_m := (Finset.mem_filter.mp hq).2
      rw [hS_eq]; ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hjm | hjS₀, hlt⟩
        · rw [hjm] at hlt
          have hqm := (hord q m (Or.inr hq_S₀) (Or.inl rfl)).mp hlt
          linarith
        · exact ⟨hjS₀, hlt⟩
      · rintro ⟨hjS₀, hlt⟩; exact ⟨Or.inr hjS₀, hlt⟩
    have hfilt_bwd : ∀ q ∈ S_bwd,
        S₀.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω) =
          S_fwd ∪ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀) := by
      intro q hq
      have hq_S₀ := (Finset.mem_filter.mp hq).1
      have hq_lt_m := (Finset.mem_filter.mp hq).2
      ext j; simp only [Finset.mem_union, Finset.mem_filter, S_fwd, S_bwd]
      constructor
      · rintro ⟨hjS₀, hlt⟩
        have hlt₀ := (hord q j (Or.inr hq_S₀) (Or.inr hjS₀)).mp hlt
        rcases lt_or_gt_of_ne (hne_m_t j hjS₀) with hj_lt | hm_lt
        · exact Or.inr ⟨⟨hjS₀, hj_lt⟩, hlt₀⟩
        · exact Or.inl ⟨hjS₀, hm_lt⟩
      · rintro (⟨hjS₀, hm_lt⟩ | ⟨⟨hjS₀, _⟩, hlt₀⟩)
        · exact ⟨hjS₀, (hord q j (Or.inr hq_S₀) (Or.inr hjS₀)).mpr (hq_lt_m.trans hm_lt)⟩
        · exact ⟨hjS₀, (hord q j (Or.inr hq_S₀) (Or.inr hjS₀)).mpr hlt₀⟩
    have hdisj_bwd : ∀ q ∈ S_bwd,
        Disjoint S_fwd (S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀)) := by
      intro q _
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).1).2
      linarith
    have hfilt_bwd_S : ∀ q ∈ S_bwd,
        S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω) =
          insert m (S₀.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω)) := by
      intro q hq
      have hq_S₀ := (Finset.mem_filter.mp hq).1
      have hq_lt_m := (Finset.mem_filter.mp hq).2
      rw [hS_eq]; ext j; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hjm | hjS₀, hlt⟩
        · exact Or.inl hjm
        · exact Or.inr ⟨hjS₀, hlt⟩
      · rintro (hjm | ⟨hjS₀, hlt⟩)
        · rw [hjm]
          exact ⟨Or.inl rfl, (hord q m (Or.inr hq_S₀) (Or.inl rfl)).mpr hq_lt_m⟩
        · exact ⟨Or.inr hjS₀, hlt⟩
    have hfilt_m_S : S.filter (fun j ↦ G.tProjReal m ψ ω < G.tProjReal j ψ ω) = S_fwd := by
      rw [hS_eq]; ext j; simp only [Finset.mem_filter, Finset.mem_insert, S_fwd]
      constructor
      · rintro ⟨hjm | hjS₀, hlt⟩
        · rw [hjm] at hlt; exact absurd hlt (lt_irrefl _)
        · exact ⟨hjS₀, (hord m j (Or.inl rfl) (Or.inr hjS₀)).mp hlt⟩
      · rintro ⟨hjS₀, hlt₀⟩
        exact ⟨Or.inr hjS₀, (hord m j (Or.inl rfl) (Or.inr hjS₀)).mpr hlt₀⟩
    have hS₀_part : ∀ g : Fin G.K → ℝ,
        ∑ q ∈ S₀, g q = ∑ q ∈ S_fwd, g q + ∑ q ∈ S_bwd, g q := fun g ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not S₀
        (fun q ↦ G.tProjReal m ψ ω₀ < G.tProjReal q ψ ω₀)]
      congr 1
      refine Finset.sum_congr (Finset.ext fun q ↦ ?_) (fun _ _ ↦ rfl)
      simp only [S_bwd, Finset.mem_filter, not_lt]
      exact ⟨fun ⟨hq, hle⟩ ↦ ⟨hq, lt_of_le_of_ne hle (hne_m_t q hq)⟩,
        fun ⟨hq, hlt⟩ ↦ ⟨hq, hlt.le⟩⟩
    have hR'_eq :
        G.rayTransform X.a₀ a' f' ψ ω =
          (∑ q ∈ S_fwd,
            (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
              Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
                ∑ j ∈ S'.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
                  (aVec j - X.a₀) * G.boundaryChordLen j ψ ω))) +
          Real.exp (-G.bgForwardAtten X.a₀ aVec m ψ ω₀ ω) *
            G.bgBackwardTrace X.a₀ aVec fVec m ψ ω₀ ω := by
      rw [G.rayTransform_eq_sum_of_ne_r X.a₀ ha'_ne hin hskip']
      change (∑ q ∈ S', _) = _
      have hS'_congr : ∀ q ∈ S',
          (f' q * (1 - Real.exp (-a' q * G.boundaryChordLen q ψ ω)) / a' q) *
            Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
              ∑ j ∈ S'.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
                (a' j - X.a₀) * G.boundaryChordLen j ψ ω)) =
          (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
            Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
              ∑ j ∈ S'.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
                (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) := by
        intro q hq
        rw [hS'_eq] at hq
        have hqm : q ≠ m := (Finset.mem_filter.mp hq).2.1
        dsimp only [a', f']
        rw [Function.update_of_ne hqm, Function.update_of_ne hqm]
        congr 2; congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_filter.mp hj
        rw [hS'_eq] at hj'
        have hjm : j ≠ m := (Finset.mem_filter.mp hj'.1).2.1
        rw [Function.update_of_ne hjm]
      rw [Finset.sum_congr rfl hS'_congr, hS'_eq, hS₀_part]
      congr 1
      rw [G.bgForwardAtten_apply, G.bgBackwardTrace_apply, hD_fwd]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [hfilt_bwd q hq, Finset.sum_union (hdisj_bwd q hq)]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      have hfilt_S₀ :
          ((Finset.univ.filter fun j : Fin G.K ↦ j ≠ m ∧ ¬(aVec j = X.a₀ ∧ fVec j = 0) ∧
            |G.nProjReal j ψ ω₀| < G.r).filter
            (fun j ↦ G.tProjReal j ψ ω₀ < G.tProjReal m ψ ω₀)).filter
            (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀) =
          S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀) := rfl
      rw [hfilt_S₀]; ring
    have hR_eq :
        G.rayTransform X.a₀ aVec fVec ψ ω =
          (∑ q ∈ S_fwd,
            (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
              Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
                ∑ j ∈ S'.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
                  (aVec j - X.a₀) * G.boundaryChordLen j ψ ω))) +
          Real.exp (-G.bgForwardAtten X.a₀ aVec m ψ ω₀ ω) *
            (fVec m * Real.exp (X.a₀ * s₀) * (1 - Real.exp (-2 * aVec m * s₀)) / aVec m +
              G.bgBackwardTrace X.a₀ aVec fVec m ψ ω₀ ω *
                Real.exp (-2 * (aVec m - X.a₀) * s₀)) := by
      rw [G.rayTransform_eq_sum_of_ne_r X.a₀ (X.aVec_ne_zero hp) hin hskip]
      change (∑ q ∈ S, _) = _
      rw [hS_eq, Finset.sum_insert hm_nS₀, hS₀_part]
      have hterm_m :
          (fVec m * (1 - Real.exp (-aVec m * G.boundaryChordLen m ψ ω)) / aVec m) *
            Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam m ψ ω) +
              ∑ j ∈ S.filter (fun j ↦ G.tProjReal m ψ ω < G.tProjReal j ψ ω),
                (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) =
          Real.exp (-G.bgForwardAtten X.a₀ aVec m ψ ω₀ ω) *
            (fVec m * Real.exp (X.a₀ * s₀) * (1 - Real.exp (-2 * aVec m * s₀)) / aVec m) := by
        rw [hfilt_m_S, G.bgForwardAtten_apply, hD_fwd, hℓm, htm_exit]
        have hexp :
            Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - (G.tProjReal m ψ ω + s₀)) +
              ∑ j ∈ S_fwd, (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) =
            Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.tProjReal m ψ ω) +
              ∑ j ∈ S_fwd, (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) *
              Real.exp (X.a₀ * s₀) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp, show -aVec m * (2 * s₀) = -2 * aVec m * s₀ by ring]
        ring
      have hsum_fwd :
          ∑ q ∈ S_fwd,
            (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
              Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
                ∑ j ∈ S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
                  (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) =
          ∑ q ∈ S_fwd,
            (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
              Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
                ∑ j ∈ S'.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
                  (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [hfilt_fwd_S q hq, hS'_eq]
      have hsum_bwd :
          ∑ q ∈ S_bwd,
            (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
              Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
                ∑ j ∈ S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
                  (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) =
          Real.exp (-G.bgForwardAtten X.a₀ aVec m ψ ω₀ ω) *
            (G.bgBackwardTrace X.a₀ aVec fVec m ψ ω₀ ω *
              Real.exp (-2 * (aVec m - X.a₀) * s₀)) := by
        rw [G.bgForwardAtten_apply, G.bgBackwardTrace_apply, hD_fwd]
        dsimp only
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [hfilt_bwd_S q hq, Finset.sum_insert (fun hm_in ↦
          hm_nS₀ (Finset.mem_filter.mp hm_in).1), hfilt_bwd q hq, Finset.sum_union (hdisj_bwd q hq),
          hℓm]
        have hfilt_S₀ :
            ((Finset.univ.filter fun j : Fin G.K ↦ j ≠ m ∧ ¬(aVec j = X.a₀ ∧ fVec j = 0) ∧
              |G.nProjReal j ψ ω₀| < G.r).filter
              (fun j ↦ G.tProjReal j ψ ω₀ < G.tProjReal m ψ ω₀)).filter
              (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀) =
            S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀) := rfl
        rw [hfilt_S₀]
        have hexp_eq :
            Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.tProjReal m ψ ω) +
              ∑ j ∈ S_fwd, (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) *
            ((fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
              Real.exp (-(X.a₀ * (G.tProjReal m ψ ω - G.boundaryExitParam q ψ ω) +
                ∑ j ∈ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
                  (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) *
              Real.exp (-2 * (aVec m - X.a₀) * s₀)) =
            (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
              (Real.exp (-(X.a₀ * (G.rayExitParam ψ ω - G.tProjReal m ψ ω) +
                ∑ j ∈ S_fwd, (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) *
              Real.exp (-(X.a₀ * (G.tProjReal m ψ ω - G.boundaryExitParam q ψ ω) +
                ∑ j ∈ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
                  (aVec j - X.a₀) * G.boundaryChordLen j ψ ω)) *
              Real.exp (-2 * (aVec m - X.a₀) * s₀)) := by ring
        rw [hexp_eq, ← Real.exp_add, ← Real.exp_add]
        congr 1; congr 1
        ring
      rw [hterm_m, hsum_fwd, hsum_bwd]
      ring
    rw [hR_eq, hR'_eq]
    ring

end RodGeometry
end NonCancellationAndSplitting

section TrigSqrtFactoringAndHR

namespace RodGeometry
variable (G : RodGeometry)

/-- Shifted normal-projection identity
$n_m(\psi, \omega_0 + \eta) = \epsilon_\tau r \cos\eta - t_m(\psi, \omega_0) \sin\eta$
at any tangency $\tau = (\psi, \omega_0) \in \mathcal{T}_m$. -/
theorem nProjReal_add (m : Fin G.K) {ψ ω₀ η : ℝ} (hn : |G.nProjReal m ψ ω₀| = G.r) :
    G.nProjReal m ψ (ω₀ + η) =
      G.singSide m ψ ω₀ * G.r * Real.cos η - G.tProjReal m ψ ω₀ * Real.sin η := by
  have h1 : ⟪perpVec (ω₀ + η), dirVec ω₀⟫_ℝ = -Real.sin η := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [perpVec_ofLp_zero, perpVec_ofLp_one, dirVec_ofLp_zero, dirVec_ofLp_one,
      Real.sin_add, Real.cos_add, RCLike.inner_apply, conj_trivial]
    linear_combination -Real.sin η * Real.cos_sq_add_sin_sq ω₀
  have h2 : ⟪perpVec (ω₀ + η), perpVec ω₀⟫_ℝ = Real.cos η := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [perpVec_ofLp_zero, perpVec_ofLp_one, Real.sin_add, Real.cos_add,
      RCLike.inner_apply, conj_trivial]
    linear_combination Real.cos η * Real.cos_sq_add_sin_sq ω₀
  rw [G.nProjReal_apply, G.centers_sub_outerPt_eq m ψ ω₀, inner_add_right, inner_smul_right,
    inner_smul_right, h1, h2, G.nProjReal_eq_singSide_mul_r m hn]
  ring

/-- Trigonometric `sinc`-factoring of the squared chord half-length along the singular side:
$r^2 - n_m(\psi, \omega_0 + \epsilon_\tau u^2)^2 = u^2 q(u^2)$. -/
theorem r_sq_sub_nProjReal_sq_mul_singSide (m : Fin G.K) {ψ ω₀ u : ℝ}
    (hn : |G.nProjReal m ψ ω₀| = G.r) :
    let L := G.tProjReal m ψ ω₀
    let q : ℝ → ℝ := fun t ↦
      Real.sinc t * (2 * G.r * L * Real.cos t + (G.r ^ 2 - L ^ 2) * Real.sin t)
    G.r ^ 2 - G.nProjReal m ψ (ω₀ + G.singSide m ψ ω₀ * u ^ 2) ^ 2 = u ^ 2 * q (u ^ 2) := by
  dsimp only
  have hε2 : G.singSide m ψ ω₀ ^ 2 = 1 := G.singSide_sq m ψ ω₀
  have hcos : Real.cos (G.singSide m ψ ω₀ * u ^ 2) = Real.cos (u ^ 2) := by
    rcases G.singSide_mem_pair m ψ ω₀ with h | h
    · rw [h, one_mul]
    · simp only [Set.mem_singleton_iff] at h; rw [h, neg_one_mul, Real.cos_neg]
  have hsin : Real.sin (G.singSide m ψ ω₀ * u ^ 2) =
      G.singSide m ψ ω₀ * Real.sin (u ^ 2) := by
    rcases G.singSide_mem_pair m ψ ω₀ with h | h
    · rw [h, one_mul, one_mul]
    · simp only [Set.mem_singleton_iff] at h; rw [h, neg_one_mul, Real.sin_neg, neg_one_mul]
  rw [G.nProjReal_add m hn, hcos, hsin]
  have hsq_n :
      (G.singSide m ψ ω₀ * G.r * Real.cos (u ^ 2) -
        G.tProjReal m ψ ω₀ * (G.singSide m ψ ω₀ * Real.sin (u ^ 2))) ^ 2 =
      (G.r * Real.cos (u ^ 2) - G.tProjReal m ψ ω₀ * Real.sin (u ^ 2)) ^ 2 := by
    rw [show G.singSide m ψ ω₀ * G.r * Real.cos (u ^ 2) -
        G.tProjReal m ψ ω₀ * (G.singSide m ψ ω₀ * Real.sin (u ^ 2)) =
        G.singSide m ψ ω₀ * (G.r * Real.cos (u ^ 2) - G.tProjReal m ψ ω₀ * Real.sin (u ^ 2))
        by ring, mul_pow, hε2, one_mul]
  have hsinc : u ^ 2 * Real.sinc (u ^ 2) = Real.sin (u ^ 2) := by
    by_cases hu : u ^ 2 = 0
    · simp [hu]
    · rw [Real.sinc_of_ne_zero hu, mul_div_cancel₀ _ hu]
  have htrig :
      G.r ^ 2 - (G.r * Real.cos (u ^ 2) - G.tProjReal m ψ ω₀ * Real.sin (u ^ 2)) ^ 2 =
      Real.sin (u ^ 2) * (2 * G.r * G.tProjReal m ψ ω₀ * Real.cos (u ^ 2) +
        (G.r ^ 2 - G.tProjReal m ψ ω₀ ^ 2) * Real.sin (u ^ 2)) := by
    have hcs := Real.cos_sq_add_sin_sq (u ^ 2)
    linear_combination -(G.r ^ 2) * hcs
  rw [hsq_n, htrig, ← hsinc]
  ring

/-- Local singularity expansion (`prop:HR`) for $H(\omega) := R_a f(\psi, \omega)$ around a simple
tangency $\tau = (\psi, \omega_0) \in \mathcal{S}_m$: establishes $H \in \mathcal{V}_\tau$,
exact formulas for $\Phi_D[H]$ (`eq:PhiD_H`) and $\Phi_N[H]$ (`eq:PhiN_H`), and the vanishing
non-intersecting limit. -/
theorem prop_HR (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m) :
    let H : ℝ → ℝ := G.rayTransform X.a₀ aVec fVec ψ
    G.InSingularSpace m ψ ω₀ H ∧
      G.phiD m ψ ω₀ H =
        Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) *
          G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ *
          Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
            (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) ∧
      G.phiN m ψ ω₀ H =
        (aVec m - X.a₀) * Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) * G.phiD m ψ ω₀ H ∧
      Tendsto (fun ω : ℝ ↦ Real.sqrt |ω - ω₀| * deriv H ω)
        (G.nonSingSideFilter m ψ ω₀) (𝓝 0) := by
  have hτ_tan := G.simpleTangencySet_subset_tangencySet m hτ
  have hm := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ_tan
  have hL_pos : 0 < G.tProjReal m ψ ω₀ := hm.2
  have ha_m_ne : aVec m ≠ 0 := X.aVec_ne_zero hp m
  let H : ℝ → ℝ := G.rayTransform X.a₀ aVec fVec ψ
  let G₀ : ℝ → ℝ :=
    G.rayTransform X.a₀ (Function.update aVec m X.a₀) (Function.update fVec m 0) ψ
  let D₀ : ℝ → ℝ := G.bgForwardAtten X.a₀ aVec m ψ ω₀
  let u₀ : ℝ → ℝ := G.bgBackwardTrace X.a₀ aVec fVec m ψ ω₀
  let L : ℝ := G.tProjReal m ψ ω₀
  let ε : ℝ := G.singSide m ψ ω₀
  have hε2 : ε ^ 2 = 1 := G.singSide_sq m ψ ω₀
  let q : ℝ → ℝ := fun t ↦
    Real.sinc t * (2 * G.r * L * Real.cos t + (G.r ^ 2 - L ^ 2) * Real.sin t)
  have hq_an : AnalyticAt ℝ q 0 :=
    analyticAt_sinc_zero.mul ((analyticAt_const.mul Real.analyticAt_cos).add
      (analyticAt_const.mul Real.analyticAt_sin))
  have hq₀ : q 0 = 2 * G.r * L := by simp [q]
  have hq₀_pos : 0 < q 0 := by rw [hq₀]; exact mul_pos (mul_pos two_pos G.r_pos) hL_pos
  let h : ℝ → ℝ := fun u ↦ Real.sqrt (q (u ^ 2))
  have hh_an : AnalyticAt ℝ h 0 :=
    (analyticAt_sqrt_pos hq₀_pos).comp_of_eq
      (hq_an.comp_of_eq (analyticAt_id.pow 2) (by simp)) (by simp)
  let Sfun : ℝ → ℝ := fun u ↦ u * h u
  have hS_an : AnalyticAt ℝ Sfun 0 := analyticAt_id.mul hh_an
  have hS_odd : ∀ u : ℝ, Sfun (-u) = -Sfun u := fun u ↦ by dsimp [Sfun, h]; ring_nf
  have hS0 : Sfun 0 = 0 := by simp [Sfun]
  have hh_diff : DifferentiableAt ℝ h 0 := hh_an.differentiableAt
  have hS_d1 : deriv Sfun 0 = Real.sqrt (2 * G.r * L) := by
    have hp1 : HasDerivAt (fun u : ℝ ↦ u * h u) (1 * h 0 + 0 * deriv h 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul hh_diff.hasDerivAt
    rw [hp1.deriv, one_mul, zero_mul, add_zero]
    dsimp [h]; rw [sq, mul_zero, hq₀]
  have hS_d2 : deriv (deriv Sfun) 0 = 0 :=
    deriv_deriv_odd_at_zero (contDiffAt_two_of_analyticAt hS_an) hS_odd
  let E : ℝ → ℝ := fun u ↦ Real.exp (-D₀ (ω₀ + ε * u ^ 2))
  let U : ℝ → ℝ := fun u ↦ u₀ (ω₀ + ε * u ^ 2)
  have hE_an : AnalyticAt ℝ E 0 := by
    have h1 : AnalyticAt ℝ (fun u : ℝ ↦ ω₀ + ε * u ^ 2) 0 :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
    exact (((G.analyticAt_bgForwardAtten X.a₀ aVec m ψ ω₀).comp_of_eq h1 (by simp)).fun_neg).rexp'
  have hU_an : AnalyticAt ℝ U 0 := by
    have h1 : AnalyticAt ℝ (fun u : ℝ ↦ ω₀ + ε * u ^ 2) 0 :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
    exact (G.analyticAt_bgBackwardTrace X.a₀ aVec fVec m ψ ω₀).comp_of_eq h1 (by simp)
  have hE0 : E 0 = Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
      (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) := by
    dsimp only [E, D₀]
    rw [sq, mul_zero, mul_zero, add_zero, G.bgForwardAtten_self X.a₀ aVec hτ]
  have hU0 : U 0 = G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ := by
    dsimp only [U, u₀]
    rw [sq, mul_zero, mul_zero, add_zero, G.bgBackwardTrace_self X hp hτ_tan]
  have hE_d1 : deriv E 0 = 0 :=
    deriv_even_at_zero hE_an.differentiableAt (Filter.Eventually.of_forall fun u ↦ by simp [E])
  have hU_d1 : deriv U 0 = 0 :=
    deriv_even_at_zero hU_an.differentiableAt (Filter.Eventually.of_forall fun u ↦ by simp [U])
  let M : ℝ → ℝ := fun s ↦
    fVec m * Real.exp (X.a₀ * s) * (1 - Real.exp (-2 * aVec m * s)) / aVec m
  let N : ℝ → ℝ := fun s ↦ Real.exp (-2 * (aVec m - X.a₀) * s) - 1
  have hM_an : AnalyticAt ℝ M 0 :=
    ((analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp')).mul
      (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).rexp'))).div_const
  have hN_an : AnalyticAt ℝ N 0 :=
    ((analyticAt_const.mul analyticAt_id).rexp').sub analyticAt_const
  have hM_eq : ∀ s : ℝ, M s =
      (fVec m / aVec m) * (Real.exp (X.a₀ * s) - Real.exp ((X.a₀ - 2 * aVec m) * s)) := by
    intro s; dsimp only [M]
    have hexp : Real.exp (X.a₀ * s) * Real.exp (-2 * aVec m * s) =
        Real.exp ((X.a₀ - 2 * aVec m) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc fVec m * Real.exp (X.a₀ * s) * (1 - Real.exp (-2 * aVec m * s)) / aVec m
        = (fVec m / aVec m) * (Real.exp (X.a₀ * s) -
            Real.exp (X.a₀ * s) * Real.exp (-2 * aVec m * s)) := by ring
      _ = (fVec m / aVec m) * (Real.exp (X.a₀ * s) - Real.exp ((X.a₀ - 2 * aVec m) * s)) := by
            rw [hexp]
  let M' : ℝ → ℝ := fun s ↦
    (fVec m / aVec m) * (X.a₀ * Real.exp (X.a₀ * s) -
      (X.a₀ - 2 * aVec m) * Real.exp ((X.a₀ - 2 * aVec m) * s))
  have hM_deriv : ∀ s : ℝ, HasDerivAt M (M' s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun t ↦ Real.exp (X.a₀ * t)) (X.a₀ * Real.exp (X.a₀ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul X.a₀).exp
    have hd2 : HasDerivAt (fun t ↦ Real.exp ((X.a₀ - 2 * aVec m) * t))
        ((X.a₀ - 2 * aVec m) * Real.exp ((X.a₀ - 2 * aVec m) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (X.a₀ - 2 * aVec m)).exp
    have hd := (hd1.fun_sub hd2).const_mul (fVec m / aVec m)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hM_eq)
  have hM0 : M 0 = 0 := by simp [M]
  have hM_d1 : deriv M 0 = 2 * fVec m := by
    rw [(hM_deriv 0).deriv]; dsimp [M']; simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [ha_m_ne]; ring
  have hM_d2 : deriv (deriv M) 0 = -4 * (aVec m - X.a₀) * fVec m := by
    have hderiv_fun : deriv M = M' := funext fun s ↦ (hM_deriv s).deriv
    rw [hderiv_fun]
    have hd1 : HasDerivAt (fun t ↦ X.a₀ * Real.exp (X.a₀ * t)) (X.a₀ ^ 2) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul X.a₀).exp).const_mul X.a₀
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl)).congr_deriv
        (by simp [sq])
    have hd2 : HasDerivAt (fun t ↦ (X.a₀ - 2 * aVec m) * Real.exp ((X.a₀ - 2 * aVec m) * t))
        ((X.a₀ - 2 * aVec m) ^ 2) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul (X.a₀ - 2 * aVec m)).exp).const_mul
        (X.a₀ - 2 * aVec m)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl)).congr_deriv
        (by simp [sq])
    have hd : HasDerivAt M' ((fVec m / aVec m) * (X.a₀ ^ 2 - (X.a₀ - 2 * aVec m) ^ 2)) 0 :=
      (hd1.fun_sub hd2).const_mul (fVec m / aVec m)
    rw [hd.deriv]
    field_simp [ha_m_ne]; ring
  let cN : ℝ := -2 * (aVec m - X.a₀)
  have hN_deriv : ∀ s : ℝ, HasDerivAt N (cN * Real.exp (cN * s)) s := fun s ↦ by
    have hd := (((hasDerivAt_id s).const_mul cN).exp).sub_const 1
    simpa [N, cN, mul_comm] using hd
  have hN0 : N 0 = 0 := by simp [N]
  have hN_d1 : deriv N 0 = -2 * (aVec m - X.a₀) := by
    rw [(hN_deriv 0).deriv]; simp [cN]
  have hN_d2 : deriv (deriv N) 0 = 4 * (aVec m - X.a₀) ^ 2 := by
    have hderiv_fun : deriv N = fun s ↦ cN * Real.exp (cN * s) :=
      funext fun s ↦ (hN_deriv s).deriv
    rw [hderiv_fun]
    have hd : HasDerivAt (fun s ↦ cN * Real.exp (cN * s)) (cN * (cN * 1)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul cN).exp).const_mul cN
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv
        (by simp)
    rw [hd.deriv]
    dsimp only [cN]; ring
  let MS : ℝ → ℝ := fun u ↦ M (Sfun u)
  let NS : ℝ → ℝ := fun u ↦ N (Sfun u)
  let UNS : ℝ → ℝ := fun u ↦ U u * NS u
  let F : ℝ → ℝ := fun u ↦ E u * (MS u + UNS u)
  have hMS_an : AnalyticAt ℝ MS 0 := hM_an.comp_of_eq hS_an hS0
  have hNS_an : AnalyticAt ℝ NS 0 := hN_an.comp_of_eq hS_an hS0
  have hUNS_an : AnalyticAt ℝ UNS 0 := hU_an.mul hNS_an
  have hF_an : AnalyticAt ℝ F 0 := hE_an.mul (hMS_an.add hUNS_an)
  have hMS0 : MS 0 = 0 := by simp [MS, hS0, hM0]
  have hNS0 : NS 0 = 0 := by simp [NS, hS0, hN0]
  have hUNS0 : UNS 0 = 0 := by simp [UNS, hNS0]
  have hMS_d1 : deriv MS 0 = 2 * fVec m * Real.sqrt (2 * G.r * L) := by
    rw [deriv_comp_at_zero_of_zero hM_an.differentiableAt hS_an.differentiableAt hS0,
      hM_d1, hS_d1]
  have hNS_d1 : deriv NS 0 = -2 * (aVec m - X.a₀) * Real.sqrt (2 * G.r * L) := by
    rw [deriv_comp_at_zero_of_zero hN_an.differentiableAt hS_an.differentiableAt hS0,
      hN_d1, hS_d1]
  have hUNS_d1 : deriv UNS 0 =
      -2 * (aVec m - X.a₀) * G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ *
        Real.sqrt (2 * G.r * L) := by
    rw [deriv_mul_at_zero_of_zero hU_an.differentiableAt hNS_an.differentiableAt hNS0,
      hU0, hNS_d1]
    ring
  have hMS_d2 : deriv (deriv MS) 0 = -4 * (aVec m - X.a₀) * fVec m * (2 * G.r * L) := by
    rw [deriv_deriv_comp_at_zero_of_odd (contDiffAt_two_of_analyticAt hM_an)
      (contDiffAt_two_of_analyticAt hS_an) hS0 hS_d2, hM_d2, hS_d1,
      Real.sq_sqrt (mul_pos (mul_pos two_pos G.r_pos) hL_pos).le]
  have hNS_d2 : deriv (deriv NS) 0 = 4 * (aVec m - X.a₀) ^ 2 * (2 * G.r * L) := by
    rw [deriv_deriv_comp_at_zero_of_odd (contDiffAt_two_of_analyticAt hN_an)
      (contDiffAt_two_of_analyticAt hS_an) hS0 hS_d2, hN_d2, hS_d1,
      Real.sq_sqrt (mul_pos (mul_pos two_pos G.r_pos) hL_pos).le]
  have hUNS_d2 : deriv (deriv UNS) 0 =
      4 * (aVec m - X.a₀) ^ 2 * G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ * (2 * G.r * L) := by
    rw [deriv_deriv_mul_at_zero_of_even_zero (contDiffAt_two_of_analyticAt hU_an)
      (contDiffAt_two_of_analyticAt hNS_an) hU_d1 hNS0, hU0, hNS_d2]
    ring
  have hsum_d1 : deriv (fun u ↦ MS u + UNS u) 0 =
      2 * G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ * Real.sqrt (2 * G.r * L) := by
    rw [(hMS_an.differentiableAt.hasDerivAt.fun_add hUNS_an.differentiableAt.hasDerivAt).deriv,
      hMS_d1, hUNS_d1, G.nonCancelCoeff_apply]
    ring
  have hsum_d2 : deriv (deriv (fun u ↦ MS u + UNS u)) 0 =
      -4 * (aVec m - X.a₀) * G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ * (2 * G.r * L) := by
    obtain ⟨hevMS, hdMS2⟩ :=
      eventually_deriv_of_contDiffAt_two (contDiffAt_two_of_analyticAt hMS_an)
    obtain ⟨hevUNS, hdUNS2⟩ :=
      eventually_deriv_of_contDiffAt_two (contDiffAt_two_of_analyticAt hUNS_an)
    have hev : deriv (fun u ↦ MS u + UNS u) =ᶠ[𝓝 (0 : ℝ)]
        fun u ↦ deriv MS u + deriv UNS u := by
      filter_upwards [hevMS, hevUNS] with u hu1 hu2
      exact (hu1.hasDerivAt.fun_add hu2.hasDerivAt).deriv
    rw [((hdMS2.hasDerivAt.fun_add hdUNS2.hasDerivAt).congr_of_eventuallyEq hev).deriv,
      hMS_d2, hUNS_d2, G.nonCancelCoeff_apply]
    ring
  have hF_d1 : deriv F 0 =
      2 * Real.sqrt (2 * G.r * L) * G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ *
        Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
          (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) := by
    dsimp only [F]
    rw [deriv_mul_at_zero_of_zero hE_an.differentiableAt
      (hMS_an.fun_add hUNS_an).differentiableAt (by simp [hMS0, hUNS0]),
      hE0, hsum_d1]
    ring
  have hF_d2 : deriv (deriv F) 0 =
      -4 * (aVec m - X.a₀) * (2 * G.r * L) * G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ *
        Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
          (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) := by
    dsimp only [F]
    rw [deriv_deriv_mul_at_zero_of_even_zero (contDiffAt_two_of_analyticAt hE_an)
      (contDiffAt_two_of_analyticAt (hMS_an.fun_add hUNS_an)) hE_d1 (by simp [hMS0, hUNS0]),
      hE0, hsum_d2]
    ring
  obtain ⟨δ₁, hδ₁_pos, hsplit⟩ := G.rayTransform_eq_split_near_simpleTangency X hp hτ
  let δ₀ := min δ₁ (G.angularWindow m ψ ω₀)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (G.angularWindow_pos m ψ ω₀)
  have hdecomp : ∃ δ₀ > 0,
      (∀ ω : ℝ, |ω - ω₀| < δ₀ → 0 < ε * (ω - ω₀) →
        H ω = G₀ ω + F (Real.sqrt (ε * (ω - ω₀)))) ∧
      (∀ ω : ℝ, |ω - ω₀| < δ₀ → ε * (ω - ω₀) < 0 → H ω = G₀ ω) := by
    refine ⟨δ₀, hδ₀_pos, fun ω hω_lt hside ↦ ?_, fun ω hω_lt hside ↦ ?_⟩
    · have hpos : 0 < |ω - ω₀| := abs_pos.mpr fun h ↦ by simp [h] at hside
      have hω_w : |ω - ω₀| < G.angularWindow m ψ ω₀ := hω_lt.trans_le (min_le_right _ _)
      have hnm : |G.nProjReal m ψ ω| < G.r :=
        (G.gFunReal_lt_zero_iff m ψ ω).mp
          ((G.gFunReal_neg_iff_singSide m hτ_tan le_rfl hpos hω_w).mpr hside)
      have hs := hsplit ω (hω_lt.trans_le (min_le_left _ _)) hnm
      let u := Real.sqrt (ε * (ω - ω₀))
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hside
      have hu2 : u ^ 2 = ε * (ω - ω₀) := Real.sq_sqrt hside.le
      have hω_eq : ω₀ + ε * u ^ 2 = ω := by
        rw [hu2, ← mul_assoc, ← sq, hε2, one_mul]; ring
      have hq_nonneg : 0 ≤ q (u ^ 2) := by
        have hfac := G.r_sq_sub_nProjReal_sq_mul_singSide m (u := u) hm.1
        dsimp only at hfac
        rw [hω_eq] at hfac
        have hsub_pos : 0 < G.r ^ 2 - G.nProjReal m ψ ω ^ 2 := by
          rw [← sq_abs (G.nProjReal m ψ ω)]
          exact sub_pos.mpr ((sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mpr hnm)
        rw [hfac] at hsub_pos
        exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hu_pos)).mp hsub_pos |>.le
      have hS_eq : Sfun u = Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2) := by
        have hfac := G.r_sq_sub_nProjReal_sq_mul_singSide m (u := u) hm.1
        dsimp only at hfac
        rw [hω_eq] at hfac
        calc Sfun u = Real.sqrt (u ^ 2) * Real.sqrt (q (u ^ 2)) := by
              rw [Real.sqrt_sq hu_pos.le]
          _ = Real.sqrt (u ^ 2 * q (u ^ 2)) := (Real.sqrt_mul (sq_nonneg u) _).symm
          _ = Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2) := by rw [← hfac]
      have hE_eq : E u = Real.exp (-D₀ ω) := by dsimp [E]; rw [hω_eq]
      have hU_eq : U u = u₀ ω := by dsimp [U]; rw [hω_eq]
      have hF_eq : F u = Real.exp (-G.bgForwardAtten X.a₀ aVec m ψ ω₀ ω) *
          (fVec m * Real.exp (X.a₀ * Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2)) *
            (1 - Real.exp (-2 * aVec m * Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2))) /
              aVec m +
            G.bgBackwardTrace X.a₀ aVec fVec m ψ ω₀ ω * (Real.exp (-2 * (aVec m - X.a₀) *
              Real.sqrt (G.r ^ 2 - G.nProjReal m ψ ω ^ 2)) - 1)) := by
        dsimp only [F, MS, UNS, NS, M]
        rw [hE_eq, hU_eq, hS_eq]
      exact hs.trans (congrArg (G₀ ω + ·) hF_eq.symm)
    · have hpos : 0 < |ω - ω₀| := abs_pos.mpr fun h ↦ by simp [h] at hside
      have hω_w : |ω - ω₀| < G.angularWindow m ψ ω₀ := hω_lt.trans_le (min_le_right _ _)
      have hdisj := G.boundaryLine_disjoint_rodClosedBall_of_singSide m hτ_tan le_rfl
        hpos hω_w hside
      have hr_le : G.r ≤ |G.nProjReal m ψ ω| :=
        ((G.boundaryLine_disjoint_rodClosedBall_iff m ψ ω).mp hdisj).le
      exact G.rayTransform_eq_neutralized_of_r_le X.a₀ aVec fVec hr_le
  obtain ⟨hIn, hD, hN, hNS⟩ := G.hasSingularLimits_of_sqrt_decomp
    (G.contDiffOn_rayTransform_puncturedWindow X hp hτ_tan)
    (contDiffAt_two_of_analyticAt (G.analyticAt_rayTransform_neutralized X hp hτ))
    (contDiffAt_two_of_analyticAt hF_an)
    hdecomp
  refine ⟨hIn, ?_, ?_, hNS⟩
  · rw [hD, hF_d1]; ring
  · rw [hN, hD, hF_d1, hF_d2]
    have hsq : Real.sqrt (2 * G.r * L) * Real.sqrt (2 * G.r * L) = 2 * G.r * L :=
      Real.mul_self_sqrt (mul_pos (mul_pos two_pos G.r_pos) hL_pos).le
    linear_combination -((aVec m - X.a₀) *
      G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ *
      Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω₀))) * hsq

/-- Attenuation jump recovery formula (`eq:Delta_a:ND`) whenever $\Phi_D[H] \ne 0$. -/
theorem eq_a₀_add_phiN_div_of_phiD_ne_zero (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m)
    (hD_ne : G.phiD m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) ≠ 0) :
    aVec m - X.a₀ = G.phiN m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) /
      (Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) *
        G.phiD m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ)) ∧
      aVec m = X.a₀ + G.phiN m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) /
        (Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) *
          G.phiD m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ)) := by
  have ht := ((G.coe_mem_tangencySet_iff m ψ ω₀).mp
    (G.simpleTangencySet_subset_tangencySet m hτ)).2
  have hsqrt_pos : 0 < Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos G.r_pos) ht)
  have hN := (G.prop_HR X hp hτ).2.2.1
  have hsub : aVec m - X.a₀ = G.phiN m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) /
      (Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) *
        G.phiD m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ)) := by
    rw [hN]
    field_simp [hsqrt_pos.ne', hD_ne]
  exact ⟨hsub, by linarith⟩

/-- General single-rod source reconstruction identity at any simple tangency (`Article.tex:1826`):
$f_m = \frac{e^{Da(y_\tau, \theta_\tau)}}{\sqrt{2 r L_\tau}}\,\Phi_D[H] +
(a_m - a_0)\,u_{\mathrm{tan}}[a, f](y_\tau, \theta_\tau)$. -/
theorem eq_source_of_simpleTangency (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m) :
    fVec m =
      (Real.exp (beamTransform (G.attenuationFn X.a₀ aVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) /
        Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀)) *
        G.phiD m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) +
      (aVec m - X.a₀) * G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ := by
  have ht := ((G.coe_mem_tangencySet_iff m ψ ω₀).mp
    (G.simpleTangencySet_subset_tangencySet m hτ)).2
  have hsqrt_pos : 0 < Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos G.r_pos) ht)
  have hD := (G.prop_HR X hp hτ).2.1
  have hexp : Real.exp (beamTransform (G.attenuationFn X.a₀ aVec)
      (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) *
      Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hD, G.nonCancelCoeff_apply]
  have h1 : (Real.exp (beamTransform (G.attenuationFn X.a₀ aVec)
      (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) /
      Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀)) *
      (Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) *
        (fVec m - (aVec m - X.a₀) * G.tangentialTrace X.a₀ aVec fVec m ψ ω₀) *
        Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
          (G.tangencyPoint m ψ ω₀) (dirVec ω₀))) =
      (fVec m - (aVec m - X.a₀) * G.tangentialTrace X.a₀ aVec fVec m ψ ω₀) *
        (Real.exp (beamTransform (G.attenuationFn X.a₀ aVec)
          (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) *
        Real.exp (-beamTransform (G.attenuationFn X.a₀ aVec)
          (G.tangencyPoint m ψ ω₀) (dirVec ω₀))) := by
    field_simp [hsqrt_pos.ne']
  rw [h1, hexp, mul_one, sub_add_cancel]

/-- Sharp repaired Section 5 limit identity (`Article.tex:1767`): restoring the outer minus sign
from `eq:PhiN-def` makes $-\bigl(\frac{1}{4}\varphi_+''(\gamma) +
\frac{1}{4\gamma}\varphi_-'(\gamma)\bigr)$ converge to $\Phi_N[H]$ as $\gamma \to 0^+$. -/
theorem tendsto_neg_quarter_second_deriv_varphiPlus_add_varphiMinus {m : Fin G.K} {ψ ω₀ : ℝ}
    {H : ℝ → ℝ} (hH : G.InSingularSpace m ψ ω₀ H) :
    Tendsto (fun γ : ℝ ↦ -((1 / 4 : ℝ) * deriv (deriv (G.varphiPlus m ψ ω₀ H)) γ +
        (1 / (4 * γ)) * deriv (G.varphiMinus m ψ ω₀ H) γ))
      (𝓝[>] (0 : ℝ)) (𝓝 (G.phiN m ψ ω₀ H)) := by
  simpa using (G.tendsto_quarter_second_deriv_varphiPlus_add_varphiMinus hH).neg

end RodGeometry
end TrigSqrtFactoringAndHR

section Section5WitnessAndDiscrepancy

/-- Concrete non-vacuity and Section 5 Case-1 sign-discrepancy witness on
`sampleRodGeometry`, `sampleParameterBox`, and `sampleCoeffs` at $m = 0$, $\omega_0 = \pi/4$:
$(a_0, a_{\mathrm{vec}}, f_{\mathrm{vec}})$ admits a simple tangency $\tau$ with zero tangential
trace, $\Phi_D[H] > 0$, $\Phi_N[H] > 0$, and the exact Section 5 limit `eq:num_lim_PhiN` equals
$-\Phi_N[H] \ne +\Phi_N[H]$ (`Article.tex:1767`). -/
theorem sample_prop_HR_and_sec5_sign_discrepancy :
    let G := sampleRodGeometry
    let X := sampleParameterBox
    let aVec := sampleCoeffs.1
    let fVec := sampleCoeffs.2
    let m : Fin G.K := sampleRod₀
    let ω₀ : ℝ := Real.pi / 4
    ∃ ψ : ℝ,
      ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
        G.simpleTangencySet m ∧
      G.InSingularSpace m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) ∧
      0 < G.phiD m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) ∧
      0 < G.phiN m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) ∧
      Tendsto (fun γ : ℝ ↦
        (1 / 4 : ℝ) * deriv (deriv (G.varphiPlus m ψ ω₀
          (G.rayTransform X.a₀ aVec fVec ψ))) γ +
        (1 / (4 * γ)) * deriv (G.varphiMinus m ψ ω₀
          (G.rayTransform X.a₀ aVec fVec ψ)) γ)
        (𝓝[>] (0 : ℝ)) (𝓝 (-G.phiN m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ))) ∧
      -G.phiN m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) ≠
        G.phiN m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) := by
  dsimp only
  let ω₀ : ℝ := Real.pi / 4
  obtain ⟨ψ, hτ_tan, hn₀⟩ := sampleRodGeometry.exists_tangency_of_omega sampleRod₀ ω₀
  have h1_lt : sampleRodGeometry.r < |sampleRodGeometry.nProjReal sampleRod₁ ψ ω₀| := by
    have hdiff : sampleRodGeometry.centers sampleRod₁ -
        sampleRodGeometry.centers sampleRod₀ = (4 : ℝ) • dirVec 0 := by
      rw [sampleRodGeometry_centers_one, sampleRodGeometry_centers_zero, ← sub_smul]
      norm_num
    have hin_d0 : ⟪perpVec ω₀, dirVec 0⟫_ℝ = -Real.sqrt 2 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [perpVec_ofLp_zero, perpVec_ofLp_one, dirVec_ofLp_zero, dirVec_ofLp_one,
        ω₀, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.cos_zero, Real.sin_zero,
        RCLike.inner_apply, conj_trivial]
      ring
    have hn1 : sampleRodGeometry.nProjReal sampleRod₁ ψ ω₀ = 1 - 2 * Real.sqrt 2 := by
      rw [sampleRodGeometry.nProjReal_apply,
        show sampleRodGeometry.centers sampleRod₁ - sampleRodGeometry.outerPt ψ =
          (sampleRodGeometry.centers sampleRod₁ - sampleRodGeometry.centers sampleRod₀) +
          (sampleRodGeometry.centers sampleRod₀ - sampleRodGeometry.outerPt ψ) by abel,
        inner_add_right, hdiff, inner_smul_right, hin_d0, ← sampleRodGeometry.nProjReal_apply,
        hn₀, sampleRodGeometry_r]
      ring
    have h2sq : (2 : ℝ) < 2 * Real.sqrt 2 := by
      have hlt : (2 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hlt
    rw [hn1, sampleRodGeometry_r, abs_of_neg (by linarith)]
    linarith
  have hcases : ∀ q : Fin sampleRodGeometry.K, q = sampleRod₀ ∨ q = sampleRod₁ :=
    sampleRod_cases (P := fun q ↦ q = sampleRod₀ ∨ q = sampleRod₁) (Or.inl rfl) (Or.inr rfl)
  have hsimple : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      sampleRodGeometry.simpleTangencySet sampleRod₀ := by
    rw [sampleRodGeometry.coe_mem_simpleTangencySet_iff_not_tangent]
    refine ⟨hτ_tan, fun q hqm ↦ ?_⟩
    rcases hcases q with rfl | rfl
    · exact absurd rfl hqm
    · exact h1_lt.ne'
  have hcross_empty :
      sampleRodGeometry.crossedRodsFinset
        (sampleRodGeometry.tangencyPoint sampleRod₀ ψ ω₀) ω₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rw [sampleRodGeometry.mem_crossedRodsFinset_iff, sampleRodGeometry.mem_crossedRods_iff,
      sampleRodGeometry.rhoProj_tangencyPoint_eq_nProjReal] at hq
    rcases hcases q with rfl | rfl
    · exact hq.2.1.ne ((sampleRodGeometry.coe_mem_tangencySet_iff sampleRod₀ ψ ω₀).mp hτ_tan).1
    · linarith [h1_lt, hq.2.1]
  have hp := sampleCoeffs_mem_coeffSet
  have hut : sampleRodGeometry.tangentialTrace sampleParameterBox.a₀
      sampleCoeffs.1 sampleCoeffs.2 sampleRod₀ ψ ω₀ = 0 := by
    rw [sampleRodGeometry.tangentialTrace_eq_sum sampleParameterBox hp
      ((sampleRodGeometry.coe_mem_tangencySet_iff sampleRod₀ ψ ω₀).mp hτ_tan).1,
      hcross_empty, Finset.sum_empty]
  have hF : sampleRodGeometry.nonCancelCoeff sampleParameterBox.a₀
      sampleCoeffs.1 sampleCoeffs.2 sampleRod₀ ψ ω₀ = 1 := by
    rw [sampleRodGeometry.nonCancelCoeff_apply, hut, mul_zero, sub_zero, sampleCoeffs_snd_zero]
  obtain ⟨hIn, hD, hN, _⟩ := sampleRodGeometry.prop_HR sampleParameterBox hp hsimple
  have ht_pos : 0 < sampleRodGeometry.tProjReal sampleRod₀ ψ ω₀ :=
    ((sampleRodGeometry.coe_mem_tangencySet_iff sampleRod₀ ψ ω₀).mp hτ_tan).2
  have ha_sub : sampleCoeffs.1 sampleRod₀ - sampleParameterBox.a₀ = 1 := by
    rw [sampleCoeffs_fst_zero, sampleParameterBox_a₀]; norm_num
  have hD_pos : 0 < sampleRodGeometry.phiD sampleRod₀ ψ ω₀
      (sampleRodGeometry.rayTransform sampleParameterBox.a₀
        sampleCoeffs.1 sampleCoeffs.2 ψ) := by
    rw [hD, hF, mul_one]
    exact mul_pos (Real.sqrt_pos.mpr (by rw [sampleRodGeometry_r]; positivity)) (Real.exp_pos _)
  have hN_pos : 0 < sampleRodGeometry.phiN sampleRod₀ ψ ω₀
      (sampleRodGeometry.rayTransform sampleParameterBox.a₀
        sampleCoeffs.1 sampleCoeffs.2 ψ) := by
    rw [hN, ha_sub, one_mul]
    exact mul_pos (Real.sqrt_pos.mpr (by rw [sampleRodGeometry_r]; positivity)) hD_pos
  have htend := sampleRodGeometry.tendsto_quarter_second_deriv_varphiPlus_add_varphiMinus hIn
  refine ⟨ψ, hsimple, hIn, hD_pos, hN_pos, htend, ?_⟩
  linarith

end Section5WitnessAndDiscrepancy

end Papers.arxiv_2610_26276
