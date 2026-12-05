module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16188.Asymptotics.IntermediateRegime
public import Papers.arxiv_2607_16188.Asymptotics.WeakCenterManifold
public import Papers.arxiv_2607_16188.Bifurcations
public import Papers.arxiv_2607_16188.Formulation
public import Papers.arxiv_2607_16188.SecondOrder.VariationalFormula

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2607_16188.Asymptotics.WeakFeedback
import TauCeti.Analysis.ODE.Gronwall

/-!
# Regime-by-Regime Second Variation Analysis (Strong, Intermediate, and Weak Regimes)

Formalization of Appendix A, Sections 1.2–1.4 (`appendix.tex`, lines 92–167) of Pearson W. Miller,
*"Optimal control of symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`), under
standard Lean axioms:

- **Strong control regime (`appendix.tex` lines 92–112, Eq. `eq:2var_strong`)**:
  `strongSecondVariation`, linearized LQR agreement
  (`strongSecondVariation_eq_secondVariation_linearized`,
  `secondDeriv_linearized_bolzaObjective_eq_strongSecondVariation`), positive definiteness
  (`strongSecondVariation_nonneg`, `strongSecondVariation_eq_zero_iff`,
  `strongSecondVariation_pos_of_ne_zero`, `strongSecondVariation_pos_of_linearizedODE`), and
  quantitative $O(\varepsilon^{1/2})$ nonlinear bound (`strong_secondVariation_approx_bound`,
  `strong_secondVariation_pos_for_small_eps`).
- **Intermediate control regime (`appendix.tex` lines 113–132, Eq. `eq:2var_int`)**:
  `intermediateSecondVariation`, `intermediateSecondVariationScalar`, scalar LQR agreement
  (`secondDeriv_intermediateReducedBolza_eq`), linearized solvability
  (`intermediate_linearized_solvability`), positive definiteness, slow-time modal rescaling
  (`intermediate_quadratic_secondVariation_rescaled`), and Appendix A scaling discrepancy
  (`appendixA_intermediate_scaling_erratum`).
- **Weak control regime (`appendix.tex` lines 133–167, Eqs. 146–162)**:
  `weak_linearized_solvability`, `hasDerivAt_weakReducedHam_second_A`,
  `secondDeriv_weakReducedHam_A`, `weakSecondVariation`, `weakSecondVariationScalar`,
  `weakSecondVariation_eq_ham_secondDeriv`, exact 1D center-manifold second variation
  (`weak_secondVariation_ibp`, `secondDeriv_weakCenterManifoldBolza_eq_weakSecondVariationScalar`),
  weak rescaling and Appendix A discrepancy (`weak_quadratic_secondVariation_rescaled`,
  `appendixA_weak_scaling_erratum`), positivity conditions
  (`weakSecondVariation_pos_of_pos_weight`, `weakSecondVariation_pos_of_nonneg_product`,
  `weakSecondVariationScalar_pos_of_nonneg_product`), and an explicit indefinite extremal witness
  (`weakSecondVariationScalar_indefinite_witness`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Private Calculus and Positivity Helpers -/

section PrivateHelpers

private lemma hasDerivAt_prod_left (s t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x, t)) (1, 0) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s t)

private lemma hasDerivAt_prod_right (s t : ℝ) : HasDerivAt (fun y : ℝ ↦ (s, y)) (0, 1) t :=
  (hasDerivAt_const t s).prodMk (hasDerivAt_id t)

private lemma hasDerivAt_s_of_contDiffAt {F : ℝ → ℝ → ℝ} {tau : ℝ}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, tau)) :
    HasDerivAt (fun s ↦ F s tau) (deriv (fun s ↦ F s tau) 0) 0 := by
  have hd : HasDerivAt (fun s ↦ F s tau)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, tau) (1, 0)) 0 := by
    simpa [Function.comp_def] using
      (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_prod_left 0 tau)
  exact hd.deriv ▸ hd

private lemma secondDeriv_quadratic (a₀ a₁ a₂ x : ℝ) :
    (deriv^[2] (fun s : ℝ ↦ a₀ + a₁ * s + (a₂ / 2) * s ^ 2)) x = a₂ := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ a₀ + a₁ * u + (a₂ / 2) * u ^ 2) (a₁ + a₂ * s) s :=
    fun s ↦ ((((hasDerivAt_id' s).const_mul a₁).const_add a₀).add
      ((hasDerivAt_pow 2 s).const_mul (a₂ / 2))).congr_deriv (by norm_num; ring)
  change deriv (deriv (fun u : ℝ ↦ a₀ + a₁ * u + (a₂ / 2) * u ^ 2)) x = a₂
  rw [show deriv (fun u : ℝ ↦ a₀ + a₁ * u + (a₂ / 2) * u ^ 2) = fun s ↦ a₁ + a₂ * s from
    funext fun s ↦ (h1 s).deriv]
  exact ((((hasDerivAt_id' x).const_mul a₂).const_add a₁).congr_deriv (mul_one a₂)).deriv

private lemma hasDerivAt_deriv_s_of_hasDerivAt_t {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {tau g' : ℝ}
    (hF_C2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, tau))
    (hFt : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ F s t) (G s) tau) (hG : HasDerivAt G g' 0) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ F s t) 0) g' tau := by
  let Φ : ℝ × ℝ → ℝ := fun q ↦ F q.1 q.2
  have hDf_at : DifferentiableAt ℝ (fderiv ℝ Φ) (0, tau) :=
    (hF_C2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), tau), DifferentiableAt ℝ Φ q :=
    (hF_C2.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hdt : HasDerivAt (fun t ↦ deriv (fun s ↦ F s t) 0)
      (fderiv ℝ (fderiv ℝ Φ) (0, tau) (0, 1) (1, 0)) tau := by
    have hD := ((hDf_at.hasFDerivAt.comp_hasDerivAt tau (hasDerivAt_prod_right 0 tau)).clm_apply
      (hasDerivAt_const tau ((1 : ℝ), (0 : ℝ)))).congr_deriv (by
        change fderiv ℝ (fderiv ℝ Φ) (0, tau) (0, 1) (1, 0) + fderiv ℝ Φ (0, tau) 0 = _
        rw [map_zero, add_zero])
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hdiff_ev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_prod_left 0 t)).deriv
  have hds : HasDerivAt G (fderiv ℝ (fderiv ℝ Φ) (0, tau) (1, 0) (0, 1)) 0 := by
    have hD := ((hDf_at.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_prod_left 0 tau)).clm_apply
      (hasDerivAt_const 0 ((0 : ℝ), (1 : ℝ)))).congr_deriv (by
        change fderiv ℝ (fderiv ℝ Φ) (0, tau) (1, 0) (0, 1) + fderiv ℝ Φ (0, tau) 0 = _
        rw [map_zero, add_zero])
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hFt, (continuousAt_id.prodMk continuousAt_const).eventually hdiff_ev]
      with s hFs hdiff_s
    exact hFs.unique (hdiff_s.hasFDerivAt.comp_hasDerivAt tau (hasDerivAt_prod_right s tau))
  rw [hG.unique hds, ← (hF_C2.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)]
  exact hdt

private lemma weighted_quad_eq_zero_iff {chi T : ℝ} (hchi : 0 ≤ chi) (hT : 0 < T)
    {w g h : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hh_cont : ContinuousOn h (Icc 0 T)) (hw_pos : ∀ t ∈ Icc 0 T, 0 < w t) :
    chi * g T ^ 2 + ∫ t in (0 : ℝ)..T, (w t * g t ^ 2 + h t ^ 2) = 0 ↔
      ∀ t ∈ Icc 0 T, g t = 0 ∧ h t = 0 := by
  have hf_cont : ContinuousOn (fun t ↦ w t * g t ^ 2 + h t ^ 2) (Icc 0 T) :=
    (hw_cont.mul (hg_cont.pow 2)).add (hh_cont.pow 2)
  have hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ w t * g t ^ 2 + h t ^ 2 := fun t ht ↦
    add_nonneg (mul_nonneg (hw_pos t ht).le (sq_nonneg _)) (sq_nonneg _)
  constructor
  · intro h0
    have hterm : 0 ≤ chi * g T ^ 2 := mul_nonneg hchi (sq_nonneg _)
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (w t * g t ^ 2 + h t ^ 2) :=
      intervalIntegral.integral_nonneg hT.le hf_nn
    have hpt := continuousOn_eq_zero_of_intervalIntegral_eq_zero hT hf_cont hf_nn (by linarith)
    intro t ht
    have hw := hw_pos t ht; have htz := hpt t ht
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (g t), sq_nonneg (h t)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (g t), sq_nonneg (h t)])⟩
  · intro hz
    rw [(hz T (right_mem_Icc.mpr hT.le)).1, zero_pow (by norm_num), mul_zero, zero_add]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht; rw [(hz t ht).1, (hz t ht).2]; ring,
      intervalIntegral.integral_zero]

private lemma weighted_quad_pos {chi T : ℝ} (hchi : 0 ≤ chi) (hT : 0 < T)
    {w g h : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hh_cont : ContinuousOn h (Icc 0 T)) (hw_pos : ∀ t ∈ Icc 0 T, 0 < w t)
    (hne : ∃ t ∈ Icc 0 T, g t ≠ 0 ∨ h t ≠ 0) :
    0 < chi * g T ^ 2 + ∫ t in (0 : ℝ)..T, (w t * g t ^ 2 + h t ^ 2) := by
  refine lt_of_le_of_ne (add_nonneg (mul_nonneg hchi (sq_nonneg _))
    (intervalIntegral.integral_nonneg hT.le fun t ht ↦
      add_nonneg (mul_nonneg (hw_pos t ht).le (sq_nonneg _)) (sq_nonneg _))) ?_
  intro h0
  have hz := (weighted_quad_eq_zero_iff hchi hT hw_cont hg_cont hh_cont hw_pos).mp h0.symm
  rcases hne with ⟨t, ht, hg | hh⟩
  · exact hg (hz t ht).1
  · exact hh (hz t ht).2

end PrivateHelpers

/-! ### Part 1: Strong Control Regime (`appendix.tex` lines 92–112, Eq. `eq:2var_strong`) -/

section StrongRegimeSecondVariation

variable {n m : ℕ}

/-- Strong-regime leading quadratic second variation functional (Eq. `eq:2var_strong`). -/
noncomputable def strongSecondVariation (chi zeta T : ℝ)
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  chi * ‖c_tilde T‖ ^ 2 + ∫ t in (0 : ℝ)..T, (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2)

lemma strongSecondVariation_def (chi zeta T : ℝ) :
    strongSecondVariation (n := n) (m := m) chi zeta T = fun c_tilde u_tilde ↦
      chi * ‖c_tilde T‖ ^ 2 + ∫ t in (0 : ℝ)..T, (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) := by
  rfl

@[simp, grind =]
lemma strongSecondVariation_apply (chi zeta T : ℝ)
    (c_tilde : ℝ → EuclideanSpace ℝ (Fin n)) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    strongSecondVariation chi zeta T c_tilde u_tilde =
      chi * ‖c_tilde T‖ ^ 2 + ∫ t in (0 : ℝ)..T, (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) := by
  rfl

/-- For linear dynamics `r_lin c u _ = A c + B u`, `secondVariation` equals
`strongSecondVariation` identically because the second Fréchet derivative vanishes. -/
theorem strongSecondVariation_eq_secondVariation_linearized
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (p_star : ℝ → EuclideanSpace ℝ (Fin n)) (chi zeta eps T : ℝ)
    (c_star_traj c_tilde : ℝ → EuclideanSpace ℝ (Fin n))
    (u_star u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    secondVariation (fun c u _ ↦ A c + B u) p_star chi zeta eps T c_star_traj u_star
        c_tilde u_tilde =
      strongSecondVariation chi zeta T c_tilde u_tilde := by
  let En := EuclideanSpace ℝ (Fin n); let Em := EuclideanSpace ℝ (Fin m)
  let L : En × Em →L[ℝ] En := A.comp (.fst ℝ En Em) + B.comp (.snd ℝ En Em)
  have hf2 : ∀ z : En × Em, fderiv ℝ (fderiv ℝ (fun z : En × Em ↦ A z.1 + B z.2)) z = 0 :=
    fun z ↦ by rw [show fderiv ℝ (fun z : En × Em ↦ A z.1 + B z.2) = fun _ ↦ L from
      funext fun _ ↦ L.fderiv, fderiv_const_apply]
  rw [secondVariation_apply, strongSecondVariation_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2 + inner ℝ (p_star t)
    (fderiv ℝ (fderiv ℝ (fun z : En × Em ↦ A z.1 + B z.2)) (c_star_traj t, u_star t)
        (c_tilde t, 0) (c_tilde t, 0) +
      (2 : ℝ) • fderiv ℝ (fderiv ℝ (fun z : En × Em ↦ A z.1 + B z.2)) (c_star_traj t, u_star t)
        (c_tilde t, 0) (0, u_tilde t) +
      fderiv ℝ (fderiv ℝ (fun z : En × Em ↦ A z.1 + B z.2)) (c_star_traj t, u_star t)
        (0, u_tilde t) (0, u_tilde t)) = _
  rw [hf2]; simp

/-- Along any affine perturbation `(c_bar + s • c_tilde, u_bar + s • u_tilde)`, the second
derivative of `bolzaObjective` equals `strongSecondVariation`. -/
theorem secondDeriv_linearized_bolzaObjective_eq_strongSecondVariation
    {c_star c_bar c_tilde : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_bar u_tilde : ℝ → EuclideanSpace ℝ (Fin m)} {chi zeta T : ℝ} (hT : 0 ≤ T)
    (hc_star : ContinuousOn c_star (Icc 0 T)) (hc_bar : ContinuousOn c_bar (Icc 0 T))
    (hc_tilde : ContinuousOn c_tilde (Icc 0 T)) (hu_bar : ContinuousOn u_bar (Icc 0 T))
    (hu_tilde : ContinuousOn u_tilde (Icc 0 T)) :
    (deriv^[2] (fun s : ℝ ↦ bolzaObjective c_star chi zeta T
      (fun t ↦ c_bar t + s • c_tilde t) (fun t ↦ u_bar t + s • u_tilde t))) 0 =
      strongSecondVariation chi zeta T c_tilde u_tilde := by
  let g0 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c_bar t - c_star t‖ ^ 2 + ‖u_bar t‖ ^ 2)
  let g1 : ℝ → ℝ := fun t ↦
    zeta * inner ℝ (c_bar t - c_star t) (c_tilde t) + inner ℝ (u_bar t) (u_tilde t)
  let g2 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2)
  have hg0 : IntervalIntegrable g0 volume 0 T := (continuousOn_const.mul ((continuousOn_const.mul
    ((hc_bar.sub hc_star).norm.pow 2)).add (hu_bar.norm.pow 2))).intervalIntegrable_of_Icc hT
  have hg1 : IntervalIntegrable g1 volume 0 T := ((continuousOn_const.mul
    ((hc_bar.sub hc_star).inner hc_tilde)).add (hu_bar.inner hu_tilde)).intervalIntegrable_of_Icc hT
  have hg2 : IntervalIntegrable g2 volume 0 T := (continuousOn_const.mul ((continuousOn_const.mul
    (hc_tilde.norm.pow 2)).add (hu_tilde.norm.pow 2))).intervalIntegrable_of_Icc hT
  let a₀ : ℝ := (∫ t in (0 : ℝ)..T, g0 t) + (chi / 2) * ‖c_bar T - c_star T‖ ^ 2
  let a₁ : ℝ := (∫ t in (0 : ℝ)..T, g1 t) + chi * inner ℝ (c_bar T - c_star T) (c_tilde T)
  let a₂ : ℝ := strongSecondVariation chi zeta T c_tilde u_tilde
  have hsq_n : ∀ (x y : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      ‖x + s • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * inner ℝ x y + s ^ 2 * ‖y‖ ^ 2 := fun x y s ↦ by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsq_m : ∀ (x y : EuclideanSpace ℝ (Fin m)) (s : ℝ),
      ‖x + s • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * inner ℝ x y + s ^ 2 * ‖y‖ ^ 2 := fun x y s ↦ by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hquad : (fun s : ℝ ↦ bolzaObjective c_star chi zeta T
      (fun t ↦ c_bar t + s • c_tilde t) (fun t ↦ u_bar t + s • u_tilde t)) =
      fun s : ℝ ↦ a₀ + a₁ * s + (a₂ / 2) * s ^ 2 := by
    ext s
    rw [bolzaObjective_apply, intervalIntegral.integral_congr
        (g := fun t ↦ (g0 t + s * g1 t) + s ^ 2 * g2 t) fun t _ ↦ by
          rw [show c_bar t + s • c_tilde t - c_star t = (c_bar t - c_star t) + s • c_tilde t
            by abel, hsq_n, hsq_m]; dsimp only [g0, g1, g2]; ring,
      intervalIntegral.integral_add (hg0.add (hg1.const_mul s)) (hg2.const_mul (s ^ 2)),
      intervalIntegral.integral_add hg0 (hg1.const_mul s),
      intervalIntegral.integral_const_mul s g1, intervalIntegral.integral_const_mul (s ^ 2) g2,
      show c_bar T + s • c_tilde T - c_star T = (c_bar T - c_star T) + s • c_tilde T by abel, hsq_n,
      show (∫ t in (0 : ℝ)..T, g2 t) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) from
        intervalIntegral.integral_const_mul _ _]
    dsimp only [a₀, a₁, a₂, strongSecondVariation]; ring
  rw [hquad]; exact secondDeriv_quadratic a₀ a₁ a₂ 0

/-- Nonnegativity of `strongSecondVariation` for `chi, zeta, T ≥ 0`. -/
theorem strongSecondVariation_nonneg {chi zeta T : ℝ} (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta)
    (hT : 0 ≤ T) (c_tilde : ℝ → EuclideanSpace ℝ (Fin n))
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ strongSecondVariation chi zeta T c_tilde u_tilde := by
  rw [strongSecondVariation_apply]
  exact add_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity)

/-- For `T > 0`, `chi ≥ 0`, `zeta > 0`, `strongSecondVariation = 0` iff both components vanish on
`[0, T]`. -/
theorem strongSecondVariation_eq_zero_iff {chi zeta T : ℝ} (hchi : 0 ≤ chi) (hzeta : 0 < zeta)
    (hT : 0 < T) {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc : ContinuousOn c_tilde (Icc 0 T)) (hu : ContinuousOn u_tilde (Icc 0 T)) :
    strongSecondVariation chi zeta T c_tilde u_tilde = 0 ↔
      ∀ t ∈ Icc 0 T, c_tilde t = 0 ∧ u_tilde t = 0 := by
  rw [strongSecondVariation_apply, weighted_quad_eq_zero_iff hchi hT continuousOn_const
    hc.norm hu.norm (fun _ _ ↦ hzeta)]
  exact ⟨fun h t ht ↦ ⟨norm_eq_zero.mp (h t ht).1, norm_eq_zero.mp (h t ht).2⟩,
    fun h t ht ↦ ⟨by rw [(h t ht).1, norm_zero], by rw [(h t ht).2, norm_zero]⟩⟩

/-- Strict positive definiteness of `strongSecondVariation` for `T > 0`, `chi ≥ 0`, `zeta > 0`. -/
theorem strongSecondVariation_pos_of_ne_zero {chi zeta T : ℝ} (hchi : 0 ≤ chi) (hzeta : 0 < zeta)
    (hT : 0 < T) {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc : ContinuousOn c_tilde (Icc 0 T)) (hu : ContinuousOn u_tilde (Icc 0 T))
    (hne : ∃ t ∈ Icc 0 T, c_tilde t ≠ 0 ∨ u_tilde t ≠ 0) :
    0 < strongSecondVariation chi zeta T c_tilde u_tilde := by
  rw [strongSecondVariation_apply]
  refine weighted_quad_pos hchi hT continuousOn_const hc.norm hu.norm (fun _ _ ↦ hzeta) ?_
  rcases hne with ⟨t, ht, hc_ne | hu_ne⟩
  · exact ⟨t, ht, Or.inl (norm_ne_zero_iff.mpr hc_ne)⟩
  · exact ⟨t, ht, Or.inr (norm_ne_zero_iff.mpr hu_ne)⟩

/-- Positive definiteness of `strongSecondVariation` even for `zeta = 0`: along any linearized ODE
solution `c̃' = A c̃ + B ũ` with `c̃(0) = 0`, any nonzero `(c_tilde, u_tilde)` gives `> 0`. -/
theorem strongSecondVariation_pos_of_linearizedODE
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {chi zeta T : ℝ} (hchi : 0 ≤ chi) (hzeta : 0 ≤ zeta) (hT : 0 < T)
    {c_tilde : ℝ → EuclideanSpace ℝ (Fin n)} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc0 : c_tilde 0 = 0) (hc : ContinuousOn c_tilde (Icc 0 T))
    (hu : ContinuousOn u_tilde (Icc 0 T))
    (hode : ∀ t ∈ Icc 0 T, HasDerivWithinAt c_tilde (A (c_tilde t) + B (u_tilde t)) (Icc 0 T) t)
    (hne : ∃ t ∈ Icc 0 T, c_tilde t ≠ 0 ∨ u_tilde t ≠ 0) :
    0 < strongSecondVariation chi zeta T c_tilde u_tilde := by
  refine lt_of_le_of_ne (strongSecondVariation_nonneg hchi hzeta hT.le c_tilde u_tilde) ?_
  intro heq
  have h0 : chi * ‖c_tilde T‖ ^ 2 + ∫ t in (0 : ℝ)..T, (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) =
      0 := by simpa [strongSecondVariation_apply] using heq.symm
  have hterm : 0 ≤ chi * ‖c_tilde T‖ ^ 2 := by positivity
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by positivity
  have hf_cont : ContinuousOn (fun t ↦ zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) (Icc 0 T) :=
    (continuousOn_const.mul (hc.norm.pow 2)).add (hu.norm.pow 2)
  have hu_zero : ∀ t ∈ Icc 0 T, u_tilde t = 0 := fun t ht ↦ by
    have htz := continuousOn_eq_zero_of_intervalIntegral_eq_zero hT hf_cont
      (fun _ _ ↦ by positivity) (by linarith) t ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖c_tilde t‖, sq_nonneg ‖u_tilde t‖]))
  have hc_gron : ∀ t ∈ Icc 0 T, ‖c_tilde t‖ ≤ 0 + ‖A‖ * ∫ s in (0 : ℝ)..t, ‖c_tilde s‖ := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hsub)
      (fun s hs ↦ by
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hd := (hode s (Ioo_subset_Icc_self hsT)).hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
        rwa [hu_zero s (Ioo_subset_Icc_self hsT), map_zero, add_zero] at hd)
      ((A.continuous.comp_continuousOn (hc.mono hsub)).intervalIntegrable_of_Icc ht.1)
    rw [hc0, sub_zero] at hftc
    simp only [Function.comp_apply] at hftc
    calc ‖c_tilde t‖ = ‖∫ s in (0 : ℝ)..t, A (c_tilde s)‖ := by rw [hftc]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖A (c_tilde s)‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, ‖A‖ * ‖c_tilde s‖ :=
          intervalIntegral.integral_mono_on ht.1
            ((A.continuous.comp_continuousOn (hc.mono hsub)).norm.intervalIntegrable_of_Icc ht.1)
            ((continuousOn_const.mul (hc.mono hsub).norm).intervalIntegrable_of_Icc ht.1)
            fun s _ ↦ A.le_opNorm (c_tilde s)
      _ = 0 + ‖A‖ * ∫ s in (0 : ℝ)..t, ‖c_tilde s‖ := by
          rw [zero_add, intervalIntegral.integral_const_mul]
  have hc_zero : ∀ t ∈ Icc 0 T, c_tilde t = 0 := fun t ht ↦ by
    have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hc.norm (norm_nonneg A) hc_gron t ht
    rw [zero_mul] at hle; exact norm_le_zero_iff.mp hle
  rcases hne with ⟨t, ht, hc_ne | hu_ne⟩
  · exact hc_ne (hc_zero t ht)
  · exact hu_ne (hu_zero t ht)

/-- **Quantitative $O(\varepsilon^{1/2})$ nonlinear correction bound** in the strong control regime
(`appendix.tex` lines 96–107). -/
theorem strong_secondVariation_approx_bound
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {p_star c_star_traj c_tilde : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    {chi zeta eps T C_p M_H : ℝ} (hT : 0 ≤ T) (hCp : 0 ≤ C_p) (hMH : 0 ≤ M_H)
    (hc_tilde : ContinuousOn c_tilde (Icc 0 T)) (hu_tilde : ContinuousOn u_tilde (Icc 0 T))
    (hr_C2 : ∀ t ∈ Icc 0 T,
      ContDiffAt ℝ 2 (fun z : _ × _ ↦ r z.1 z.2 eps) (c_star_traj t, u_star t))
    (hH_bound : ∀ t ∈ Icc 0 T,
      ‖fderiv ℝ (fderiv ℝ (fun z : _ × _ ↦ r z.1 z.2 eps)) (c_star_traj t, u_star t)‖ ≤ M_H)
    (hp_bound : ∀ t ∈ Icc 0 T, ‖p_star t‖ ≤ C_p * Real.sqrt eps)
    (hrem_int : IntervalIntegrable (fun t ↦ inner ℝ (p_star t)
      (fderiv ℝ (fderiv ℝ (fun z : _ × _ ↦ r z.1 z.2 eps)) (c_star_traj t, u_star t)
        (c_tilde t, u_tilde t) (c_tilde t, u_tilde t))) volume 0 T) :
    |secondVariation r p_star chi zeta eps T c_star_traj u_star c_tilde u_tilde -
        strongSecondVariation chi zeta T c_tilde u_tilde| ≤
      C_p * M_H * Real.sqrt eps * ∫ t in (0 : ℝ)..T, (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) := by
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ r z.1 z.2 eps
  let q : ℝ → ℝ := fun t ↦ zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2
  let rem : ℝ → ℝ := fun t ↦
    inner ℝ (p_star t) (fderiv ℝ (fderiv ℝ F) (c_star_traj t, u_star t)
      (c_tilde t, u_tilde t) (c_tilde t, u_tilde t))
  have hq_int : IntervalIntegrable q volume 0 T :=
    ((continuousOn_const.mul (hc_tilde.norm.pow 2)).add
      (hu_tilde.norm.pow 2)).intervalIntegrable_of_Icc hT
  have hdiff_eq : secondVariation r p_star chi zeta eps T c_star_traj u_star c_tilde u_tilde -
      strongSecondVariation chi zeta T c_tilde u_tilde = ∫ t in (0 : ℝ)..T, rem t := by
    rw [secondVariation_eq_total_sndFDeriv hT hr_C2, strongSecondVariation_apply]
    change (chi * ‖c_tilde T‖ ^ 2 + ∫ t in (0 : ℝ)..T, (q t + rem t)) -
      (chi * ‖c_tilde T‖ ^ 2 + ∫ t in (0 : ℝ)..T, q t) = _
    rw [intervalIntegral.integral_add hq_int hrem_int]; ring
  rw [hdiff_eq, ← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..T, rem t‖
      ≤ ∫ t in (0 : ℝ)..T, ‖rem t‖ := intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ t in (0 : ℝ)..T, (C_p * M_H * Real.sqrt eps) * (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hT hrem_int.norm
          ((continuousOn_const.mul ((hc_tilde.norm.pow 2).add
            (hu_tilde.norm.pow 2))).intervalIntegrable_of_Icc hT) fun t ht ↦ ?_
        let D := fderiv ℝ (fderiv ℝ F) (c_star_traj t, u_star t)
        let v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := (c_tilde t, u_tilde t)
        have hv_sq : ‖v‖ ^ 2 ≤ ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2 := by
          change (max ‖c_tilde t‖ ‖u_tilde t‖) ^ 2 ≤ _
          rcases le_total ‖c_tilde t‖ ‖u_tilde t‖ with hle | hle
          · rw [max_eq_right hle]; linarith [sq_nonneg ‖c_tilde t‖]
          · rw [max_eq_left hle]; linarith [sq_nonneg ‖u_tilde t‖]
        have hDvv : ‖D v v‖ ≤ M_H * (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) :=
          ((D v).le_opNorm v).trans <|
            (mul_le_mul_of_nonneg_right (D.le_opNorm v) (norm_nonneg v)).trans <| by
              rw [mul_assoc, ← sq]; exact mul_le_mul (hH_bound t ht) hv_sq (sq_nonneg _) hMH
        calc ‖rem t‖ = |inner ℝ (p_star t) (D v v)| := Real.norm_eq_abs _
          _ ≤ ‖p_star t‖ * ‖D v v‖ := abs_real_inner_le_norm _ _
          _ ≤ (C_p * Real.sqrt eps) * (M_H * (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2)) :=
              mul_le_mul (hp_bound t ht) hDvv (norm_nonneg _) (mul_nonneg hCp (Real.sqrt_nonneg _))
          _ = (C_p * M_H * Real.sqrt eps) * (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) := by ring
    _ = C_p * M_H * Real.sqrt eps * ∫ t in (0 : ℝ)..T, (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) :=
        intervalIntegral.integral_const_mul _ _

/-- **Small-$\varepsilon$ positive definiteness of the nonlinear strong-regime second variation**:
if `C_p * M_H * √ε < min zeta 1` (`chi ≥ 0`, `T > 0`), `secondVariation` is strictly positive on
every nonzero continuous perturbation `(c_tilde, u_tilde)`. -/
theorem strong_secondVariation_pos_for_small_eps
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {p_star c_star_traj c_tilde : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    {chi zeta eps T C_p M_H : ℝ} (hchi : 0 ≤ chi) (hT : 0 < T) (hCp : 0 ≤ C_p) (hMH : 0 ≤ M_H)
    (hsmall : C_p * M_H * Real.sqrt eps < min zeta 1)
    (hc_tilde : ContinuousOn c_tilde (Icc 0 T)) (hu_tilde : ContinuousOn u_tilde (Icc 0 T))
    (hr_C2 : ∀ t ∈ Icc 0 T,
      ContDiffAt ℝ 2 (fun z : _ × _ ↦ r z.1 z.2 eps) (c_star_traj t, u_star t))
    (hH_bound : ∀ t ∈ Icc 0 T,
      ‖fderiv ℝ (fderiv ℝ (fun z : _ × _ ↦ r z.1 z.2 eps)) (c_star_traj t, u_star t)‖ ≤ M_H)
    (hp_bound : ∀ t ∈ Icc 0 T, ‖p_star t‖ ≤ C_p * Real.sqrt eps)
    (hrem_int : IntervalIntegrable (fun t ↦ inner ℝ (p_star t)
      (fderiv ℝ (fderiv ℝ (fun z : _ × _ ↦ r z.1 z.2 eps)) (c_star_traj t, u_star t)
        (c_tilde t, u_tilde t) (c_tilde t, u_tilde t))) volume 0 T)
    (hne : ∃ t ∈ Icc 0 T, c_tilde t ≠ 0 ∨ u_tilde t ≠ 0) :
    0 < secondVariation r p_star chi zeta eps T c_star_traj u_star c_tilde u_tilde := by
  have hbound := strong_secondVariation_approx_bound (chi := chi) (zeta := zeta) hT.le hCp hMH
    hc_tilde hu_tilde hr_C2 hH_bound hp_bound hrem_int
  let I := ∫ t in (0 : ℝ)..T, (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2)
  have hI_pos : 0 < I := by
    simpa [strongSecondVariation_apply, I] using
      strongSecondVariation_pos_of_ne_zero (chi := 0) (zeta := 1) le_rfl one_pos hT
        hc_tilde hu_tilde hne
  have hmin_le : min zeta 1 * I ≤ strongSecondVariation chi zeta T c_tilde u_tilde := by
    rw [strongSecondVariation_apply, ← intervalIntegral.integral_const_mul]
    have hterm : 0 ≤ chi * ‖c_tilde T‖ ^ 2 := by positivity
    have hint : ∫ t in (0 : ℝ)..T, min zeta 1 * (‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..T, (zeta * ‖c_tilde t‖ ^ 2 + ‖u_tilde t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT.le
        ((continuousOn_const.mul ((hc_tilde.norm.pow 2).add
          (hu_tilde.norm.pow 2))).intervalIntegrable_of_Icc hT.le)
        (((continuousOn_const.mul (hc_tilde.norm.pow 2)).add
          (hu_tilde.norm.pow 2)).intervalIntegrable_of_Icc hT.le)
        fun t _ ↦ by
          have h1 := mul_le_mul_of_nonneg_right (min_le_left zeta 1) (sq_nonneg ‖c_tilde t‖)
          have h2 := mul_le_mul_of_nonneg_right (min_le_right zeta 1) (sq_nonneg ‖u_tilde t‖)
          linarith
    linarith
  linarith [mul_lt_mul_of_pos_right hsmall hI_pos, (abs_le.mp hbound).1]

end StrongRegimeSecondVariation

/-! ### Part 2: Intermediate Control Regime (`appendix.tex` lines 113–132, Eq. `eq:2var_int`) -/

section IntermediateRegimeSecondVariation

variable {n m : ℕ}

/-- Intermediate-regime leading second variation functional in slow time (`eq:2var_int`). -/
noncomputable def intermediateSecondVariation (chiTilde zetaTilde T_tau : ℝ)
    (a_hat : ℝ → ℝ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  chiTilde * a_hat T_tau ^ 2 +
    ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2)

lemma intermediateSecondVariation_def (chiTilde zetaTilde T_tau : ℝ) :
    intermediateSecondVariation (m := m) chiTilde zetaTilde T_tau = fun a_hat u_tilde ↦
      chiTilde * a_hat T_tau ^ 2 +
        ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2) := by rfl

@[simp, grind =]
lemma intermediateSecondVariation_apply (chiTilde zetaTilde T_tau : ℝ)
    (a_hat : ℝ → ℝ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    intermediateSecondVariation chiTilde zetaTilde T_tau a_hat u_tilde =
      chiTilde * a_hat T_tau ^ 2 +
        ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2) := by rfl

/-- Scalar-control intermediate-regime second variation functional for `intermediateReducedBolza`.
-/
noncomputable def intermediateSecondVariationScalar (chiTilde zetaTilde T_tau : ℝ)
    (a_hat v_tilde : ℝ → ℝ) : ℝ :=
  chiTilde * a_hat T_tau ^ 2 +
    ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + v_tilde tau ^ 2)

lemma intermediateSecondVariationScalar_def (chiTilde zetaTilde T_tau : ℝ) :
    intermediateSecondVariationScalar chiTilde zetaTilde T_tau = fun a_hat v_tilde ↦
      chiTilde * a_hat T_tau ^ 2 +
        ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + v_tilde tau ^ 2) := by rfl

@[simp, grind =]
lemma intermediateSecondVariationScalar_apply (chiTilde zetaTilde T_tau : ℝ)
    (a_hat v_tilde : ℝ → ℝ) :
    intermediateSecondVariationScalar chiTilde zetaTilde T_tau a_hat v_tilde =
      chiTilde * a_hat T_tau ^ 2 +
        ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + v_tilde tau ^ 2) := by rfl

/-- Exact agreement between `(deriv^[2] intermediateReducedBolza) 0` and
`intermediateSecondVariationScalar`. -/
theorem secondDeriv_intermediateReducedBolza_eq
    {A_star A_bar a_hat v_bar v_tilde : ℝ → ℝ} {chiTilde zetaTilde T_tau : ℝ} (hT : 0 ≤ T_tau)
    (hAs : ContinuousOn A_star (Icc 0 T_tau)) (hAb : ContinuousOn A_bar (Icc 0 T_tau))
    (hah : ContinuousOn a_hat (Icc 0 T_tau)) (hvb : ContinuousOn v_bar (Icc 0 T_tau))
    (hvt : ContinuousOn v_tilde (Icc 0 T_tau)) :
    (deriv^[2] (fun s : ℝ ↦ intermediateReducedBolza A_star chiTilde zetaTilde T_tau
      (fun τ ↦ A_bar τ + s * a_hat τ) (fun τ ↦ v_bar τ + s * v_tilde τ))) 0 =
      intermediateSecondVariationScalar chiTilde zetaTilde T_tau a_hat v_tilde := by
  let g0 : ℝ → ℝ := fun τ ↦ zetaTilde * (A_bar τ - A_star τ) ^ 2 + v_bar τ ^ 2
  let g1 : ℝ → ℝ := fun τ ↦ 2 * zetaTilde * (A_bar τ - A_star τ) * a_hat τ + 2 * v_bar τ * v_tilde τ
  let g2 : ℝ → ℝ := fun τ ↦ zetaTilde * a_hat τ ^ 2 + v_tilde τ ^ 2
  have hg0 : IntervalIntegrable g0 volume 0 T_tau :=
    ((continuousOn_const.mul ((hAb.sub hAs).pow 2)).add (hvb.pow 2)).intervalIntegrable_of_Icc hT
  have hg1 : IntervalIntegrable g1 volume 0 T_tau := (((continuousOn_const.mul (hAb.sub hAs)).mul
    hah).add ((continuousOn_const.mul hvb).mul hvt)).intervalIntegrable_of_Icc hT
  have hg2 : IntervalIntegrable g2 volume 0 T_tau :=
    ((continuousOn_const.mul (hah.pow 2)).add (hvt.pow 2)).intervalIntegrable_of_Icc hT
  let a₀ : ℝ := (1 / 2) * (∫ τ in (0 : ℝ)..T_tau, g0 τ) +
    (chiTilde / 2) * (A_bar T_tau - A_star T_tau) ^ 2
  let a₁ : ℝ := (1 / 2) * (∫ τ in (0 : ℝ)..T_tau, g1 τ) +
    chiTilde * (A_bar T_tau - A_star T_tau) * a_hat T_tau
  let a₂ : ℝ := intermediateSecondVariationScalar chiTilde zetaTilde T_tau a_hat v_tilde
  have hquad : (fun s : ℝ ↦ intermediateReducedBolza A_star chiTilde zetaTilde T_tau
      (fun τ ↦ A_bar τ + s * a_hat τ) (fun τ ↦ v_bar τ + s * v_tilde τ)) =
      fun s : ℝ ↦ a₀ + a₁ * s + (a₂ / 2) * s ^ 2 := by
    ext s
    rw [intermediateReducedBolza_apply, intervalIntegral.integral_congr
        (g := fun τ ↦ (g0 τ + s * g1 τ) + s ^ 2 * g2 τ) fun τ _ ↦ by dsimp only [g0, g1, g2]; ring,
      intervalIntegral.integral_add (hg0.add (hg1.const_mul s)) (hg2.const_mul (s ^ 2)),
      intervalIntegral.integral_add hg0 (hg1.const_mul s),
      intervalIntegral.integral_const_mul s g1, intervalIntegral.integral_const_mul (s ^ 2) g2]
    dsimp only [a₀, a₁, a₂, intermediateSecondVariationScalar, g2]; ring
  rw [hquad]; exact secondDeriv_quadratic a₀ a₁ a₂ 0

/-- **Linearized intermediate solvability equations (`appendix.tex` line 129)**: differentiating a
`C²` family solving `A_s' = -β_c Q_s`, `Q_s' = -ζ̃ (A_s - A*)` at `s = 0` yields `ã_c' = -β_c Q̃`,
`Q̃' = -ζ̃ ã_c`. -/
theorem intermediate_linearized_solvability {beta_c zetaTilde tau : ℝ} {A_star : ℝ → ℝ}
    {A_fam Q_fam : ℝ → ℝ → ℝ}
    (hA_C2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ A_fam q.1 q.2) (0, tau))
    (hQ_C2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Q_fam q.1 q.2) (0, tau))
    (hA_ode : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ A_fam s t) (-beta_c * Q_fam s tau) tau)
    (hQ_ode : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t ↦ Q_fam s t) (-zetaTilde * (A_fam s tau - A_star tau)) tau) :
    let a_tilde : ℝ → ℝ := fun t ↦ deriv (fun s ↦ A_fam s t) 0
    let Q_tilde : ℝ → ℝ := fun t ↦ deriv (fun s ↦ Q_fam s t) 0
    HasDerivAt a_tilde (-beta_c * Q_tilde tau) tau ∧
      HasDerivAt Q_tilde (-zetaTilde * a_tilde tau) tau :=
  ⟨hasDerivAt_deriv_s_of_hasDerivAt_t hA_C2 hA_ode
      ((hasDerivAt_s_of_contDiffAt hQ_C2).const_mul (-beta_c)),
    hasDerivAt_deriv_s_of_hasDerivAt_t hQ_C2 hQ_ode
      (((hasDerivAt_s_of_contDiffAt hA_C2).sub_const (A_star tau)).const_mul (-zetaTilde))⟩

/-- Nonnegativity of `intermediateSecondVariation` for `chiTilde, zetaTilde, T_tau ≥ 0`. -/
theorem intermediateSecondVariation_nonneg {chiTilde zetaTilde T_tau : ℝ} (hchi : 0 ≤ chiTilde)
    (hzeta : 0 ≤ zetaTilde) (hT : 0 ≤ T_tau) (a_hat : ℝ → ℝ)
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ intermediateSecondVariation chiTilde zetaTilde T_tau a_hat u_tilde := by
  rw [intermediateSecondVariation_apply]
  exact add_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity)

/-- Strict positive definiteness of `intermediateSecondVariation`. -/
theorem intermediateSecondVariation_pos_of_ne_zero {chiTilde zetaTilde T_tau : ℝ}
    (hchi : 0 ≤ chiTilde) (hzeta : 0 < zetaTilde) (hT : 0 < T_tau)
    {a_hat : ℝ → ℝ} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (ha : ContinuousOn a_hat (Icc 0 T_tau)) (hu : ContinuousOn u_tilde (Icc 0 T_tau))
    (hne : ∃ τ ∈ Icc 0 T_tau, a_hat τ ≠ 0 ∨ u_tilde τ ≠ 0) :
    0 < intermediateSecondVariation chiTilde zetaTilde T_tau a_hat u_tilde := by
  rw [intermediateSecondVariation_apply]
  refine weighted_quad_pos hchi hT continuousOn_const ha hu.norm (fun _ _ ↦ hzeta) ?_
  rcases hne with ⟨τ, hτ, ha_ne | hu_ne⟩
  · exact ⟨τ, hτ, Or.inl ha_ne⟩
  · exact ⟨τ, hτ, Or.inr (norm_ne_zero_iff.mpr hu_ne)⟩

/-- Strict positive definiteness of `intermediateSecondVariationScalar`. -/
theorem intermediateSecondVariationScalar_pos_of_ne_zero {chiTilde zetaTilde T_tau : ℝ}
    (hchi : 0 ≤ chiTilde) (hzeta : 0 < zetaTilde) (hT : 0 < T_tau)
    {a_hat v_tilde : ℝ → ℝ} (ha : ContinuousOn a_hat (Icc 0 T_tau))
    (hv : ContinuousOn v_tilde (Icc 0 T_tau))
    (hne : ∃ τ ∈ Icc 0 T_tau, a_hat τ ≠ 0 ∨ v_tilde τ ≠ 0) :
    0 < intermediateSecondVariationScalar chiTilde zetaTilde T_tau a_hat v_tilde := by
  rw [intermediateSecondVariationScalar_apply]
  exact weighted_quad_pos hchi hT continuousOn_const ha hv (fun _ _ ↦ hzeta) hne

private lemma scaled_strongSecondVariation_decomp {α chiTilde zetaTilde T_tau : ℝ} (hα : 0 < α)
    (hT : 0 ≤ T_tau) {v_c : EuclideanSpace ℝ (Fin n)} (hv_c : ‖v_c‖ = 1)
    {a_hat : ℝ → ℝ} {c_tilde c_s : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (ha : ContinuousOn a_hat (Icc 0 T_tau)) (hcs : ContinuousOn c_s (Icc 0 T_tau))
    (hu : ContinuousOn u_tilde (Icc 0 T_tau))
    (hdecomp : ∀ τ ∈ Icc 0 T_tau, c_tilde (τ / α) = α⁻¹ • (a_hat τ • v_c) + c_s τ) :
    α * strongSecondVariation (α * chiTilde) (α ^ 2 * zetaTilde) (T_tau / α)
        c_tilde (fun t ↦ u_tilde (α * t)) =
      intermediateSecondVariation chiTilde zetaTilde T_tau a_hat u_tilde +
        2 * α * (chiTilde * a_hat T_tau * inner ℝ v_c (c_s T_tau) +
          ∫ tau in (0 : ℝ)..T_tau, zetaTilde * a_hat tau * inner ℝ v_c (c_s tau)) +
        α ^ 2 * (chiTilde * ‖c_s T_tau‖ ^ 2 +
          ∫ tau in (0 : ℝ)..T_tau, zetaTilde * ‖c_s tau‖ ^ 2) := by
  have hα_ne : α ≠ 0 := hα.ne'
  have hnorm : ∀ τ ∈ Icc 0 T_tau, α ^ 2 * ‖c_tilde (τ / α)‖ ^ 2 =
      a_hat τ ^ 2 + 2 * α * (a_hat τ * inner ℝ v_c (c_s τ)) + α ^ 2 * ‖c_s τ‖ ^ 2 := by
    intro τ hτ
    rw [hdecomp τ hτ, norm_add_sq_real, norm_smul, norm_smul, hv_c, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]
    field_simp [hα_ne]
  rw [strongSecondVariation_apply, intermediateSecondVariation_apply]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun tau ↦ α ^ 2 * zetaTilde * ‖c_tilde (tau / α)‖ ^ 2 + ‖u_tilde tau‖ ^ 2)
    hα_ne (a := (0 : ℝ)) (b := T_tau / α)
  rw [mul_zero, mul_div_cancel₀ _ hα_ne, smul_eq_mul] at hcomp
  have hchg : (∫ t in (0 : ℝ)..(T_tau / α),
        (α ^ 2 * zetaTilde * ‖c_tilde t‖ ^ 2 + ‖u_tilde (α * t)‖ ^ 2)) =
      α⁻¹ * ∫ tau in (0 : ℝ)..T_tau,
        (α ^ 2 * zetaTilde * ‖c_tilde (tau / α)‖ ^ 2 + ‖u_tilde tau‖ ^ 2) := by
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_div_cancel_left₀ _ hα_ne]
  have hi1 : IntervalIntegrable (fun tau ↦ zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2)
      volume 0 T_tau :=
    ((continuousOn_const.mul (ha.pow 2)).add (hu.norm.pow 2)).intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable (fun tau ↦ zetaTilde * a_hat tau * inner ℝ v_c (c_s tau))
      volume 0 T_tau :=
    ((continuousOn_const.mul ha).mul (continuousOn_const.inner hcs)).intervalIntegrable_of_Icc hT
  have hi3 : IntervalIntegrable (fun tau ↦ zetaTilde * ‖c_s tau‖ ^ 2) volume 0 T_tau :=
    (continuousOn_const.mul (hcs.norm.pow 2)).intervalIntegrable_of_Icc hT
  rw [hchg, intervalIntegral.integral_congr (g := fun tau ↦
        (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2) +
          (2 * α * (zetaTilde * a_hat tau * inner ℝ v_c (c_s tau)) +
            α ^ 2 * (zetaTilde * ‖c_s tau‖ ^ 2))) fun tau htau ↦ by
      rw [uIcc_of_le hT] at htau
      linear_combination zetaTilde * hnorm tau htau,
    intervalIntegral.integral_add hi1 ((hi2.const_mul _).add (hi3.const_mul _)),
    intervalIntegral.integral_add (hi2.const_mul _) (hi3.const_mul _),
    intervalIntegral.integral_const_mul (2 * α), intervalIntegral.integral_const_mul (α ^ 2)]
  have hT_n := hnorm T_tau (right_mem_Icc.mpr hT)
  linear_combination chiTilde * hT_n +
    ((∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2)) +
      (2 * α * (∫ tau in (0 : ℝ)..T_tau, zetaTilde * a_hat tau * inner ℝ v_c (c_s tau)) +
        α ^ 2 * ∫ tau in (0 : ℝ)..T_tau, zetaTilde * ‖c_s tau‖ ^ 2)) * mul_inv_cancel₀ hα_ne

/-- **Exact physical-to-slow-time modal rescaling in the intermediate regime**: leading order is
`ε^{-1/2} * intermediateSecondVariation`, cross terms are `O(1)`, and pure stable modes are
`O(ε^{1/2})` (subleading by `O(ε)`). -/
theorem intermediate_quadratic_secondVariation_rescaled
    {eps chiTilde zetaTilde T_tau : ℝ} (heps : 0 < eps) (hT : 0 ≤ T_tau)
    {v_c : EuclideanSpace ℝ (Fin n)} (hv_c : ‖v_c‖ = 1)
    {a_hat : ℝ → ℝ} {c_tilde c_s : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (ha : ContinuousOn a_hat (Icc 0 T_tau)) (hcs : ContinuousOn c_s (Icc 0 T_tau))
    (hu : ContinuousOn u_tilde (Icc 0 T_tau))
    (hdecomp : ∀ τ ∈ Icc 0 T_tau,
      c_tilde (τ / Real.sqrt eps) = (Real.sqrt eps)⁻¹ • (a_hat τ • v_c) + c_s τ) :
    Real.sqrt eps * strongSecondVariation (Real.sqrt eps * chiTilde) (eps * zetaTilde)
        (T_tau / Real.sqrt eps) c_tilde (fun t ↦ u_tilde (Real.sqrt eps * t)) =
      intermediateSecondVariation chiTilde zetaTilde T_tau a_hat u_tilde +
        2 * Real.sqrt eps * (chiTilde * a_hat T_tau * inner ℝ v_c (c_s T_tau) +
          ∫ tau in (0 : ℝ)..T_tau, zetaTilde * a_hat tau * inner ℝ v_c (c_s tau)) +
        eps * (chiTilde * ‖c_s T_tau‖ ^ 2 +
          ∫ tau in (0 : ℝ)..T_tau, zetaTilde * ‖c_s tau‖ ^ 2) := by
  have h := scaled_strongSecondVariation_decomp (chiTilde := chiTilde) (zetaTilde := zetaTilde)
    (Real.sqrt_pos.mpr heps) hT hv_c ha hcs hu hdecomp
  rwa [Real.sq_sqrt heps.le] at h

/-- **Appendix A intermediate scaling erratum (`appendix.tex` lines 115–126, Eq. `eq:2var_int`)**:
for a constant unit control perturbation `ũ ≡ u₀` (`‖u₀‖ = 1`, `c̃ ≡ 0`), the physical second
variation equals `ε^{-1/2} T_τ` — distinct from `ε^{-3/2} T_τ` whenever `ε ≠ 1` — while rescaling
by `ε⁻¹` recovers `ε^{-3/2} T_τ`. -/
theorem appendixA_intermediate_scaling_erratum {eps chiTilde zetaTilde T_tau : ℝ}
    (heps : 0 < eps) (hT : 0 < T_tau) {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : ‖u₀‖ = 1) :
    strongSecondVariation (Real.sqrt eps * chiTilde) (eps * zetaTilde)
        (T_tau / Real.sqrt eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) =
        (Real.sqrt eps)⁻¹ * T_tau ∧
      strongSecondVariation (Real.sqrt eps * chiTilde) (eps * zetaTilde)
        (T_tau / Real.sqrt eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) =
        eps ^ (-(1 / 2 : ℝ)) * T_tau ∧
      (eps ≠ 1 →
        strongSecondVariation (Real.sqrt eps * chiTilde) (eps * zetaTilde)
          (T_tau / Real.sqrt eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) ≠
          eps ^ (-(3 / 2 : ℝ)) * T_tau) ∧
      eps⁻¹ * strongSecondVariation (Real.sqrt eps * chiTilde) (eps * zetaTilde)
        (T_tau / Real.sqrt eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) =
        eps ^ (-(3 / 2 : ℝ)) * T_tau := by
  have hs_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps
  have hval : strongSecondVariation (Real.sqrt eps * chiTilde) (eps * zetaTilde)
      (T_tau / Real.sqrt eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) =
      (Real.sqrt eps)⁻¹ * T_tau := by
    rw [strongSecondVariation_apply]
    simp only [Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
      hu₀, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
  have hrpow1 : (Real.sqrt eps)⁻¹ = eps ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg heps.le, Real.sqrt_eq_rpow]
  have hrpow3 : eps⁻¹ * (Real.sqrt eps)⁻¹ = eps ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num, Real.rpow_add heps,
      Real.rpow_neg_one, ← hrpow1]
  refine ⟨hval, by rw [hval, hrpow1], fun hne heq ↦ hne ?_, by rw [hval, ← mul_assoc, hrpow3]⟩
  rw [hval, ← hrpow3] at heq
  have hmul := congrArg (· * Real.sqrt eps) (mul_right_cancel₀ hT.ne' heq)
  simp only [inv_mul_cancel₀ hs_pos.ne', mul_assoc] at hmul
  exact inv_eq_one.mp (by linarith)

end IntermediateRegimeSecondVariation

/-! ### Part 3: Weak Control Regime (`appendix.tex` lines 133–167, Eqs. 146–162) -/

section WeakRegimeSecondVariation

variable {n m : ℕ}

/-- **Linearized weak-regime solvability equations (Eqs. 146–149)**. -/
theorem weak_linearized_solvability {μ ν β_c zetaTilde tau : ℝ} {A_star : ℝ → ℝ}
    {A_fam Q_fam : ℝ → ℝ → ℝ}
    (hA_C2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ A_fam q.1 q.2) (0, tau))
    (hQ_C2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Q_fam q.1 q.2) (0, tau))
    (hA_ode : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t ↦ A_fam s t)
        (μ * A_fam s tau + ν * A_fam s tau ^ 3 - β_c * Q_fam s tau) tau)
    (hQ_ode : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t ↦ Q_fam s t)
        (zetaTilde * (A_star tau - A_fam s tau) - 3 * ν * A_fam s tau ^ 2 * Q_fam s tau -
          μ * Q_fam s tau) tau) :
    let A_bar := A_fam 0
    let Q_bar := Q_fam 0
    let a_tilde : ℝ → ℝ := fun t ↦ deriv (fun s ↦ A_fam s t) 0
    let Q_tilde : ℝ → ℝ := fun t ↦ deriv (fun s ↦ Q_fam s t) 0
    HasDerivAt a_tilde ((μ + 3 * ν * A_bar tau ^ 2) * a_tilde tau - β_c * Q_tilde tau) tau ∧
      HasDerivAt Q_tilde
        (-zetaTilde * a_tilde tau - 6 * ν * A_bar tau * Q_bar tau * a_tilde tau -
          (μ + 3 * ν * A_bar tau ^ 2) * Q_tilde tau) tau := by
  have hAs := hasDerivAt_s_of_contDiffAt hA_C2
  have hQs := hasDerivAt_s_of_contDiffAt hQ_C2
  exact ⟨hasDerivAt_deriv_s_of_hasDerivAt_t hA_C2 hA_ode
      ((((hAs.const_mul μ).add ((hAs.fun_pow 3).const_mul ν)).sub
        (hQs.const_mul β_c)).congr_deriv (by ring)),
    hasDerivAt_deriv_s_of_hasDerivAt_t hQ_C2 hQ_ode
      ((((((hasDerivAt_const (0 : ℝ) (A_star tau)).sub hAs).const_mul zetaTilde).sub
        (((hAs.fun_pow 2).const_mul (3 * ν)).mul hQs)).sub
        (hQs.const_mul μ)).congr_deriv (by ring))⟩

/-- Exact second partial derivative `∂² H_reduced / ∂A² = ζ̃ + 6 ν A Q` (`appendix.tex` line 163).
-/
lemma hasDerivAt_weakReducedHam_second_A (μ ν β_c zetaTilde A_star A Q : ℝ) :
    HasDerivAt (fun a ↦ deriv (fun x ↦ weakReducedHam μ ν β_c zetaTilde A_star x Q) a)
      (zetaTilde + 6 * ν * A * Q) A := by
  rw [show (fun a ↦ deriv (fun x ↦ weakReducedHam μ ν β_c zetaTilde A_star x Q) a) =
      fun a ↦ -(zetaTilde * (A_star - a) - 3 * ν * a ^ 2 * Q - μ * Q) from
    funext fun a ↦ (hasDerivAt_weakReducedHam_A μ ν β_c zetaTilde A_star a Q).deriv]
  exact (((((hasDerivAt_const A A_star).sub (hasDerivAt_id' A)).const_mul zetaTilde).sub
    (((hasDerivAt_pow 2 A).const_mul (3 * ν)).mul_const Q)).sub_const (μ * Q)).neg.congr_deriv
    (by norm_num; ring)

/-- Evaluative form: `∂²_A H_reduced(A, Q) = ζ̃ + 6 ν A Q`. -/
lemma secondDeriv_weakReducedHam_A (μ ν β_c zetaTilde A_star A Q : ℝ) :
    deriv (fun a ↦ deriv (fun x ↦ weakReducedHam μ ν β_c zetaTilde A_star x Q) a) A =
      zetaTilde + 6 * ν * A * Q :=
  (hasDerivAt_weakReducedHam_second_A μ ν β_c zetaTilde A_star A Q).deriv

/-- Weak-regime leading second variation functional (Eq. `eq:2var_weak`). -/
noncomputable def weakSecondVariation (ν chiTilde zetaTilde T_tau : ℝ)
    (A_bar Q_bar a_hat : ℝ → ℝ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  chiTilde * a_hat T_tau ^ 2 + ∫ tau in (0 : ℝ)..T_tau,
    (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2 + 6 * ν * A_bar tau * Q_bar tau * a_hat tau ^ 2)

lemma weakSecondVariation_def (ν chiTilde zetaTilde T_tau : ℝ) :
    weakSecondVariation (m := m) ν chiTilde zetaTilde T_tau = fun A_bar Q_bar a_hat u_tilde ↦
      chiTilde * a_hat T_tau ^ 2 + ∫ tau in (0 : ℝ)..T_tau,
        (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2 +
          6 * ν * A_bar tau * Q_bar tau * a_hat tau ^ 2) := by rfl

@[simp, grind =]
lemma weakSecondVariation_apply (ν chiTilde zetaTilde T_tau : ℝ)
    (A_bar Q_bar a_hat : ℝ → ℝ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    weakSecondVariation ν chiTilde zetaTilde T_tau A_bar Q_bar a_hat u_tilde =
      chiTilde * a_hat T_tau ^ 2 + ∫ tau in (0 : ℝ)..T_tau,
        (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2 +
          6 * ν * A_bar tau * Q_bar tau * a_hat tau ^ 2) := by rfl

/-- Scalar-control weak-regime second variation functional for `weakCenterManifoldBolza`. -/
noncomputable def weakSecondVariationScalar (ν chiTilde zetaTilde T_tau : ℝ)
    (A_bar Q_bar a_hat v_tilde : ℝ → ℝ) : ℝ :=
  chiTilde * a_hat T_tau ^ 2 + ∫ tau in (0 : ℝ)..T_tau,
    (zetaTilde * a_hat tau ^ 2 + v_tilde tau ^ 2 + 6 * ν * A_bar tau * Q_bar tau * a_hat tau ^ 2)

lemma weakSecondVariationScalar_def (ν chiTilde zetaTilde T_tau : ℝ) :
    weakSecondVariationScalar ν chiTilde zetaTilde T_tau = fun A_bar Q_bar a_hat v_tilde ↦
      chiTilde * a_hat T_tau ^ 2 + ∫ tau in (0 : ℝ)..T_tau,
        (zetaTilde * a_hat tau ^ 2 + v_tilde tau ^ 2 +
          6 * ν * A_bar tau * Q_bar tau * a_hat tau ^ 2) := by rfl

@[simp, grind =]
lemma weakSecondVariationScalar_apply (ν chiTilde zetaTilde T_tau : ℝ)
    (A_bar Q_bar a_hat v_tilde : ℝ → ℝ) :
    weakSecondVariationScalar ν chiTilde zetaTilde T_tau A_bar Q_bar a_hat v_tilde =
      chiTilde * a_hat T_tau ^ 2 + ∫ tau in (0 : ℝ)..T_tau,
        (zetaTilde * a_hat tau ^ 2 + v_tilde tau ^ 2 +
          6 * ν * A_bar tau * Q_bar tau * a_hat tau ^ 2) := by rfl

/-- Identification of the integrand of `weakSecondVariation` with
`(∂²_A H_reduced) * â² + ‖ũ‖²` (`appendix.tex` line 163). -/
theorem weakSecondVariation_eq_ham_secondDeriv (μ ν β_c chiTilde zetaTilde T_tau : ℝ)
    (A_star A_bar Q_bar a_hat : ℝ → ℝ) (u_tilde : ℝ → EuclideanSpace ℝ (Fin m)) :
    weakSecondVariation ν chiTilde zetaTilde T_tau A_bar Q_bar a_hat u_tilde =
      chiTilde * a_hat T_tau ^ 2 + ∫ tau in (0 : ℝ)..T_tau,
        (deriv (fun a ↦ deriv (fun x ↦
          weakReducedHam μ ν β_c zetaTilde (A_star tau) x (Q_bar tau)) a) (A_bar tau) *
            a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2) := by
  rw [weakSecondVariation_apply]
  congr 1
  exact intervalIntegral.integral_congr fun tau _ ↦ by rw [secondDeriv_weakReducedHam_A]; ring

/-- **Weak-regime second-variation integration by parts**: eliminates the second state variation
`eta` against the extremal costate `Q_bar` into the curvature integral
`∫_0^{T_τ} 6 ν A_bar Q_bar â² dτ`. -/
theorem weak_secondVariation_ibp {μ ν chiTilde zetaTilde T_tau : ℝ} (hT : 0 ≤ T_tau)
    {A_star A_bar Q_bar a_hat eta : ℝ → ℝ}
    (hAs : ContinuousOn A_star (Icc 0 T_tau)) (hAb : ContinuousOn A_bar (Icc 0 T_tau))
    (hQb : ContinuousOn Q_bar (Icc 0 T_tau)) (hah : ContinuousOn a_hat (Icc 0 T_tau))
    (heta_0 : eta 0 = 0) (heta_cont : ContinuousOn eta (Icc 0 T_tau))
    (heta_ode : ∀ τ ∈ Ioo 0 T_tau,
      HasDerivAt eta ((μ + 3 * ν * A_bar τ ^ 2) * eta τ + 6 * ν * A_bar τ * a_hat τ ^ 2) τ)
    (hQ_ode : ∀ τ ∈ Ioo 0 T_tau,
      HasDerivAt Q_bar
        (zetaTilde * (A_star τ - A_bar τ) - (μ + 3 * ν * A_bar τ ^ 2) * Q_bar τ) τ)
    (hQ_term : Q_bar T_tau = chiTilde * (A_bar T_tau - A_star T_tau)) :
    chiTilde * (A_bar T_tau - A_star T_tau) * eta T_tau +
        ∫ tau in (0 : ℝ)..T_tau, zetaTilde * (A_bar tau - A_star tau) * eta tau =
      ∫ tau in (0 : ℝ)..T_tau, 6 * ν * A_bar tau * Q_bar tau * a_hat tau ^ 2 := by
  let f1 : ℝ → ℝ := fun τ ↦ zetaTilde * (A_bar τ - A_star τ) * eta τ
  let f2 : ℝ → ℝ := fun τ ↦ 6 * ν * A_bar τ * Q_bar τ * a_hat τ ^ 2
  have hf1 : IntervalIntegrable f1 volume 0 T_tau :=
    ((continuousOn_const.mul (hAb.sub hAs)).mul heta_cont).intervalIntegrable_of_Icc hT
  have hf2 : IntervalIntegrable f2 volume 0 T_tau :=
    ((((continuousOn_const.mul hAb).mul hQb).mul (hah.pow 2))).intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hQb.mul heta_cont)
    (fun τ hτ ↦ ((hQ_ode τ hτ).mul (heta_ode τ hτ)).congr_deriv (by dsimp only [f1, f2]; ring))
    (hf2.sub hf1)
  rw [intervalIntegral.integral_sub hf2 hf1, Pi.mul_apply, Pi.mul_apply, heta_0, mul_zero,
    sub_zero, hQ_term] at hftc
  linarith

private noncomputable def e1Vec : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma e1Vec_norm_sq (x : ℝ) : ‖x • e1Vec‖ ^ 2 = x ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq]
  simp [e1Vec]

private lemma e1Vec_inner (x y : ℝ) : inner ℝ (x • e1Vec) (y • e1Vec) = x * y := by
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have h1 : ‖e1Vec‖ ^ 2 = 1 := by simpa using e1Vec_norm_sq 1
  rw [h1, mul_one]

/-- **Exact second variation of the 1D weak center-manifold Bolza functional**: for a `C²`
one-parameter family `A_fam s` of admissible trajectories of `IsWeakCenterManifoldTrajectory`
under affine control variations `v_bar + s * v_tilde`, `(deriv^[2] J_weak) 0` equals
`weakSecondVariationScalar`. -/
theorem secondDeriv_weakCenterManifoldBolza_eq_weakSecondVariationScalar
    {μ ν β_c chiTilde zetaTilde T_tau A₀ : ℝ} (hT : 0 ≤ T_tau)
    {A_star Q_bar a_hat v_bar v_tilde : ℝ → ℝ} {A_fam : ℝ → ℝ → ℝ}
    {U_st : Set (ℝ × ℝ)} (hU_st : IsOpen U_st) (hmem_st : ∀ τ ∈ Icc 0 T_tau, (0, τ) ∈ U_st)
    (hA_fam_C2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ A_fam q.1 q.2) U_st)
    (hAs : ContinuousOn A_star (Icc 0 T_tau)) (hv_bar : ContinuousOn v_bar (Icc 0 T_tau))
    (hv_tilde : ContinuousOn v_tilde (Icc 0 T_tau))
    (hA_fam_traj : ∀ᶠ s in 𝓝 (0 : ℝ),
      IsWeakCenterManifoldTrajectory μ ν β_c T_tau A₀ (A_fam s) (fun τ ↦ v_bar τ + s * v_tilde τ))
    (hQ_cont : ContinuousOn Q_bar (Icc 0 T_tau))
    (hQ_ode : ∀ τ ∈ Ioo 0 T_tau,
      HasDerivAt Q_bar
        (zetaTilde * (A_star τ - A_fam 0 τ) - (μ + 3 * ν * A_fam 0 τ ^ 2) * Q_bar τ) τ)
    (hQ_term : Q_bar T_tau = chiTilde * (A_fam 0 T_tau - A_star T_tau))
    (ha_hat : ∀ τ ∈ Icc 0 T_tau, a_hat τ = deriv (fun s ↦ A_fam s τ) 0) :
    (deriv^[2] (fun s : ℝ ↦ weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau
      (A_fam s) (fun τ ↦ v_bar τ + s * v_tilde τ))) 0 =
      weakSecondVariationScalar ν chiTilde zetaTilde T_tau (A_fam 0) Q_bar a_hat v_tilde := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let p1 : E1 × E1 →L[ℝ] ℝ := p0.comp (.fst ℝ E1 E1)
  let p2 : E1 × E1 →L[ℝ] ℝ := p0.comp (.snd ℝ E1 E1)
  let r1 : E1 → E1 → ℝ → E1 := fun x v _ ↦ (μ * p0 x + ν * p0 x ^ 3 + Real.sqrt β_c * p0 v) • e1Vec
  let F : E1 × E1 → E1 := fun z ↦ r1 z.1 z.2 0
  have hp0_smul : ∀ x : ℝ, p0 (x • e1Vec) = x := fun x ↦ by
    change (x • e1Vec) 0 = x
    simp [e1Vec]
  have hF_C2 : ContDiffOn ℝ 2 F univ := by
    have hsc : ContDiff ℝ 2 (fun z : E1 × E1 ↦ μ * p1 z + ν * p1 z ^ 3 + Real.sqrt β_c * p2 z) :=
      ((contDiff_const.mul p1.contDiff).add (contDiff_const.mul (p1.contDiff.pow 3))).add
        (contDiff_const.mul p2.contDiff)
    exact (hsc.smul contDiff_const).contDiffOn
  have hF_fd : ∀ z : E1 × E1, fderiv ℝ F z =
      ((μ + 3 * ν * p1 z ^ 2) • p1 + Real.sqrt β_c • p2).smulRight e1Vec := fun z ↦ by
    have hsc : HasFDerivAt (fun w : E1 × E1 ↦ μ * p1 w + ν * p1 w ^ 3 + Real.sqrt β_c * p2 w)
        ((μ + 3 * ν * p1 z ^ 2) • p1 + Real.sqrt β_c • p2) z := by
      have h1 := ((p1.hasFDerivAt.const_mul μ).add
        (((hasDerivAt_pow 3 (p1 z)).hasFDerivAt.comp z p1.hasFDerivAt).const_mul ν)).add
        (p2.hasFDerivAt.const_mul (Real.sqrt β_c))
      refine h1.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Nat.cast_ofNat]
      norm_num; ring
    exact (hsc.smul_const e1Vec).fderiv
  have hF_fd2 : ∀ (z w₁ w₂ : E1 × E1),
      fderiv ℝ (fderiv ℝ F) z w₁ w₂ = (6 * ν * p1 z * p1 w₁ * p1 w₂) • e1Vec := fun z w₁ w₂ ↦ by
    let C1 : E1 × E1 →L[ℝ] E1 := p1.smulRight e1Vec
    let C2 : E1 × E1 →L[ℝ] E1 := (μ • p1 + Real.sqrt β_c • p2).smulRight e1Vec
    have hfun : fderiv ℝ F = fun w ↦ (3 * ν * p1 w ^ 2) • C1 + C2 := by
      funext w
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [hF_fd]
      simp only [C1, C2, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul,
        add_smul, smul_smul]
      abel_nf
    have hd : HasFDerivAt (fun w : E1 × E1 ↦ (3 * ν * p1 w ^ 2) • C1 + C2)
        ((((6 * ν * p1 z) • p1)).smulRight C1) z := by
      have hsc : HasFDerivAt (fun w : E1 × E1 ↦ 3 * ν * p1 w ^ 2) ((6 * ν * p1 z) • p1) z := by
        refine (((hasDerivAt_pow 2 (p1 z)).hasFDerivAt.comp z p1.hasFDerivAt).const_mul
          (3 * ν)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Nat.cast_ofNat]
        norm_num; ring
      exact (hsc.smul_const C1).add_const C2
    rw [hfun, hd.fderiv]
    simp only [C1, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul]
  have hrx_adj : ∀ (x v p : E1), (fderiv ℝ (fun y ↦ r1 y v 0) x).adjoint p =
      ((μ + 3 * ν * p0 x ^ 2) * p0 p) • e1Vec := fun x v p ↦ by
    apply ext_inner_left ℝ; intro h
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hdx : fderiv ℝ (fun y ↦ r1 y v 0) x = (fderiv ℝ F (x, v)).comp (.inl ℝ E1 E1) := by
      have hF_d := ((hF_C2.contDiffAt (isOpen_univ.mem_nhds (x := (x, v)) trivial)).differentiableAt
        (by norm_num)).hasFDerivAt
      exact (hF_d.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)).fderiv
    rw [hdx, ContinuousLinearMap.comp_apply, hF_fd]
    simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul, p1, p2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.inl_apply, map_zero, mul_zero, add_zero, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    have hpe : inner ℝ e1Vec p = p0 p := by
      rw [PiLp.inner_apply]; simp [e1Vec]; rfl
    have hhe : inner ℝ h e1Vec = p0 h := by
      rw [PiLp.inner_apply]; simp [e1Vec]; rfl
    rw [hpe, hhe]; ring
  let c_fam : ℝ → ℝ → E1 := fun s τ ↦ A_fam s τ • e1Vec
  have hbolza : ∀ s : ℝ, bolzaObjective (fun τ ↦ A_star τ • e1Vec) chiTilde zetaTilde T_tau
      (c_fam s) (fun τ ↦ v_bar τ • e1Vec + s • (v_tilde τ • e1Vec)) =
      weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau (A_fam s)
        (fun τ ↦ v_bar τ + s * v_tilde τ) := fun s ↦ by
    rw [bolzaObjective_apply, weakCenterManifoldBolza_apply, intervalIntegral.integral_const_mul]
    have h1 : ∀ τ, ‖c_fam s τ - A_star τ • e1Vec‖ ^ 2 = (A_fam s τ - A_star τ) ^ 2 := fun τ ↦ by
      rw [← sub_smul, e1Vec_norm_sq]
    have h2 : ∀ τ, ‖v_bar τ • e1Vec + s • (v_tilde τ • e1Vec)‖ ^ 2 =
        (v_bar τ + s * v_tilde τ) ^ 2 := fun τ ↦ by
      rw [smul_smul, ← add_smul, e1Vec_norm_sq]
    simp_rw [h1, h2]
  have hmain := secondDeriv_bolzaObjective_eq_secondVariation (r := r1)
    (c_target := fun τ ↦ A_star τ • e1Vec) (chi := chiTilde) (zeta := zetaTilde) (eps := 0) hT
    (c₀ := A₀ • e1Vec) (c_fam := c_fam) (p_star := fun τ ↦ Q_bar τ • e1Vec)
    (u_star := fun τ ↦ v_bar τ • e1Vec) (u_tilde := fun τ ↦ v_tilde τ • e1Vec)
    (c_tilde := fun τ ↦ a_hat τ • e1Vec) isOpen_univ hF_C2 hU_st hmem_st
    (hA_fam_C2.smul contDiffOn_const) (hAs.smul continuousOn_const) (hv_bar.smul continuousOn_const)
    (hv_tilde.smul continuousOn_const) (fun _ _ ↦ trivial)
    (hA_fam_traj.mono fun s hs ↦ by
      rcases isWeakCenterManifoldTrajectory_iff.mp hs with ⟨h0, hc, hd⟩
      refine isStateTrajectory_iff.mpr ⟨by simp [c_fam, h0], hc.smul continuousOn_const,
        fun τ hτ ↦ ((hd τ hτ).smul_const e1Vec).congr_deriv ?_⟩
      simp only [r1, c_fam, hp0_smul, smul_smul, ← add_smul])
    (hQ_cont.smul continuousOn_const)
    (fun τ hτ ↦ ((hQ_ode τ hτ).smul_const e1Vec).congr_deriv (by
      rw [hrx_adj]; simp only [c_fam, hp0_smul, ← sub_smul, ← neg_smul, smul_smul]; congr 1; ring))
    (by simp [c_fam, hQ_term, ← sub_smul, smul_smul])
    (fun τ hτ ↦ by
      have hd : HasDerivAt (fun s ↦ A_fam s τ)
          (fderiv ℝ (fun q : ℝ × ℝ ↦ A_fam q.1 q.2) (0, τ) (1, 0)) 0 := by
        simpa [Function.comp_def] using
          ((hA_fam_C2.contDiffAt (hU_st.mem_nhds (hmem_st τ hτ))).differentiableAt
            (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_prod_left 0 τ)
      have hsm := (hd.smul_const e1Vec).deriv
      change a_hat τ • e1Vec = deriv (fun s ↦ A_fam s τ • e1Vec) 0
      rw [hsm, ← hd.deriv, ha_hat τ hτ])
  change deriv (fun s ↦ deriv (fun s' ↦ weakCenterManifoldBolza A_star chiTilde zetaTilde T_tau
    (A_fam s') (fun τ ↦ v_bar τ + s' * v_tilde τ)) s) 0 = _
  simp_rw [← hbolza]
  rw [hmain, secondVariation_eq_total_sndFDeriv hT (fun _ _ ↦ hF_C2.contDiffAt
    (isOpen_univ.mem_nhds trivial)), weakSecondVariationScalar_apply, e1Vec_norm_sq]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change zetaTilde * ‖a_hat τ • e1Vec‖ ^ 2 + ‖v_tilde τ • e1Vec‖ ^ 2 +
    inner ℝ (Q_bar τ • e1Vec) (fderiv ℝ (fderiv ℝ F) (c_fam 0 τ, v_bar τ • e1Vec)
      (a_hat τ • e1Vec, v_tilde τ • e1Vec) (a_hat τ • e1Vec, v_tilde τ • e1Vec)) = _
  rw [hF_fd2, e1Vec_norm_sq, e1Vec_norm_sq, e1Vec_inner]
  simp only [p1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', c_fam, hp0_smul]
  ring

/-- **Exact physical-to-slow-time modal rescaling in the weak regime**: leading order is `O(ε⁻¹)`,
while pure stable modes enter at `O(ε)` (subleading by `O(ε²)`). -/
theorem weak_quadratic_secondVariation_rescaled
    {eps chiTilde zetaTilde T_tau : ℝ} (heps : 0 < eps) (hT : 0 ≤ T_tau)
    {v_c : EuclideanSpace ℝ (Fin n)} (hv_c : ‖v_c‖ = 1)
    {a_hat : ℝ → ℝ} {c_tilde c_s : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (ha : ContinuousOn a_hat (Icc 0 T_tau)) (hcs : ContinuousOn c_s (Icc 0 T_tau))
    (hu : ContinuousOn u_tilde (Icc 0 T_tau))
    (hdecomp : ∀ τ ∈ Icc 0 T_tau, c_tilde (τ / eps) = eps⁻¹ • (a_hat τ • v_c) + c_s τ) :
    eps * strongSecondVariation (eps * chiTilde) (eps ^ 2 * zetaTilde) (T_tau / eps)
        c_tilde (fun t ↦ u_tilde (eps * t)) =
      (chiTilde * a_hat T_tau ^ 2 +
        ∫ tau in (0 : ℝ)..T_tau, (zetaTilde * a_hat tau ^ 2 + ‖u_tilde tau‖ ^ 2)) +
        2 * eps * (chiTilde * a_hat T_tau * inner ℝ v_c (c_s T_tau) +
          ∫ tau in (0 : ℝ)..T_tau, zetaTilde * a_hat tau * inner ℝ v_c (c_s tau)) +
        eps ^ 2 * (chiTilde * ‖c_s T_tau‖ ^ 2 +
          ∫ tau in (0 : ℝ)..T_tau, zetaTilde * ‖c_s tau‖ ^ 2) := by
  rw [← intermediateSecondVariation_apply]
  exact scaled_strongSecondVariation_decomp (chiTilde := chiTilde) (zetaTilde := zetaTilde)
    heps hT hv_c ha hcs hu hdecomp

/-- **Appendix A weak scaling erratum (`appendix.tex` lines 136–162, Eq. `eq:2var_weak`)**: for a
constant unit control perturbation `ũ ≡ u₀` (`‖u₀‖ = 1`, `c̃ ≡ 0`), the physical second variation
equals `ε⁻¹ T_τ` — distinct from `ε⁻³ T_τ` whenever `ε ≠ 1` — while rescaling by `ε⁻²` recovers
`ε⁻³ T_τ`. -/
theorem appendixA_weak_scaling_erratum {eps chiTilde zetaTilde T_tau : ℝ}
    (heps : 0 < eps) (hT : 0 < T_tau) {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : ‖u₀‖ = 1) :
    strongSecondVariation (eps * chiTilde) (eps ^ 2 * zetaTilde)
        (T_tau / eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) = eps⁻¹ * T_tau ∧
      (eps ≠ 1 →
        strongSecondVariation (eps * chiTilde) (eps ^ 2 * zetaTilde)
          (T_tau / eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) ≠
          (eps ^ (-3 : ℤ)) * T_tau) ∧
      (eps⁻¹ ^ 2) * strongSecondVariation (eps * chiTilde) (eps ^ 2 * zetaTilde)
        (T_tau / eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) =
        (eps ^ (-3 : ℤ)) * T_tau := by
  have hval : strongSecondVariation (eps * chiTilde) (eps ^ 2 * zetaTilde)
      (T_tau / eps) (0 : ℝ → EuclideanSpace ℝ (Fin n)) (fun _ ↦ u₀) = eps⁻¹ * T_tau := by
    rw [strongSecondVariation_apply]
    simp only [Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
      hu₀, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
  have hz3 : eps ^ (-3 : ℤ) = eps⁻¹ ^ 3 := by rw [zpow_neg, inv_pow]; norm_cast
  refine ⟨hval, fun hne heq ↦ hne ?_, by rw [hval, hz3]; ring⟩
  rw [hval, hz3] at heq
  have hmul := congrArg (· * eps ^ 3) (mul_right_cancel₀ hT.ne' heq)
  have hsq : eps ^ 2 = 1 := by
    have hL : eps⁻¹ * eps ^ 3 = eps ^ 2 := by field_simp [heps.ne']
    have hR : eps⁻¹ ^ 3 * eps ^ 3 = 1 := by field_simp [heps.ne']
    rwa [hL, hR] at hmul
  nlinarith

/-- Sufficient positive-definiteness condition for `weakSecondVariation` when the effective
curvature weight `ζ̃ + 6 ν A_bar Q_bar` is strictly positive on `[0, T_τ]`. -/
theorem weakSecondVariation_pos_of_pos_weight {ν chiTilde zetaTilde T_tau : ℝ}
    (hchi : 0 ≤ chiTilde) (hT : 0 < T_tau) {A_bar Q_bar a_hat : ℝ → ℝ}
    {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hAb : ContinuousOn A_bar (Icc 0 T_tau)) (hQb : ContinuousOn Q_bar (Icc 0 T_tau))
    (ha : ContinuousOn a_hat (Icc 0 T_tau)) (hu : ContinuousOn u_tilde (Icc 0 T_tau))
    (hweight : ∀ τ ∈ Icc 0 T_tau, 0 < zetaTilde + 6 * ν * A_bar τ * Q_bar τ)
    (hne : ∃ τ ∈ Icc 0 T_tau, a_hat τ ≠ 0 ∨ u_tilde τ ≠ 0) :
    0 < weakSecondVariation ν chiTilde zetaTilde T_tau A_bar Q_bar a_hat u_tilde := by
  let w : ℝ → ℝ := fun τ ↦ zetaTilde + 6 * ν * A_bar τ * Q_bar τ
  rw [weakSecondVariation_apply, intervalIntegral.integral_congr
    (g := fun τ ↦ w τ * a_hat τ ^ 2 + ‖u_tilde τ‖ ^ 2) fun τ _ ↦ by dsimp only [w]; ring]
  refine weighted_quad_pos hchi hT
    (continuousOn_const.add ((continuousOn_const.mul hAb).mul hQb)) ha hu.norm hweight ?_
  rcases hne with ⟨τ, hτ, ha_ne | hu_ne⟩
  · exact ⟨τ, hτ, Or.inl ha_ne⟩
  · exact ⟨τ, hτ, Or.inr (norm_ne_zero_iff.mpr hu_ne)⟩

/-- Positive definiteness of `weakSecondVariation` when `ν * A_bar * Q_bar ≥ 0` on `[0, T_τ]`
(`appendix.tex` lines 164–166). -/
theorem weakSecondVariation_pos_of_nonneg_product {ν chiTilde zetaTilde T_tau : ℝ}
    (hchi : 0 ≤ chiTilde) (hzeta : 0 < zetaTilde) (hT : 0 < T_tau)
    {A_bar Q_bar a_hat : ℝ → ℝ} {u_tilde : ℝ → EuclideanSpace ℝ (Fin m)}
    (hAb : ContinuousOn A_bar (Icc 0 T_tau)) (hQb : ContinuousOn Q_bar (Icc 0 T_tau))
    (ha : ContinuousOn a_hat (Icc 0 T_tau)) (hu : ContinuousOn u_tilde (Icc 0 T_tau))
    (hprod : ∀ τ ∈ Icc 0 T_tau, 0 ≤ ν * A_bar τ * Q_bar τ)
    (hne : ∃ τ ∈ Icc 0 T_tau, a_hat τ ≠ 0 ∨ u_tilde τ ≠ 0) :
    0 < weakSecondVariation ν chiTilde zetaTilde T_tau A_bar Q_bar a_hat u_tilde :=
  weakSecondVariation_pos_of_pos_weight hchi hT hAb hQb ha hu
    (fun τ hτ ↦ by linarith [hprod τ hτ]) hne

/-- Scalar-control counterpart of `weakSecondVariation_pos_of_nonneg_product`. -/
theorem weakSecondVariationScalar_pos_of_nonneg_product {ν chiTilde zetaTilde T_tau : ℝ}
    (hchi : 0 ≤ chiTilde) (hzeta : 0 < zetaTilde) (hT : 0 < T_tau)
    {A_bar Q_bar a_hat v_tilde : ℝ → ℝ}
    (hAb : ContinuousOn A_bar (Icc 0 T_tau)) (hQb : ContinuousOn Q_bar (Icc 0 T_tau))
    (ha : ContinuousOn a_hat (Icc 0 T_tau)) (hv : ContinuousOn v_tilde (Icc 0 T_tau))
    (hprod : ∀ τ ∈ Icc 0 T_tau, 0 ≤ ν * A_bar τ * Q_bar τ)
    (hne : ∃ τ ∈ Icc 0 T_tau, a_hat τ ≠ 0 ∨ v_tilde τ ≠ 0) :
    0 < weakSecondVariationScalar ν chiTilde zetaTilde T_tau A_bar Q_bar a_hat v_tilde := by
  let w : ℝ → ℝ := fun τ ↦ zetaTilde + 6 * ν * A_bar τ * Q_bar τ
  rw [weakSecondVariationScalar_apply, intervalIntegral.integral_congr
    (g := fun τ ↦ w τ * a_hat τ ^ 2 + v_tilde τ ^ 2) fun τ _ ↦ by dsimp only [w]; ring]
  exact weighted_quad_pos hchi hT
    (continuousOn_const.add ((continuousOn_const.mul hAb).mul hQb)) ha hv
    (fun τ hτ ↦ by dsimp only [w]; linarith [hprod τ hτ]) hne

/-- **Failure of global positive definiteness in the weak control regime (`appendix.tex`
lines 164–166)**: at `μ = 2, ν = -1, β_c = 1, χ̃ = 1, ζ̃ = 1, A* ≡ 0, T_τ = 2`, the stationary
PMP extremal `(A_bar ≡ 1, Q_bar ≡ 1, v_bar ≡ -1)` has strictly negative second variation `-8 / 5`
along the feasible linearized perturbation `â(τ) = τ (2 - τ)`, `ṽ(τ) = 2 - 2 τ + τ (2 - τ)`. -/
theorem weakSecondVariationScalar_indefinite_witness :
    let A_star : ℝ → ℝ := fun _ ↦ 0
    let A_bar : ℝ → ℝ := fun _ ↦ 1
    let Q_bar : ℝ → ℝ := fun _ ↦ 1
    let v_bar : ℝ → ℝ := fun _ ↦ -1
    let a_hat : ℝ → ℝ := fun τ ↦ τ * (2 - τ)
    let v_tilde : ℝ → ℝ := fun τ ↦ 2 - 2 * τ + τ * (2 - τ)
    IsWeakCenterManifoldTrajectory 2 (-1) 1 2 1 A_bar v_bar ∧
      (∀ τ ∈ Icc (0 : ℝ) 2,
        HasDerivAt A_bar (2 * A_bar τ + (-1) * A_bar τ ^ 3 - 1 * Q_bar τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 2,
        HasDerivAt Q_bar
          (1 * (A_star τ - A_bar τ) - (2 + 3 * (-1) * A_bar τ ^ 2) * Q_bar τ) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 2, v_bar τ = -(Real.sqrt 1) * Q_bar τ) ∧
      Q_bar 2 = 1 * (A_bar 2 - A_star 2) ∧
      a_hat 0 = 0 ∧ a_hat 2 = 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) 2,
        HasDerivAt a_hat ((2 + 3 * (-1) * A_bar τ ^ 2) * a_hat τ + Real.sqrt 1 * v_tilde τ) τ) ∧
      weakSecondVariationScalar (-1) 1 1 2 A_bar Q_bar a_hat v_tilde = -8 / 5 ∧
      weakSecondVariationScalar (-1) 1 1 2 A_bar Q_bar a_hat v_tilde < 0 := by
  intro A_star A_bar Q_bar v_bar a_hat v_tilde
  have hlin : ∀ τ ∈ Icc (0 : ℝ) 2,
      HasDerivAt a_hat ((2 + 3 * (-1) * A_bar τ ^ 2) * a_hat τ + Real.sqrt 1 * v_tilde τ) τ :=
    fun τ _ ↦ ((hasDerivAt_id' τ).mul ((hasDerivAt_const τ (2 : ℝ)).sub (hasDerivAt_id' τ)))
      |>.congr_deriv (by
        simp only [Pi.sub_apply, A_bar, a_hat, v_tilde, Real.sqrt_one]; ring)
  have hval : weakSecondVariationScalar (-1) 1 1 2 A_bar Q_bar a_hat v_tilde = -8 / 5 := by
    rw [weakSecondVariationScalar_apply, show (1 : ℝ) * a_hat 2 ^ 2 = 0 by simp [a_hat], zero_add,
      intervalIntegral.integral_congr
        (g := fun τ : ℝ ↦ 4 - 24 * τ ^ 2 + 20 * τ ^ 3 - 4 * τ ^ 4)
        fun τ _ ↦ by dsimp only [A_bar, Q_bar, a_hat, v_tilde]; ring]
    have hF : ∀ τ ∈ uIcc (0 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ 4 * x - 8 * x ^ 3 + 5 * x ^ 4 - (4 / 5 : ℝ) * x ^ 5)
          (4 - 24 * τ ^ 2 + 20 * τ ^ 3 - 4 * τ ^ 4) τ := fun τ _ ↦
      (((((hasDerivAt_id' τ).const_mul (4 : ℝ)).sub ((hasDerivAt_pow 3 τ).const_mul 8)).add
        ((hasDerivAt_pow 4 τ).const_mul 5)).sub ((hasDerivAt_pow 5 τ).const_mul (4 / 5)))
        |>.congr_deriv (by norm_num; ring)
    have hc : IntervalIntegrable (fun τ : ℝ ↦ 4 - 24 * τ ^ 2 + 20 * τ ^ 3 - 4 * τ ^ 4)
        volume 0 2 :=
      (show Continuous (fun τ : ℝ ↦ (4 : ℝ) - 24 * τ ^ 2 + 20 * τ ^ 3 - 4 * τ ^ 4) by
        fun_prop).intervalIntegrable 0 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc]; norm_num
  exact ⟨⟨rfl, continuousOn_const, fun τ _ ↦
      (hasDerivAt_const τ (1 : ℝ)).hasDerivWithinAt.congr_deriv (by norm_num)⟩,
    fun τ _ ↦ (hasDerivAt_const τ (1 : ℝ)).congr_deriv (by norm_num),
    fun τ _ ↦ (hasDerivAt_const τ (1 : ℝ)).congr_deriv (by norm_num),
    fun τ _ ↦ by dsimp only [v_bar, Q_bar]; norm_num,
    by norm_num [Q_bar, A_bar, A_star], by simp [a_hat], by simp [a_hat], hlin, hval, by linarith⟩

end WeakRegimeSecondVariation

end Papers.arxiv_2607_16188
