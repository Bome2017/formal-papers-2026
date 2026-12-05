module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Power, "Robustness of random-walk
   Metropolis for steep potentials", arXiv:2608.20279, https://arxiv.org/abs/2608.20279v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20279.ScalarFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averaged Curvature Profiles, Taylor Remainders, and Explicit Flow Formulas

Formalization of Lemma 4 and the explicit comparison-flow formulas in Section 2.4 of Sam Power,
*Robustness of random-walk Metropolis for steep potentials* (`arXiv:2608.20279`):

- Averaged curvature profile `averagedProfile` ($\overline{G}(r, s) =
  2 \int_0^1 (1 - t) G(\Gamma(t r, s))\,dt$) with two-sided bounds
  $G(s) \le \overline{G}(r, s) \le G(\Gamma(r, s))$ and joint monotonicity.
- Integral Taylor remainder identity `taylor_remainder_eq_integral` and second-order remainder
  estimate `abs_taylor_remainder_le`.
- Auxiliary function `varPhi` and exact formulas for constant profiles (`comparisonFlow_const`,
  `averagedProfile_const`), affine $(L_0, L_1)$ profiles (`comparisonFlow_affine_eq`,
  `averagedProfile_affine_eq`, `comparisonFlow_le_affine`), and sublinear power-law envelopes
  (`comparisonFlow_le_rpow`).

## Main declarations

- `Papers.arxiv_2608_20279.averagedProfile`,
  `Papers.arxiv_2608_20279.le_averagedProfile`,
  `Papers.arxiv_2608_20279.averagedProfile_le`,
  `Papers.arxiv_2608_20279.averagedProfile_mono`.
- `Papers.arxiv_2608_20279.taylor_remainder_eq_integral`,
  `Papers.arxiv_2608_20279.abs_taylor_remainder_le`.
- `Papers.arxiv_2608_20279.varPhi`,
  `Papers.arxiv_2608_20279.comparisonFlow_const`,
  `Papers.arxiv_2608_20279.averagedProfile_const`,
  `Papers.arxiv_2608_20279.comparisonFlow_affine_eq`,
  `Papers.arxiv_2608_20279.averagedProfile_affine_eq`,
  `Papers.arxiv_2608_20279.comparisonFlow_le_affine`,
  `Papers.arxiv_2608_20279.comparisonFlow_le_rpow`.

## Source correspondence

- `steep_rwm_arxiv.tex`:
  - `\label{lem:taylor-remainder}`: `averagedProfile`, `le_averagedProfile`,
    `averagedProfile_le`, `taylor_remainder_eq_integral`, `abs_taylor_remainder_le`,
    `varPhi`, `comparisonFlow_affine_eq`, `averagedProfile_affine_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology intervalIntegral

namespace Papers.arxiv_2608_20279

/-! ### Averaged curvature profile and Taylor remainder bound -/

/-- Averaged curvature-force profile
$\overline{G}(r, s) := 2 \int_0^1 (1 - t)\,G(\Gamma_G(t r, s))\,dt$. -/
def averagedProfile (G : ℝ → ℝ) (r s : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, (1 - t) * G (comparisonFlow G (t * r) s)

/-- Definitional unfolding of `averagedProfile`. -/
theorem averagedProfile_def (G : ℝ → ℝ) (r s : ℝ) :
    averagedProfile G r s =
      2 * ∫ t in (0 : ℝ)..1, (1 - t) * G (comparisonFlow G (t * r) s) := rfl

private lemma continuousOn_integrand_averagedProfile {G : ℝ → ℝ} (hG : IsCurvatureProfile G)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ContinuousOn (fun t : ℝ ↦ (1 - t) * G (comparisonFlow G (t * r) s)) (Icc 0 1) := by
  have hc_flow : ContinuousOn (fun t : ℝ ↦ comparisonFlow G (t * r) s) (Icc 0 1) :=
    (continuousOn_comparisonFlow hG hs).comp (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ mul_nonneg ht.1 hr
  have hc_G : ContinuousOn (fun t : ℝ ↦ profileExt G (comparisonFlow G (t * r) s)) (Icc 0 1) :=
    (continuous_profileExt hG).comp_continuousOn hc_flow
  refine (continuousOn_const.sub continuousOn_id).mul (hc_G.congr fun t ht ↦ ?_)
  exact (profileExt_eq_of_nonneg G (comparisonFlow_nonneg hG (mul_nonneg ht.1 hr) hs)).symm

private lemma intervalIntegrable_integrand_averagedProfile {G : ℝ → ℝ} (hG : IsCurvatureProfile G)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) * G (comparisonFlow G (t * r) s)) volume 0 1 :=
  ((continuousOn_integrand_averagedProfile hG hr hs).mono
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)).intervalIntegrable

private lemma integral_one_sub_eq_half : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ τ - τ ^ 2 / 2) (1 - t) t :=
    fun t _ ↦ by
      have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
      exact hd.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

/-- Lower bound $G(s) \le \overline{G}(r, s)$ for $r, s \ge 0$. -/
theorem le_averagedProfile {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    G s ≤ averagedProfile G r s := by
  have hint1 : ∫ t in (0 : ℝ)..1, (1 - t) * G s = G s / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_eq_half]; ring
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * G s ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * G (comparisonFlow G (t * r) s) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
      (intervalIntegrable_integrand_averagedProfile hG hr hs) fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (hG.monotoneOn hs (comparisonFlow_nonneg hG (mul_nonneg ht.1 hr) hs)
        (self_le_comparisonFlow hG (mul_nonneg ht.1 hr) hs))
      (sub_nonneg.mpr ht.2)
  rw [averagedProfile]
  linarith

/-- Upper bound $\overline{G}(r, s) \le G(\Gamma_G(r, s))$ for $r, s \ge 0$. -/
theorem averagedProfile_le {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    averagedProfile G r s ≤ G (comparisonFlow G r s) := by
  have hint1 : ∫ t in (0 : ℝ)..1, (1 - t) * G (comparisonFlow G r s) =
      G (comparisonFlow G r s) / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_eq_half]; ring
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * G (comparisonFlow G (t * r) s) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * G (comparisonFlow G r s) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_integrand_averagedProfile hG hr hs)
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
      fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (hG.monotoneOn (comparisonFlow_nonneg hG (mul_nonneg ht.1 hr) hs)
        (comparisonFlow_nonneg hG hr hs)
        (comparisonFlow_mono hG (mul_nonneg ht.1 hr) (mul_le_of_le_one_left hr ht.2) hs le_rfl))
      (sub_nonneg.mpr ht.2)
  rw [averagedProfile]
  linarith

/-- Nonnegativity of $\overline{G}(r, s)$ for $r, s \ge 0$. -/
theorem averagedProfile_nonneg {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ averagedProfile G r s :=
  (hG.nonneg hs).trans (le_averagedProfile hG hr hs)

/-- Joint monotonicity of $\overline{G}(r, s)$ in $(r, s)$ on $[0, \infty)^2$. -/
theorem averagedProfile_mono {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    averagedProfile G r₁ s₁ ≤ averagedProfile G r₂ s₂ := by
  rw [averagedProfile, averagedProfile]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_integrand_averagedProfile hG hr₁ hs₁)
    (intervalIntegrable_integrand_averagedProfile hG (hr₁.trans hr) (hs₁.trans hs))
    fun t ht ↦ ?_) zero_le_two
  exact mul_le_mul_of_nonneg_left
    (hG.monotoneOn (comparisonFlow_nonneg hG (mul_nonneg ht.1 hr₁) hs₁)
      (comparisonFlow_nonneg hG (mul_nonneg ht.1 (hr₁.trans hr)) (hs₁.trans hs))
      (comparisonFlow_mono hG (mul_nonneg ht.1 hr₁)
        (mul_le_mul_of_nonneg_left hr ht.1) hs₁ hs))
    (sub_nonneg.mpr ht.2)

/-- Integral Taylor remainder identity along line segments for $C^2$ functions on a Hilbert space:
$$U(x + h) - U(x) - \langle \nabla U(x), h \rangle =
  \int_0^1 (1 - t)\,\langle \nabla^2 U(x + t h) h, h \rangle\,dt.$$ -/
theorem taylor_remainder_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E → ℝ} (hU : ContDiff ℝ 2 U) (x h : E) :
    U (x + h) - U x - ⟪gradient U x, h⟫ =
      ∫ t in (0 : ℝ)..1, (1 - t) * ⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫ := by
  have hdiffU : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hc1_grad : ContDiff ℝ 1 (gradient U) := contDiff_one_gradient hU
  have hdiff_grad : Differentiable ℝ (gradient U) := hc1_grad.differentiable one_ne_zero
  let ψ : ℝ → ℝ := fun t ↦ U (x + t • h)
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient U (x + t • h), h⟫
  let ψ'' : ℝ → ℝ := fun t ↦ ⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • h) h t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hψ1 : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hd := ((hdiffU (x + t • h)).hasFDerivAt).comp_hasDerivAt t (hline t)
    refine hd.congr_deriv ?_
    dsimp only [ψ', gradient]
    rw [InnerProductSpace.toDual_symm_apply]
  have hψ2 : ∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
    have hd := HasFDerivAt.comp_hasDerivAt t (innerSL ℝ h).hasFDerivAt
      ((hdiff_grad (x + t • h)).hasFDerivAt.comp_hasDerivAt t (hline t))
    simpa [ψ', ψ'', Function.comp_def, innerSL_apply_apply, real_inner_comm] using hd
  have hcont_ψ' : Continuous ψ' := Differentiable.continuous fun t ↦ (hψ2 t).differentiableAt
  have hcont_ψ'' : Continuous ψ'' := by
    have hfcont : Continuous (fderiv ℝ (gradient U)) := hc1_grad.continuous_fderiv one_ne_zero
    have hcomp : Continuous (fun t : ℝ ↦ (fderiv ℝ (gradient U) (x + t • h)) h) :=
      (hfcont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    exact hcomp.inner continuous_const
  let F : ℝ → ℝ := fun t ↦ (1 - t) * ψ' t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (-ψ' t + (1 - t) * ψ'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact (h1.fun_mul (hψ2 t)).congr_deriv (by ring)
  have hint_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hF_deriv t)
    ((hcont_ψ'.neg.add ((continuous_const.sub continuous_id).mul hcont_ψ'')).intervalIntegrable 0 1)
  have hint_ψ' := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hψ1 t) (hcont_ψ'.intervalIntegrable 0 1)
  have hsplit := intervalIntegral.integral_add (μ := volume)
    (hcont_ψ'.neg.intervalIntegrable 0 1)
    ((((continuous_const (y := (1 : ℝ))).sub continuous_id).mul hcont_ψ'').intervalIntegrable 0 1)
  dsimp only [F, ψ, ψ', ψ''] at hint_ibp hint_ψ' hsplit
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, id_eq] at hsplit
  simp only [zero_smul, one_smul, add_zero, sub_self, sub_zero, zero_mul, one_mul]
    at hint_ibp hint_ψ'
  have hneg : ∫ t in (0 : ℝ)..1, -ψ' t = -(∫ t in (0 : ℝ)..1, ψ' t) :=
    intervalIntegral.integral_neg
  dsimp only [ψ'] at hneg
  linarith

/-- **Second-order Taylor remainder bound**: if $U$ is $G$-smooth
on a real Hilbert space $E$ with curvature-force profile $G$, then for every $x, h \in E$,
$$|U(x + h) - U(x) - \langle \nabla U(x), h \rangle| \le
  \frac{\|h\|^2}{2}\,\overline{G}(\|h\|, \|\nabla U(x)\|).$$ -/
theorem abs_taylor_remainder_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {U : E → ℝ}
    (hU : IsCurvatureForceSmooth G U) (x h : E) :
    |U (x + h) - U x - ⟪gradient U x, h⟫| ≤
      ‖h‖ ^ 2 / 2 * averagedProfile G ‖h‖ ‖gradient U x‖ := by
  rw [taylor_remainder_eq_integral hU.1 x h, ← Real.norm_eq_abs]
  have hmono : ‖∫ t in (0 : ℝ)..1, (1 - t) * ⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫‖ ≤
      ∫ t in (0 : ℝ)..1,
        ‖h‖ ^ 2 * ((1 - t) * G (comparisonFlow G (t * ‖h‖) ‖gradient U x‖)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_)
    · have hfcont : Continuous (fderiv ℝ (gradient U)) :=
        (contDiff_one_gradient hU.1).continuous_fderiv one_ne_zero
      have hcont : Continuous (fun t : ℝ ↦ (1 - t) * ⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫) :=
        (continuous_const.sub continuous_id).mul
          (((hfcont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
            continuous_const).inner continuous_const)
      exact hcont.norm.intervalIntegrable 0 1
    · exact (intervalIntegrable_integrand_averagedProfile hG (norm_nonneg h)
        (norm_nonneg _)).const_mul (‖h‖ ^ 2)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hcs : |⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫| ≤
          ‖(fderiv ℝ (gradient U) (x + t • h)) h‖ * ‖h‖ := abs_real_inner_le_norm _ _
      have hop : ‖(fderiv ℝ (gradient U) (x + t • h)) h‖ ≤
          ‖fderiv ℝ (gradient U) (x + t • h)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      have hG1 : ‖fderiv ℝ (gradient U) (x + t • h)‖ ≤ G ‖gradient U (x + t • h)‖ :=
        hU.2 (x + t • h)
      have hG2 : G ‖gradient U (x + t • h)‖ ≤
          G (comparisonFlow G (t * ‖h‖) ‖gradient U x‖) := by
        refine hG.monotoneOn (norm_nonneg _)
          (comparisonFlow_nonneg hG (mul_nonneg ht.1 (norm_nonneg h)) (norm_nonneg _)) ?_
        have hc := norm_gradient_add_le_comparisonFlow hG hU x (t • h)
        rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hc
      have hinner_bound : |⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫| ≤
          ‖h‖ ^ 2 * G (comparisonFlow G (t * ‖h‖) ‖gradient U x‖) := by
        calc |⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫|
            ≤ ‖(fderiv ℝ (gradient U) (x + t • h)) h‖ * ‖h‖ := hcs
          _ ≤ (‖fderiv ℝ (gradient U) (x + t • h)‖ * ‖h‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right hop (norm_nonneg h)
          _ = ‖fderiv ℝ (gradient U) (x + t • h)‖ * ‖h‖ ^ 2 := by ring
          _ ≤ G (comparisonFlow G (t * ‖h‖) ‖gradient U x‖) * ‖h‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hG1.trans hG2) (sq_nonneg ‖h‖)
          _ = ‖h‖ ^ 2 * G (comparisonFlow G (t * ‖h‖) ‖gradient U x‖) := by ring
      calc (1 - t) * |⟪(fderiv ℝ (gradient U) (x + t • h)) h, h⟫|
          ≤ (1 - t) * (‖h‖ ^ 2 * G (comparisonFlow G (t * ‖h‖) ‖gradient U x‖)) :=
            mul_le_mul_of_nonneg_left hinner_bound (sub_nonneg.mpr ht.2)
        _ = ‖h‖ ^ 2 * ((1 - t) * G (comparisonFlow G (t * ‖h‖) ‖gradient U x‖)) := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [averagedProfile]
  linarith

/-! ### Explicit formulas for constant, affine, and power-law profiles -/

/-- Exact comparison flow for a constant profile $G(s) = L$ ($L \ge 0$):
$\Gamma(r, s) = s + L r$. -/
theorem comparisonFlow_const {L r s : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    comparisonFlow (fun _ ↦ L) r s = s + L * r := by
  have hG := isCurvatureProfile_const hL
  have hreg : ∀ ε > 0, regFlow (fun _ ↦ L) ε r s = s + (L + ε) * r := fun ε hε ↦ by
    have hpos : 0 < L + ε := by linarith
    have heq : regFlowTime (fun _ ↦ L) ε s (s + (L + ε) * r) = r := by
      rw [regFlowTime_def]
      simp only [profileExt_def]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hpos.ne']; ring
    exact (regFlowTime_strictMono hG hε s).injective
      ((regFlow_spec hG hε hs hr).2.trans heq.symm)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [comparisonFlow_zero hG hs, hδ.le]
    · have h1 : comparisonFlow (fun _ ↦ L) r s ≤ regFlow (fun _ ↦ L) (δ / r) r s :=
        csInf_le (comparisonFlow_bddBelow hG hr hs) ⟨δ / r, div_pos hδ hr_pos, rfl⟩
      rw [hreg (δ / r) (div_pos hδ hr_pos)] at h1
      have hmul : δ / r * r = δ := div_mul_cancel₀ δ hr_pos.ne'
      linarith
  · refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
    dsimp only
    rw [hreg ε hε]
    nlinarith

/-- Exact averaged profile for a constant profile $G(s) = L$ ($L \ge 0$):
$\overline{G}(r, s) = L$. -/
theorem averagedProfile_const {L r s : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    averagedProfile (fun _ ↦ L) r s = L :=
  le_antisymm (averagedProfile_le (isCurvatureProfile_const hL) hr hs)
    (le_averagedProfile (isCurvatureProfile_const hL) hr hs)

/-- Auxiliary entire function $\varphi(u) = (e^u - 1 - u) / u^2$ for $u \neq 0$ and
$\varphi(0) = 1 / 2$. -/
def varPhi (u : ℝ) : ℝ :=
  if u = 0 then 1 / 2 else (Real.exp u - 1 - u) / u ^ 2

/-- Evaluation of `varPhi` at $0$. -/
@[simp]
theorem varPhi_zero : varPhi 0 = 1 / 2 := by simp [varPhi]

/-- Evaluation of `varPhi` for $u \neq 0$. -/
theorem varPhi_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    varPhi u = (Real.exp u - 1 - u) / u ^ 2 := by
  simp [varPhi, hu]

/-- Nonnegativity of `varPhi` for all $u \ge 0$. -/
theorem varPhi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ varPhi u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num
  · rw [varPhi_of_ne_zero hpos.ne']
    have h1 := Real.add_one_le_exp u
    exact div_nonneg (by linarith) (sq_nonneg u)

/-- Exact comparison flow for an affine profile $G(s) = L_0 + L_1 s$ with $L_0 \ge 0, L_1 > 0$:
$\Gamma(r, s) = (s + L_0 / L_1) e^{L_1 r} - L_0 / L_1$. -/
theorem comparisonFlow_affine_eq {L₀ L₁ r s : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    comparisonFlow (fun u ↦ L₀ + L₁ * u) r s = (s + L₀ / L₁) * Real.exp (L₁ * r) - L₀ / L₁ := by
  have hG := isCurvatureProfile_affine hL₀ hL₁.le
  have hreg : ∀ ε > 0, regFlow (fun u ↦ L₀ + L₁ * u) ε r s =
      (s + (L₀ + ε) / L₁) * Real.exp (L₁ * r) - (L₀ + ε) / L₁ := fun ε hε ↦ by
    set y := (s + (L₀ + ε) / L₁) * Real.exp (L₁ * r) - (L₀ + ε) / L₁
    have hy_ge_s : s ≤ y := by
      have hexp1 : 1 ≤ Real.exp (L₁ * r) := Real.one_le_exp (mul_nonneg hL₁.le hr)
      have hpos : 0 < s + (L₀ + ε) / L₁ := by positivity
      dsimp only [y]; nlinarith
    have heq : regFlowTime (fun u ↦ L₀ + L₁ * u) ε s y = r := by
      rw [regFlowTime_def]
      have hcongr : ∫ u in s..y, (profileExt (fun v ↦ L₀ + L₁ * v) u + ε)⁻¹ =
          ∫ u in s..y, (L₀ + ε + L₁ * u)⁻¹ := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hy_ge_s] at hu
        rw [profileExt_eq_of_nonneg _ (hs.trans hu.1)]
        ring
      rw [hcongr]
      have hderiv : ∀ u ∈ uIcc s y,
          HasDerivAt (fun v : ℝ ↦ L₁⁻¹ * Real.log (L₀ + ε + L₁ * v)) (L₀ + ε + L₁ * u)⁻¹ u :=
        fun u hu ↦ by
        rw [uIcc_of_le hy_ge_s] at hu
        have hu0 : 0 ≤ u := hs.trans hu.1
        have hpos : 0 < L₀ + ε + L₁ * u := by positivity
        have hlin : HasDerivAt (fun v : ℝ ↦ L₀ + ε + L₁ * v) L₁ u := by
          simpa using ((hasDerivAt_id u).const_mul L₁).const_add (L₀ + ε)
        refine ((hlin.log hpos.ne').const_mul L₁⁻¹).congr_deriv ?_
        field_simp [hL₁.ne', hpos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
          fun u hu ↦ by
            simp only [Pi.add_apply, Pi.mul_apply, id_eq]
            rw [uIcc_of_le hy_ge_s] at hu
            have hu0 : 0 ≤ u := hs.trans hu.1
            positivity).intervalIntegrable]
      have hnum : L₀ + ε + L₁ * y = (L₀ + ε + L₁ * s) * Real.exp (L₁ * r) := by
        dsimp only [y]; field_simp [hL₁.ne']; ring
      have hpos_s : 0 < L₀ + ε + L₁ * s := by positivity
      rw [hnum, Real.log_mul hpos_s.ne' (Real.exp_pos _).ne', Real.log_exp]
      field_simp [hL₁.ne']; ring
    exact (regFlowTime_strictMono hG hε s).injective
      ((regFlow_spec hG hε hs hr).2.trans heq.symm)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε := δ * L₁ / (Real.exp (L₁ * r) + 1)
    have hε : 0 < ε := by positivity
    have h1 : comparisonFlow (fun u ↦ L₀ + L₁ * u) r s ≤
        regFlow (fun u ↦ L₀ + L₁ * u) ε r s :=
      csInf_le (comparisonFlow_bddBelow hG hr hs) ⟨ε, hε, rfl⟩
    rw [hreg ε hε] at h1
    have hdiff : ((s + (L₀ + ε) / L₁) * Real.exp (L₁ * r) - (L₀ + ε) / L₁) -
        ((s + L₀ / L₁) * Real.exp (L₁ * r) - L₀ / L₁) =
        ε / L₁ * (Real.exp (L₁ * r) - 1) := by ring
    have hbound : ε / L₁ * (Real.exp (L₁ * r) - 1) ≤ δ := by
      have hexp_ge : 1 ≤ Real.exp (L₁ * r) := Real.one_le_exp (mul_nonneg hL₁.le hr)
      dsimp only [ε]
      rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨ε, (hε : 0 < ε), rfl⟩
    dsimp only
    rw [hreg ε hε]
    have hexp_ge : 1 ≤ Real.exp (L₁ * r) := Real.one_le_exp (mul_nonneg hL₁.le hr)
    have hdiff : ((s + (L₀ + ε) / L₁) * Real.exp (L₁ * r) - (L₀ + ε) / L₁) -
        ((s + L₀ / L₁) * Real.exp (L₁ * r) - L₀ / L₁) =
        ε / L₁ * (Real.exp (L₁ * r) - 1) := by ring
    have hnonneg : 0 ≤ ε / L₁ * (Real.exp (L₁ * r) - 1) := by positivity
    linarith

/-- Exact value of $G(\Gamma(r, s))$ for $G(u) = L_0 + L_1 u$ ($L_0 \ge 0, L_1 > 0$). -/
theorem affine_comp_comparisonFlow {L₀ L₁ r s : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    L₀ + L₁ * comparisonFlow (fun u ↦ L₀ + L₁ * u) r s =
      Real.exp (L₁ * r) * (L₀ + L₁ * s) := by
  rw [comparisonFlow_affine_eq hL₀ hL₁ hr hs]
  field_simp [hL₁.ne']; ring

/-- Exact averaged curvature profile for $G(u) = L_0 + L_1 u$ ($L_0 \ge 0, L_1 > 0$):
$\overline{G}(r, s) = 2 \varphi(L_1 r)(L_0 + L_1 s)$. -/
theorem averagedProfile_affine_eq {L₀ L₁ r s : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    averagedProfile (fun u ↦ L₀ + L₁ * u) r s = 2 * varPhi (L₁ * r) * (L₀ + L₁ * s) := by
  rw [averagedProfile]
  have hcongr : ∫ t in (0 : ℝ)..1,
      (1 - t) * (L₀ + L₁ * comparisonFlow (fun u ↦ L₀ + L₁ * u) (t * r) s) =
      (L₀ + L₁ * s) * ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (L₁ * r * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [affine_comp_comparisonFlow hL₀ hL₁ (mul_nonneg ht.1 hr) hs,
      show L₁ * (t * r) = L₁ * r * t by ring]
    ring
  rw [hcongr]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, varPhi_zero]
    rw [integral_one_sub_eq_half]
    ring
  · set u := L₁ * r
    have hu : u ≠ 0 := (mul_pos hL₁ hr_pos).ne'
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ ((1 - τ) / u + 1 / u ^ 2) * Real.exp (u * τ))
          ((1 - t) * Real.exp (u * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) / u + 1 / u ^ 2) (-1 / u) t := by
        have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using (hsub.div_const u).add_const (1 / u ^ 2)
      have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (u * τ)) (u * Real.exp (u * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul u).exp
      refine (h1.fun_mul h2).congr_deriv ?_
      field_simp [hu]; ring
    have hint_cont : Continuous (fun t : ℝ ↦ (1 - t) * Real.exp (u * t)) :=
      (continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_cont.intervalIntegrable 0 1)
    simp only [mul_one, mul_zero, sub_self, sub_zero, zero_div, zero_add, Real.exp_zero] at hint
    rw [hint, varPhi_of_ne_zero hu]
    field_simp [hu]; ring

/-- Affine envelope bound on `comparisonFlow`: if $G(u) \le A + B u$ on $[0, \infty)$ with
$A \ge 0$ and $B > 0$, then $\Gamma_G(r, s) \le (s + A / B) e^{B r} - A / B$. -/
theorem comparisonFlow_le_affine {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {A B r s : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hAB : ∀ u, 0 ≤ u → G u ≤ A + B * u) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    comparisonFlow G r s ≤ (s + A / B) * Real.exp (B * r) - A / B :=
  (comparisonFlow_mono_profile hG (isCurvatureProfile_affine hA hB.le) hAB hr hs).trans_eq
    (comparisonFlow_affine_eq hA hB hr hs)

/-- Sublinear power-law upper envelope on `comparisonFlow`: if $G(u) \le D (a + u)^\beta$ on
$[0, \infty)$ with $0 < \beta < 1$, $D > 0$, and $a \ge 0$, then
$$\Gamma_G(r, s) \le \bigl((a + s)^{1 - \beta} + (1 - \beta) D r\bigr)^{1 / (1 - \beta)} - a.$$ -/
theorem comparisonFlow_le_rpow {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {β D a r s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 < D) (ha : 0 ≤ a)
    (hbound : ∀ u, 0 ≤ u → G u ≤ D * (a + u) ^ β) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    comparisonFlow G r s ≤
      ((a + s) ^ (1 - β) + (1 - β) * D * r) ^ (1 / (1 - β)) - a := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let G₂ : ℝ → ℝ := fun u ↦ D * (a + u) ^ β
  have hG₂ : IsCurvatureProfile G₂ := by
    refine ⟨continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun u hu ↦ Or.inr (by linarith [show 0 ≤ u from hu])),
      fun u hu v hv huv ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [show 0 ≤ u from hu]) (by linarith) hβ0.le) hD.le,
      fun u hu ↦ mul_nonneg hD.le (Real.rpow_nonneg (by linarith) β),
      D * (a + 1), D, by positivity, hD.le, fun u hu ↦ ?_⟩
    rcases le_total (a + u) 1 with h1 | h1
    · have : (a + u) ^ β ≤ 1 := Real.rpow_le_one (by linarith) h1 hβ0.le
      nlinarith
    · have : (a + u) ^ β ≤ (a + u) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hβ1.le
      rw [Real.rpow_one] at this
      nlinarith
  refine (comparisonFlow_mono_profile hG hG₂ hbound hr hs).trans ?_
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hcont_init : ContinuousAt
      (fun η : ℝ ↦
        ((a + s + max η 0) ^ (1 - β) + (1 - β) * (D + max η 0) * r) ^ (1 / (1 - β)) - a) 0 := by
    have hc : Continuous (fun η : ℝ ↦
        ((a + s + max η 0) ^ (1 - β) + (1 - β) * (D + max η 0) * r) ^ (1 / (1 - β)) - a) :=
      (((continuous_const.add (continuous_id.max continuous_const)).rpow_const
        fun _ ↦ Or.inr h1β.le).add
        ((continuous_const.mul (continuous_const.add (continuous_id.max continuous_const))).mul
          continuous_const)).rpow_const
        (fun _ ↦ Or.inr (by positivity)) |>.sub continuous_const
    exact hc.continuousAt
  obtain ⟨η₀, hη₀, hnear⟩ := Metric.continuousAt_iff.mp hcont_init δ hδ
  let η := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  let D' := D + η
  have hD' : 0 < D' := by positivity
  let p : ℝ := 1 / (1 - β)
  let z : ℝ → ℝ := fun t ↦ ((a + s + η) ^ (1 - β) + (1 - β) * D' * t) ^ p - a
  have hz_base_pos : ∀ t ≥ 0, 0 < (a + s + η) ^ (1 - β) + (1 - β) * D' * t := fun t ht ↦
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) _) (by positivity)
  have hz_ge_s : ∀ t ≥ 0, s + η ≤ z t := fun t ht ↦ by
    have h1 : (a + s + η) ^ (1 - β) ≤ (a + s + η) ^ (1 - β) + (1 - β) * D' * t :=
      le_add_of_nonneg_right (by positivity)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 (by positivity : 0 ≤ p)
    rw [← Real.rpow_mul (by linarith), show (1 - β) * p = 1 by dsimp [p]; field_simp [h1β.ne'],
      Real.rpow_one] at h2
    dsimp only [z]; linarith
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z (D' * (a + z t) ^ β) t := fun t ht ↦ by
    have hbase : HasDerivAt (fun τ : ℝ ↦ (a + s + η) ^ (1 - β) + (1 - β) * D' * τ)
        ((1 - β) * D') t := by
      simpa using ((hasDerivAt_id t).const_mul ((1 - β) * D')).const_add ((a + s + η) ^ (1 - β))
    have hpow := (hbase.rpow_const (p := p) (Or.inl (hz_base_pos t ht).ne')).sub_const a
    refine hpow.congr_deriv ?_
    have haz : a + z t = ((a + s + η) ^ (1 - β) + (1 - β) * D' * t) ^ p := by
      dsimp only [z]; ring
    rw [haz, ← Real.rpow_mul (hz_base_pos t ht).le]
    have hexp1 : p - 1 = p * β := by dsimp [p]; field_simp [h1β.ne']; ring
    rw [hexp1, show (1 - β) * D' * p = D' by dsimp [p]; field_simp [h1β.ne']]
  let ε := η * (a + s + η) ^ β
  have hε : 0 < ε := by positivity
  have htime_ge : r ≤ regFlowTime G₂ ε s (z r) := by
    let H : ℝ → ℝ := fun t ↦ regFlowTime G₂ ε s (z t) - t
    have hH_deriv : ∀ t ≥ 0,
        HasDerivAt H ((profileExt G₂ (z t) + ε)⁻¹ * (D' * (a + z t) ^ β) - 1) t :=
      fun t ht ↦
      ((regFlowTime_hasDerivAt hG₂ hε s (z t)).comp t (hz_deriv t ht)).sub (hasDerivAt_id t)
    have hH_mono : MonotoneOn H (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (DifferentiableOn.continuousOn fun t ht ↦
          (hH_deriv t ht).differentiableAt.differentiableWithinAt)
      · intro t ht
        exact (hH_deriv t (interior_subset ht)).hasDerivWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        have hzt0 : 0 ≤ z t := hs.trans (by linarith [hz_ge_s t ht0])
        rw [profileExt_eq_of_nonneg G₂ hzt0]
        have hposG : 0 < G₂ (z t) + ε := by linarith [hG₂.nonneg hzt0]
        have hpow_ge : (a + s + η) ^ β ≤ (a + z t) ^ β :=
          Real.rpow_le_rpow (by linarith) (by linarith [hz_ge_s t ht0]) hβ0.le
        have hsuper : G₂ (z t) + ε ≤ D' * (a + z t) ^ β := by
          dsimp only [G₂, D', ε]
          nlinarith
        have hge1 : 1 ≤ (G₂ (z t) + ε)⁻¹ * (D' * (a + z t) ^ β) := by
          rw [le_inv_mul_iff₀ hposG]; linarith
        linarith
    have hH0_le : H 0 ≤ H r := hH_mono le_rfl hr hr
    have hH0_nonneg : 0 ≤ H 0 := by
      dsimp only [H]
      rw [regFlowTime_def]
      have hz0_ge : s ≤ z 0 := by linarith [hz_ge_s 0 le_rfl]
      have hnonneg : 0 ≤ ∫ u in s..z 0, (profileExt G₂ u + ε)⁻¹ :=
        intervalIntegral.integral_nonneg (μ := volume) hz0_ge fun u _ ↦
          inv_nonneg.mpr (by linarith [profileExt_nonneg hG₂ u])
      linarith
    dsimp only [H] at hH0_le; linarith
  have hcomp_le_zr : comparisonFlow G₂ r s ≤ z r := by
    refine (csInf_le (comparisonFlow_bddBelow hG₂ hr hs) ⟨ε, hε, rfl⟩).trans ?_
    have hy_eq : regFlowTime G₂ ε s (regFlow G₂ ε r s) = r := (regFlow_spec hG₂ hε hs hr).2
    by_contra hgt; push Not at hgt
    have hlt := (regFlowTime_strictMono hG₂ hε s) hgt
    linarith [htime_ge]
  have hzr_near : z r ≤ ((a + s) ^ (1 - β) + (1 - β) * D * r) ^ p - a + δ := by
    have hdist : dist η 0 < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη]; dsimp only [η]; linarith
    have hnb := hnear hdist
    simp only [max_eq_left hη.le, max_self, add_zero, Real.dist_eq] at hnb
    dsimp only [z, p, D']
    linarith [(abs_lt.mp hnb).2]
  exact hcomp_le_zr.trans hzr_near

end Papers.arxiv_2608_20279

end
