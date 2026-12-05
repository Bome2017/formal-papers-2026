module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14073.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Multi-Site Symmetric Simple Exclusion Process (M-SSEP) MFT and Exact Results

Formalization of the multi-site exclusion process (`letter.tex`, End Matter, lines 309--326,
Eqs. (E.21)--(E.23); `supplement.tex`, Sections 2--3): the canonical transformation reducing M-SSEP
hydrodynamics, MSRJD action, initial free energy, and GCEMS constants $c_0^M, c_1^M$ to SSEP
($M = 0$); the annealed M-SSEP SCGF series $\chi_{\mathcal{A}}^M(\xi, B)$, its partial
derivatives, and GCEMS fluctuation symmetries; and formal counterexamples with sharp repairs for
`letter.tex` line 325 (both the half-filling density mismatch $\bar{\rho} = \frac{1}{2(M+1)}
\mapsto \bar{r} = \frac{1}{M+2} \ne \frac{1}{2}$ and the $O(\lambda^4)$ saddle-point breakdown of
$\mu_{\mathcal{A}}^{\mathrm{ic}, M}(\lambda) = \sqrt{2}\mu_{\mathcal{Q}}^{\mathrm{ic}, M}(\lambda)$
for $M \ne 0$, alongside the valid $O(\lambda^2)$ variance ratio $\sqrt{2}$).

## Source correspondence

- `arXiv:2607.14073v1` (`letter.tex`, lines 309--326, Eqs. (E.21)--(E.23); `supplement.tex`,
  Sections 2--3).
- `letter.tex`, line 325: formalized in `renormDensity_mssep_halfFilling_eq`,
  `erratum_line325_density_counterexample`, `erratum_line325_quartic_scgf_counterexample`, and
  (in companion module `MultiSiteExclusionSaddle`) `chiMssepAnnealed_half_quartic_expansion`,
  `mssepCurrentTrial_saddle_quartic`, and `erratum_line325_saddle_scgf_counterexample` (see
  `Papers/arxiv_2607_14073/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real Asymptotics
open scoped Interval

private lemma abs_half_sub_erfcHalf_le (x : ℝ) : |1 / 2 - erfcHalf x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [erfcHalf_lt_one x], by linarith [erfcHalf_pos x]⟩

/-! ## M-SSEP Transport Coefficients, Canonical Transformation & GCEMS Constants -/

/-- Under $\rho = r / (1 + Mr)$, M-SSEP diffusivity equals $(1 + Mr)^2 = (1 + Mr)^2 D_0(r)$
(`letter.tex`, End Matter). -/
theorem mssepDiffusivity_invRenormDensity {M r : ℝ} (h1Mr : 1 + M * r ≠ 0) :
    mssepDiffusivity M (invRenormDensity M r) = (1 + M * r) ^ 2 * mssepDiffusivity 0 r := by
  rw [mssepDiffusivity_def, mssepDiffusivity_def, one_sub_mul_invRenormDensity h1Mr]
  simp only [zero_mul, sub_zero, one_pow, div_one, inv_pow, one_div, inv_inv, mul_one]

/-- Under $\rho = r / (1 + Mr)$, M-SSEP mobility reduces to SSEP mobility divided by $1 + Mr$:
$\sigma_M(\rho) = \frac{2r(1 - r)}{1 + Mr} = \frac{\sigma_0(r)}{1 + Mr}$
(`letter.tex`, End Matter). -/
theorem mssepMobility_invRenormDensity {M r : ℝ} (h1Mr : 1 + M * r ≠ 0) :
    mssepMobility M (invRenormDensity M r) = mssepMobility 0 r / (1 + M * r) := by
  rw [mssepMobility_def, mssepMobility_zero, invRenormDensity_def,
    show 1 - (M + 1) * (r / (1 + M * r)) = (1 - r) / (1 + M * r) by field_simp [h1Mr]; ring,
    show 1 - M * (r / (1 + M * r)) = 1 / (1 + M * r) by field_simp [h1Mr]; ring]
  field_simp [h1Mr]

/-- Canonical invariance of the M-SSEP MSRJD Hamiltonian density under $\rho = r / (1 + Mr)$,
$\partial_x \rho = \partial_X r / (1 + Mr)^3$, and $\partial_x \hat{\rho} = \partial_X \hat{r}$
(`letter.tex`, End Matter; `supplement.tex`, Eq. (44)). -/
theorem mssep_hamiltonianDensity_changeOfVar {M r dXr dXrHat : ℝ} (h1Mr : 1 + M * r ≠ 0) :
    (1 + M * r) * mftHamiltonianDensity (mssepDiffusivity M (invRenormDensity M r))
        (mssepMobility M (invRenormDensity M r)) (invRenormDensity M r)
        (dXr / (1 + M * r) ^ 3) dXrHat =
      mftHamiltonianDensity (mssepDiffusivity 0 r) (mssepMobility 0 r) r dXr dXrHat := by
  rw [mftHamiltonianDensity_def, mftHamiltonianDensity_def, mssepDiffusivity_invRenormDensity h1Mr,
    mssepMobility_invRenormDensity h1Mr]; field_simp [h1Mr]

/-- Algebraic kinetic-term divergence identity for M-SSEP (`supplement.tex`, Eqs. (45)--(48)). -/
theorem mssep_kineticIntegrand_identity {M r ρHat rHat dtr dXr Jr dxJr : ℝ}
    (h1Mr : 1 + M * r ≠ 0) (hcont : dtr = -dxJr) :
    (1 + M * r) * ρHat * (dtr / (1 + M * r) ^ 2 + M * Jr * dXr / (1 + M * r) ^ 3) - rHat * dtr =
      -(dxJr * (ρHat / (1 + M * r) - rHat) + Jr * (-(M * ρHat * dXr / (1 + M * r) ^ 2))) := by
  subst dtr; field_simp [h1Mr]; ring

/-- Canonical transformation of the full M-SSEP MSRJD action density to SSEP ($M = 0$) modulo a
total spatial derivative (`letter.tex`, End Matter; `supplement.tex`, Eqs. (44)--(48)). -/
theorem mssep_actionDensity_changeOfVar {M r ρHat rHat dtr dXr Jr dxJr dXrHat : ℝ}
    (h1Mr : 1 + M * r ≠ 0) (hcont : dtr = -dxJr) :
    (1 + M * r) * mftActionDensity (mssepDiffusivity M (invRenormDensity M r))
        (mssepMobility M (invRenormDensity M r)) (invRenormDensity M r)
        (dtr / (1 + M * r) ^ 2 + M * Jr * dXr / (1 + M * r) ^ 3)
        (dXr / (1 + M * r) ^ 3) dXrHat ρHat =
      mftActionDensity (mssepDiffusivity 0 r) (mssepMobility 0 r) r dtr dXr dXrHat rHat -
        (dxJr * (ρHat / (1 + M * r) - rHat) + Jr * (-(M * ρHat * dXr / (1 + M * r) ^ 2))) := by
  rw [mftActionDensity_def, mftActionDensity_def, mul_sub,
    mssep_hamiltonianDensity_changeOfVar h1Mr]
  linarith [mssep_kineticIntegrand_identity (M := M) (r := r) (ρHat := ρHat) (rHat := rHat)
    (dtr := dtr) (dXr := dXr) (Jr := Jr) (dxJr := dxJr) h1Mr hcont,
    mul_assoc (1 + M * r) ρHat (dtr / (1 + M * r) ^ 2 + M * Jr * dXr / (1 + M * r) ^ 3)]

/-- Change of variables reducing the M-SSEP initial free-energy integrand to SSEP ($M = 0$)
(`letter.tex`, End Matter; `supplement.tex`, Eqs. (49)--(50)). -/
theorem mssep_initialFreeEnergyIntegrand_changeOfVar {M rBar r₀ : ℝ}
    (hpos : ∀ u ∈ [[rBar, r₀]], u ≠ 0 ∧ 1 - u ≠ 0 ∧ 1 + M * u ≠ 0) :
    (1 + M * r₀) * initialFreeEnergyIntegrand (mssepDiffusivity M) (mssepMobility M)
        (invRenormDensity M rBar) (invRenormDensity M r₀) =
      initialFreeEnergyIntegrand (mssepDiffusivity 0) (mssepMobility 0) rBar r₀ := by
  rw [initialFreeEnergyIntegrand_def, initialFreeEnergyIntegrand_def]
  have h1Mr0 : 1 + M * r₀ ≠ 0 := (hpos r₀ right_mem_uIcc).2.2
  let φ := invRenormDensity M; let φ' : ℝ → ℝ := fun u ↦ 1 / (1 + M * u) ^ 2
  let g : ℝ → ℝ := fun w ↦ (φ r₀ - w) * (2 * mssepDiffusivity M w / mssepMobility M w)
  have hcov := intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := φ') (g := g)
    (fun u hu ↦ (((hasDerivAt_id u).div (((hasDerivAt_id u).const_mul M).const_add 1)
      (hpos u hu).2.2).congr_of_eventuallyEq (Eventually.of_forall
        (invRenormDensity_def M))).congr_deriv (by dsimp [φ']; ring))
    (continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul
      continuousOn_id)).pow 2) fun u hu ↦ pow_ne_zero 2 (hpos u hu).2.2) (by
      rintro _ ⟨u, hu, rfl⟩; rcases hpos u hu with ⟨hu0, h1u, h1Mu⟩
      have h1Mw : 1 - M * φ u ≠ 0 := by
        dsimp [φ]; rw [one_sub_mul_invRenormDensity h1Mu]; exact inv_ne_zero h1Mu
      have hm_ne : mssepMobility M (φ u) ≠ 0 := by
        rw [mssepMobility_invRenormDensity h1Mu, mssepMobility_zero]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu0) h1u) h1Mu
      have hd_c : ContinuousAt (mssepDiffusivity M) (φ u) := by
        rw [funext (mssepDiffusivity_def M)]; fun_prop (disch := exact pow_ne_zero 2 h1Mw)
      have hm_c : ContinuousAt (mssepMobility M) (φ u) := by
        rw [funext (mssepMobility_def M)]; fun_prop (disch := exact h1Mw)
      exact ((continuousAt_const.sub continuousAt_id).mul
        ((continuousAt_const.mul hd_c).div hm_c hm_ne)).continuousWithinAt)
  change (∫ u in rBar..r₀, g (φ u) * φ' u) = ∫ w in φ rBar..φ r₀, g w at hcov
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have h1Mu : 1 + M * u ≠ 0 := (hpos u hu).2.2
  dsimp [g, φ, φ']; rw [mssepDiffusivity_invRenormDensity h1Mu,
    mssepMobility_invRenormDensity h1Mu, invRenormDensity_def, invRenormDensity_def]
  field_simp [h1Mr0, h1Mu]; ring

private lemma mssep_pos_on_uIcc {M ρMinus ρPlus : ℝ}
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hMm : 0 < 1 - M * ρMinus) (hMp : 0 < 1 - M * ρPlus)
    (h1m : 0 < 1 - (M + 1) * ρMinus) (h1p : 0 < 1 - (M + 1) * ρPlus)
    {w : ℝ} (hw : w ∈ [[ρMinus, ρPlus]]) :
    0 < w ∧ 0 < 1 - M * w ∧ 0 < 1 - (M + 1) * w := by
  have hcases : ∀ {u v : ℝ}, u ≤ w → w ≤ v → 0 < u →
      0 < 1 - M * u → 0 < 1 - M * v → 0 < 1 - (M + 1) * u → 0 < 1 - (M + 1) * v →
      0 < w ∧ 0 < 1 - M * w ∧ 0 < 1 - (M + 1) * w := fun h1 h2 hu hMu hMv h1u h1v ↦
    ⟨lt_of_lt_of_le hu h1, by rcases le_total 0 M with _ | _ <;> nlinarith,
      by rcases le_total 0 (M + 1) with _ | _ <;> nlinarith⟩
  rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcases h1 h2 hρm hMm hMp h1m h1p
  · exact hcases h1 h2 hρp hMp hMm h1p h1m

private lemma mssep_ratio_eq {M w : ℝ} (hw : w ≠ 0) (hMw : 1 - M * w ≠ 0) :
    2 * mssepDiffusivity M w / mssepMobility M w = 1 / (w * (1 - M * w) * (1 - (M + 1) * w)) := by
  rw [mssepDiffusivity_def, mssepMobility_def]; field_simp [hw, hMw]

private lemma one_sub_renormDensity_eq {M ρ : ℝ} (hMρ : 1 - M * ρ ≠ 0) :
    1 - renormDensity M ρ = (1 - (M + 1) * ρ) / (1 - M * ρ) := by
  rw [renormDensity_def, one_sub_div hMρ]; ring

/-- Closed-form evaluation of the zeroth M-SSEP GCEMS constant:
$c_0^M = \int_{\bar{\rho}_-}^{\bar{\rho}_+} \frac{2D_M(w)}{\sigma_M(w)}\,\mathrm{d}w =
\ln\frac{\bar{r}_+}{\bar{r}_-} + (M + 1)\ln\frac{1 - \bar{r}_-}{1 - \bar{r}_+}$
(`letter.tex`, Eqs. (4), (E.23)). -/
theorem gcemsConstant_mssep_zero (M ρMinus ρPlus : ℝ)
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hMm : 0 < 1 - M * ρMinus) (hMp : 0 < 1 - M * ρPlus)
    (h1m : 0 < 1 - (M + 1) * ρMinus) (h1p : 0 < 1 - (M + 1) * ρPlus) :
    gcemsConstant (mssepDiffusivity M) (mssepMobility M) 0 ρMinus ρPlus =
      Real.log (renormDensity M ρPlus / renormDensity M ρMinus) +
        (M + 1) * Real.log ((1 - renormDensity M ρMinus) / (1 - renormDensity M ρPlus)) := by
  rw [gcemsConstant_def]
  let F : ℝ → ℝ := fun w ↦
    Real.log w + M * Real.log (1 - M * w) - (M + 1) * Real.log (1 - (M + 1) * w)
  have hderiv : ∀ w ∈ [[ρMinus, ρPlus]],
      HasDerivAt F (w ^ 0 * (2 * mssepDiffusivity M w / mssepMobility M w)) w := fun w hw ↦ by
    rcases mssep_pos_on_uIcc hρm hρp hMm hMp h1m h1p hw with ⟨hw0, hMw, h1w⟩
    refine (((Real.hasDerivAt_log hw0.ne').add (((Real.hasDerivAt_log hMw.ne').comp w
      (((hasDerivAt_id w).const_mul M).const_sub 1)).const_mul M)).sub
      (((Real.hasDerivAt_log h1w.ne').comp w (((hasDerivAt_id w).const_mul
        (M + 1)).const_sub 1)).const_mul (M + 1))).congr_deriv ?_
    rw [mssep_ratio_eq hw0.ne' hMw.ne', pow_zero, one_mul]
    field_simp [hw0.ne', hMw.ne', h1w.ne', (by linarith : 1 - w * M ≠ 0),
      (by linarith : 1 - w * (M + 1) ≠ 0)]; ring
  have hcont : ContinuousOn
      (fun w ↦ w ^ 0 * (2 * mssepDiffusivity M w / mssepMobility M w)) [[ρMinus, ρPlus]] :=
    ContinuousOn.congr (f := fun t ↦ 1 / (t * (1 - M * t) * (1 - (M + 1) * t))) (fun w hw ↦ by
      rcases mssep_pos_on_uIcc hρm hρp hMm hMp h1m h1p hw with ⟨hw0, hMw, h1w⟩
      exact (by fun_prop (disch := exact mul_ne_zero (mul_ne_zero hw0.ne' hMw.ne') h1w.ne') :
        ContinuousAt (fun t ↦ 1 / (t * (1 - M * t) * (1 - (M + 1) * t))) w).continuousWithinAt)
      fun w hw ↦ by
        rcases mssep_pos_on_uIcc hρm hρp hMm hMp h1m h1p hw with ⟨hw0, hMw, _⟩
        rw [pow_zero, one_mul, mssep_ratio_eq hw0.ne' hMw.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1rm := one_sub_renormDensity_eq hMm.ne'; have h1rp := one_sub_renormDensity_eq hMp.ne'
  dsimp [F]; rw [Real.log_div (by rw [renormDensity_def]; exact (div_pos hρp hMp).ne')
    (by rw [renormDensity_def]; exact (div_pos hρm hMm).ne'),
    Real.log_div (by rw [h1rm]; exact (div_pos h1m hMm).ne')
      (by rw [h1rp]; exact (div_pos h1p hMp).ne'),
    h1rm, h1rp, renormDensity_def, renormDensity_def, Real.log_div hρp.ne' hMp.ne',
    Real.log_div hρm.ne' hMm.ne', Real.log_div h1m.ne' hMm.ne', Real.log_div h1p.ne' hMp.ne']; ring

/-- Closed-form evaluation of the first M-SSEP GCEMS constant:
$c_1^M = \int_{\bar{\rho}_-}^{\bar{\rho}_+} w \frac{2D_M(w)}{\sigma_M(w)}\,\mathrm{d}w =
\ln\frac{1 - \bar{r}_-}{1 - \bar{r}_+}$ (`letter.tex`, Eqs. (4), (E.23)). -/
theorem gcemsConstant_mssep_one (M ρMinus ρPlus : ℝ)
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hMm : 0 < 1 - M * ρMinus) (hMp : 0 < 1 - M * ρPlus)
    (h1m : 0 < 1 - (M + 1) * ρMinus) (h1p : 0 < 1 - (M + 1) * ρPlus) :
    gcemsConstant (mssepDiffusivity M) (mssepMobility M) 1 ρMinus ρPlus =
      Real.log ((1 - renormDensity M ρMinus) / (1 - renormDensity M ρPlus)) := by
  rw [gcemsConstant_def]
  let F : ℝ → ℝ := fun w ↦ Real.log (1 - M * w) - Real.log (1 - (M + 1) * w)
  have hderiv : ∀ w ∈ [[ρMinus, ρPlus]],
      HasDerivAt F (w ^ 1 * (2 * mssepDiffusivity M w / mssepMobility M w)) w := fun w hw ↦ by
    rcases mssep_pos_on_uIcc hρm hρp hMm hMp h1m h1p hw with ⟨hw0, hMw, h1w⟩
    refine (((Real.hasDerivAt_log hMw.ne').comp w
      (((hasDerivAt_id w).const_mul M).const_sub 1)).sub ((Real.hasDerivAt_log h1w.ne').comp w
      (((hasDerivAt_id w).const_mul (M + 1)).const_sub 1))).congr_deriv ?_
    rw [mssep_ratio_eq hw0.ne' hMw.ne', pow_one]
    field_simp [hw0.ne', hMw.ne', h1w.ne', (by linarith : 1 - w * M ≠ 0),
      (by linarith : 1 - w * (M + 1) ≠ 0)]; ring
  have hcont : ContinuousOn
      (fun w ↦ w ^ 1 * (2 * mssepDiffusivity M w / mssepMobility M w)) [[ρMinus, ρPlus]] :=
    ContinuousOn.congr (f := fun t ↦ 1 / ((1 - M * t) * (1 - (M + 1) * t))) (fun w hw ↦ by
      rcases mssep_pos_on_uIcc hρm hρp hMm hMp h1m h1p hw with ⟨_, hMw, h1w⟩
      exact (by fun_prop (disch := exact mul_ne_zero hMw.ne' h1w.ne') :
        ContinuousAt (fun t ↦ 1 / ((1 - M * t) * (1 - (M + 1) * t))) w).continuousWithinAt)
      fun w hw ↦ by
        rcases mssep_pos_on_uIcc hρm hρp hMm hMp h1m h1p hw with ⟨hw0, hMw, h1w⟩
        rw [pow_one, mssep_ratio_eq hw0.ne' hMw.ne']; field_simp [hw0.ne', hMw.ne', h1w.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1rm := one_sub_renormDensity_eq hMm.ne'; have h1rp := one_sub_renormDensity_eq hMp.ne'
  dsimp [F]; rw [Real.log_div (by rw [h1rm]; exact (div_pos h1m hMm).ne')
    (by rw [h1rp]; exact (div_pos h1p hMp).ne'), h1rm, h1rp,
    Real.log_div h1m.ne' hMm.ne', Real.log_div h1p.ne' hMp.ne']; ring

/-! ## Annealed M-SSEP SCGF Series & Partial Derivatives (`Eqs. E.21--E.23`) -/

/-- Fugacity combination $\omega(B) = \bar{r}_-(1 - \bar{r}_+)(\mathrm{e}^B - 1) +
\bar{r}_+(1 - \bar{r}_-)(\mathrm{e}^{-B} - 1)$ in the annealed M-SSEP SCGF
(`letter.tex`, Eq. (E.22)). -/
def mssepOmega (rMinus rPlus B : ℝ) : ℝ :=
  rMinus * (1 - rPlus) * (Real.exp B - 1) + rPlus * (1 - rMinus) * (Real.exp (-B) - 1)
theorem mssepOmega_def (rMinus rPlus B : ℝ) : mssepOmega rMinus rPlus B =
    rMinus * (1 - rPlus) * (Real.exp B - 1) + rPlus * (1 - rMinus) * (Real.exp (-B) - 1) := by
  rw [mssepOmega]

@[simp]
theorem mssepOmega_zero (rMinus rPlus : ℝ) : mssepOmega rMinus rPlus 0 = 0 := by
  simp [mssepOmega_def]

theorem mssepOmega_uniform (r B : ℝ) :
    mssepOmega r r B = r * (1 - r) * (Real.exp B + Real.exp (-B) - 2) := by
  rw [mssepOmega_def]; ring

theorem hasDerivAt_mssepOmega (rMinus rPlus B : ℝ) :
    HasDerivAt (mssepOmega rMinus rPlus)
      (rMinus * (1 - rPlus) * Real.exp B - rPlus * (1 - rMinus) * Real.exp (-B)) B :=
  (((((Real.hasDerivAt_exp B).sub_const 1).const_mul (rMinus * (1 - rPlus))).add
    ((((Real.hasDerivAt_exp (-B)).comp B (hasDerivAt_neg B)).sub_const 1).const_mul
      (rPlus * (1 - rMinus)))).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ (mssepOmega_def rMinus rPlus b).symm)).congr_deriv (by ring)

@[fun_prop]
theorem continuous_mssepOmega (rMinus rPlus : ℝ) : Continuous (mssepOmega rMinus rPlus) :=
  continuous_iff_continuousAt.mpr fun B ↦ (hasDerivAt_mssepOmega rMinus rPlus B).continuousAt

/-- Coefficient integral $I_n(\xi) = -\frac{\xi}{2} + \int_{-\xi}^\infty H(\sqrt{n}\,u)\,
\mathrm{d}u$ in the annealed M-SSEP SCGF (`letter.tex`, Eq. (E.23)). -/
def mssepIn (n : ℕ) (ξ : ℝ) : ℝ := -ξ / 2 + ∫ u in Ioi (-ξ), erfcHalf (√n * u)
theorem mssepIn_def (n : ℕ) (ξ : ℝ) :
    mssepIn n ξ = -ξ / 2 + ∫ u in Ioi (-ξ), erfcHalf (√n * u) := by rw [mssepIn]

private lemma integrableOn_erfcHalf_mul_Ioi {s : ℝ} (hs : 0 < s) (a : ℝ) :
    IntegrableOn (fun u ↦ erfcHalf (s * u)) (Ioi a) := by
  have h0 : IntegrableOn (fun u ↦ erfcHalf (s * u)) (Ioi 0) :=
    (((integrable_exp_neg_mul_sq (b := s ^ 2 / 4) (by positivity)).integrableOn).const_mul
      (1 / 2 : ℝ)).mono' (continuous_erfcHalf.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (erfcHalf_nonneg _)]
        have h := erfcHalf_le_half_exp_neg_sq (mul_nonneg hs.le (mem_Ioi.mp hu).le)
        rwa [show -(s * u) ^ 2 / 4 = -(s ^ 2 / 4) * u ^ 2 by ring] at h)
  rcases le_total 0 a with ha | ha
  · exact h0.mono_set (Ioi_subset_Ioi ha)
  · rw [← Ioc_union_Ioi_eq_Ioi ha]
    exact ((continuous_erfcHalf.comp
      (continuous_const.mul continuous_id)).integrableOn_Ioc).union h0

theorem integrableOn_erfcHalf_mul_sqrt {n : ℕ} (hn : 0 < n) (a : ℝ) :
    IntegrableOn (fun u ↦ erfcHalf (√n * u)) (Ioi a) :=
  integrableOn_erfcHalf_mul_Ioi (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) a

private lemma integral_erfcHalf_mul_Ioi {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∫ u in Ioi a, erfcHalf (s * u)) = erfcHalfTail (s * a) / s := by
  have h1 := intervalIntegral_tendsto_integral_Ioi a (integrableOn_erfcHalf_mul_Ioi hs a) tendsto_id
  dsimp only [id] at h1
  have h2 : Tendsto (fun b : ℝ ↦ s⁻¹ * ∫ v in (s * a)..(s * b), erfcHalf v)
      atTop (𝓝 (s⁻¹ * erfcHalfTail (s * a))) := by
    rw [erfcHalfTail_def]
    exact (intervalIntegral_tendsto_integral_Ioi (s * a) (integrableOn_erfcHalf_Ioi (s * a))
      (tendsto_id.const_mul_atTop hs)).const_mul s⁻¹
  rw [show (fun b : ℝ ↦ ∫ u in a..b, erfcHalf (s * u)) =
    fun b : ℝ ↦ s⁻¹ * ∫ v in (s * a)..(s * b), erfcHalf v from funext fun b ↦
      intervalIntegral.integral_comp_mul_left (fun v ↦ erfcHalf v) hs.ne' (a := a) (b := b)] at h1
  rw [tendsto_nhds_unique h1 h2, div_eq_inv_mul]

/-- Exact closed-form evaluation
$I_n(\xi) = \frac{|\xi|}{2} + \frac{\mathrm{erfcHalfTail}(\sqrt{n}|\xi|)}{\sqrt{n}}$
for all $n \ge 1$ and $\xi \in \mathbb{R}$. -/
theorem mssepIn_eq {n : ℕ} (hn : 0 < n) (ξ : ℝ) :
    mssepIn n ξ = |ξ| / 2 + erfcHalfTail (√n * |ξ|) / √n := by
  have hs : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [mssepIn_def, integral_erfcHalf_mul_Ioi hs (-ξ)]
  rcases le_total 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ, mul_neg, show erfcHalfTail (-(√n * ξ)) = √n * ξ + erfcHalfTail (√n * ξ) by
      linarith [erfcHalfTail_neg_sub (√n * ξ)], add_div, mul_div_cancel_left₀ _ hs.ne']; ring
  · rw [abs_of_nonpos hξ, mul_neg]

theorem mssepIn_neg {n : ℕ} (hn : 0 < n) (ξ : ℝ) : mssepIn n (-ξ) = mssepIn n ξ := by
  simp [mssepIn_eq hn]

theorem mssepIn_pos {n : ℕ} (hn : 0 < n) (ξ : ℝ) : 0 < mssepIn n ξ := by
  rw [mssepIn_eq hn]
  linarith [abs_nonneg ξ,
    div_pos (erfcHalfTail_pos (√n * |ξ|)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]

theorem mssepIn_le {n : ℕ} (hn : 0 < n) (ξ : ℝ) : mssepIn n ξ ≤ |ξ| / 2 + 1 / √π := by
  have hs : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : (1 : ℝ) ≤ √n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
  rw [mssepIn_eq hn]
  linarith [div_le_div₀ (by positivity) (erfcHalfTail_zero ▸ strictAnti_erfcHalfTail.antitone
    (mul_nonneg hs.le (abs_nonneg ξ))) zero_lt_one h1]

theorem hasDerivAt_mssepIn {n : ℕ} (hn : 0 < n) (ξ : ℝ) :
    HasDerivAt (mssepIn n) (1 / 2 - erfcHalf (√n * ξ)) ξ := by
  have h1 := ((hasDerivAt_neg ξ).div_const 2).congr_deriv (by ring : -(1 : ℝ) / 2 = -1 / 2)
  have hbase := ((integrableOn_erfcHalf_mul_sqrt hn (-ξ - 1)).hasDerivAt_integral_Ioi
    ((continuous_erfcHalf.comp (continuous_const.mul continuous_id)).continuousAt)
    (by linarith : -ξ - 1 < -ξ)).comp ξ (hasDerivAt_neg ξ)
  refine ((h1.add hbase).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (mssepIn_def n x).symm)).congr_deriv ?_
  rw [mul_neg (√n) ξ, erfcHalf_neg]; ring

/-- Annealed M-SSEP local-height SCGF
$\chi_{\mathcal{A}}^M(\xi, B) = \frac{\xi}{2}\ln\frac{1 + \bar{r}_+(\mathrm{e}^{-B} - 1)}
{1 + \bar{r}_-(\mathrm{e}^B - 1)} - \sum_{n \ge 1} \frac{(-\omega(B))^n I_n(\xi)}{n}$
(`letter.tex`, Eq. (E.21)). -/
def chiMssepAnnealed (rMinus rPlus ξ B : ℝ) : ℝ :=
  (ξ / 2) * Real.log ((1 + rPlus * (Real.exp (-B) - 1)) / (1 + rMinus * (Real.exp B - 1))) -
    ∑' k : ℕ, (-mssepOmega rMinus rPlus B) ^ (k + 1) * mssepIn (k + 1) ξ / (k + 1 : ℝ)
theorem chiMssepAnnealed_def (rMinus rPlus ξ B : ℝ) : chiMssepAnnealed rMinus rPlus ξ B =
    (ξ / 2) * Real.log ((1 + rPlus * (Real.exp (-B) - 1)) / (1 + rMinus * (Real.exp B - 1))) -
      ∑' k : ℕ, (-mssepOmega rMinus rPlus B) ^ (k + 1) * mssepIn (k + 1) ξ / (k + 1 : ℝ) := by
  rw [chiMssepAnnealed]

@[simp]
theorem chiMssepAnnealed_zero_B (rMinus rPlus ξ : ℝ) : chiMssepAnnealed rMinus rPlus ξ 0 = 0 := by
  simp [chiMssepAnnealed_def]

/-- Absolute summability of the annealed M-SSEP SCGF series whenever $|\omega(B)| < 1$
(`letter.tex`, Eq. (E.21)). -/
theorem summable_chiMssepAnnealed {rMinus rPlus ξ B : ℝ}
    (hω : |mssepOmega rMinus rPlus B| < 1) :
    Summable fun k : ℕ ↦
      (-mssepOmega rMinus rPlus B) ^ (k + 1) * mssepIn (k + 1) ξ / (k + 1 : ℝ) := by
  let C := |ξ| / 2 + 1 / √π
  have hdom : Summable fun k : ℕ ↦ C * |mssepOmega rMinus rPlus B| ^ (k + 1) := by
    simpa only [pow_succ', ← mul_assoc] using
      (summable_geometric_of_lt_one (abs_nonneg _) hω).mul_left (C * |mssepOmega rMinus rPlus B|)
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
    abs_of_pos (mssepIn_pos (Nat.succ_pos k) ξ), abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mssepIn_le (Nat.succ_pos k) ξ)
    (pow_nonneg (abs_nonneg _) _)) zero_lt_one (by exact_mod_cast Nat.succ_pos k)).trans_eq
    (by ring)

/-- Exact $\xi$-partial derivative of $\chi_{\mathcal{A}}^M(\xi, B)$ for $|\omega(B)| < 1$. -/
theorem hasDerivAt_chiMssepAnnealed_xi {rMinus rPlus ξ B : ℝ}
    (hω : |mssepOmega rMinus rPlus B| < 1) :
    HasDerivAt (fun x ↦ chiMssepAnnealed rMinus rPlus x B)
      ((1 / 2) * Real.log ((1 + rPlus * (Real.exp (-B) - 1)) / (1 + rMinus * (Real.exp B - 1))) -
        ∑' k : ℕ, (-mssepOmega rMinus rPlus B) ^ (k + 1) *
          (1 / 2 - erfcHalf (√(k + 1 : ℕ) * ξ)) / (k + 1 : ℝ)) ξ := by
  let L := Real.log ((1 + rPlus * (Real.exp (-B) - 1)) / (1 + rMinus * (Real.exp B - 1)))
  have hu : Summable fun k : ℕ ↦ |mssepOmega rMinus rPlus B| ^ (k + 1) := by
    simpa only [pow_succ', ← mul_assoc] using
      (summable_geometric_of_lt_one (abs_nonneg _) hω).mul_left |mssepOmega rMinus rPlus B|
  have hser := hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ
    (fun k x _ ↦ ((hasDerivAt_mssepIn (Nat.succ_pos k) x).const_mul
      ((-mssepOmega rMinus rPlus B) ^ (k + 1))).div_const (k + 1 : ℝ))
    (fun k x _ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((abs_half_sub_erfcHalf_le _).trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
        (pow_nonneg (abs_nonneg _) _)) zero_lt_one (by exact_mod_cast Nat.succ_pos k)).trans_eq
        (by ring)) (mem_univ ξ) (summable_chiMssepAnnealed hω) (mem_univ ξ)
  exact ((((hasDerivAt_id ξ).div_const 2).mul_const L |>.congr_deriv (by ring)).sub
    hser).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (chiMssepAnnealed_def _ _ x B).symm)

/-- Exact $B$-partial derivative of $\chi_{\mathcal{A}}^M(\xi, B)$ on the domain
$1 + \bar{r}_-(\mathrm{e}^B - 1) > 0$, $1 + \bar{r}_+(\mathrm{e}^{-B} - 1) > 0$, and
$|\omega(B)| < 1$. -/
theorem hasDerivAt_chiMssepAnnealed_B {rMinus rPlus ξ B : ℝ}
    (h1m : 0 < 1 + rMinus * (Real.exp B - 1)) (h1p : 0 < 1 + rPlus * (Real.exp (-B) - 1))
    (hω : |mssepOmega rMinus rPlus B| < 1) :
    HasDerivAt (fun b ↦ chiMssepAnnealed rMinus rPlus ξ b)
      ((ξ / 2) * (-rPlus * Real.exp (-B) / (1 + rPlus * (Real.exp (-B) - 1)) -
          rMinus * Real.exp B / (1 + rMinus * (Real.exp B - 1))) +
        (rMinus * (1 - rPlus) * Real.exp B - rPlus * (1 - rMinus) * Real.exp (-B)) *
          ∑' k : ℕ, (-mssepOmega rMinus rPlus B) ^ k * mssepIn (k + 1) ξ) B := by
  let fm : ℝ → ℝ := fun b ↦ 1 + rMinus * (Real.exp b - 1)
  let fp : ℝ → ℝ := fun b ↦ 1 + rPlus * (Real.exp (-b) - 1)
  have hlog : HasDerivAt (fun b ↦ (ξ / 2) * Real.log (fp b / fm b))
      ((ξ / 2) * (-rPlus * Real.exp (-B) / fp B - rMinus * Real.exp B / fm B)) B :=
    (((((((Real.hasDerivAt_exp (-B)).comp B (hasDerivAt_neg B)).sub_const 1).const_mul
        rPlus).const_add 1).div ((((Real.hasDerivAt_exp B).sub_const 1).const_mul rMinus).const_add
        1) h1m.ne').log (div_pos h1p h1m).ne').const_mul (ξ / 2) |>.congr_deriv
      (by dsimp [fm, fp]; field_simp [h1m.ne', h1p.ne'])
  let q := (|mssepOmega rMinus rPlus B| + 1) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [abs_nonneg (mssepOmega rMinus rPlus B)]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_abs.comp (continuous_mssepOmega rMinus rPlus)).continuousAt (x := B))
    (q - |mssepOmega rMinus rPlus B|) (sub_pos.mpr (by dsimp [q]; linarith))
  let Cω := (|rMinus * (1 - rPlus)| + |rPlus * (1 - rMinus)|) * Real.exp (|B| + δ)
  have hser := hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one hq0 (by dsimp [q]; linarith)).mul_left (Cω * (|ξ| / 2 + 1 / √π)))
    Metric.isOpen_ball (convex_ball B δ).isPreconnected
    (fun k b _ ↦ (((hasDerivAt_mssepOmega rMinus rPlus b).neg.pow (k + 1)).mul_const
      (mssepIn (k + 1) ξ)).div_const (k + 1 : ℝ) |>.congr_deriv (by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.neg_apply]
        rw [mul_assoc (k + 1 : ℝ), mul_assoc (k + 1 : ℝ),
          mul_div_cancel_left₀ _ (by positivity : (k + 1 : ℝ) ≠ 0)]))
    (fun k b hb ↦ by
      have hb_abs : |b| ≤ |B| + δ := by
        linarith [abs_sub_abs_le_abs_sub b B, Real.dist_eq b B ▸ Metric.mem_ball.mp hb]
      have hω_le : |mssepOmega rMinus rPlus b| ≤ q := by
        have h1 := hball hb; dsimp at h1; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
      have hω'_le :
          |rMinus * (1 - rPlus) * Real.exp b - rPlus * (1 - rMinus) * Real.exp (-b)| ≤ Cω := by
        have he1 := Real.exp_le_exp.mpr ((le_abs_self b).trans hb_abs)
        have he2 := Real.exp_le_exp.mpr ((neg_le_abs b).trans hb_abs)
        exact (((abs_sub _ _).trans_eq (by
          rw [abs_mul (rMinus * (1 - rPlus)), abs_mul (rPlus * (1 - rMinus)),
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)])).trans
          (show _ ≤ |rMinus * (1 - rPlus)| * Real.exp (|B| + δ) +
            |rPlus * (1 - rMinus)| * Real.exp (|B| + δ) by gcongr)).trans_eq (by dsimp [Cω]; ring)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_neg,
        abs_of_pos (mssepIn_pos (Nat.succ_pos k) ξ)]
      exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hω_le k) hω'_le
        (abs_nonneg _) (pow_nonneg hq0 _)) (mssepIn_le (Nat.succ_pos k) ξ)
        (mssepIn_pos (Nat.succ_pos k) ξ).le
        (mul_nonneg (pow_nonneg hq0 _) (by dsimp [Cω]; positivity))).trans_eq (by ring))
    (Metric.mem_ball_self hδ) (summable_chiMssepAnnealed hω) (Metric.mem_ball_self hδ)
  refine ((hlog.sub hser).congr_of_eventuallyEq (Eventually.of_forall fun b ↦
    (chiMssepAnnealed_def rMinus rPlus ξ b).symm)).congr_deriv ?_
  rw [show (∑' k : ℕ, (-mssepOmega rMinus rPlus B) ^ k *
      -(rMinus * (1 - rPlus) * Real.exp B - rPlus * (1 - rMinus) * Real.exp (-B)) *
      mssepIn (k + 1) ξ) = -(rMinus * (1 - rPlus) * Real.exp B - rPlus * (1 - rMinus) *
        Real.exp (-B)) * ∑' k : ℕ, (-mssepOmega rMinus rPlus B) ^ k * mssepIn (k + 1) ξ by
    rw [← tsum_mul_left]; congr 1; ext k; ring]; dsimp [fm, fp]; ring

/-! ## Annealed M-SSEP GCEMS Fluctuation Symmetry -/

/-- Invariance of $\omega(\mu)$ under $\mu \mapsto \ln\frac{\bar{r}_+(1 - \bar{r}_-)}
{\bar{r}_-(1 - \bar{r}_+)} - \mu$. -/
theorem mssepOmega_gcems_symm {rMinus rPlus : ℝ}
    (hm0 : 0 < rMinus) (hm1 : rMinus < 1) (hp0 : 0 < rPlus) (hp1 : rPlus < 1) (μ : ℝ) :
    mssepOmega rMinus rPlus
      (Real.log (rPlus * (1 - rMinus) / (rMinus * (1 - rPlus))) - μ) =
      mssepOmega rMinus rPlus μ := by
  have hnum : 0 < rPlus * (1 - rMinus) := mul_pos hp0 (sub_pos.mpr hm1)
  have hden : 0 < rMinus * (1 - rPlus) := mul_pos hm0 (sub_pos.mpr hp1)
  rw [mssepOmega_def, mssepOmega_def, Real.exp_sub, neg_sub, Real.exp_sub,
    Real.exp_log (div_pos hnum hden), Real.exp_neg]
  field_simp [hnum.ne', hden.ne', (Real.exp_pos μ).ne']; ring

/-- Fundamental reflection identity for $\chi_{\mathcal{A}}^M$ under $\xi \mapsto -\xi$ and
$\mu \mapsto \ln\frac{\bar{r}_+(1 - \bar{r}_-)}{\bar{r}_-(1 - \bar{r}_+)} - \mu$:
$\chi_{\mathcal{A}}^M(-\xi, K - \mu) = \chi_{\mathcal{A}}^M(\xi, \mu) + c_1^M \xi$. -/
theorem chiMssepAnnealed_gcems_symm {rMinus rPlus : ℝ}
    (hm0 : 0 < rMinus) (hm1 : rMinus < 1) (hp0 : 0 < rPlus) (hp1 : rPlus < 1) (ξ μ : ℝ) :
    chiMssepAnnealed rMinus rPlus (-ξ)
        (Real.log (rPlus * (1 - rMinus) / (rMinus * (1 - rPlus))) - μ) =
      chiMssepAnnealed rMinus rPlus ξ μ + Real.log ((1 - rMinus) / (1 - rPlus)) * ξ := by
  have hnum : 0 < rPlus * (1 - rMinus) := mul_pos hp0 (sub_pos.mpr hm1)
  have hden : 0 < rMinus * (1 - rPlus) := mul_pos hm0 (sub_pos.mpr hp1)
  have h1m : 0 < 1 + rMinus * (Real.exp μ - 1) := by
    linarith [show 0 < (1 - rMinus) * 1 + rMinus * Real.exp μ by positivity]
  have h1p : 0 < 1 + rPlus * (Real.exp (-μ) - 1) := by
    linarith [show 0 < (1 - rPlus) * 1 + rPlus * Real.exp (-μ) by positivity]
  rw [chiMssepAnnealed_def, chiMssepAnnealed_def]
  have hser : (∑' k : ℕ, (-mssepOmega rMinus rPlus
      (Real.log (rPlus * (1 - rMinus) / (rMinus * (1 - rPlus))) - μ)) ^ (k + 1) *
      mssepIn (k + 1) (-ξ) / (k + 1 : ℝ)) =
      ∑' k : ℕ, (-mssepOmega rMinus rPlus μ) ^ (k + 1) * mssepIn (k + 1) ξ / (k + 1 : ℝ) := by
    congr 1; ext k; rw [mssepOmega_gcems_symm hm0 hm1 hp0 hp1 μ, mssepIn_neg (Nat.succ_pos k) ξ]
  have hf1 : 1 + rPlus * (Real.exp (-(Real.log (rPlus * (1 - rMinus) /
      (rMinus * (1 - rPlus))) - μ)) - 1) =
      (1 - rPlus) / (1 - rMinus) * (1 + rMinus * (Real.exp μ - 1)) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (div_pos hnum hden)]
    field_simp [hm0.ne', hp0.ne', (sub_pos.mpr hm1).ne', (sub_pos.mpr hp1).ne']; ring
  have hf2 : 1 + rMinus * (Real.exp (Real.log (rPlus * (1 - rMinus) /
      (rMinus * (1 - rPlus))) - μ) - 1) =
      (1 - rMinus) / (1 - rPlus) * (1 + rPlus * (Real.exp (-μ) - 1)) := by
    rw [Real.exp_sub, Real.exp_log (div_pos hnum hden), Real.exp_neg]
    field_simp [hm0.ne', hp0.ne', (sub_pos.mpr hm1).ne', (sub_pos.mpr hp1).ne',
      (Real.exp_pos μ).ne']; ring
  have hratio : (1 + rPlus * (Real.exp (-(Real.log (rPlus * (1 - rMinus) /
      (rMinus * (1 - rPlus))) - μ)) - 1)) /
      (1 + rMinus * (Real.exp (Real.log (rPlus * (1 - rMinus) /
      (rMinus * (1 - rPlus))) - μ) - 1)) =
      ((1 - rPlus) / (1 - rMinus)) ^ 2 /
        ((1 + rPlus * (Real.exp (-μ) - 1)) / (1 + rMinus * (Real.exp μ - 1))) := by
    rw [hf1, hf2]; field_simp [(sub_pos.mpr hm1).ne', (sub_pos.mpr hp1).ne', h1m.ne', h1p.ne']
  rw [hser, hratio, Real.log_div (pow_ne_zero 2 (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hm1)).ne')
    (div_pos h1p h1m).ne', Real.log_pow,
    show Real.log ((1 - rPlus) / (1 - rMinus)) = -Real.log ((1 - rMinus) / (1 - rPlus)) by
      rw [← Real.log_inv, inv_div] ]
  push_cast; ring

/-- M-SSEP local-height trial functional $(\xi - \zeta)B + \chi(\xi, \lambda - MB)$. -/
def mssepLocalHeightTrial (χ : ℝ → ℝ → ℝ) (M ζ lam ξ B : ℝ) : ℝ := (ξ - ζ) * B + χ ξ (lam - M * B)
theorem mssepLocalHeightTrial_def (χ : ℝ → ℝ → ℝ) (M ζ lam ξ B : ℝ) :
    mssepLocalHeightTrial χ M ζ lam ξ B = (ξ - ζ) * B + χ ξ (lam - M * B) := by
  rw [mssepLocalHeightTrial]

/-- M-SSEP integrated-current trial functional $\xi B + \chi(\xi, \lambda - MB)$. -/
def mssepCurrentTrial (χ : ℝ → ℝ → ℝ) (M lam ξ B : ℝ) : ℝ := ξ * B + χ ξ (lam - M * B)
theorem mssepCurrentTrial_def (χ : ℝ → ℝ → ℝ) (M lam ξ B : ℝ) :
    mssepCurrentTrial χ M lam ξ B = ξ * B + χ ξ (lam - M * B) := by rw [mssepCurrentTrial]

/-- M-SSEP tracer-position trial functional $\xi\lambda + \chi(\xi, B)$. -/
def mssepTracerTrial (χ : ℝ → ℝ → ℝ) (lam ξ B : ℝ) : ℝ := ξ * lam + χ ξ B
theorem mssepTracerTrial_def (χ : ℝ → ℝ → ℝ) (lam ξ B : ℝ) :
    mssepTracerTrial χ lam ξ B = ξ * lam + χ ξ B := by rw [mssepTracerTrial]

/-- Pointwise GCEMS fluctuation symmetry for the annealed M-SSEP local-height trial
(`letter.tex`, Eqs. (4), (E.3), (E.21)). -/
theorem mssepLocalHeightTrial_gcems_symm {rMinus rPlus : ℝ}
    (hm0 : 0 < rMinus) (hm1 : rMinus < 1) (hp0 : 0 < rPlus) (hp1 : rPlus < 1)
    (M ζ lam ξ B : ℝ) :
    mssepLocalHeightTrial (chiMssepAnnealed rMinus rPlus) M (-ζ)
        (Real.log (rPlus / rMinus) + (M + 1) * Real.log ((1 - rMinus) / (1 - rPlus)) - lam)
        (-ξ) (Real.log ((1 - rMinus) / (1 - rPlus)) - B) -
        Real.log ((1 - rMinus) / (1 - rPlus)) * ζ =
      mssepLocalHeightTrial (chiMssepAnnealed rMinus rPlus) M ζ lam ξ B := by
  rw [mssepLocalHeightTrial_def, mssepLocalHeightTrial_def]
  have harg : Real.log (rPlus / rMinus) + (M + 1) * Real.log ((1 - rMinus) / (1 - rPlus)) - lam -
      M * (Real.log ((1 - rMinus) / (1 - rPlus)) - B) =
      Real.log (rPlus * (1 - rMinus) / (rMinus * (1 - rPlus))) - (lam - M * B) := by
    rw [show Real.log (rPlus * (1 - rMinus) / (rMinus * (1 - rPlus))) =
      Real.log (rPlus / rMinus) + Real.log ((1 - rMinus) / (1 - rPlus)) by
        rw [← Real.log_mul (div_pos hp0 hm0).ne'
          (div_pos (sub_pos.mpr hm1) (sub_pos.mpr hp1)).ne']
        congr 1; field_simp [hm0.ne', (sub_pos.mpr hp1).ne'] ]; ring
  rw [harg, chiMssepAnnealed_gcems_symm hm0 hm1 hp0 hp1 ξ (lam - M * B)]; ring

/-- Pointwise GCEMS fluctuation symmetry for the annealed M-SSEP integrated-current trial. -/
theorem mssepCurrentTrial_gcems_symm {rMinus rPlus : ℝ}
    (hm0 : 0 < rMinus) (hm1 : rMinus < 1) (hp0 : 0 < rPlus) (hp1 : rPlus < 1)
    (M lam ξ B : ℝ) :
    mssepCurrentTrial (chiMssepAnnealed rMinus rPlus) M
        (Real.log (rPlus / rMinus) + (M + 1) * Real.log ((1 - rMinus) / (1 - rPlus)) - lam)
        (-ξ) (Real.log ((1 - rMinus) / (1 - rPlus)) - B) =
      mssepCurrentTrial (chiMssepAnnealed rMinus rPlus) M lam ξ B := by
  simpa [mssepLocalHeightTrial_def, mssepCurrentTrial_def] using
    mssepLocalHeightTrial_gcems_symm hm0 hm1 hp0 hp1 M 0 lam ξ B

/-- Pointwise GCEMS fluctuation symmetry for the annealed M-SSEP tracer-position trial. -/
theorem mssepTracerTrial_gcems_symm {rMinus rPlus : ℝ}
    (hm0 : 0 < rMinus) (hm1 : rMinus < 1) (hp0 : 0 < rPlus) (hp1 : rPlus < 1)
    (lam ξ B : ℝ) :
    mssepTracerTrial (chiMssepAnnealed rMinus rPlus)
        (Real.log ((1 - rMinus) / (1 - rPlus)) - lam) (-ξ)
        (Real.log (rPlus * (1 - rMinus) / (rMinus * (1 - rPlus))) - B) =
      mssepTracerTrial (chiMssepAnnealed rMinus rPlus) lam ξ B := by
  rw [mssepTracerTrial_def, mssepTracerTrial_def,
    chiMssepAnnealed_gcems_symm hm0 hm1 hp0 hp1 ξ B]; ring

/-! ## `letter.tex` Line 325 Counterexamples & Sharp Repairs -/

/-- Under `renormDensity M ρ = ρ / (1 - M * ρ)` (`Eq. (E.23)`), the density $\bar{\rho} =
\frac{1}{2(M + 1)}$ stated at `letter.tex` line 325 maps to $\bar{r} = \frac{1}{M + 2} \ne
\frac{1}{2}$ whenever $M \ne 0$. -/
theorem renormDensity_mssep_halfFilling_eq {M : ℝ} (hM1 : M + 1 ≠ 0) (hM2 : M + 2 ≠ 0) :
    renormDensity M (1 / (2 * (M + 1))) = 1 / (M + 2) := by
  rw [renormDensity_def, show 1 - M * (1 / (2 * (M + 1))) = (M + 2) / (2 * (M + 1)) by
    field_simp [hM1]; ring]; field_simp [hM1, hM2]

/-- Explicit counterexamples on $M = 1$ (dimer) and $M = 2$ (trimer) showing that
$\bar{\rho} = \frac{1}{2(M + 1)}$ does not map to SSEP half-filling $\bar{r} = \frac{1}{2}$. -/
theorem erratum_line325_density_counterexample :
    renormDensity 1 (1 / 4) = 1 / 3 ∧ renormDensity 1 (1 / 4) ≠ 1 / 2 ∧
      renormDensity 2 (1 / 6) = 1 / 4 ∧ renormDensity 2 (1 / 6) ≠ 1 / 2 := by
  rw [renormDensity_def, renormDensity_def]; norm_num

/-- Sharp repair for the M-SSEP half-filling density: SSEP half-filling $\bar{r} = \frac{1}{2}$
corresponds to $\bar{\rho} = \frac{1}{M + 2}$. -/
theorem renormDensity_eq_half_iff {M ρ : ℝ} (hMρ : 1 - M * ρ ≠ 0) (hM2 : M + 2 ≠ 0) :
    renormDensity M ρ = 1 / 2 ↔ ρ = 1 / (M + 2) := by
  rw [renormDensity_def, div_eq_iff hMρ]
  exact ⟨fun h ↦ mul_left_cancel₀ hM2 (by rw [mul_one_div_cancel hM2]; linarith),
    fun h ↦ by subst h; field_simp [hM2]; ring⟩

/-- Quadratic variance coefficient $a_2 / (1 + Mr)^2$ for the M-SSEP integrated current at uniform
renormalized density $r$ (`letter.tex`, Eq. (E.14)). -/
def mssepCurrentQuadVariance (M r a₂ : ℝ) : ℝ := a₂ / (1 + M * r) ^ 2
theorem mssepCurrentQuadVariance_def (M r a₂ : ℝ) :
    mssepCurrentQuadVariance M r a₂ = a₂ / (1 + M * r) ^ 2 := by rw [mssepCurrentQuadVariance]

/-- Quadratic variance coefficient $a_2 / r^2$ for the M-SSEP tracer position at uniform
renormalized density $r$ (`letter.tex`, Eq. (E.14)). -/
def mssepTracerQuadVariance (r a₂ : ℝ) : ℝ := a₂ / r ^ 2
theorem mssepTracerQuadVariance_def (r a₂ : ℝ) :
    mssepTracerQuadVariance r a₂ = a₂ / r ^ 2 := by rw [mssepTracerQuadVariance]

/-- At the level of $O(\lambda^2)$ variances, $\langle \mathcal{O}_t^2 \rangle_{\mathcal{A}} =
\sqrt{2}\langle \mathcal{O}_t^2 \rangle_{\mathcal{Q}}$ holds at every uniform density $r$
whenever $a_2^{\mathcal{A}} = \sqrt{2} a_2^{\mathcal{Q}}$. -/
theorem mssep_quadVariance_ratio_sqrt_two (M r a₂A a₂Q : ℝ) (hratio : a₂A = √2 * a₂Q) :
    mssepCurrentQuadVariance M r a₂A = √2 * mssepCurrentQuadVariance M r a₂Q ∧
      mssepTracerQuadVariance r a₂A = √2 * mssepTracerQuadVariance r a₂Q := by
  rw [mssepCurrentQuadVariance_def, mssepCurrentQuadVariance_def,
    mssepTracerQuadVariance_def, mssepTracerQuadVariance_def, hratio]
  exact ⟨mul_div_assoc _ _ _, mul_div_assoc _ _ _⟩

/-- Exact quartic saddle coefficient of `mssepCurrentTrial` at $r = 1/2$ ($\bar{\rho} =
\frac{1}{M + 2}$) for $\chi(\xi, \beta) = -\frac{1}{2}\xi\beta + a_2 \beta^2 + a_{22} \xi^2
\beta^2 + a_4 \beta^4$. -/
def mssepHalfCurrentQuarticCoeff (M a₂ a₂₂ a₄ : ℝ) : ℝ :=
  (2 / (M + 2)) ^ 4 * (a₄ + 16 * M ^ 2 / (M + 2) ^ 2 * a₂ ^ 2 * a₂₂)
theorem mssepHalfCurrentQuarticCoeff_def (M a₂ a₂₂ a₄ : ℝ) :
    mssepHalfCurrentQuarticCoeff M a₂ a₂₂ a₄ =
      (2 / (M + 2)) ^ 4 * (a₄ + 16 * M ^ 2 / (M + 2) ^ 2 * a₂ ^ 2 * a₂₂) := by
  rw [mssepHalfCurrentQuarticCoeff]

/-- Exact quartic discrepancy $c_4^{\mathcal{A}}(M) - \sqrt{2}\,c_4^{\mathcal{Q}}(M) =
\frac{M^2}{(M + 2)^6 \pi \sqrt{\pi}} > 0$ for every $M \ne 0$ (`letter.tex`, line 325). -/
theorem erratum_line325_quartic_scgf_counterexample {M a₄A a₄Q : ℝ}
    (hM : M ≠ 0) (hM2 : M + 2 ≠ 0) (ha4 : a₄A = √2 * a₄Q) :
    mssepHalfCurrentQuarticCoeff M (1 / (4 * √π)) (1 / (16 * √π)) a₄A -
        √2 * mssepHalfCurrentQuarticCoeff M (1 / (4 * √(2 * π))) 0 a₄Q =
      M ^ 2 / ((M + 2) ^ 6 * π * √π) ∧
      0 < mssepHalfCurrentQuarticCoeff M (1 / (4 * √π)) (1 / (16 * √π)) a₄A -
        √2 * mssepHalfCurrentQuarticCoeff M (1 / (4 * √(2 * π))) 0 a₄Q := by
  have hπ : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [mssepHalfCurrentQuarticCoeff_def, mssepHalfCurrentQuarticCoeff_def, ha4,
    show (2 / (M + 2)) ^ 4 * (√2 * a₄Q + 16 * M ^ 2 / (M + 2) ^ 2 * (1 / (4 * √π)) ^ 2 *
      (1 / (16 * √π))) - √2 * ((2 / (M + 2)) ^ 4 * (a₄Q + 16 * M ^ 2 / (M + 2) ^ 2 *
      (1 / (4 * √(2 * π))) ^ 2 * 0)) = M ^ 2 / ((M + 2) ^ 6 * √π ^ 2 * √π) by
        field_simp [hM2, hπ]; ring, Real.sq_sqrt Real.pi_pos.le]
  have : 0 < (M + 2) ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hM2) 3
  exact ⟨rfl, div_pos (sq_pos_of_ne_zero hM) (by positivity)⟩

end Papers.arxiv_2607_14073
