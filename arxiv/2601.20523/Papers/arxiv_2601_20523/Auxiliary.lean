module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiyan Wang, Melinda Wang, "Necessary and
   Sufficient Conditions for Existence of a Unique Solution to Gamma Moment Closure for the
   Stochastic Ricker Equation", arXiv:2601.20523, https://arxiv.org/abs/2601.20523. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogRatio

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Function and Threshold Analysis for the Gamma-Ricker Moment Closure

This module formalizes under standard Lean axioms the analytic machinery of the scalar
auxiliary function $F(z; r, v)$, the equilibrium reconstruction maps $\mu(z, r)$ and $s(z, r)$,
the feasibility cutoff $z_{\min}(r) = e^r - 1$, and the critical noise threshold
$R(r) = (2 - e^{-r})^2$ governing positive equilibria of the Gamma moment closure for the
stochastic Ricker difference equation.

## Main declarations

* `auxFunc`, `auxFunc_def`, `eqMeanFromZ`, `eqMeanFromZ_def`, `eqVarFromZ`, `eqVarFromZ_def`:
  scalar auxiliary function $F(z; r, v)$ and positive equilibrium coordinate maps.
* `noiseThreshold`, `noiseThreshold_def`, `noiseThreshold_pos`, `one_lt_noiseThreshold`,
  `noiseThreshold_lt_four`, `strictMonoOn_noiseThreshold`, `tendsto_noiseThreshold_atTop`,
  `not_lt_noiseThreshold_of_four_le`: definition and analytic properties of $R(r) = (2 - e^{-r})^2$.
* `zMin`, `zMin_def`, `zMin_pos`, `log_one_add_zMin`, `log_one_add_lt_iff_lt_zMin`:
  feasibility threshold $z_{\min}(r) = e^r - 1$ and logarithm comparison equivalence.
* `auxFunc_eq_logRatio`, `lemma_Phi`, `continuousOn_auxFunc`, `hasDerivAt_auxFunc`,
  `hasDerivAt_deriv_auxFunc`: reduction of $F$ to `Real.logRatio`, summary of the shifted
  logarithmic ratio lemma, continuity, and first and second derivatives on $(0, \infty)$.
* `tendsto_auxFunc_nhdsGT_zero`, `tendsto_auxFunc_atTop`, `auxFunc_zMin`,
  `auxFunc_zMin_pos_iff`, `auxFunc_zMin_nonpos_iff`, `eqMeanFromZ_pos_iff`,
  `eqVarFromZ_pos_iff`: boundary asymptotics, evaluation at $z_{\min}$, and positivity criteria.
* `exists_auxFunc_eq_zero_lt_zMin`, `strictMonoOn_auxFunc_of_le_two`,
  `exists_critPt_auxFunc_of_two_lt`, `existsUnique_auxFunc_eq_zero`, `deriv_auxFunc_zMin_pos`,
  `zMin_le_of_auxFunc_eq_zero_of_noiseThreshold_le`,
  `lt_zMin_of_auxFunc_eq_zero_of_lt_noiseThreshold`,
  `eqMeanFromZ_pos_of_auxFunc_eq_zero_of_lt_noiseThreshold`,
  `eqMeanFromZ_nonpos_of_auxFunc_eq_zero_of_noiseThreshold_le`: existence, uniqueness, and
  feasibility threshold separation for the positive root of $F(\cdot; r, v)$.

## Source correspondence

* `1-26-26-ricker.tex` (Section 3 and Appendix):
  - : `auxFunc`, `auxFunc_def`.
  - : `eqMeanFromZ`, `eqMeanFromZ_def`, `eqVarFromZ`,
    `eqVarFromZ_def`.
  - : `noiseThreshold`, `noiseThreshold_def`, `one_lt_noiseThreshold`,
    `noiseThreshold_lt_four`, `strictMonoOn_noiseThreshold`, `tendsto_noiseThreshold_atTop`,
    `not_lt_noiseThreshold_of_four_le`.
  - , : `zMin`, `zMin_def`,
    `zMin_pos`, `log_one_add_zMin`, `auxFunc_zMin`, `auxFunc_zMin_pos_iff`,
    `auxFunc_zMin_nonpos_iff`, `exists_auxFunc_eq_zero_lt_zMin`.
  - , , , , ,
    : `lemma_Phi` (reusing `PaperLib.Analysis.SpecialFunctions.LogRatio`).
  - : `auxFunc_eq_logRatio`, `hasDerivAt_auxFunc`,
    `hasDerivAt_deriv_auxFunc`, `strictMonoOn_auxFunc_of_le_two`,
    `exists_critPt_auxFunc_of_two_lt`, `existsUnique_auxFunc_eq_zero`.
  - : `deriv_auxFunc_zMin_pos`,
    `zMin_le_of_auxFunc_eq_zero_of_noiseThreshold_le`,
    `eqMeanFromZ_pos_of_auxFunc_eq_zero_of_lt_noiseThreshold`,
    `eqMeanFromZ_nonpos_of_auxFunc_eq_zero_of_noiseThreshold_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20523

open Filter Set
open scoped Topology

/-! ### Core definitions and threshold `zMin` -/

/-- The scalar auxiliary function $F(z; r, v)$ governing nontrivial equilibria of the Gamma
moment closure for the stochastic Ricker model. -/
noncomputable def auxFunc (z r v : ℝ) : ℝ :=
  (r / Real.log (1 + z) + 1) * Real.log (1 + 2 * z) - 2 * r - Real.log v

/-- Definitional unfolding of `auxFunc`. -/
theorem auxFunc_def (z r v : ℝ) :
    auxFunc z r v = (r / Real.log (1 + z) + 1) * Real.log (1 + 2 * z) - 2 * r - Real.log v :=
  rfl

/-- Equilibrium mean $\mu(z, r)$ reconstructed from the dimensionless ratio $z = r s / \mu$. -/
noncomputable def eqMeanFromZ (z r : ℝ) : ℝ :=
  z * (r - Real.log (1 + z)) / (r * Real.log (1 + z))

/-- Definitional unfolding of `eqMeanFromZ`. -/
theorem eqMeanFromZ_def (z r : ℝ) :
    eqMeanFromZ z r = z * (r - Real.log (1 + z)) / (r * Real.log (1 + z)) :=
  rfl

/-- Equilibrium variance $s(z, r) = \mu(z, r) z / r$ reconstructed from $z$ and $r$. -/
noncomputable def eqVarFromZ (z r : ℝ) : ℝ :=
  eqMeanFromZ z r * z / r

/-- Definitional unfolding of `eqVarFromZ`. -/
theorem eqVarFromZ_def (z r : ℝ) : eqVarFromZ z r = eqMeanFromZ z r * z / r :=
  rfl

/-- The critical noise threshold $R(r) = (2 - e^{-r})^2$. -/
noncomputable def noiseThreshold (r : ℝ) : ℝ :=
  (2 - Real.exp (-r)) ^ 2

/-- Definitional unfolding of `noiseThreshold`. -/
theorem noiseThreshold_def (r : ℝ) : noiseThreshold r = (2 - Real.exp (-r)) ^ 2 :=
  rfl

/-- The feasibility cutoff $z_{\min}(r) = e^r - 1$. -/
noncomputable def zMin (r : ℝ) : ℝ :=
  Real.exp r - 1

/-- Definitional unfolding of `zMin`. -/
theorem zMin_def (r : ℝ) : zMin r = Real.exp r - 1 :=
  rfl

/-- For `r > 0`, the feasibility cutoff `zMin r` is strictly positive. -/
theorem zMin_pos {r : ℝ} (hr : 0 < r) : 0 < zMin r := by
  rw [zMin_def]
  linarith [Real.one_lt_exp_iff.mpr hr]

/-- Identity $\log(1 + z_{\min}(r)) = r$. -/
theorem log_one_add_zMin (r : ℝ) : Real.log (1 + zMin r) = r := by
  rw [zMin_def, add_sub_cancel, Real.log_exp]

/-- For `-1 < z`, the feasibility condition `log (1 + z) < r` is equivalent to `z < zMin r`. -/
theorem log_one_add_lt_iff_lt_zMin {z r : ℝ} (hz : -1 < z) :
    Real.log (1 + z) < r ↔ z < zMin r := by
  rw [zMin_def, Real.log_lt_iff_lt_exp (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### Properties of the noise threshold `R(r)` -/

/-- Nonnegativity of `noiseThreshold r` for all `r : ℝ`. -/
theorem noiseThreshold_nonneg (r : ℝ) : 0 ≤ noiseThreshold r := by
  rw [noiseThreshold_def]
  exact sq_nonneg _

/-- Strict positivity of `noiseThreshold r` for `0 ≤ r`. -/
theorem noiseThreshold_pos {r : ℝ} (hr : 0 ≤ r) : 0 < noiseThreshold r := by
  rw [noiseThreshold_def]
  have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hbase : 0 < 2 - Real.exp (-r) := by linarith
  exact sq_pos_of_pos hbase

/-- For `0 < r`, `1 < noiseThreshold r`. -/
theorem one_lt_noiseThreshold {r : ℝ} (hr : 0 < r) : 1 < noiseThreshold r := by
  rw [noiseThreshold_def]
  have hexp : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hbase : 1 < 2 - Real.exp (-r) := by linarith
  nlinarith

/-- For `0 ≤ r`, `noiseThreshold r < 4`. -/
theorem noiseThreshold_lt_four {r : ℝ} (hr : 0 ≤ r) : noiseThreshold r < 4 := by
  rw [noiseThreshold_def]
  have hexp_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hexp_le : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hlo : 1 ≤ 2 - Real.exp (-r) := by linarith
  have hhi : 2 - Real.exp (-r) < 2 := by linarith
  nlinarith

/-- On `[0, ∞)`, `noiseThreshold` is strictly increasing. -/
theorem strictMonoOn_noiseThreshold : StrictMonoOn noiseThreshold (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [noiseThreshold_def, noiseThreshold_def]
  have h1 : 0 < 2 - Real.exp (-r₁) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp hr₁))]
  have h2 : 0 < 2 - Real.exp (-r₂) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp hr₂))]
  have hexp : Real.exp (-r₂) < Real.exp (-r₁) := Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  have hbase : 2 - Real.exp (-r₁) < 2 - Real.exp (-r₂) := by linarith
  nlinarith

/-- Limit of the noise threshold as `r → +∞`: `noiseThreshold r → 4`. -/
theorem tendsto_noiseThreshold_atTop : Tendsto noiseThreshold atTop (𝓝 4) := by
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (fun r : ℝ ↦ (2 - Real.exp (-r)) ^ 2) atTop (𝓝 ((2 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub hexp).pow 2
  norm_num at hlim
  exact hlim

/-- If `0 ≤ r` and `4 ≤ v`, the threshold condition `v < noiseThreshold r` cannot hold. -/
theorem not_lt_noiseThreshold_of_four_le {r v : ℝ} (hr : 0 ≤ r) (hv : 4 ≤ v) :
    ¬ v < noiseThreshold r := by
  linarith [noiseThreshold_lt_four hr]

/-! ### Bridge to `Real.logRatio`, Lemma `\Phi`, and derivatives of `auxFunc` -/

private lemma auxFunc_eq_logRatio_all (z r v : ℝ) :
    auxFunc z r v = r * (Real.logRatio z - 2) + Real.log (1 + 2 * z) - Real.log v := by
  rw [auxFunc_def, Real.logRatio_def]
  ring

/-- Expression of `auxFunc` in terms of `Real.logRatio` for `0 < z`. -/
theorem auxFunc_eq_logRatio {z r v : ℝ} (hz : 0 < z) :
    auxFunc z r v = r * (Real.logRatio z - 2) + Real.log (1 + 2 * z) - Real.log v := by
  have hg : Real.log (1 + z) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [auxFunc_def, Real.logRatio_def]
  field_simp [hg]
  ring

/-- Summary of the asymptotic limits and strict monotonicity properties of `Real.logRatio` and
`Real.logRatioWeight` on `(0, ∞)`. -/
theorem lemma_Phi :
    Tendsto Real.logRatio (𝓝[>] 0) (𝓝 2) ∧
      Tendsto (deriv Real.logRatio) (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto (deriv Real.logRatio) atTop (𝓝 0) ∧
      Tendsto Real.logRatioWeight (𝓝[>] 0) (𝓝 3) ∧
      Tendsto Real.logRatioWeight atTop (𝓝 0) ∧
      ∀ z : ℝ, 0 < z → deriv Real.logRatioWeight z < 0 :=
  ⟨Real.tendsto_logRatio_nhdsGT_zero, Real.tendsto_deriv_logRatio_nhdsGT_zero,
    Real.tendsto_deriv_logRatio_atTop, Real.tendsto_logRatioWeight_nhdsGT_zero,
    Real.tendsto_logRatioWeight_atTop, fun _ hz ↦ Real.logRatioWeight_deriv_neg hz⟩

/-- Continuity of `z ↦ auxFunc z r v` on `(0, ∞)`. -/
theorem continuousOn_auxFunc (r v : ℝ) :
    ContinuousOn (fun z ↦ auxFunc z r v) (Set.Ioi 0) := by
  have hlog : ContinuousOn (fun z : ℝ ↦ Real.log (1 + 2 * z)) (Set.Ioi 0) := fun z hz ↦
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.log
      (by linarith [mem_Ioi.mp hz] : 1 + 2 * z ≠ 0)).continuousWithinAt
  have hcont : ContinuousOn
      (fun z ↦ r * (Real.logRatio z - 2) + Real.log (1 + 2 * z) - Real.log v) (Set.Ioi 0) :=
    ((continuousOn_const.mul (Real.continuousOn_logRatio.sub continuousOn_const)).add hlog).sub
      continuousOn_const
  refine hcont.congr fun z _ ↦ ?_
  exact auxFunc_eq_logRatio_all z r v

/-- Explicit first derivative of `z ↦ auxFunc z r v` for `0 < z`. -/
theorem hasDerivAt_auxFunc {r v z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ auxFunc t r v) (r * deriv Real.logRatio z + 2 / (1 + 2 * z)) z := by
  have hphi : HasDerivAt Real.logRatio (deriv Real.logRatio z) z :=
    (Real.hasDerivAt_logRatio hz).congr_deriv (Real.deriv_logRatio_eq hz).symm
  have h1 : HasDerivAt (fun t ↦ r * (Real.logRatio t - 2)) (r * deriv Real.logRatio z) z :=
    (hphi.sub_const 2).const_mul r
  have h2 : HasDerivAt (fun t ↦ Real.log (1 + 2 * t)) (2 / (1 + 2 * z)) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 z := by
      simpa using ((hasDerivAt_id' z).const_mul 2).const_add 1
    exact hlin.log (by linarith : 1 + 2 * z ≠ 0)
  have hcomb : HasDerivAt
      (fun t ↦ r * (Real.logRatio t - 2) + Real.log (1 + 2 * t) - Real.log v)
      (r * deriv Real.logRatio z + 2 / (1 + 2 * z)) z := by
    simpa using (h1.add h2).sub_const (Real.log v)
  have heq : (fun t ↦ auxFunc t r v) =
      fun t ↦ r * (Real.logRatio t - 2) + Real.log (1 + 2 * t) - Real.log v :=
    funext fun t ↦ auxFunc_eq_logRatio_all t r v
  rwa [heq]

private lemma deriv_auxFunc_eq {r v z : ℝ} (hz : 0 < z) :
    deriv (fun t ↦ auxFunc t r v) z = r * deriv Real.logRatio z + 2 / (1 + 2 * z) :=
  (hasDerivAt_auxFunc hz).deriv

private lemma hasDerivAt_deriv_auxFunc_raw {r v z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv (fun t ↦ auxFunc t r v))
      (r * deriv (deriv Real.logRatio) z - 4 / (1 + 2 * z) ^ 2) z := by
  have hphi2 : HasDerivAt (deriv Real.logRatio) (deriv (deriv Real.logRatio) z) z :=
    (Real.hasDerivAt_deriv_logRatio hz).congr_deriv (Real.deriv_deriv_logRatio_eq hz).symm
  have h1 : HasDerivAt (fun t ↦ r * deriv Real.logRatio t)
      (r * deriv (deriv Real.logRatio) z) z :=
    hphi2.const_mul r
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 / (1 + 2 * t)) (-4 / (1 + 2 * z) ^ 2) z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 z := by
      simpa using ((hasDerivAt_id' z).const_mul 2).const_add 1
    convert (hasDerivAt_const z (2 : ℝ)).div hlin (by linarith : 1 + 2 * z ≠ 0) using 1
    ring
  have hcomb : HasDerivAt (fun t ↦ r * deriv Real.logRatio t + 2 / (1 + 2 * t))
      (r * deriv (deriv Real.logRatio) z - 4 / (1 + 2 * z) ^ 2) z :=
    (h1.add h2).congr_deriv (by ring)
  have hevent : deriv (fun t ↦ auxFunc t r v) =ᶠ[𝓝 z]
      fun t ↦ r * deriv Real.logRatio t + 2 / (1 + 2 * t) := by
    filter_upwards [eventually_gt_nhds hz] with t ht
    exact deriv_auxFunc_eq ht
  exact hcomb.congr_of_eventuallyEq hevent

/-- Explicit second derivative of `z ↦ auxFunc z r v` for `r ≠ 0` and `0 < z`. -/
theorem hasDerivAt_deriv_auxFunc {r v z : ℝ} (hr : r ≠ 0) (hz : 0 < z) :
    HasDerivAt (deriv (fun t ↦ auxFunc t r v))
      (r / (1 + 2 * z) ^ 2 * (Real.logRatioWeight z - 4 / r)) z := by
  refine (hasDerivAt_deriv_auxFunc_raw hz).congr_deriv ?_
  rw [Real.logRatioWeight_def]
  have hb : 1 + 2 * z ≠ 0 := by linarith
  field_simp [hr, hb]

private lemma deriv_deriv_auxFunc_eq {r v z : ℝ} (hr : r ≠ 0) (hz : 0 < z) :
    deriv (deriv (fun t ↦ auxFunc t r v)) z =
      r / (1 + 2 * z) ^ 2 * (Real.logRatioWeight z - 4 / r) :=
  (hasDerivAt_deriv_auxFunc hr hz).deriv

private lemma continuousOn_deriv_auxFunc (r v : ℝ) :
    ContinuousOn (deriv (fun t ↦ auxFunc t r v)) (Set.Ioi 0) := fun _ hz ↦
  (hasDerivAt_deriv_auxFunc_raw (mem_Ioi.mp hz)).continuousAt.continuousWithinAt

/-! ### Asymptotic limits, evaluation at `zMin`, and feasibility equivalences -/

/-- Right-hand limit `auxFunc z r v → -Real.log v` as `z → 0⁺`. -/
theorem tendsto_auxFunc_nhdsGT_zero (r v : ℝ) :
    Tendsto (fun z ↦ auxFunc z r v) (𝓝[>] 0) (𝓝 (-Real.log v)) := by
  have hlog2 : Tendsto (fun z : ℝ ↦ Real.log (1 + 2 * z)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ Real.log (1 + 2 * z)) 0 :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.log (by norm_num)
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using h0
  have hlim : Tendsto
      (fun z ↦ r * (Real.logRatio z - 2) + Real.log (1 + 2 * z) - Real.log v)
      (𝓝[>] 0) (𝓝 (r * (2 - 2) + 0 - Real.log v)) :=
    ((tendsto_const_nhds.mul (Real.tendsto_logRatio_nhdsGT_zero.sub tendsto_const_nhds)).add
      hlog2).sub tendsto_const_nhds
  norm_num at hlim
  exact hlim.congr fun z ↦ (auxFunc_eq_logRatio_all z r v).symm

/-- Limit at `+∞`: `auxFunc z r v → +∞` as `z → +∞`. -/
theorem tendsto_auxFunc_atTop (r v : ℝ) :
    Tendsto (fun z ↦ auxFunc z r v) atTop atTop := by
  have h1 : Tendsto (fun z : ℝ ↦ r * (Real.logRatio z - 2)) atTop (𝓝 (r * (1 - 2))) :=
    tendsto_const_nhds.mul (Real.tendsto_logRatio_atTop.sub tendsto_const_nhds)
  have h2 : Tendsto (fun z : ℝ ↦ Real.log (1 + 2 * z)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop
      (tendsto_id.const_mul_atTop zero_lt_two))
  have h12 : Tendsto (fun z : ℝ ↦ r * (Real.logRatio z - 2) + Real.log (1 + 2 * z))
      atTop atTop :=
    h1.add_atTop h2
  have h123 : Tendsto
      (fun z : ℝ ↦ r * (Real.logRatio z - 2) + Real.log (1 + 2 * z) - Real.log v)
      atTop atTop := by
    simpa [sub_eq_add_neg] using h12.atTop_add tendsto_const_nhds
  exact h123.congr fun z ↦ (auxFunc_eq_logRatio_all z r v).symm

/-- Exact formula for `auxFunc (zMin r) r v` when `r ≠ 0`. -/
theorem auxFunc_zMin {r : ℝ} (hr : r ≠ 0) (v : ℝ) :
    auxFunc (zMin r) r v = 2 * Real.log (2 * Real.exp r - 1) - 2 * r - Real.log v := by
  rw [auxFunc_def, log_one_add_zMin, div_self hr, zMin_def]
  ring_nf

/-- For `0 < r`, `auxFunc (zMin r) r v` equals `Real.log (noiseThreshold r) - Real.log v`. -/
theorem auxFunc_zMin_eq_log_noiseThreshold {r : ℝ} (hr : 0 < r) (v : ℝ) :
    auxFunc (zMin r) r v = Real.log (noiseThreshold r) - Real.log v := by
  rw [auxFunc_zMin hr.ne', noiseThreshold_def]
  have hexp_pos : 0 < Real.exp r := Real.exp_pos r
  have hnum_pos : 0 < 2 * Real.exp r - 1 := by linarith [Real.one_lt_exp_iff.mpr hr]
  have hratio : 2 - Real.exp (-r) = (2 * Real.exp r - 1) / Real.exp r := by
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne']
  rw [hratio, Real.log_pow, Real.log_div hnum_pos.ne' hexp_pos.ne', Real.log_exp]
  ring

/-- For `0 < r` and `0 < v`, `0 < auxFunc (zMin r) r v ↔ v < noiseThreshold r`. -/
theorem auxFunc_zMin_pos_iff {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    0 < auxFunc (zMin r) r v ↔ v < noiseThreshold r := by
  rw [auxFunc_zMin_eq_log_noiseThreshold hr, sub_pos,
    Real.log_lt_log_iff hv (noiseThreshold_pos hr.le)]

/-- For `0 < r` and `0 < v`, `auxFunc (zMin r) r v ≤ 0 ↔ noiseThreshold r ≤ v`. -/
theorem auxFunc_zMin_nonpos_iff {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    auxFunc (zMin r) r v ≤ 0 ↔ noiseThreshold r ≤ v := by
  rw [auxFunc_zMin_eq_log_noiseThreshold hr, sub_nonpos,
    Real.log_le_log_iff (noiseThreshold_pos hr.le) hv]

/-- For `0 < z` and `0 < r`, `eqMeanFromZ z r > 0` iff `Real.log (1 + z) < r`. -/
theorem eqMeanFromZ_pos_iff {z r : ℝ} (hz : 0 < z) (hr : 0 < r) :
    0 < eqMeanFromZ z r ↔ Real.log (1 + z) < r := by
  have hg : 0 < Real.log (1 + z) := Real.log_pos (by linarith)
  have hden : 0 < r * Real.log (1 + z) := mul_pos hr hg
  rw [eqMeanFromZ_def, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hz, sub_pos]

/-- For `0 < z` and `0 < r`, `eqVarFromZ z r > 0` iff `Real.log (1 + z) < r`. -/
theorem eqVarFromZ_pos_iff {z r : ℝ} (hz : 0 < z) (hr : 0 < r) :
    0 < eqVarFromZ z r ↔ Real.log (1 + z) < r := by
  rw [eqVarFromZ_def, div_pos_iff_of_pos_right hr, mul_pos_iff_of_pos_right hz,
    eqMeanFromZ_pos_iff hz hr]

/-- For `0 < z`, `0 < r`, and `z < zMin r`, the reconstructed mean `eqMeanFromZ z r` is positive. -/
theorem eqMeanFromZ_pos_of_lt_zMin {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (hzl : z < zMin r) :
    0 < eqMeanFromZ z r :=
  (eqMeanFromZ_pos_iff hz hr).mpr ((log_one_add_lt_iff_lt_zMin (by linarith)).mpr hzl)

/-- For `0 < z`, `0 < r`, and `z < zMin r`, the reconstructed variance `eqVarFromZ z r` is
positive. -/
theorem eqVarFromZ_pos_of_lt_zMin {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (hzl : z < zMin r) :
    0 < eqVarFromZ z r :=
  (eqVarFromZ_pos_iff hz hr).mpr ((log_one_add_lt_iff_lt_zMin (by linarith)).mpr hzl)

/-! ### Existence, critical points, and uniqueness of the positive root `z*` -/

private lemma tendsto_deriv_auxFunc_nhdsGT_zero (r v : ℝ) :
    Tendsto (deriv (fun t ↦ auxFunc t r v)) (𝓝[>] 0) (𝓝 (2 - r)) := by
  have hrat : Tendsto (fun z : ℝ ↦ 2 / (1 + 2 * z)) (𝓝[>] 0) (𝓝 2) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ 2 / (1 + 2 * z)) 0 :=
      continuousAt_const.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt (by norm_num)
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa using h0
  have hlim : Tendsto (fun z ↦ r * deriv Real.logRatio z + 2 / (1 + 2 * z))
      (𝓝[>] 0) (𝓝 (r * (-1) + 2)) :=
    (tendsto_const_nhds.mul Real.tendsto_deriv_logRatio_nhdsGT_zero).add hrat
  have hr1 : r * (-1) + 2 = 2 - r := by ring
  rw [hr1] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (deriv_auxFunc_eq (mem_Ioi.mp hz)).symm

private lemma tendsto_deriv_auxFunc_atTop (r v : ℝ) :
    Tendsto (deriv (fun t ↦ auxFunc t r v)) atTop (𝓝 0) := by
  have hrat : Tendsto (fun z : ℝ ↦ 2 / (1 + 2 * z)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop zero_lt_two))
  have hlim : Tendsto (fun z ↦ r * deriv Real.logRatio z + 2 / (1 + 2 * z))
      atTop (𝓝 (r * 0 + 0)) :=
    (tendsto_const_nhds.mul Real.tendsto_deriv_logRatio_atTop).add hrat
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (deriv_auxFunc_eq hz).symm

private lemma exists_logRatioWeight_eq {c : ℝ} (hc0 : 0 < c) (hc3 : c < 3) :
    ∃ z_infl > 0, Real.logRatioWeight z_infl = c := by
  have ha_ev : ∀ᶠ z in 𝓝[>] (0 : ℝ), c < Real.logRatioWeight z :=
    Real.tendsto_logRatioWeight_nhdsGT_zero.eventually (Ioi_mem_nhds hc3)
  obtain ⟨a, ha_gt, ha_pos⟩ := (ha_ev.and self_mem_nhdsWithin).exists
  have hb_ev : ∀ᶠ z in atTop, Real.logRatioWeight z < c :=
    Real.tendsto_logRatioWeight_atTop.eventually (Iio_mem_nhds hc0)
  obtain ⟨b, hb_lt, hb_gt⟩ := (hb_ev.and (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn Real.logRatioWeight (Icc a b) := fun z hz ↦
    (Real.hasDerivAt_logRatioWeight (ha_pos.trans_le hz.1)).continuousAt.continuousWithinAt
  have hmem : c ∈ Icc (Real.logRatioWeight b) (Real.logRatioWeight a) := ⟨hb_lt.le, ha_gt.le⟩
  obtain ⟨z_infl, hz_mem, hz_eq⟩ := intermediate_value_Icc' hb_gt.le hcont hmem
  exact ⟨z_infl, ha_pos.trans_le hz_mem.1, hz_eq⟩

private lemma deriv_auxFunc_pos_ge_infl {r v z_infl : ℝ} (hr0 : 0 < r) (hz_infl : 0 < z_infl)
    (h_infl : Real.logRatioWeight z_infl = 4 / r) :
    StrictAntiOn (deriv (fun t ↦ auxFunc t r v)) (Ici z_infl) ∧
      ∀ z ∈ Ici z_infl, 0 < deriv (fun t ↦ auxFunc t r v) z := by
  have hanti : StrictAntiOn (deriv (fun t ↦ auxFunc t r v)) (Ici z_infl) := by
    have hcont : ContinuousOn (deriv (fun t ↦ auxFunc t r v)) (Ici z_infl) :=
      (continuousOn_deriv_auxFunc r v).mono fun z hz ↦ hz_infl.trans_le (mem_Ici.mp hz)
    refine strictAntiOn_of_deriv_neg (convex_Ici z_infl) hcont fun z hz ↦ ?_
    rw [interior_Ici, mem_Ioi] at hz
    have hz_pos : 0 < z := hz_infl.trans hz
    rw [deriv_deriv_auxFunc_eq hr0.ne' hz_pos]
    have hH : Real.logRatioWeight z < Real.logRatioWeight z_infl :=
      Real.strictAntiOn_logRatioWeight hz_infl hz_pos hz
    rw [h_infl] at hH
    have hfac : 0 < r / (1 + 2 * z) ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hH)
  refine ⟨hanti, fun z hz ↦ ?_⟩
  have hz1 : z + 1 ∈ Ici z_infl := mem_Ici.mpr (by linarith [mem_Ici.mp hz])
  have hle : 0 ≤ deriv (fun t ↦ auxFunc t r v) (z + 1) := by
    refine le_of_tendsto (tendsto_deriv_auxFunc_atTop r v) ?_
    filter_upwards [eventually_ge_atTop (z + 1)] with y hy
    exact hanti.antitoneOn hz1 (mem_Ici.mpr (by linarith [mem_Ici.mp hz])) hy
  have hlt : deriv (fun t ↦ auxFunc t r v) (z + 1) < deriv (fun t ↦ auxFunc t r v) z :=
    hanti hz hz1 (by linarith)
  exact hle.trans_lt hlt

private lemma strictMonoOn_deriv_auxFunc_Ioc {r v z_infl : ℝ} (hr0 : 0 < r) (hz_infl : 0 < z_infl)
    (h_infl : Real.logRatioWeight z_infl = 4 / r) :
    StrictMonoOn (deriv (fun t ↦ auxFunc t r v)) (Ioc 0 z_infl) := by
  have hcont : ContinuousOn (deriv (fun t ↦ auxFunc t r v)) (Ioc 0 z_infl) :=
    (continuousOn_deriv_auxFunc r v).mono fun z hz ↦ hz.1
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 z_infl) hcont fun z hz ↦ ?_
  rw [interior_Ioc, mem_Ioo] at hz
  have hz_pos : 0 < z := hz.1
  rw [deriv_deriv_auxFunc_eq hr0.ne' hz_pos]
  have hH : Real.logRatioWeight z_infl < Real.logRatioWeight z :=
    Real.strictAntiOn_logRatioWeight hz_pos hz_infl hz.2
  rw [h_infl] at hH
  have hfac : 0 < r / (1 + 2 * z) ^ 2 := by positivity
  exact mul_pos hfac (sub_pos.mpr hH)

/-- Existence of a positive root `z < zMin r` of `auxFunc · r v` when `0 < r`, `1 < v`, and
`v < noiseThreshold r`. -/
theorem exists_auxFunc_eq_zero_lt_zMin {r v : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hcond : v < noiseThreshold r) :
    ∃ z, 0 < z ∧ z < zMin r ∧ auxFunc z r v = 0 := by
  have hv_pos : 0 < v := zero_lt_one.trans hv
  have hzmin_pos : 0 < zMin r := zMin_pos hr
  have hzmin_pos_val : 0 < auxFunc (zMin r) r v := (auxFunc_zMin_pos_iff hr hv_pos).mpr hcond
  have hneg_zero : -Real.log v < 0 := neg_lt_zero.mpr (Real.log_pos hv)
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), auxFunc z r v < 0 :=
    (tendsto_auxFunc_nhdsGT_zero r v).eventually (Iio_mem_nhds hneg_zero)
  obtain ⟨z₁, hz₁_neg, hz₁_mem⟩ := (hev.and (Ioo_mem_nhdsGT hzmin_pos)).exists
  have hcont : ContinuousOn (fun z ↦ auxFunc z r v) (Icc z₁ (zMin r)) :=
    (continuousOn_auxFunc r v).mono fun z hz ↦ hz₁_mem.1.trans_le hz.1
  have hmem : (0 : ℝ) ∈ Icc (auxFunc z₁ r v) (auxFunc (zMin r) r v) :=
    ⟨hz₁_neg.le, hzmin_pos_val.le⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hz₁_mem.2.le hcont hmem
  have hz_ne : z ≠ zMin r := fun heq ↦ by
    rw [heq] at hz_eq
    linarith
  exact ⟨z, hz₁_mem.1.trans_le hz_mem.1, lt_of_le_of_ne hz_mem.2 hz_ne, hz_eq⟩

private lemma deriv_auxFunc_pos_of_le_two {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) (v : ℝ)
    {z : ℝ} (hz : 0 < z) :
    0 < deriv (fun t ↦ auxFunc t r v) z := by
  by_cases hr43 : r ≤ 4 / 3
  · have hanti : StrictAntiOn (deriv (fun t ↦ auxFunc t r v)) (Ioi 0) := by
      refine strictAntiOn_of_deriv_neg
          (convex_Ioi 0) (continuousOn_deriv_auxFunc r v) fun x hx ↦ ?_
      rw [interior_Ioi, mem_Ioi] at hx
      rw [deriv_deriv_auxFunc_eq hr0.ne' hx]
      have h4r : 3 ≤ 4 / r := (le_div_iff₀ hr0).mpr (by linarith)
      have hH : Real.logRatioWeight x < 3 := Real.logRatioWeight_lt_three hx
      have hfac : 0 < r / (1 + 2 * x) ^ 2 := by positivity
      exact mul_neg_of_pos_of_neg hfac (by linarith)
    have hz1 : z + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
    have hle : 0 ≤ deriv (fun t ↦ auxFunc t r v) (z + 1) := by
      refine le_of_tendsto (tendsto_deriv_auxFunc_atTop r v) ?_
      filter_upwards [eventually_ge_atTop (z + 1)] with y hy
      exact hanti.antitoneOn hz1 (mem_Ioi.mpr (by linarith)) hy
    have hlt : deriv (fun t ↦ auxFunc t r v) (z + 1) < deriv (fun t ↦ auxFunc t r v) z :=
      hanti hz hz1 (by linarith)
    exact hle.trans_lt hlt
  · push Not at hr43
    have hc0 : 0 < 4 / r := div_pos (by norm_num) hr0
    have hc3 : 4 / r < 3 := (div_lt_iff₀ hr0).mpr (by linarith)
    obtain ⟨z_infl, hz_infl, h_infl⟩ := exists_logRatioWeight_eq hc0 hc3
    obtain ⟨_, hpos_ge⟩ := deriv_auxFunc_pos_ge_infl (v := v) hr0 hz_infl h_infl
    by_cases hz_le : z ≤ z_infl
    · have hmono := strictMonoOn_deriv_auxFunc_Ioc (v := v) hr0 hz_infl h_infl
      have hle : 2 - r ≤ deriv (fun t ↦ auxFunc t r v) (z / 2) := by
        refine le_of_tendsto (tendsto_deriv_auxFunc_nhdsGT_zero r v) ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hz)] with y hy
        exact hmono.monotoneOn ⟨hy.1, hy.2.le.trans ((half_lt_self hz).le.trans hz_le)⟩
          ⟨half_pos hz, (half_lt_self hz).le.trans hz_le⟩ hy.2.le
      have hlt : deriv (fun t ↦ auxFunc t r v) (z / 2) < deriv (fun t ↦ auxFunc t r v) z :=
        hmono ⟨half_pos hz, (half_lt_self hz).le.trans hz_le⟩ ⟨hz, hz_le⟩ (half_lt_self hz)
      have h2r : 0 ≤ 2 - r := by linarith
      exact h2r.trans_lt (hle.trans_lt hlt)
    · push Not at hz_le
      exact hpos_ge z hz_le.le

/-- When `0 < r ≤ 2`, `z ↦ auxFunc z r v` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_auxFunc_of_le_two {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) (v : ℝ) :
    StrictMonoOn (fun z ↦ auxFunc z r v) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_auxFunc r v) fun z hz ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hz
  exact deriv_auxFunc_pos_of_le_two hr0 hr2 v hz

/-- When `2 < r`, `z ↦ auxFunc z r v` has a unique positive critical point `zHat > 0` where its
derivative switches from strictly negative on `(0, zHat)` to strictly positive on `(zHat, ∞)`. -/
theorem exists_critPt_auxFunc_of_two_lt {r : ℝ} (hr2 : 2 < r) (v : ℝ) :
    ∃ zHat > 0, (∀ z ∈ Set.Ioo 0 zHat, deriv (fun t ↦ auxFunc t r v) z < 0) ∧
      deriv (fun t ↦ auxFunc t r v) zHat = 0 ∧
      (∀ z ∈ Set.Ioi zHat, 0 < deriv (fun t ↦ auxFunc t r v) z) := by
  have hr0 : 0 < r := by linarith
  have hc0 : 0 < 4 / r := div_pos (by norm_num) hr0
  have hc3 : 4 / r < 3 := (div_lt_iff₀ hr0).mpr (by linarith)
  obtain ⟨z_infl, hz_infl, h_infl⟩ := exists_logRatioWeight_eq hc0 hc3
  obtain ⟨_, hpos_ge⟩ := deriv_auxFunc_pos_ge_infl (v := v) hr0 hz_infl h_infl
  have hmono := strictMonoOn_deriv_auxFunc_Ioc (v := v) hr0 hz_infl h_infl
  have hinfl_pos : 0 < deriv (fun t ↦ auxFunc t r v) z_infl := hpos_ge z_infl le_rfl
  have h2r : 2 - r < 0 := by linarith
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), deriv (fun t ↦ auxFunc t r v) z < 0 :=
    (tendsto_deriv_auxFunc_nhdsGT_zero r v).eventually (Iio_mem_nhds h2r)
  obtain ⟨a, ha_neg, ha_mem⟩ := (hev.and (Ioo_mem_nhdsGT hz_infl)).exists
  have hcont : ContinuousOn (deriv (fun t ↦ auxFunc t r v)) (Icc a z_infl) :=
    (continuousOn_deriv_auxFunc r v).mono fun z hz ↦ ha_mem.1.trans_le hz.1
  have hmem : (0 : ℝ) ∈ Icc (deriv (fun t ↦ auxFunc t r v) a)
      (deriv (fun t ↦ auxFunc t r v) z_infl) := ⟨ha_neg.le, hinfl_pos.le⟩
  obtain ⟨zHat, hzHat_mem, hzHat_eq⟩ := intermediate_value_Icc ha_mem.2.le hcont hmem
  have hzHat_pos : 0 < zHat := ha_mem.1.trans_le hzHat_mem.1
  have hzHat_lt : zHat < z_infl := lt_of_le_of_ne hzHat_mem.2 fun heq ↦ by
    rw [heq] at hzHat_eq
    linarith
  refine ⟨zHat, hzHat_pos, ?_, hzHat_eq, ?_⟩
  · intro z hz
    rw [← hzHat_eq]
    exact hmono ⟨hz.1, hz.2.le.trans hzHat_lt.le⟩ ⟨hzHat_pos, hzHat_lt.le⟩ hz.2
  · intro z hz
    rw [mem_Ioi] at hz
    by_cases hz_le : z ≤ z_infl
    · rw [← hzHat_eq]
      exact hmono ⟨hzHat_pos, hzHat_lt.le⟩ ⟨hzHat_pos.trans hz, hz_le⟩ hz
    · push Not at hz_le
      exact hpos_ge z hz_le.le

private lemma auxFunc_neg_and_strictMono_of_critPt {r v zHat : ℝ} (hv : 1 < v) (hzHat : 0 < zHat)
    (hneg : ∀ z ∈ Set.Ioo 0 zHat, deriv (fun t ↦ auxFunc t r v) z < 0)
    (hpos : ∀ z ∈ Set.Ioi zHat, 0 < deriv (fun t ↦ auxFunc t r v) z) :
    (∀ z ∈ Set.Ioc 0 zHat, auxFunc z r v < 0) ∧
      StrictMonoOn (fun z ↦ auxFunc z r v) (Set.Ici zHat) := by
  have hanti : StrictAntiOn (fun z ↦ auxFunc z r v) (Ioc 0 zHat) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 zHat)
      ((continuousOn_auxFunc r v).mono fun z hz ↦ hz.1) fun z hz ↦ ?_
    rw [interior_Ioc] at hz
    exact hneg z hz
  have hmono : StrictMonoOn (fun z ↦ auxFunc z r v) (Ici zHat) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici zHat)
      ((continuousOn_auxFunc r v).mono fun z hz ↦ hzHat.trans_le (mem_Ici.mp hz)) fun z hz ↦ ?_
    rw [interior_Ici] at hz
    exact hpos z hz
  refine ⟨fun z hz ↦ ?_, hmono⟩
  have hneg_zero : -Real.log v < 0 := neg_lt_zero.mpr (Real.log_pos hv)
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), auxFunc y r v < 0 :=
    (tendsto_auxFunc_nhdsGT_zero r v).eventually (Iio_mem_nhds hneg_zero)
  obtain ⟨y, hy_neg, hy_mem⟩ := (hev.and (Ioo_mem_nhdsGT hz.1)).exists
  have hlt : auxFunc z r v < auxFunc y r v :=
    hanti ⟨hy_mem.1, hy_mem.2.le.trans hz.2⟩ hz hy_mem.2
  exact hlt.trans hy_neg

/-- For every `r > 0` and `v > 1`, `auxFunc · r v` has a unique positive zero `z* > 0`. -/
theorem existsUnique_auxFunc_eq_zero {r v : ℝ} (hr : 0 < r) (hv : 1 < v) :
    ∃! z : ℝ, 0 < z ∧ auxFunc z r v = 0 := by
  by_cases hr2 : r ≤ 2
  · have hmono := strictMonoOn_auxFunc_of_le_two hr hr2 v
    have hneg_zero : -Real.log v < 0 := neg_lt_zero.mpr (Real.log_pos hv)
    have hev_a : ∀ᶠ z in 𝓝[>] (0 : ℝ), auxFunc z r v < 0 :=
      (tendsto_auxFunc_nhdsGT_zero r v).eventually (Iio_mem_nhds hneg_zero)
    obtain ⟨a, ha_neg, ha_pos⟩ := (hev_a.and self_mem_nhdsWithin).exists
    have hev_b : ∀ᶠ z in atTop, 0 < auxFunc z r v :=
      (tendsto_auxFunc_atTop r v) (Ioi_mem_atTop 0)
    obtain ⟨b, hb_pos, hb_gt⟩ := (hev_b.and (eventually_gt_atTop a)).exists
    have hcont : ContinuousOn (fun z ↦ auxFunc z r v) (Icc a b) :=
      (continuousOn_auxFunc r v).mono fun z hz ↦ ha_pos.trans_le hz.1
    have hmem : (0 : ℝ) ∈ Icc (auxFunc a r v) (auxFunc b r v) := ⟨ha_neg.le, hb_pos.le⟩
    obtain ⟨z_star, hz_mem, hz_eq⟩ := intermediate_value_Icc hb_gt.le hcont hmem
    have hz_pos : 0 < z_star := ha_pos.trans_le hz_mem.1
    refine ⟨z_star, ⟨hz_pos, hz_eq⟩, fun z ⟨hz, hfz⟩ ↦ ?_⟩
    exact hmono.injOn hz hz_pos (hfz.trans hz_eq.symm)
  · push Not at hr2
    obtain ⟨zHat, hzHat_pos, hneg, _, hpos⟩ := exists_critPt_auxFunc_of_two_lt hr2 v
    obtain ⟨h_ioc_neg, hmono⟩ := auxFunc_neg_and_strictMono_of_critPt hv hzHat_pos hneg hpos
    have hzHat_neg : auxFunc zHat r v < 0 := h_ioc_neg zHat ⟨hzHat_pos, le_rfl⟩
    have hev_b : ∀ᶠ z in atTop, 0 < auxFunc z r v :=
      (tendsto_auxFunc_atTop r v) (Ioi_mem_atTop 0)
    obtain ⟨b, hb_pos, hb_gt⟩ := (hev_b.and (eventually_gt_atTop zHat)).exists
    have hcont : ContinuousOn (fun z ↦ auxFunc z r v) (Icc zHat b) :=
      (continuousOn_auxFunc r v).mono fun z hz ↦ hzHat_pos.trans_le hz.1
    have hmem : (0 : ℝ) ∈ Icc (auxFunc zHat r v) (auxFunc b r v) := ⟨hzHat_neg.le, hb_pos.le⟩
    obtain ⟨z_star, hz_mem, hz_eq⟩ := intermediate_value_Icc hb_gt.le hcont hmem
    have hz_pos : 0 < z_star := hzHat_pos.trans_le hz_mem.1
    refine ⟨z_star, ⟨hz_pos, hz_eq⟩, fun z ⟨hz, hfz⟩ ↦ ?_⟩
    have hz_gt : zHat < z := by
      by_contra hle
      push Not at hle
      have := h_ioc_neg z ⟨hz, hle⟩
      linarith
    exact hmono.injOn hz_gt.le hz_mem.1 (hfz.trans hz_eq.symm)

/-- For all `r > 0` and `v : ℝ`, the derivative of `auxFunc · r v` at `zMin r` is strictly
positive. -/
theorem deriv_auxFunc_zMin_pos {r : ℝ} (hr : 0 < r) (v : ℝ) :
    0 < deriv (fun z ↦ auxFunc z r v) (zMin r) := by
  have hz : 0 < zMin r := zMin_pos hr
  rw [deriv_auxFunc_eq hz, Real.deriv_logRatio_eq hz]
  have hlog : Real.log (1 + zMin r) = r := log_one_add_zMin r
  have ha : 0 < 1 + zMin r := by linarith
  have hb : 0 < 1 + 2 * zMin r := by linarith
  have hphi_lt : Real.logRatio (zMin r) < 2 := Real.logRatio_lt_two hz
  have hid : r * ((2 * (1 + zMin r) * Real.log (1 + zMin r) -
      (1 + 2 * zMin r) * Real.log (1 + 2 * zMin r)) /
      ((1 + zMin r) * (1 + 2 * zMin r) * Real.log (1 + zMin r) ^ 2)) + 2 / (1 + 2 * zMin r) =
      (1 / (1 + zMin r)) * (2 / (1 + 2 * zMin r) + (2 - Real.logRatio (zMin r))) := by
    rw [Real.logRatio_def, hlog]
    field_simp [hr.ne', ha.ne', hb.ne']
    ring
  rw [hid]
  have hterm : 0 < 2 / (1 + 2 * zMin r) + (2 - Real.logRatio (zMin r)) := by
    have h2 : 0 < 2 / (1 + 2 * zMin r) := by positivity
    linarith
  exact mul_pos (one_div_pos.mpr ha) hterm

/-- If `noiseThreshold r ≤ v` (`r > 0`, `v > 1`), then any positive root `z₀` of `auxFunc · r v`
satisfies `zMin r ≤ z₀` (and hence is biologically unfeasible). -/
theorem zMin_le_of_auxFunc_eq_zero_of_noiseThreshold_le {r v z₀ : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hcond : noiseThreshold r ≤ v) (hz₀ : 0 < z₀) (hroot : auxFunc z₀ r v = 0) :
    zMin r ≤ z₀ := by
  have hv_pos : 0 < v := zero_lt_one.trans hv
  have hzmin_pos : 0 < zMin r := zMin_pos hr
  have hzmin_nonpos : auxFunc (zMin r) r v ≤ auxFunc z₀ r v := by
    rw [hroot]
    exact (auxFunc_zMin_nonpos_iff hr hv_pos).mpr hcond
  by_cases hr2 : r ≤ 2
  · have hmono := strictMonoOn_auxFunc_of_le_two hr hr2 v
    exact (hmono.le_iff_le hzmin_pos hz₀).mp hzmin_nonpos
  · push Not at hr2
    obtain ⟨zHat, hzHat_pos, hneg, hzero, hpos⟩ := exists_critPt_auxFunc_of_two_lt hr2 v
    obtain ⟨h_ioc_neg, hmono⟩ := auxFunc_neg_and_strictMono_of_critPt hv hzHat_pos hneg hpos
    have hzHat_lt_zmin : zHat < zMin r := by
      have hd_pos := deriv_auxFunc_zMin_pos hr v
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith [hneg (zMin r) ⟨hzmin_pos, hlt⟩]
      · rw [heq, hzero] at hd_pos
        linarith
    have hzHat_lt_z₀ : zHat < z₀ := by
      by_contra hle
      push Not at hle
      have := h_ioc_neg z₀ ⟨hz₀, hle⟩
      linarith
    exact (hmono.le_iff_le hzHat_lt_zmin.le hzHat_lt_z₀.le).mp hzmin_nonpos

/-- If `v < noiseThreshold r` (`r > 0`, `v > 1`), then any positive root `z₀` of `auxFunc · r v`
satisfies `z₀ < zMin r`. -/
theorem lt_zMin_of_auxFunc_eq_zero_of_lt_noiseThreshold {r v z₀ : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hcond : v < noiseThreshold r) (hz₀ : 0 < z₀) (hroot : auxFunc z₀ r v = 0) :
    z₀ < zMin r := by
  obtain ⟨z₁, hz₁_pos, hz₁_lt, hz₁_root⟩ := exists_auxFunc_eq_zero_lt_zMin hr hv hcond
  obtain ⟨_, _, huniq⟩ := existsUnique_auxFunc_eq_zero hr hv
  have heq : z₀ = z₁ := (huniq z₀ ⟨hz₀, hroot⟩).trans (huniq z₁ ⟨hz₁_pos, hz₁_root⟩).symm
  rwa [heq]

/-- Threshold sign separation for the reconstructed equilibrium `(μ*, s*)` (Section 3.4):
if `v < noiseThreshold r` (`r > 0`, `v > 1`), the positive root `z₀` yields `μ* > 0` and `s* > 0`.
-/
theorem eqMeanFromZ_pos_of_auxFunc_eq_zero_of_lt_noiseThreshold {r v z₀ : ℝ} (hr : 0 < r)
    (hv : 1 < v) (hcond : v < noiseThreshold r) (hz₀ : 0 < z₀) (hroot : auxFunc z₀ r v = 0) :
    0 < eqMeanFromZ z₀ r ∧ 0 < eqVarFromZ z₀ r := by
  have hlt := lt_zMin_of_auxFunc_eq_zero_of_lt_noiseThreshold hr hv hcond hz₀ hroot
  exact ⟨eqMeanFromZ_pos_of_lt_zMin hz₀ hr hlt, eqVarFromZ_pos_of_lt_zMin hz₀ hr hlt⟩

/-- Threshold sign separation for the reconstructed equilibrium `(μ*, s*)` (Section 3.4):
if `noiseThreshold r ≤ v` (`r > 0`, `v > 1`), the positive root `z₀` yields `μ* ≤ 0` and `s* ≤ 0`.
-/
theorem eqMeanFromZ_nonpos_of_auxFunc_eq_zero_of_noiseThreshold_le {r v z₀ : ℝ} (hr : 0 < r)
    (hv : 1 < v) (hcond : noiseThreshold r ≤ v) (hz₀ : 0 < z₀) (hroot : auxFunc z₀ r v = 0) :
    eqMeanFromZ z₀ r ≤ 0 ∧ eqVarFromZ z₀ r ≤ 0 := by
  have hge := zMin_le_of_auxFunc_eq_zero_of_noiseThreshold_le hr hv hcond hz₀ hroot
  have hnot_lt : ¬ Real.log (1 + z₀) < r := fun hlt ↦
    not_lt_of_ge hge ((log_one_add_lt_iff_lt_zMin (by linarith)).mp hlt)
  exact ⟨not_lt.mp (fun h ↦ hnot_lt ((eqMeanFromZ_pos_iff hz₀ hr).mp h)),
    not_lt.mp (fun h ↦ hnot_lt ((eqVarFromZ_pos_iff hz₀ hr).mp h))⟩

end Papers.arxiv_2601_20523
