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

public import Papers.arxiv_2610_26276.Transport

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chord Decomposition and Regularity of Ray Measurements

Formalizes the boundary-line chord parametrization on $\Omega = B(0, r_{\mathrm{out}})$, the exact
closed-form attenuated X-ray, beam-transform, and backward-transport finite sums away from
tangencies, real-analyticity and $C^2(I_\tau^\circ)$ regularity of $R_a f(\psi, \cdot)$ inside
the punctured angular window, and local analyticity of the rod-$m$-neutralized background
$G_0$, forward attenuation $D_0$, and backward trace $u_0$ around simple tangencies from
Sections 2 and 3 of `arXiv:2610.26276` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.rayTransform_eq_sum_of_ne_r`
- `Papers.arxiv_2610_26276.RodGeometry.contDiffOn_rayTransform_puncturedWindow`
- `Papers.arxiv_2610_26276.RodGeometry.analyticAt_rayTransform_neutralized`
- `Papers.arxiv_2610_26276.RodGeometry.bgForwardAtten`
- `Papers.arxiv_2610_26276.RodGeometry.bgBackwardTrace`

## Source correspondence

- `Article.tex:765-955` (`\label{sec:singular_asymptotics}`, chord-sum decomposition and punctured
  $C^2$ regularity inside $I_\tau^\circ$): `rayTransform_eq_sum_of_ne_r`,
  `contDiffOn_rayTransform_puncturedWindow`, `analyticAt_rayTransform_neutralized`,
  `bgForwardAtten`, `bgBackwardTrace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open Filter InnerProductSpace MeasureTheory Real Set Topology

section BoundaryLineChordSum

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

private lemma volume_boundaryLine_mem_sphere_eq_zero (x θ c : EuclideanSpace ℝ (Fin 2))
    (hθ : ‖θ‖ = 1) (R : ℝ) :
    volume {t : ℝ | x + t • θ ∈ Metric.sphere c R} = 0 := by
  let S : Set ℝ := {t : ℝ | x + t • θ ∈ Metric.sphere c R}
  change volume S = 0
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hsub : S ⊆ {t₀, -2 * ⟪x - c, θ⟫_ℝ - t₀} := by
      intro t ht
      have h1 : ‖(x - c) + t • θ‖ = R := by
        simpa [S, Metric.mem_sphere, dist_eq_norm, add_sub_right_comm] using ht
      have h0 : ‖(x - c) + t₀ • θ‖ = R := by
        simpa [S, Metric.mem_sphere, dist_eq_norm, add_sub_right_comm] using ht₀
      have hsq : ‖(x - c) + t • θ‖ ^ 2 = ‖(x - c) + t₀ • θ‖ ^ 2 := by rw [h1, h0]
      simp only [norm_add_sq_real, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right] at hsq
      have hmul : (t - t₀) * (t - (-2 * ⟪x - c, θ⟫_ℝ - t₀)) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hmul with hl | hr
      · exact Or.inl (sub_eq_zero.mp hl)
      · exact Or.inr (sub_eq_zero.mp hr)
    exact (((Set.finite_singleton _).insert _).subset hsub).measure_zero volume
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma integrable_of_bdd_supp {g : ℝ → ℝ} (hm : Measurable g) (C R : ℝ)
    (hbound : ∀ t : ℝ, ‖g t‖ ≤ C) (hsupp : ∀ t : ℝ, R < |t| → g t = 0) :
    Integrable g volume := by
  have hint_ind : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  refine hint_ind.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem ht]; exact hbound t
  · have habs : R < |t| := not_le.mp fun hle ↦ ht (abs_le.mp hle)
    rw [Set.indicator_of_notMem ht, hsupp t habs, norm_zero]

private lemma integral_exp_neg_mul_interval {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    (∫ s in (0 : ℝ)..c, Real.exp (-α * s)) = (1 - Real.exp (-α * c)) / α := by
  have hd : ∀ s ∈ uIcc 0 c,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-α * t) / α) (Real.exp (-α * s)) s := fun s _ ↦ by
    have h1 := (((hasDerivAt_id s).const_mul (-α)).exp.fun_neg).div_const α
    have heq : -(Real.exp (-α * s) * (-α * 1)) / α = Real.exp (-α * s) := by
      field_simp [hα]
    exact heq ▸ h1
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s)) volume 0 c :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma integrableOn_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (T : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ T, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ T, f i x) s μ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : (fun _ : α ↦ (0 : ℝ)) = 0 := rfl
    rw [hzero]
    exact integrableOn_zero
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd : (fun x ↦ f i x + ∑ j ∈ T, f j x) = f i + fun x ↦ ∑ j ∈ T, f j x := rfl
    rw [hadd]
    exact (hf i (Finset.mem_insert_self i T)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (T : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ T, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ T, f i x ∂μ) = ∑ i ∈ T, ∫ x in s, f i x ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i T))
      (integrableOn_finset_sum_fun T fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma analyticAt_finset_sum {ι : Type*} (T : Finset ι) {f : ι → ℝ → ℝ} {ω₀ : ℝ}
    (hf : ∀ i ∈ T, AnalyticAt ℝ (f i) ω₀) :
    AnalyticAt ℝ (fun ω ↦ ∑ i ∈ T, f i ω) ω₀ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i T)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

namespace RodGeometry
variable (G : RodGeometry)

/-- Forward exit parameter $T(\psi, \omega) = -2\langle x(\psi), \theta(\omega) \rangle$ along the
boundary line $L(\psi, \omega)$. -/
noncomputable def rayExitParam (ψ ω : ℝ) : ℝ :=
  -2 * ⟪G.outerPt ψ, dirVec ω⟫_ℝ

/-- Pointwise evaluation of `RodGeometry.rayExitParam`. -/
@[simp, grind =]
theorem rayExitParam_apply (ψ ω : ℝ) :
    G.rayExitParam ψ ω = -2 * ⟪G.outerPt ψ, dirVec ω⟫_ℝ := by rfl

/-- Boundary-line entry parameter $t_q^-(\psi, \omega) = t_q(\psi, \omega) -
\sqrt{r^2 - n_q(\psi, \omega)^2}$ of rod $B_q$ along $L(\psi, \omega)$. -/
noncomputable def boundaryEntryParam (q : Fin G.K) (ψ ω : ℝ) : ℝ :=
  G.tProjReal q ψ ω - Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2)

/-- Pointwise evaluation of `RodGeometry.boundaryEntryParam`. -/
@[simp, grind =]
theorem boundaryEntryParam_apply (q : Fin G.K) (ψ ω : ℝ) :
    G.boundaryEntryParam q ψ ω =
      G.tProjReal q ψ ω - Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2) := by rfl

/-- Boundary-line chord length $2\sqrt{r^2 - n_q(\psi, \omega)^2}$ of $L(\psi, \omega) \cap
B_q$. -/
noncomputable def boundaryChordLen (q : Fin G.K) (ψ ω : ℝ) : ℝ :=
  2 * Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2)

/-- Pointwise evaluation of `RodGeometry.boundaryChordLen`. -/
@[simp, grind =]
theorem boundaryChordLen_apply (q : Fin G.K) (ψ ω : ℝ) :
    G.boundaryChordLen q ψ ω = 2 * Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2) := by rfl

/-- Boundary-line exit parameter $t_q^+(\psi, \omega) = t_q(\psi, \omega) +
\sqrt{r^2 - n_q(\psi, \omega)^2}$ of rod $B_q$ along $L(\psi, \omega)$. -/
noncomputable def boundaryExitParam (q : Fin G.K) (ψ ω : ℝ) : ℝ :=
  G.tProjReal q ψ ω + Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2)

/-- Pointwise evaluation of `RodGeometry.boundaryExitParam`. -/
@[simp, grind =]
theorem boundaryExitParam_apply (q : Fin G.K) (ψ ω : ℝ) :
    G.boundaryExitParam q ψ ω =
      G.tProjReal q ψ ω + Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2) := by rfl

/-- Relationship $t_q^+ = t_q^- + \ell_q$. -/
theorem boundaryExitParam_eq_entry_add_len (q : Fin G.K) (ψ ω : ℝ) :
    G.boundaryExitParam q ψ ω = G.boundaryEntryParam q ψ ω + G.boundaryChordLen q ψ ω := by
  simp only [boundaryExitParam_apply, boundaryEntryParam_apply, boundaryChordLen_apply]; ring

/-- Nonnegativity of `boundaryChordLen`. -/
theorem boundaryChordLen_nonneg (q : Fin G.K) (ψ ω : ℝ) : 0 ≤ G.boundaryChordLen q ψ ω := by
  rw [boundaryChordLen_apply]; positivity

/-- Positivity of `boundaryChordLen` when $|n_q(\psi, \omega)| < r$. -/
theorem boundaryChordLen_pos (q : Fin G.K) {ψ ω : ℝ} (hn : |G.nProjReal q ψ ω| < G.r) :
    0 < G.boundaryChordLen q ψ ω := by
  have hsq : G.nProjReal q ψ ω ^ 2 < G.r ^ 2 := by
    rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mpr hn
  rw [boundaryChordLen_apply]; exact mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hsq))

/-- Real-analyticity of $\omega \mapsto t_q(\psi, \omega)$. -/
theorem analyticAt_tProjReal_omega (q : Fin G.K) (ψ ω : ℝ) :
    AnalyticAt ℝ (fun ω' ↦ G.tProjReal q ψ ω') ω := by
  let v := G.centers q - G.outerPt ψ
  have heq : (fun ω' ↦ G.tProjReal q ψ ω') =
      fun ω' ↦ Real.cos ω' * v.ofLp 0 + Real.sin ω' * v.ofLp 1 := by
    ext ω'; rw [G.tProjReal_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [v, dirVec_ofLp_zero, dirVec_ofLp_one, mul_comm]
  rw [heq]
  exact (Real.analyticAt_cos.mul analyticAt_const).add
    (Real.analyticAt_sin.mul analyticAt_const)

/-- Real-analyticity of $\omega \mapsto T(\psi, \omega)$. -/
theorem analyticAt_rayExitParam_omega (ψ ω : ℝ) :
    AnalyticAt ℝ (fun ω' ↦ G.rayExitParam ψ ω') ω := by
  let x := G.outerPt ψ
  have heq : (fun ω' ↦ G.rayExitParam ψ ω') =
      fun ω' ↦ -2 * (Real.cos ω' * x.ofLp 0 + Real.sin ω' * x.ofLp 1) := by
    ext ω'; rw [G.rayExitParam_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [x, dirVec_ofLp_zero, dirVec_ofLp_one]
  rw [heq]
  exact analyticAt_const.mul
    ((Real.analyticAt_cos.mul analyticAt_const).add (Real.analyticAt_sin.mul analyticAt_const))

private lemma analyticAt_sqrt_r_sq_sub_nProj_omega (q : Fin G.K) {ψ ω : ℝ}
    (hn : |G.nProjReal q ψ ω| < G.r) :
    AnalyticAt ℝ (fun ω' ↦ Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω' ^ 2)) ω := by
  have hsq : G.nProjReal q ψ ω ^ 2 < G.r ^ 2 := by
    rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mpr hn
  have hsub : AnalyticAt ℝ (fun ω' ↦ G.r ^ 2 - G.nProjReal q ψ ω' ^ 2) ω :=
    analyticAt_const.sub ((G.analyticAt_nProjReal_omega q ψ ω).pow 2)
  exact (analyticAt_sqrt_pos (sub_pos.mpr hsq)).comp_of_eq hsub rfl

/-- Real-analyticity of $\omega \mapsto t_q^-(\psi, \omega)$ where $|n_q(\psi, \omega)| < r$. -/
theorem analyticAt_boundaryEntryParam_omega (q : Fin G.K) {ψ ω : ℝ}
    (hn : |G.nProjReal q ψ ω| < G.r) :
    AnalyticAt ℝ (fun ω' ↦ G.boundaryEntryParam q ψ ω') ω :=
  (G.analyticAt_tProjReal_omega q ψ ω).sub (G.analyticAt_sqrt_r_sq_sub_nProj_omega q hn)

/-- Real-analyticity of $\omega \mapsto \ell_q(\psi, \omega)$ where $|n_q(\psi, \omega)| < r$. -/
theorem analyticAt_boundaryChordLen_omega (q : Fin G.K) {ψ ω : ℝ}
    (hn : |G.nProjReal q ψ ω| < G.r) :
    AnalyticAt ℝ (fun ω' ↦ G.boundaryChordLen q ψ ω') ω :=
  analyticAt_const.mul (G.analyticAt_sqrt_r_sq_sub_nProj_omega q hn)

/-- Real-analyticity of $\omega \mapsto t_q^+(\psi, \omega)$ where $|n_q(\psi, \omega)| < r$. -/
theorem analyticAt_boundaryExitParam_omega (q : Fin G.K) {ψ ω : ℝ}
    (hn : |G.nProjReal q ψ ω| < G.r) :
    AnalyticAt ℝ (fun ω' ↦ G.boundaryExitParam q ψ ω') ω :=
  (G.analyticAt_tProjReal_omega q ψ ω).add (G.analyticAt_sqrt_r_sq_sub_nProj_omega q hn)

/-- For an inward-pointing boundary line ($\langle x(\psi), \theta(\omega) \rangle < 0$),
$x(\psi) + t\theta(\omega) \in \Omega \iff t \in (0, T(\psi, \omega))$. -/
theorem outerPt_add_smul_mem_omegaBall_iff {ψ ω t : ℝ}
    (hin : ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0) :
    G.outerPt ψ + t • dirVec ω ∈ G.omegaBall ↔ t ∈ Set.Ioo 0 (G.rayExitParam ψ ω) := by
  have hT_pos : 0 < G.rayExitParam ψ ω := by rw [rayExitParam_apply]; linarith
  rw [G.mem_omegaBall_iff, Set.mem_Ioo]
  have hsq : ‖G.outerPt ψ + t • dirVec ω‖ ^ 2 =
      G.rOut ^ 2 + t * (t - G.rayExitParam ψ ω) := by
    rw [norm_add_sq_real, G.norm_outerPt, norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs,
      sq_abs, inner_smul_right, rayExitParam_apply]
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) G.rOut_pos.le, hsq,
    show G.rOut ^ 2 + t * (t - G.rayExitParam ψ ω) < G.rOut ^ 2 ↔
      t * (t - G.rayExitParam ψ ω) < 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  refine ⟨fun hmul ↦ ?_, fun ht ↦ mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr ht.2)⟩
  by_cases ht0 : 0 < t
  · refine ⟨ht0, by_contra fun hge ↦ ?_⟩
    push Not at hge
    exact hmul.not_ge (mul_nonneg ht0.le (sub_nonneg.mpr hge))
  · push Not at ht0
    have hle : t - G.rayExitParam ψ ω ≤ 0 := by linarith
    exact absurd hmul (mul_nonneg_of_nonpos_of_nonpos ht0 hle).not_gt

private lemma outerPt_add_smul_mem_rodBall_iff {q : Fin G.K} {ψ ω t : ℝ}
    (hn : |G.nProjReal q ψ ω| ≤ G.r) :
    G.outerPt ψ + t • dirVec ω ∈ G.rodBall q ↔
      t ∈ Set.Ioo (G.boundaryEntryParam q ψ ω) (G.boundaryExitParam q ψ ω) := by
  have hnsq : G.nProjReal q ψ ω ^ 2 ≤ G.r ^ 2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) G.r_pos.le).mpr hn
  have hsqrt := Real.sq_sqrt (sub_nonneg.mpr hnsq)
  rw [G.mem_rodBall_iff, Set.mem_Ioo, boundaryEntryParam_apply, boundaryExitParam_apply]
  have hsq : ‖G.outerPt ψ + t • dirVec ω - G.centers q‖ < G.r ↔
      |t - G.tProjReal q ψ ω| < Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2) := by
    rw [← sq_lt_sq₀ (norm_nonneg _) G.r_pos.le, ← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),
      G.norm_sq_outerPt_add_smul_sub_center, sq_abs, hsqrt]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsq, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma outerPt_add_smul_mem_rodClosedBall_iff {q : Fin G.K} {ψ ω t : ℝ}
    (hn : |G.nProjReal q ψ ω| ≤ G.r) :
    G.outerPt ψ + t • dirVec ω ∈ G.rodClosedBall q ↔
      t ∈ Set.Icc (G.boundaryEntryParam q ψ ω) (G.boundaryExitParam q ψ ω) := by
  have hnsq : G.nProjReal q ψ ω ^ 2 ≤ G.r ^ 2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) G.r_pos.le).mpr hn
  have hsqrt := Real.sq_sqrt (sub_nonneg.mpr hnsq)
  rw [G.mem_rodClosedBall_iff, Set.mem_Icc, boundaryEntryParam_apply, boundaryExitParam_apply]
  have hsq : ‖G.outerPt ψ + t • dirVec ω - G.centers q‖ ≤ G.r ↔
      |t - G.tProjReal q ψ ω| ≤ Real.sqrt (G.r ^ 2 - G.nProjReal q ψ ω ^ 2) := by
    rw [← sq_le_sq₀ (norm_nonneg _) G.r_pos.le, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),
      G.norm_sq_outerPt_add_smul_sub_center, sq_abs, hsqrt]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma outerPt_add_smul_notMem_rodBall_of_r_le {q : Fin G.K} {ψ ω t : ℝ}
    (hn : G.r ≤ |G.nProjReal q ψ ω|) :
    G.outerPt ψ + t • dirVec ω ∉ G.rodBall q := by
  rw [G.mem_rodBall_iff]; intro hlt
  have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  rw [G.norm_sq_outerPt_add_smul_sub_center] at hsq
  have hnsq : G.r ^ 2 ≤ G.nProjReal q ψ ω ^ 2 := by
    rw [← sq_abs (G.nProjReal q ψ ω)]; exact (sq_le_sq₀ G.r_pos.le (abs_nonneg _)).mpr hn
  nlinarith [sq_nonneg (t - G.tProjReal q ψ ω)]

private lemma boundaryChord_subset_Ioo {q : Fin G.K} {ψ ω : ℝ}
    (hin : ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0) (hn : |G.nProjReal q ψ ω| ≤ G.r) :
    0 < G.boundaryEntryParam q ψ ω ∧
      G.boundaryEntryParam q ψ ω ≤ G.boundaryExitParam q ψ ω ∧
      G.boundaryExitParam q ψ ω < G.rayExitParam ψ ω := by
  have hle : G.boundaryEntryParam q ψ ω ≤ G.boundaryExitParam q ψ ω := by
    rw [G.boundaryExitParam_eq_entry_add_len]
    linarith [G.boundaryChordLen_nonneg q ψ ω]
  have hmem_e : G.outerPt ψ + G.boundaryEntryParam q ψ ω • dirVec ω ∈ G.omegaBall :=
    G.mem_omegaBall_of_mem_rodClosedBall q
      ((G.outerPt_add_smul_mem_rodClosedBall_iff hn).mpr ⟨le_rfl, hle⟩)
  have hmem_x : G.outerPt ψ + G.boundaryExitParam q ψ ω • dirVec ω ∈ G.omegaBall :=
    G.mem_omegaBall_of_mem_rodClosedBall q
      ((G.outerPt_add_smul_mem_rodClosedBall_iff hn).mpr ⟨hle, le_rfl⟩)
  exact ⟨((G.outerPt_add_smul_mem_omegaBall_iff hin).mp hmem_e).1, hle,
    ((G.outerPt_add_smul_mem_omegaBall_iff hin).mp hmem_x).2⟩

/-- Disjointness ordering of boundary-line rod intervals for distinct rods $p \ne q$. -/
theorem boundaryExitParam_lt_entryParam_or {p q : Fin G.K} (hpq : p ≠ q) {ψ ω : ℝ}
    (hp : |G.nProjReal p ψ ω| ≤ G.r) (hq : |G.nProjReal q ψ ω| ≤ G.r) :
    G.boundaryExitParam p ψ ω < G.boundaryEntryParam q ψ ω ∨
      G.boundaryExitParam q ψ ω < G.boundaryEntryParam p ψ ω := by
  have hep : G.boundaryEntryParam p ψ ω ≤ G.boundaryExitParam p ψ ω := by
    rw [G.boundaryExitParam_eq_entry_add_len]; linarith [G.boundaryChordLen_nonneg p ψ ω]
  have heq : G.boundaryEntryParam q ψ ω ≤ G.boundaryExitParam q ψ ω := by
    rw [G.boundaryExitParam_eq_entry_add_len]; linarith [G.boundaryChordLen_nonneg q ψ ω]
  by_contra hnot; push Not at hnot
  let t := max (G.boundaryEntryParam p ψ ω) (G.boundaryEntryParam q ψ ω)
  have htp : G.outerPt ψ + t • dirVec ω ∈ G.rodClosedBall p :=
    (G.outerPt_add_smul_mem_rodClosedBall_iff hp).mpr ⟨le_max_left _ _, max_le hep hnot.1⟩
  have htq : G.outerPt ψ + t • dirVec ω ∈ G.rodClosedBall q :=
    (G.outerPt_add_smul_mem_rodClosedBall_iff hq).mpr ⟨le_max_right _ _, max_le hnot.2 heq⟩
  exact Set.disjoint_left.mp (G.disjoint_rodClosedBall hpq) htp htq

/-- Equivalence between boundary-line chord ordering $t_p^+ < t_q^-$ and center-projection
ordering $t_p < t_q$ for distinct rods meeting the line. -/
theorem boundaryExitParam_lt_iff_tProjReal_lt {p q : Fin G.K} (hpq : p ≠ q) {ψ ω : ℝ}
    (hp : |G.nProjReal p ψ ω| ≤ G.r) (hq : |G.nProjReal q ψ ω| ≤ G.r) :
    G.boundaryExitParam p ψ ω < G.boundaryEntryParam q ψ ω ↔
      G.tProjReal p ψ ω < G.tProjReal q ψ ω := by
  have hp_le : G.boundaryEntryParam p ψ ω ≤ G.tProjReal p ψ ω ∧
      G.tProjReal p ψ ω ≤ G.boundaryExitParam p ψ ω := by
    rw [boundaryEntryParam_apply, boundaryExitParam_apply]
    exact ⟨by linarith [Real.sqrt_nonneg (G.r ^ 2 - G.nProjReal p ψ ω ^ 2)],
      by linarith [Real.sqrt_nonneg (G.r ^ 2 - G.nProjReal p ψ ω ^ 2)]⟩
  have hq_le : G.boundaryEntryParam q ψ ω ≤ G.tProjReal q ψ ω ∧
      G.tProjReal q ψ ω ≤ G.boundaryExitParam q ψ ω := by
    rw [boundaryEntryParam_apply, boundaryExitParam_apply]
    exact ⟨by linarith [Real.sqrt_nonneg (G.r ^ 2 - G.nProjReal q ψ ω ^ 2)],
      by linarith [Real.sqrt_nonneg (G.r ^ 2 - G.nProjReal q ψ ω ^ 2)]⟩
  refine ⟨fun h ↦ lt_of_le_of_lt hp_le.2 (h.trans_le hq_le.1), fun h ↦ ?_⟩
  rcases G.boundaryExitParam_lt_entryParam_or hpq hp hq with h1 | h2
  · exact h1
  · linarith

private lemma boundaryLine_attenuation_ae_eq (a₀ : ℝ) (aVec : Fin G.K → ℝ) {ψ ω : ℝ}
    (hin : ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0)
    (hskip : ∀ j : Fin G.K, aVec j = a₀ ∨ |G.nProjReal j ψ ω| ≠ G.r) :
    let T := G.rayExitParam ψ ω
    let S := Finset.univ.filter fun j : Fin G.K ↦ aVec j ≠ a₀ ∧ |G.nProjReal j ψ ω| < G.r
    (fun t : ℝ ↦ G.attenuationFn a₀ aVec (G.outerPt ψ + t • dirVec ω)) =ᵐ[volume]
      fun t : ℝ ↦ (Set.Ioo 0 T).indicator (fun _ ↦ a₀) t +
        ∑ j ∈ S, (Set.Ioo (G.boundaryEntryParam j ψ ω) (G.boundaryExitParam j ψ ω)).indicator
          (fun _ ↦ aVec j - a₀) t := by
  classical
  intro T S
  have hnull : volume (⋃ j : Fin G.K,
      {t : ℝ | G.outerPt ψ + t • dirVec ω ∈ Metric.sphere (G.centers j) G.r}) = 0 :=
    measure_iUnion_null fun j ↦
      volume_boundaryLine_mem_sphere_eq_zero (G.outerPt ψ) (dirVec ω) (G.centers j)
        (norm_dirVec ω) G.r
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht_nsph
  have hnsph : ∀ j : Fin G.K, G.outerPt ψ + t • dirVec ω ∉ Metric.sphere (G.centers j) G.r :=
    fun j hj ↦ ht_nsph (Set.mem_iUnion.mpr ⟨j, hj⟩)
  by_cases ht_ω : t ∈ Set.Ioo 0 T
  · have hz_ω : G.outerPt ψ + t • dirVec ω ∈ G.omegaBall :=
      (G.outerPt_add_smul_mem_omegaBall_iff hin).mpr ht_ω
    rw [Set.indicator_of_mem ht_ω]
    by_cases hex : ∃ j : Fin G.K, G.outerPt ψ + t • dirVec ω ∈ G.rodBall j
    · obtain ⟨j, hj⟩ := hex
      rw [G.attenuationFn_of_mem_rodBall a₀ aVec hj]
      by_cases hja : aVec j = a₀
      · have hsum0 : ∑ k ∈ S, (Set.Ioo (G.boundaryEntryParam k ψ ω)
            (G.boundaryExitParam k ψ ω)).indicator (fun _ ↦ aVec k - a₀) t = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkS := Finset.mem_filter.mp hk
          have hkj : k ≠ j := fun h ↦ hkS.2.1 (h ▸ hja)
          have hnot_k : G.outerPt ψ + t • dirVec ω ∉ G.rodBall k :=
            G.notMem_rodBall_of_mem_rodClosedBall_ne hkj (G.rodBall_subset_rodClosedBall j hj)
          exact Set.indicator_of_notMem
            (fun htI ↦ hnot_k ((G.outerPt_add_smul_mem_rodBall_iff hkS.2.2.le).mpr htI)) _
        rw [hsum0, add_zero, hja]
      · have hnj : |G.nProjReal j ψ ω| < G.r := by
          rcases lt_trichotomy |G.nProjReal j ψ ω| G.r with hlt | heq | hgt
          · exact hlt
          · exact False.elim ((hskip j).elim hja (fun hne ↦ hne heq))
          · exact False.elim (G.outerPt_add_smul_notMem_rodBall_of_r_le hgt.le hj)
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja, hnj⟩
        have htj : t ∈ Set.Ioo (G.boundaryEntryParam j ψ ω) (G.boundaryExitParam j ψ ω) :=
          (G.outerPt_add_smul_mem_rodBall_iff hnj.le).mp hj
        rw [Finset.sum_eq_single j]
        · rw [Set.indicator_of_mem htj]; ring
        · intro k hk hkj
          have hkS := Finset.mem_filter.mp hk
          have hnot_k : G.outerPt ψ + t • dirVec ω ∉ G.rodBall k :=
            G.notMem_rodBall_of_mem_rodClosedBall_ne hkj (G.rodBall_subset_rodClosedBall j hj)
          exact Set.indicator_of_notMem
            (fun htI ↦ hnot_k ((G.outerPt_add_smul_mem_rodBall_iff hkS.2.2.le).mpr htI)) _
        · exact fun h ↦ absurd hjS h
    · push Not at hex
      have hmod : G.outerPt ψ + t • dirVec ω ∈ G.moderatorRegion := by
        rw [G.mem_moderatorRegion_iff]; refine ⟨hz_ω, fun j hjc ↦ ?_⟩
        rw [G.mem_rodClosedBall_iff] at hjc
        rcases lt_or_eq_of_le hjc with hlt | heq
        · exact hex j ((G.mem_rodBall_iff j _).mpr hlt)
        · exact hnsph j (by rw [Metric.mem_sphere, dist_eq_norm]; exact heq)
      rw [G.attenuationFn_of_mem_moderatorRegion a₀ aVec hmod]
      have hsum0 : ∑ k ∈ S, (Set.Ioo (G.boundaryEntryParam k ψ ω)
          (G.boundaryExitParam k ψ ω)).indicator (fun _ ↦ aVec k - a₀) t = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkS := Finset.mem_filter.mp hk
        exact Set.indicator_of_notMem
          (fun htI ↦ hex k ((G.outerPt_add_smul_mem_rodBall_iff hkS.2.2.le).mpr htI)) _
      rw [hsum0, add_zero]
  · have hz_nω : G.outerPt ψ + t • dirVec ω ∉ G.omegaBall :=
      fun hmem ↦ ht_ω ((G.outerPt_add_smul_mem_omegaBall_iff hin).mp hmem)
    rw [G.attenuationFn_of_notMem_omegaBall a₀ aVec hz_nω, Set.indicator_of_notMem ht_ω,
      zero_add, Finset.sum_eq_zero]
    intro k hk
    have hkS := Finset.mem_filter.mp hk
    exact Set.indicator_of_notMem (fun htI ↦ hz_nω (G.rodBall_subset_omegaBall k
      ((G.outerPt_add_smul_mem_rodBall_iff hkS.2.2.le).mpr htI))) _

/-- Exact forward-line chord-sum formula for `rayTransform` when
$\langle x(\psi), \theta(\omega) \rangle < 0$ and every rod either matches the moderator background
($a_j = a_0, f_j = 0$) or meets $L(\psi, \omega)$ non-tangentially ($|n_j(\psi, \omega)| \ne r$). -/
theorem rayTransform_eq_sum_of_ne_r (a₀ : ℝ) {aVec fVec : Fin G.K → ℝ}
    (ha : ∀ j : Fin G.K, aVec j ≠ 0) {ψ ω : ℝ}
    (hin : ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0)
    (hskip : ∀ j : Fin G.K, (aVec j = a₀ ∧ fVec j = 0) ∨ |G.nProjReal j ψ ω| ≠ G.r) :
    let S := Finset.univ.filter fun j : Fin G.K ↦ ¬(aVec j = a₀ ∧ fVec j = 0) ∧
      |G.nProjReal j ψ ω| < G.r
    G.rayTransform a₀ aVec fVec ψ ω =
      ∑ q ∈ S,
        (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
          Real.exp (-(a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
            ∑ j ∈ S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
              (aVec j - a₀) * G.boundaryChordLen j ψ ω)) := by
  classical
  intro S
  let T := G.rayExitParam ψ ω
  let x := G.outerPt ψ
  let θ := dirVec ω
  let a := G.attenuationFn a₀ aVec
  let Sa := Finset.univ.filter fun j : Fin G.K ↦ aVec j ≠ a₀ ∧ |G.nProjReal j ψ ω| < G.r
  have hSa_sub : Sa ⊆ S := fun j hj ↦ by
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h ↦ hj'.2.1 h.1, hj'.2.2⟩
  have hT_pos : 0 < T := by dsimp [T]; rw [rayExitParam_apply]; linarith
  have ha_line := G.integrable_attenuationFn_line a₀ aVec x (norm_dirVec ω)
  have hf_line := G.integrable_attenuated_sourceFn_line a₀ aVec fVec x (norm_dirVec ω)
  have hskip_a : ∀ j : Fin G.K, aVec j = a₀ ∨ |G.nProjReal j ψ ω| ≠ G.r :=
    fun j ↦ (hskip j).imp And.left id
  have ha_ae := G.boundaryLine_attenuation_ae_eq a₀ aVec hin hskip_a
  have hint_term : ∀ j : Fin G.K, Integrable
      (fun t : ℝ ↦ (G.rodBall j).indicator (fun _ ↦ fVec j) (x + t • θ) *
        Real.exp (-beamTransform a (x + t • θ) θ)) volume := fun j ↦ by
    have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-beamTransform a (x + t • θ) θ)) := by
      have heq : (fun t : ℝ ↦ Real.exp (-beamTransform a (x + t • θ) θ)) =
          fun t : ℝ ↦ Real.exp (-(beamTransform a x θ - ∫ u in (0 : ℝ)..t, a (x + u • θ))) := by
        ext t; rw [beamTransform_add_smul a x θ t ha_line.integrableOn]
      rw [heq]
      exact Real.continuous_exp.comp
        (continuous_const.sub (intervalIntegral.continuous_primitive
          (fun _ _ ↦ ha_line.intervalIntegrable) 0)).neg
    let R := ‖x‖ + G.rOut
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-R) R) hexp_cont.continuousOn
    have hM_nn : 0 ≤ M := by
      have h0 : (0 : ℝ) ∈ Set.Icc (-R) R :=
        ⟨by linarith [norm_nonneg x, G.rOut_pos], by linarith [norm_nonneg x, G.rOut_pos]⟩
      exact (norm_nonneg _).trans (hM 0 h0)
    have hm_ind : Measurable (fun t : ℝ ↦ (G.rodBall j).indicator (fun _ ↦ fVec j) (x + t • θ)) :=
      (measurable_const.indicator (G.measurableSet_rodBall j)).comp
        (continuous_const.add (continuous_id.smul continuous_const)).measurable
    have hsupp : ∀ t : ℝ, R < |t| →
        (G.rodBall j).indicator (fun _ ↦ fVec j) (x + t • θ) = 0 := fun t ht ↦ by
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      have hω := G.rodBall_subset_omegaBall j hmem
      rw [G.mem_omegaBall_iff] at hω
      have hsub : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (x + t • θ) x
      rw [norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs] at hsub
      exact ht.not_ge (by linarith)
    refine integrable_of_bdd_supp (hm_ind.mul hexp_cont.measurable) (|fVec j| * M) R
      (fun t ↦ ?_) (fun t ht ↦ by rw [hsupp t ht, zero_mul])
    by_cases htR : t ∈ Set.Icc (-R) R
    · rw [norm_mul]
      have hfj : ‖(G.rodBall j).indicator (fun _ ↦ fVec j) (x + t • θ)‖ ≤ |fVec j| := by
        by_cases hmem : x + t • θ ∈ G.rodBall j <;> simp [hmem, Real.norm_eq_abs]
      exact mul_le_mul hfj (hM t htR) (norm_nonneg _) (abs_nonneg _)
    · rw [hsupp t (not_le.mp fun hle ↦ htR (abs_le.mp hle)), zero_mul, norm_zero]
      exact mul_nonneg (abs_nonneg _) hM_nn
  rw [rayTransform_apply, attenuatedXRayTransform_apply]
  have hsum_fn : (fun t : ℝ ↦ G.sourceFn fVec (x + t • θ) *
      Real.exp (-beamTransform a (x + t • θ) θ)) =
      fun t : ℝ ↦ ∑ j : Fin G.K,
        (G.rodBall j).indicator (fun _ ↦ fVec j) (x + t • θ) *
          Real.exp (-beamTransform a (x + t • θ) θ) := by
    ext t; rw [G.sourceFn_apply, Finset.sum_mul]
  rw [hsum_fn, ← setIntegral_univ, setIntegral_finset_sum_fun Finset.univ fun j _ ↦
    (hint_term j).integrableOn]
  have hf_van : ∀ j : Fin G.K, j ∉ S →
      (∫ t in (Set.univ : Set ℝ),
        (G.rodBall j).indicator (fun _ ↦ fVec j) (x + t • θ) *
          Real.exp (-beamTransform a (x + t • θ) θ)) = 0 := by
    intro j hj
    have hj' : (aVec j = a₀ ∧ fVec j = 0) ∨ G.r ≤ |G.nProjReal j ψ ω| := by
      by_cases h0 : aVec j = a₀ ∧ fVec j = 0
      · exact Or.inl h0
      · exact Or.inr (not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0, hlt⟩))
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    rcases hj' with ⟨_, hfj0⟩ | hrle
    · by_cases hmem : x + t • θ ∈ G.rodBall j <;> simp [hmem, hfj0]
    · rw [Set.indicator_of_notMem (G.outerPt_add_smul_notMem_rodBall_of_r_le hrle), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ hf_van j hj)]
  refine Finset.sum_congr rfl fun q hqS ↦ ?_
  have hq' := Finset.mem_filter.mp hqS
  have hnq : |G.nProjReal q ψ ω| < G.r := hq'.2.2
  let tq0 := G.boundaryEntryParam q ψ ω
  let tq1 := G.boundaryExitParam q ψ ω
  have hqb := G.boundaryChord_subset_Ioo hin hnq.le
  have hℓq : tq1 - tq0 = G.boundaryChordLen q ψ ω := by
    dsimp [tq1, tq0]; rw [G.boundaryExitParam_eq_entry_add_len]; ring
  have hcongr_q : Set.EqOn
      (fun t : ℝ ↦ (G.rodBall q).indicator (fun _ ↦ fVec q) (x + t • θ) *
        Real.exp (-beamTransform a (x + t • θ) θ))
      ((Set.Ioo tq0 tq1).indicator fun t ↦
        fVec q * Real.exp (-beamTransform a (x + t • θ) θ)) Set.univ := by
    intro t _
    dsimp only
    by_cases htq : t ∈ Set.Ioo tq0 tq1
    · rw [Set.indicator_of_mem ((G.outerPt_add_smul_mem_rodBall_iff hnq.le).mpr htq),
        Set.indicator_of_mem htq]
    · rw [Set.indicator_of_notMem ((G.outerPt_add_smul_mem_rodBall_iff hnq.le).not.mpr htq),
        zero_mul, Set.indicator_of_notMem htq]
  rw [setIntegral_congr_fun MeasurableSet.univ hcongr_q,
    setIntegral_indicator measurableSet_Ioo, Set.univ_inter, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hqb.2.1]
  have hbeam_eq : ∀ t ∈ Set.Ioo tq0 tq1,
      beamTransform a (x + t • θ) θ =
        a₀ * (T - tq1) +
          (∑ j ∈ S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
            (aVec j - a₀) * G.boundaryChordLen j ψ ω) +
          aVec q * (tq1 - t) := by
    intro t ht
    have hshift : beamTransform a (x + t • θ) θ = ∫ u in Set.Ioi t, a (x + u • θ) := by
      rw [beamTransform_apply]
      have hpre : (fun ρ : ℝ ↦ t + ρ) ⁻¹' Set.Ioi t = Set.Ioi (0 : ℝ) := by ext ρ; simp
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft t).measurableEmbedding (fun u : ℝ ↦ a (x + u • θ)) (Set.Ioi t)
      rw [hpre] at hmp
      refine Eq.trans ?_ hmp
      congr 1 with ρ
      rw [add_assoc, add_smul]
    have ha_restr : (fun u : ℝ ↦ a (x + u • θ)) =ᵐ[volume.restrict (Set.Ioi t)]
        fun u : ℝ ↦ (Set.Ioo 0 T).indicator (fun _ ↦ a₀) u +
          ∑ j ∈ Sa, (Set.Ioo (G.boundaryEntryParam j ψ ω)
            (G.boundaryExitParam j ψ ω)).indicator (fun _ ↦ aVec j - a₀) u :=
      ae_restrict_of_ae ha_ae
    have hint_Ioi_ω : IntegrableOn (fun u : ℝ ↦ (Set.Ioo 0 T).indicator (fun _ ↦ a₀) u)
        (Set.Ioi t) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
    have hint_Ioi_j : ∀ j ∈ Sa, IntegrableOn
        (fun u : ℝ ↦ (Set.Ioo (G.boundaryEntryParam j ψ ω)
          (G.boundaryExitParam j ψ ω)).indicator (fun _ ↦ aVec j - a₀) u)
        (Set.Ioi t) volume := fun j _ ↦
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
    have hint_Ioi_sum : IntegrableOn
        (fun u : ℝ ↦ ∑ j ∈ Sa, (Set.Ioo (G.boundaryEntryParam j ψ ω)
          (G.boundaryExitParam j ψ ω)).indicator (fun _ ↦ aVec j - a₀) u)
        (Set.Ioi t) volume :=
      integrableOn_finset_sum_fun Sa hint_Ioi_j
    rw [hshift, integral_congr_ae ha_restr,
      integral_add hint_Ioi_ω hint_Ioi_sum, setIntegral_finset_sum_fun Sa hint_Ioi_j]
    have hω_val : (∫ u in Set.Ioi t, (Set.Ioo 0 T).indicator (fun _ ↦ a₀) u) = a₀ * (T - t) := by
      have hinter : Set.Ioi t ∩ Set.Ioo 0 T = Set.Ioo t T := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨hqb.1.trans (ht.1.trans h1), h2⟩⟩⟩
      rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, hinter,
        Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [ht.2, hqb.2.2]), mul_comm]
    have hSa_val : ∀ j ∈ Sa,
        (∫ u in Set.Ioi t, (Set.Ioo (G.boundaryEntryParam j ψ ω)
          (G.boundaryExitParam j ψ ω)).indicator (fun _ ↦ aVec j - a₀) u) =
        if j = q then (aVec q - a₀) * (tq1 - t)
        else if G.tProjReal q ψ ω < G.tProjReal j ψ ω then
          (aVec j - a₀) * G.boundaryChordLen j ψ ω
        else 0 := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hnj := hj'.2.2
      have hjb := G.boundaryChord_subset_Ioo hin hnj.le
      rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
      by_cases hjq : j = q
      · subst hjq; simp only [↓reduceIte]
        have hinter : Set.Ioi t ∩ Set.Ioo tq0 tq1 = Set.Ioo t tq1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨ht.1.trans h1, h2⟩⟩⟩
        rw [hinter, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [ht.2]), mul_comm]
      · simp only [hjq, ↓reduceIte]
        rcases lt_trichotomy (G.tProjReal q ψ ω) (G.tProjReal j ψ ω) with hlt | heq | hgt
        · simp only [hlt, ↓reduceIte]
          have hq_lt_j : tq1 < G.boundaryEntryParam j ψ ω :=
            (G.boundaryExitParam_lt_iff_tProjReal_lt (Ne.symm hjq) hnq.le hnj.le).mpr hlt
          have hinter : Set.Ioi t ∩ Set.Ioo (G.boundaryEntryParam j ψ ω)
              (G.boundaryExitParam j ψ ω) =
              Set.Ioo (G.boundaryEntryParam j ψ ω) (G.boundaryExitParam j ψ ω) := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
            exact ⟨And.right, fun hu ↦ ⟨by linarith [ht.2, hq_lt_j, hu.1], hu⟩⟩
          rw [hinter, Measure.real_def, Real.volume_Ioo,
            show G.boundaryExitParam j ψ ω - G.boundaryEntryParam j ψ ω =
              G.boundaryChordLen j ψ ω by
              rw [G.boundaryExitParam_eq_entry_add_len]; ring,
            ENNReal.toReal_ofReal (G.boundaryChordLen_nonneg j ψ ω), mul_comm]
        · have hj_lt_q : G.boundaryExitParam j ψ ω < tq0 := by
            rcases G.boundaryExitParam_lt_entryParam_or hjq hnj.le hnq.le with h1 | h2
            · exact h1
            · exact absurd
                ((G.boundaryExitParam_lt_iff_tProjReal_lt (Ne.symm hjq) hnq.le hnj.le).mp h2)
                (by rw [heq]; exact lt_irrefl _)
          simp only [heq, lt_irrefl, ↓reduceIte]
          have hinter : Set.Ioi t ∩ Set.Ioo (G.boundaryEntryParam j ψ ω)
              (G.boundaryExitParam j ψ ω) = ∅ := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro hu1 _ hu2; linarith [ht.1, hj_lt_q, hu2]
          rw [hinter, Measure.real_def, measure_empty, ENNReal.toReal_zero, zero_mul]
        · simp only [hgt.not_gt, ↓reduceIte]
          have hj_lt_q : G.boundaryExitParam j ψ ω < tq0 :=
            (G.boundaryExitParam_lt_iff_tProjReal_lt hjq hnj.le hnq.le).mpr hgt
          have hinter : Set.Ioi t ∩ Set.Ioo (G.boundaryEntryParam j ψ ω)
              (G.boundaryExitParam j ψ ω) = ∅ := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro hu1 _ hu2; linarith [ht.1, hj_lt_q, hu2]
          rw [hinter, Measure.real_def, measure_empty, ENNReal.toReal_zero, zero_mul]
    rw [hω_val, Finset.sum_congr rfl hSa_val]
    have hsplit_sum :
        (∑ j ∈ Sa, if j = q then (aVec q - a₀) * (tq1 - t)
          else if G.tProjReal q ψ ω < G.tProjReal j ψ ω then
            (aVec j - a₀) * G.boundaryChordLen j ψ ω else 0) =
        (if q ∈ Sa then (aVec q - a₀) * (tq1 - t) else 0) +
          ∑ j ∈ Sa.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
            (aVec j - a₀) * G.boundaryChordLen j ψ ω := by
      have heq_f : ∀ j ∈ Sa,
          (if j = q then (aVec q - a₀) * (tq1 - t)
            else if G.tProjReal q ψ ω < G.tProjReal j ψ ω then
              (aVec j - a₀) * G.boundaryChordLen j ψ ω else 0) =
          (if j = q then (aVec q - a₀) * (tq1 - t) else 0) +
            (if G.tProjReal q ψ ω < G.tProjReal j ψ ω then
              (aVec j - a₀) * G.boundaryChordLen j ψ ω else 0) := by
        intro j _; split_ifs with h1 h2
        · subst h1; exact absurd h2 (lt_irrefl _)
        · ring
        · ring
        · ring
      rw [Finset.sum_congr rfl heq_f, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter]
    have hSa_filt :
        (∑ j ∈ Sa.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω) =
        ∑ j ∈ S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω := by
      refine Finset.sum_subset (Finset.filter_subset_filter _ hSa_sub) fun j hj hj_n ↦ ?_
      have hjf := Finset.mem_filter.mp hj
      have hj' := Finset.mem_filter.mp hjf.1
      have hja : aVec j = a₀ := by
        by_contra hne
        exact hj_n (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hj'.2.2⟩, hjf.2⟩)
      simp [hja]
    rw [hsplit_sum, hSa_filt]
    by_cases hqSa : q ∈ Sa
    · simp only [hqSa, ↓reduceIte]; ring
    · have hqa : aVec q = a₀ := by
        by_contra hne
        exact hqSa (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne, hnq⟩)
      simp only [hqSa, ↓reduceIte, hqa]; ring
  let B := a₀ * (T - tq1) +
    ∑ j ∈ S.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω),
      (aVec j - a₀) * G.boundaryChordLen j ψ ω
  have hrev := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ fVec q * Real.exp (-beamTransform a (x + t • θ) θ)) tq1
    (a := (0 : ℝ)) (b := G.boundaryChordLen q ψ ω)
  have hsub0 : tq1 - G.boundaryChordLen q ψ ω = tq0 := by
    dsimp [tq1, tq0]; rw [G.boundaryExitParam_eq_entry_add_len]; ring
  rw [sub_zero, hsub0] at hrev
  have hae_κ : ∀ᵐ κ ∂volume, κ ∈ uIoc 0 (G.boundaryChordLen q ψ ω) →
      fVec q * Real.exp (-beamTransform a (x + (tq1 - κ) • θ) θ) =
        (fVec q * Real.exp (-B)) * Real.exp (-aVec q * κ) := by
    have hne0 : ∀ᵐ κ : ℝ ∂volume, κ ≠ 0 := by rw [ae_iff]; simp
    have hneL : ∀ᵐ κ : ℝ ∂volume, κ ≠ G.boundaryChordLen q ψ ω := by rw [ae_iff]; simp
    filter_upwards [hne0, hneL] with κ hκ0 hκL hκ_mem
    rw [uIoc_of_le (G.boundaryChordLen_nonneg q ψ ω)] at hκ_mem
    have hκ_pos : 0 < κ := hκ_mem.1
    have hκ_lt : κ < G.boundaryChordLen q ψ ω := lt_of_le_of_ne hκ_mem.2 hκL
    have ht_mem : tq1 - κ ∈ Set.Ioo tq0 tq1 := ⟨by linarith, by linarith⟩
    rw [hbeam_eq (tq1 - κ) ht_mem, show tq1 - (tq1 - κ) = κ by ring]
    change fVec q * Real.exp (-(B + aVec q * κ)) = _
    rw [neg_add, Real.exp_add, neg_mul]; ring
  rw [← hrev, intervalIntegral.integral_congr_ae hae_κ, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul_interval (ha q)]
  ring

end RodGeometry
end BoundaryLineChordSum

section RegularityAndBackground

namespace RodGeometry
variable (G : RodGeometry)

/-- Real-analyticity of $\omega \mapsto R_a f(\psi, \omega)$ at any inward-pointing angle where
every rod either matches the moderator background ($a_j = a_0, f_j = 0$) or is non-tangent to
$L(\psi, \omega_0)$. -/
theorem analyticAt_rayTransform_of_skip (a₀ : ℝ) {aVec fVec : Fin G.K → ℝ}
    (ha : ∀ j : Fin G.K, aVec j ≠ 0) {ψ ω₀ : ℝ}
    (hin : ⟪G.outerPt ψ, dirVec ω₀⟫_ℝ < 0)
    (hskip : ∀ j : Fin G.K, (aVec j = a₀ ∧ fVec j = 0) ∨ |G.nProjReal j ψ ω₀| ≠ G.r) :
    AnalyticAt ℝ (G.rayTransform a₀ aVec fVec ψ) ω₀ := by
  classical
  let S₀ := Finset.univ.filter fun j : Fin G.K ↦ ¬(aVec j = a₀ ∧ fVec j = 0) ∧
    |G.nProjReal j ψ ω₀| < G.r
  have hev_in : ∀ᶠ ω in 𝓝 ω₀, ⟪G.outerPt ψ, dirVec ω⟫_ℝ < 0 := by
    have hc : Continuous (fun ω ↦ ⟪G.outerPt ψ, dirVec ω⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ) continuous_const (contDiff_dirVec (n := 0)).continuous
    exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds hin)
  have hev_j : ∀ j : Fin G.K, ∀ᶠ ω in 𝓝 ω₀,
      ((aVec j = a₀ ∧ fVec j = 0) ∨ |G.nProjReal j ψ ω| ≠ G.r) ∧
      ((¬(aVec j = a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω| < G.r) ↔ j ∈ S₀) := by
    intro j
    by_cases h0 : aVec j = a₀ ∧ fVec j = 0
    · exact Filter.Eventually.of_forall fun _ ↦
        ⟨Or.inl h0, by simp [S₀, Finset.mem_filter, h0]⟩
    · have hne_j : |G.nProjReal j ψ ω₀| ≠ G.r := (hskip j).resolve_left h0
      have hc : ContinuousAt (fun ω ↦ |G.nProjReal j ψ ω|) ω₀ :=
        (G.analyticAt_nProjReal_omega j ψ ω₀).continuousAt.abs
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · filter_upwards [hc.eventually (isOpen_Iio.mem_nhds hlt)] with ω hω
        refine ⟨Or.inr hω.ne, ?_⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_true ⟨h0, hω⟩ ⟨h0, hlt⟩
      · filter_upwards [hc.eventually (isOpen_Ioi.mem_nhds hgt)] with ω hω
        refine ⟨Or.inr hω.ne', ?_⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_false (fun h ↦ hω.not_gt h.2) (fun h ↦ hgt.not_gt h.2)
  have hev_ord : ∀ p q : Fin G.K, ∀ᶠ ω in 𝓝 ω₀,
      p ∈ S₀ → q ∈ S₀ →
        (G.tProjReal p ψ ω < G.tProjReal q ψ ω ↔
          G.tProjReal p ψ ω₀ < G.tProjReal q ψ ω₀) := by
    intro p q
    by_cases hpq : p ∈ S₀ ∧ q ∈ S₀ ∧ p ≠ q
    · have hnp := (Finset.mem_filter.mp hpq.1).2.2
      have hnq := (Finset.mem_filter.mp hpq.2.1).2.2
      have hcp := (G.analyticAt_tProjReal_omega p ψ ω₀).continuousAt
      have hcq := (G.analyticAt_tProjReal_omega q ψ ω₀).continuousAt
      rcases G.boundaryExitParam_lt_entryParam_or hpq.2.2 hnp.le hnq.le with h1 | h2
      · have hlt₀ := (G.boundaryExitParam_lt_iff_tProjReal_lt hpq.2.2 hnp.le hnq.le).mp h1
        filter_upwards [(hcq.sub hcp).eventually (lt_mem_nhds (sub_pos.mpr hlt₀))] with ω hω _ _
        exact iff_of_true (sub_pos.mp hω) hlt₀
      · have hgt₀ :=
          (G.boundaryExitParam_lt_iff_tProjReal_lt hpq.2.2.symm hnq.le hnp.le).mp h2
        filter_upwards [(hcp.sub hcq).eventually (lt_mem_nhds (sub_pos.mpr hgt₀))] with ω hω _ _
        exact iff_of_false (sub_pos.mp hω).not_gt hgt₀.not_gt
    · exact Filter.Eventually.of_forall fun _ hp hq ↦ by
        have hp_eq_q : p = q := by
          by_contra hne; exact hpq ⟨hp, hq, hne⟩
        subst hp_eq_q; simp only [lt_self_iff_false]
  let F : ℝ → ℝ := fun ω ↦ ∑ q ∈ S₀,
    (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
      Real.exp (-(a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
        ∑ j ∈ S₀.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω))
  have hev_eq : G.rayTransform a₀ aVec fVec ψ =ᶠ[𝓝 ω₀] F := by
    filter_upwards [hev_in, Filter.eventually_all.mpr hev_j,
      Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr (hev_ord p)]
      with ω hω_in hω_j hω_ord
    have hS : (Finset.univ.filter fun j : Fin G.K ↦ ¬(aVec j = a₀ ∧ fVec j = 0) ∧
        |G.nProjReal j ψ ω| < G.r) = S₀ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hω_j j).2
    rw [G.rayTransform_eq_sum_of_ne_r a₀ ha hω_in (fun j ↦ (hω_j j).1), hS]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hfilt : S₀.filter (fun j ↦ G.tProjReal q ψ ω < G.tProjReal j ψ ω) =
        S₀.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀) := by
      ext j; simp only [Finset.mem_filter]
      exact and_congr_right fun hj ↦ hω_ord q j hq hj
    rw [hfilt]
  refine AnalyticAt.congr ?_ hev_eq.symm
  refine analyticAt_finset_sum S₀ fun q hq ↦ ?_
  have hnq := (Finset.mem_filter.mp hq).2.2
  have hterm1 : AnalyticAt ℝ
      (fun ω ↦ fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) ω₀ :=
    (analyticAt_const.mul (analyticAt_const.sub
      (analyticAt_const.mul (G.analyticAt_boundaryChordLen_omega q hnq)).rexp')).div_const
  have hsum_j : AnalyticAt ℝ (fun ω ↦
      ∑ j ∈ S₀.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
        (aVec j - a₀) * G.boundaryChordLen j ψ ω) ω₀ :=
    analyticAt_finset_sum _ fun j hj ↦
      analyticAt_const.mul (G.analyticAt_boundaryChordLen_omega j
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.2)
  have hterm2 : AnalyticAt ℝ (fun ω ↦
      Real.exp (-(a₀ * (G.rayExitParam ψ ω - G.boundaryExitParam q ψ ω) +
        ∑ j ∈ S₀.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω))) ω₀ :=
    (((analyticAt_const.mul ((G.analyticAt_rayExitParam_omega ψ ω₀).sub
      (G.analyticAt_boundaryExitParam_omega q hnq))).add hsum_j).fun_neg).rexp'
  exact hterm1.mul hterm2

/-- Real-analyticity of $\omega \mapsto R_a f(\psi, \omega)$ at any inward-pointing non-tangential
angle for admissible parameters in `ParameterBox.coeffSet`. -/
theorem analyticAt_rayTransform_of_ne_r (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {ψ ω₀ : ℝ}
    (hin : ⟪G.outerPt ψ, dirVec ω₀⟫_ℝ < 0)
    (hne : ∀ j : Fin G.K, |G.nProjReal j ψ ω₀| ≠ G.r) :
    AnalyticAt ℝ (G.rayTransform X.a₀ aVec fVec ψ) ω₀ :=
  G.analyticAt_rayTransform_of_skip X.a₀ (X.aVec_ne_zero hp) hin fun j ↦ Or.inr (hne j)

/-- Real-analyticity at $\omega_0$ of the neutralized ray measurement obtained by resetting rod $m$
to the moderator attenuation $a_0$ and zero source at a simple tangency $\tau \in \mathcal{S}_m$. -/
theorem analyticAt_rayTransform_neutralized (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m) :
    AnalyticAt ℝ (G.rayTransform X.a₀ (Function.update aVec m X.a₀)
      (Function.update fVec m 0) ψ) ω₀ := by
  obtain ⟨hτ_tan, hsimple⟩ := (G.coe_mem_simpleTangencySet_iff_not_tangent m ψ ω₀).mp hτ
  have hmem := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ_tan
  refine G.analyticAt_rayTransform_of_skip X.a₀ (fun j ↦ ?_)
    (G.inner_outerPt_dirVec_neg_of_tangency m hmem.1 hmem.2) (fun j ↦ ?_)
  · by_cases hjm : j = m
    · subst hjm; simpa using X.a₀_pos.ne'
    · simpa [hjm] using X.aVec_ne_zero hp j
  · by_cases hjm : j = m
    · subst hjm; exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr (hsimple j hjm)

/-- $C^2$ regularity of $\omega \mapsto R_a f(\psi, \omega)$ on the punctured angular window
$I_\tau^\circ$ around any tangency $\tau \in \mathcal{T}_m$. -/
theorem contDiffOn_rayTransform_puncturedWindow (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.tangencySet m) :
    ContDiffOn ℝ 2 (G.rayTransform X.a₀ aVec fVec ψ) (G.puncturedWindow m ψ ω₀) := by
  intro ω hω
  have hω_int : ω ∈ G.angularInterval m ψ ω₀ :=
    (G.mem_angularInterval_iff m ψ ω₀ ω).mpr ((G.mem_puncturedWindow_iff m ψ ω₀ ω).mp hω).2
  have hin := G.inner_outerPt_dirVec_neg_of_mem_angularWindow m hτ hω_int
  have hne : ∀ q : Fin G.K, |G.nProjReal q ψ ω| ≠ G.r := fun q hn ↦ by
    have ht_pos : 0 < G.tProjReal q ψ ω :=
      G.pos_of_inner_outerPt_dirVec_neg_of_mem_omegaBall hin
        (G.tangencyPoint_apply q ψ ω ▸ G.tangencyPoint_mem_omegaBall q hn)
    exact G.notMem_tangencySet_of_mem_angularWindow m hτ hω q
      ((G.coe_mem_tangencySet_iff q ψ ω).mpr ⟨hn, ht_pos⟩)
  exact ((G.analyticAt_rayTransform_of_ne_r X hp hin hne).contDiffAt.of_le le_top).contDiffWithinAt

/-- When $|n_m(\psi, \omega)| \ge r$, resetting rod $m$ to $(a_0, 0)$ leaves $R_a f(\psi, \omega)$
unchanged. -/
theorem rayTransform_eq_neutralized_of_r_le (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ)
    {m : Fin G.K} {ψ ω : ℝ} (hn : G.r ≤ |G.nProjReal m ψ ω|) :
    G.rayTransform a₀ aVec fVec ψ ω =
      G.rayTransform a₀ (Function.update aVec m a₀) (Function.update fVec m 0) ψ ω := by
  let x := G.outerPt ψ
  let θ := dirVec ω
  let a' := Function.update aVec m a₀
  let f' := Function.update fVec m 0
  have ha_eq : ∀ z : EuclideanSpace ℝ (Fin 2), z ∉ G.rodBall m →
      G.attenuationFn a₀ aVec z = G.attenuationFn a₀ a' z := by
    intro z hz
    simp only [G.attenuationFn_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j = m
    · subst hjm; simp [Set.indicator_of_notMem hz]
    · simp [a', hjm]
  have hf_eq : ∀ z : EuclideanSpace ℝ (Fin 2), z ∉ G.rodBall m →
      G.sourceFn fVec z = G.sourceFn f' z := by
    intro z hz
    simp only [G.sourceFn_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j = m
    · subst hjm; simp [Set.indicator_of_notMem hz]
    · simp [f', hjm]
  have hbeam_eq : ∀ t : ℝ,
      beamTransform (G.attenuationFn a₀ aVec) (x + t • θ) θ =
        beamTransform (G.attenuationFn a₀ a') (x + t • θ) θ := fun t ↦ by
    simp only [beamTransform_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    rw [add_assoc, ← add_smul]
    exact ha_eq _ (G.outerPt_add_smul_notMem_rodBall_of_r_le hn)
  rw [rayTransform_apply, rayTransform_apply, attenuatedXRayTransform_apply,
    attenuatedXRayTransform_apply]
  congr 1 with t
  rw [hf_eq _ (G.outerPt_add_smul_notMem_rodBall_of_r_le hn), hbeam_eq t]

/-- Frozen-support neutralized forward attenuation $D_0(\omega)$ along the forward ray from
$y_m(\omega) = x(\psi) + t_m(\psi, \omega)\theta(\omega)$ for simple tangency $\tau = (\psi,
\omega_0)$. -/
noncomputable def bgForwardAtten (a₀ : ℝ) (aVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    ℝ :=
  let S_fwd := Finset.univ.filter fun j : Fin G.K ↦
    j ≠ m ∧ aVec j ≠ a₀ ∧ |G.nProjReal j ψ ω₀| < G.r ∧
      G.tProjReal m ψ ω₀ < G.tProjReal j ψ ω₀
  a₀ * (G.rayExitParam ψ ω - G.tProjReal m ψ ω) +
    ∑ j ∈ S_fwd, (aVec j - a₀) * G.boundaryChordLen j ψ ω

/-- Function-level unfolding of `RodGeometry.bgForwardAtten`. -/
theorem bgForwardAtten_def (a₀ : ℝ) (aVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.bgForwardAtten a₀ aVec m ψ ω₀ = fun ω ↦
      a₀ * (G.rayExitParam ψ ω - G.tProjReal m ψ ω) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin G.K ↦
          j ≠ m ∧ aVec j ≠ a₀ ∧ |G.nProjReal j ψ ω₀| < G.r ∧
            G.tProjReal m ψ ω₀ < G.tProjReal j ψ ω₀),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω := by rfl

/-- Pointwise evaluation of `RodGeometry.bgForwardAtten`. -/
@[simp, grind =]
theorem bgForwardAtten_apply (a₀ : ℝ) (aVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    G.bgForwardAtten a₀ aVec m ψ ω₀ ω =
      a₀ * (G.rayExitParam ψ ω - G.tProjReal m ψ ω) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin G.K ↦
          j ≠ m ∧ aVec j ≠ a₀ ∧ |G.nProjReal j ψ ω₀| < G.r ∧
            G.tProjReal m ψ ω₀ < G.tProjReal j ψ ω₀),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω := by rfl

/-- Real-analyticity of `bgForwardAtten` around $\omega_0$. -/
theorem analyticAt_bgForwardAtten (a₀ : ℝ) (aVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ : ℝ) :
    AnalyticAt ℝ (G.bgForwardAtten a₀ aVec m ψ ω₀) ω₀ := by
  rw [G.bgForwardAtten_def]
  refine (analyticAt_const.mul ((G.analyticAt_rayExitParam_omega ψ ω₀).sub
    (G.analyticAt_tProjReal_omega m ψ ω₀))).add (analyticAt_finset_sum _ fun j hj ↦ ?_)
  have hnj := (Finset.mem_filter.mp hj).2.2.2.1
  exact analyticAt_const.mul (G.analyticAt_boundaryChordLen_omega j hnj)

/-- At a simple tangency $\tau = (\psi, \omega_0) \in \mathcal{S}_m$, `bgForwardAtten` at
$\omega_0$ equals the forward beam transform $D a(y_\tau, \theta_\tau)$. -/
theorem bgForwardAtten_self (a₀ : ℝ) (aVec : Fin G.K → ℝ) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m) :
    G.bgForwardAtten a₀ aVec m ψ ω₀ ω₀ =
      beamTransform (G.attenuationFn a₀ aVec) (G.tangencyPoint m ψ ω₀) (dirVec ω₀) := by
  classical
  obtain ⟨hτ_tan, hsimple⟩ := (G.coe_mem_simpleTangencySet_iff_not_tangent m ψ ω₀).mp hτ
  have hm := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ_tan
  have hin := G.inner_outerPt_dirVec_neg_of_tangency m hm.1 hm.2
  have hym_ω : G.tangencyPoint m ψ ω₀ ∈ G.omegaBall := G.tangencyPoint_mem_omegaBall m hm.1
  have htm_mem : G.tProjReal m ψ ω₀ ∈ Set.Ioo 0 (G.rayExitParam ψ ω₀) :=
    (G.outerPt_add_smul_mem_omegaBall_iff hin).mp (G.tangencyPoint_apply m ψ ω₀ ▸ hym_ω)
  let x := G.outerPt ψ
  let θ₀ := dirVec ω₀
  let tm := G.tProjReal m ψ ω₀
  let T := G.rayExitParam ψ ω₀
  let a' := Function.update aVec m a₀
  let Sa' := Finset.univ.filter fun j : Fin G.K ↦ a' j ≠ a₀ ∧ |G.nProjReal j ψ ω₀| < G.r
  have ha_eq : ∀ t : ℝ, G.attenuationFn a₀ aVec (x + t • θ₀) =
      G.attenuationFn a₀ a' (x + t • θ₀) := fun t ↦ by
    simp only [G.attenuationFn_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j = m
    · subst hjm
      rw [Set.indicator_of_notMem (G.outerPt_add_smul_notMem_rodBall_of_r_le hm.1.ge),
        Set.indicator_of_notMem (G.outerPt_add_smul_notMem_rodBall_of_r_le hm.1.ge)]
    · simp [a', hjm]
  have hskip_a' : ∀ j : Fin G.K, a' j = a₀ ∨ |G.nProjReal j ψ ω₀| ≠ G.r := fun j ↦ by
    by_cases hjm : j = m
    · subst hjm; exact Or.inl (by simp [a'])
    · exact Or.inr (hsimple j hjm)
  have hshift : beamTransform (G.attenuationFn a₀ aVec) (G.tangencyPoint m ψ ω₀) θ₀ =
      ∫ t in Set.Ioi tm, G.attenuationFn a₀ a' (x + t • θ₀) := by
    rw [beamTransform_apply]
    have hpre : (fun ρ : ℝ ↦ tm + ρ) ⁻¹' Set.Ioi tm = Set.Ioi (0 : ℝ) := by ext ρ; simp
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) tm).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft tm).measurableEmbedding
      (fun u : ℝ ↦ G.attenuationFn a₀ a' (x + u • θ₀)) (Set.Ioi tm)
    rw [hpre] at hmp
    refine Eq.trans ?_ hmp
    congr 1 with ρ
    rw [G.tangencyPoint_apply, add_assoc, ← add_smul, ha_eq]
  have ha_restr : (fun t : ℝ ↦ G.attenuationFn a₀ a' (x + t • θ₀)) =ᵐ[volume.restrict (Set.Ioi tm)]
      fun t : ℝ ↦ (Set.Ioo 0 T).indicator (fun _ ↦ a₀) t +
        ∑ j ∈ Sa', (Set.Ioo (G.boundaryEntryParam j ψ ω₀)
          (G.boundaryExitParam j ψ ω₀)).indicator (fun _ ↦ a' j - a₀) t :=
    ae_restrict_of_ae (G.boundaryLine_attenuation_ae_eq a₀ a' hin hskip_a')
  have hint_Ioi_ω : IntegrableOn (fun t : ℝ ↦ (Set.Ioo 0 T).indicator (fun _ ↦ a₀) t)
      (Set.Ioi tm) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
  have hint_Ioi_j : ∀ j ∈ Sa', IntegrableOn
      (fun t : ℝ ↦ (Set.Ioo (G.boundaryEntryParam j ψ ω₀)
        (G.boundaryExitParam j ψ ω₀)).indicator (fun _ ↦ a' j - a₀) t)
      (Set.Ioi tm) volume := fun j _ ↦
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
  have hint_Ioi_sum : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ Sa', (Set.Ioo (G.boundaryEntryParam j ψ ω₀)
        (G.boundaryExitParam j ψ ω₀)).indicator (fun _ ↦ a' j - a₀) t)
      (Set.Ioi tm) volume :=
    integrableOn_finset_sum_fun Sa' hint_Ioi_j
  rw [hshift, integral_congr_ae ha_restr, integral_add hint_Ioi_ω hint_Ioi_sum,
    setIntegral_finset_sum_fun Sa' hint_Ioi_j]
  have hω_val : (∫ t in Set.Ioi tm, (Set.Ioo 0 T).indicator (fun _ ↦ a₀) t) =
      a₀ * (T - tm) := by
    have hinter : Set.Ioi tm ∩ Set.Ioo 0 T = Set.Ioo tm T := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨htm_mem.1.trans h1, h2⟩⟩⟩
    rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, hinter,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [htm_mem.2]), mul_comm]
  have hym_sph : G.tangencyPoint m ψ ω₀ ∈ G.rodClosedBall m := by
    rw [G.mem_rodClosedBall_iff, G.norm_tangencyPoint_sub_center, hm.1]
  have hSa'_val : ∀ j ∈ Sa',
      (∫ t in Set.Ioi tm, (Set.Ioo (G.boundaryEntryParam j ψ ω₀)
        (G.boundaryExitParam j ψ ω₀)).indicator (fun _ ↦ a' j - a₀) t) =
      if tm < G.tProjReal j ψ ω₀ then (aVec j - a₀) * G.boundaryChordLen j ψ ω₀ else 0 := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjm : j ≠ m := fun h ↦ hj'.2.1 (by subst h; simp [a'])
    have ha'_j : a' j = aVec j := by simp [a', hjm]
    have hnj := hj'.2.2
    have hnot_closed : G.tangencyPoint m ψ ω₀ ∉ G.rodClosedBall j :=
      Set.disjoint_left.mp (G.disjoint_rodClosedBall hjm.symm) hym_sph
    have htm_nmem : tm ∉ Set.Icc (G.boundaryEntryParam j ψ ω₀) (G.boundaryExitParam j ψ ω₀) :=
      fun hmem ↦ hnot_closed
        ((G.tangencyPoint_apply m ψ ω₀).symm ▸
          (G.outerPt_add_smul_mem_rodClosedBall_iff hnj.le).mpr hmem)
    have hle_j : G.boundaryEntryParam j ψ ω₀ ≤ G.tProjReal j ψ ω₀ ∧
        G.tProjReal j ψ ω₀ ≤ G.boundaryExitParam j ψ ω₀ := by
      rw [boundaryEntryParam_apply, boundaryExitParam_apply]
      exact ⟨by linarith [Real.sqrt_nonneg (G.r ^ 2 - G.nProjReal j ψ ω₀ ^ 2)],
        by linarith [Real.sqrt_nonneg (G.r ^ 2 - G.nProjReal j ψ ω₀ ^ 2)]⟩
    rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, ha'_j]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at htm_nmem
    rcases htm_nmem with hlt_e' | hgt_x'
    · have hlt_t : tm < G.tProjReal j ψ ω₀ := lt_of_lt_of_le hlt_e' hle_j.1
      simp only [hlt_t, ↓reduceIte]
      have hinter : Set.Ioi tm ∩
          Set.Ioo (G.boundaryEntryParam j ψ ω₀) (G.boundaryExitParam j ψ ω₀) =
          Set.Ioo (G.boundaryEntryParam j ψ ω₀) (G.boundaryExitParam j ψ ω₀) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨And.right, fun ht ↦ ⟨hlt_e'.trans ht.1, ht⟩⟩
      rw [hinter, Measure.real_def, Real.volume_Ioo,
        show G.boundaryExitParam j ψ ω₀ - G.boundaryEntryParam j ψ ω₀ =
          G.boundaryChordLen j ψ ω₀ by
          rw [G.boundaryExitParam_eq_entry_add_len]; ring,
        ENNReal.toReal_ofReal (G.boundaryChordLen_nonneg j ψ ω₀), mul_comm]
    · have hle_t : ¬tm < G.tProjReal j ψ ω₀ := not_lt.mpr (hle_j.2.trans hgt_x'.le)
      simp only [hle_t, ↓reduceIte]
      have hinter : Set.Ioi tm ∩
          Set.Ioo (G.boundaryEntryParam j ψ ω₀) (G.boundaryExitParam j ψ ω₀) = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro ht1 _ ht2; linarith
      rw [hinter, Measure.real_def, measure_empty, ENNReal.toReal_zero, zero_mul]
  rw [hω_val, Finset.sum_congr rfl hSa'_val, ← Finset.sum_filter, bgForwardAtten_apply]
  congr 1
  have hS_eq : Sa'.filter (fun j ↦ tm < G.tProjReal j ψ ω₀) =
      Finset.univ.filter (fun j : Fin G.K ↦ j ≠ m ∧ aVec j ≠ a₀ ∧
        |G.nProjReal j ψ ω₀| < G.r ∧ tm < G.tProjReal j ψ ω₀) := by
    ext j; simp only [Sa', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ha', hnj⟩, htj⟩
      have hjm : j ≠ m := fun h ↦ ha' (by subst h; simp [a'])
      have ha_j : aVec j ≠ a₀ := by simpa [a', hjm] using ha'
      exact ⟨hjm, ha_j, hnj, htj⟩
    · rintro ⟨hjm, ha_j, hnj, htj⟩
      exact ⟨⟨by simpa [a', hjm] using ha_j, hnj⟩, htj⟩
  rw [hS_eq]

/-- Frozen-support neutralized backward transport trace $u_0(\omega)$ along the backward ray
from $y_m(\omega)$ for simple tangency $\tau = (\psi, \omega_0)$. -/
noncomputable def bgBackwardTrace (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (ψ ω₀ ω : ℝ) : ℝ :=
  let S₀ := Finset.univ.filter fun j : Fin G.K ↦
    j ≠ m ∧ ¬(aVec j = a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω₀| < G.r
  let S_bwd := S₀.filter fun q ↦ G.tProjReal q ψ ω₀ < G.tProjReal m ψ ω₀
  ∑ q ∈ S_bwd,
    (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
      Real.exp (-(a₀ * (G.tProjReal m ψ ω - G.boundaryExitParam q ψ ω) +
        ∑ j ∈ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω))

/-- Function-level unfolding of `RodGeometry.bgBackwardTrace`. -/
theorem bgBackwardTrace_def (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.bgBackwardTrace a₀ aVec fVec m ψ ω₀ = fun ω ↦
      let S₀ := Finset.univ.filter fun j : Fin G.K ↦
        j ≠ m ∧ ¬(aVec j = a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω₀| < G.r
      let S_bwd := S₀.filter fun q ↦ G.tProjReal q ψ ω₀ < G.tProjReal m ψ ω₀
      ∑ q ∈ S_bwd,
        (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
          Real.exp (-(a₀ * (G.tProjReal m ψ ω - G.boundaryExitParam q ψ ω) +
            ∑ j ∈ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
              (aVec j - a₀) * G.boundaryChordLen j ψ ω)) := by rfl

/-- Pointwise evaluation of `RodGeometry.bgBackwardTrace`. -/
@[simp, grind =]
theorem bgBackwardTrace_apply (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    G.bgBackwardTrace a₀ aVec fVec m ψ ω₀ ω =
      let S₀ := Finset.univ.filter fun j : Fin G.K ↦
        j ≠ m ∧ ¬(aVec j = a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω₀| < G.r
      let S_bwd := S₀.filter fun q ↦ G.tProjReal q ψ ω₀ < G.tProjReal m ψ ω₀
      ∑ q ∈ S_bwd,
        (fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) *
          Real.exp (-(a₀ * (G.tProjReal m ψ ω - G.boundaryExitParam q ψ ω) +
            ∑ j ∈ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
              (aVec j - a₀) * G.boundaryChordLen j ψ ω)) := by rfl

/-- Real-analyticity of `bgBackwardTrace` around $\omega_0$. -/
theorem analyticAt_bgBackwardTrace (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (ψ ω₀ : ℝ) : AnalyticAt ℝ (G.bgBackwardTrace a₀ aVec fVec m ψ ω₀) ω₀ := by
  rw [G.bgBackwardTrace_def]
  refine analyticAt_finset_sum _ fun q hq ↦ ?_
  have hnq := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2
  have hterm1 : AnalyticAt ℝ
      (fun ω ↦ fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω)) / aVec q) ω₀ :=
    (analyticAt_const.mul (analyticAt_const.sub
      (analyticAt_const.mul (G.analyticAt_boundaryChordLen_omega q hnq)).rexp')).div_const
  have hsum_j : AnalyticAt ℝ (fun ω ↦
      ∑ j ∈ ((Finset.univ.filter fun j : Fin G.K ↦
        j ≠ m ∧ ¬(aVec j = a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω₀| < G.r).filter
        fun k ↦ G.tProjReal k ψ ω₀ < G.tProjReal m ψ ω₀).filter
        (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
        (aVec j - a₀) * G.boundaryChordLen j ψ ω) ω₀ :=
    analyticAt_finset_sum _ fun j hj ↦
      analyticAt_const.mul (G.analyticAt_boundaryChordLen_omega j
        (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hj).1).1).2.2.2)
  have hterm2 : AnalyticAt ℝ (fun ω ↦
      Real.exp (-(a₀ * (G.tProjReal m ψ ω - G.boundaryExitParam q ψ ω) +
        ∑ j ∈ ((Finset.univ.filter fun j : Fin G.K ↦
          j ≠ m ∧ ¬(aVec j = a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω₀| < G.r).filter
          fun k ↦ G.tProjReal k ψ ω₀ < G.tProjReal m ψ ω₀).filter
          (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
          (aVec j - a₀) * G.boundaryChordLen j ψ ω))) ω₀ :=
    (((analyticAt_const.mul ((G.analyticAt_tProjReal_omega m ψ ω₀).sub
      (G.analyticAt_boundaryExitParam_omega q hnq))).add hsum_j).fun_neg).rexp'
  exact hterm1.mul hterm2

/-- At any tangency $\tau = (\psi, \omega_0) \in \mathcal{T}_m$, `bgBackwardTrace` at $\omega_0$
equals the tangential trace $u_{\mathrm{tan}}[a, f](y_\tau, \theta_\tau)$. -/
theorem bgBackwardTrace_self (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.tangencySet m) :
    G.bgBackwardTrace X.a₀ aVec fVec m ψ ω₀ ω₀ =
      G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ := by
  classical
  have hm := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ
  let y₀ := G.tangencyPoint m ψ ω₀
  have hym_sph : y₀ ∈ Metric.sphere (G.centers m) G.r := G.tangencyPoint_mem_sphere m hm.1
  have hym_norm : ‖G.centers m - y₀‖ = G.r := by
    rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hym_sph; exact hym_sph
  have hσ_self : G.sigmaProj m y₀ ω₀ ≤ 0 := by
    rw [G.sigmaProj_tangencyPoint_self]
  let S₀ := Finset.univ.filter fun j : Fin G.K ↦
    j ≠ m ∧ ¬(aVec j = X.a₀ ∧ fVec j = 0) ∧ |G.nProjReal j ψ ω₀| < G.r
  let S_bwd := S₀.filter fun q ↦ G.tProjReal q ψ ω₀ < G.tProjReal m ψ ω₀
  have hcross_eq : ∀ q : Fin G.K, q ∈ G.crossedRodsFinset y₀ ω₀ ↔
      q ≠ m ∧ |G.nProjReal q ψ ω₀| < G.r ∧ G.tProjReal q ψ ω₀ < G.tProjReal m ψ ω₀ := by
    intro q
    rw [G.mem_crossedRodsFinset_iff, G.mem_crossedRods_iff,
      G.rhoProj_tangencyPoint_eq_nProjReal, G.sigmaProj_tangencyPoint_eq]
    constructor
    · rintro ⟨hq_dist, hnq, hσq⟩
      exact ⟨fun hqm ↦ hq_dist.ne (hqm ▸ hym_norm).symm, hnq, sub_pos.mp hσq⟩
    · rintro ⟨hqm, hnq, hlt⟩
      exact ⟨G.r_lt_norm_center_sub_tangencyPoint hqm hm.1, hnq, sub_pos.mpr hlt⟩
  have hS_sub : S_bwd ⊆ G.crossedRodsFinset y₀ ω₀ := fun q hq ↦ by
    have hq1 := Finset.mem_filter.mp hq
    have hq0 := Finset.mem_filter.mp hq1.1
    exact (hcross_eq q).mpr ⟨hq0.2.1, hq0.2.2.2, hq1.2⟩
  rw [G.tangentialTrace_eq_sum X hp hm.1, bgBackwardTrace_apply]
  dsimp only
  rw [← Finset.sum_subset hS_sub fun q hq hqn ↦ ?_]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_cr := hS_sub hq
    have hnq := ((hcross_eq q).mp hq_cr).2.1
    have hchord_eq : G.chordLength q y₀ ω₀ = G.boundaryChordLen q ψ ω₀ := by
      rw [chordLength_apply, boundaryChordLen_apply, G.rhoProj_tangencyPoint_eq_nProjReal]
    have hentry_eq : G.entryParam q y₀ ω₀ =
        G.tProjReal m ψ ω₀ - G.boundaryExitParam q ψ ω₀ := by
      rw [entryParam_apply, boundaryExitParam_apply, G.sigmaProj_tangencyPoint_eq,
        G.rhoProj_tangencyPoint_eq_nProjReal]
      ring
    have hW_eq : G.chordWeight aVec fVec m q ψ ω₀ ω₀ =
        fVec q * (1 - Real.exp (-aVec q * G.boundaryChordLen q ψ ω₀)) / aVec q := by
      rw [chordWeight_apply, chordWeightFrom_apply, hchord_eq]
    have hacc_eq : G.accumAtten X.a₀ aVec m q ψ ω₀ ω₀ =
        X.a₀ * (G.tProjReal m ψ ω₀ - G.boundaryExitParam q ψ ω₀) +
          ∑ j ∈ S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀),
            (aVec j - X.a₀) * G.boundaryChordLen j ψ ω₀ := by
      rw [accumAtten_apply, G.accumAttenFrom_eq_moderator_add_rods_of_sigmaProj_nonpos X.a₀ aVec
        (G.tangencyPoint_mem_sphere m hm.1) hσ_self
        ((G.mem_crossedRodsFinset_iff y₀ ω₀ q).mp hq_cr), hentry_eq]
      congr 1
      let F_cr := (G.crossedRodsFinset y₀ ω₀).filter
        (fun j ↦ G.entryParam j y₀ ω₀ < G.tProjReal m ψ ω₀ - G.boundaryExitParam q ψ ω₀)
      let F_bwd := S_bwd.filter (fun j ↦ G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀)
      have hF_sub : F_bwd ⊆ F_cr := fun j hj ↦ by
        have hj1 := Finset.mem_filter.mp hj
        have hj_cr := hS_sub hj1.1
        have hnj := ((hcross_eq j).mp hj_cr).2.1
        have hj_ent : G.entryParam j y₀ ω₀ =
            G.tProjReal m ψ ω₀ - G.boundaryExitParam j ψ ω₀ := by
          rw [entryParam_apply, boundaryExitParam_apply, G.sigmaProj_tangencyPoint_eq,
            G.rhoProj_tangencyPoint_eq_nProjReal]
          ring
        have hjq : j ≠ q := fun h ↦ hj1.2.ne (by subst h; rfl)
        have hbx : G.boundaryExitParam q ψ ω₀ < G.boundaryExitParam j ψ ω₀ := by
          have h1 := (G.boundaryExitParam_lt_iff_tProjReal_lt hjq.symm hnq.le hnj.le).mpr hj1.2
          have h2 : G.boundaryEntryParam j ψ ω₀ ≤ G.boundaryExitParam j ψ ω₀ := by
            rw [G.boundaryExitParam_eq_entry_add_len]
            linarith [G.boundaryChordLen_nonneg j ψ ω₀]
          linarith
        exact Finset.mem_filter.mpr ⟨hj_cr, by rw [hj_ent]; linarith⟩
      rw [← Finset.sum_subset hF_sub fun j hj hjn ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chordLength_apply, boundaryChordLen_apply, G.rhoProj_tangencyPoint_eq_nProjReal]
      · have hj1 := Finset.mem_filter.mp hj
        have hj_cr' := (hcross_eq j).mp hj1.1
        have hnj := hj_cr'.2.1
        have hj_ent : G.entryParam j y₀ ω₀ =
            G.tProjReal m ψ ω₀ - G.boundaryExitParam j ψ ω₀ := by
          rw [entryParam_apply, boundaryExitParam_apply, G.sigmaProj_tangencyPoint_eq,
            G.rhoProj_tangencyPoint_eq_nProjReal]
          ring
        have hjq : j ≠ q := fun h ↦ hj1.2.ne (by subst h; exact hentry_eq)
        have hqtj : G.tProjReal q ψ ω₀ < G.tProjReal j ψ ω₀ := by
          have hbx : G.boundaryExitParam q ψ ω₀ < G.boundaryExitParam j ψ ω₀ := by
            have hlt_j : G.entryParam j y₀ ω₀ < G.tProjReal m ψ ω₀ - G.boundaryExitParam q ψ ω₀ :=
              hj1.2
            rw [hj_ent] at hlt_j; linarith
          rcases G.boundaryExitParam_lt_entryParam_or hjq.symm hnq.le hnj.le with h1 | h2
          · exact (G.boundaryExitParam_lt_iff_tProjReal_lt hjq.symm hnq.le hnj.le).mp h1
          · exfalso
            have hle : G.boundaryEntryParam q ψ ω₀ ≤ G.boundaryExitParam q ψ ω₀ := by
              rw [G.boundaryExitParam_eq_entry_add_len]
              linarith [G.boundaryChordLen_nonneg q ψ ω₀]
            linarith
        have h0 : aVec j = X.a₀ ∧ fVec j = 0 := by
          by_contra hnot
          exact hjn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_cr'.1, hnot, hnj⟩, hj_cr'.2.2⟩, hqtj⟩)
        simp [h0.1]
    rw [hW_eq, hacc_eq]
  · have hq_cr' := (hcross_eq q).mp hq
    have h0 : aVec q = X.a₀ ∧ fVec q = 0 := by
      by_contra hnot
      exact hqn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ q, hq_cr'.1, hnot, hq_cr'.2.1⟩, hq_cr'.2.2⟩)
    simp [chordWeight_apply, chordWeightFrom_apply, h0.2]

end RodGeometry
end RegularityAndBackground

end Papers.arxiv_2610_26276
