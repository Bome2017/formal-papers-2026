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

public import PaperLib.Analysis.RadonTransform.AttenuatedXRay
public import Papers.arxiv_2610_26276.Chords
public import Papers.arxiv_2610_26276.ParameterSpace
public import Papers.arxiv_2610_26276.Tangency

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport Chord Sum, Tangential Trace, and Ray Measurements

Formalizes boundary reduction $R_a f(x(\psi), \theta) = u(x(\psi), \theta)$ for outward rays,
the backward transport chord-sum representation (`lm:u_tan_as_sum`), the explicit moderator and
rod decomposition of accumulated attenuation, local angular continuity and tangential trace
evaluation at simple tangencies (`def:u_tan`, `cor:u_tan_value`), uniform a priori bounds
(`rm:apriori_bound_utan`), and boundary ray measurement functions (`def:data`) from Section 2 of
`arXiv:2610.26276` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.chordWeight`
- `Papers.arxiv_2610_26276.RodGeometry.accumAtten`
- `Papers.arxiv_2610_26276.RodGeometry.transportBackward_eq_sum_crossedRods`
- `Papers.arxiv_2610_26276.RodGeometry.tangentialTrace`
- `Papers.arxiv_2610_26276.RodGeometry.tangentialTrace_le_div`
- `Papers.arxiv_2610_26276.RodGeometry.rayTransform`

## Source correspondence

- `Article.tex:520-536`: `rayTransform`,
  `attenuatedXRayTransform_outerPt_eq_transportBackward`.
- `Article.tex:620-764`: `transportBackward_eq_sum_crossedRods`, `tangentialTrace`,
  `tangentialTrace_eq_sum`, `continuousAt_transportBackward_simpleTangency`,
  `tangentialTrace_le_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open Filter InnerProductSpace MeasureTheory Real Set Topology

section RayIntegrabilityAndBoundary

private lemma integrable_of_bdd_support {g : ℝ → ℝ} (hm : Measurable g) (C R : ℝ)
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

namespace RodGeometry
variable (G : RodGeometry)

private lemma abs_le_of_add_smul_mem_omegaBall {y θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht : y + t • θ ∈ G.omegaBall) : |t| ≤ ‖y‖ + G.rOut := by
  rw [G.mem_omegaBall_iff] at ht
  have hsub : ‖t • θ‖ ≤ ‖y + t • θ‖ + ‖y‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (y + t • θ) y
  rw [norm_smul, hθ, mul_one, Real.norm_eq_abs] at hsub
  linarith

/-- Integrability of `attenuationFn` along any unit-speed forward line $t \mapsto y + t\theta$. -/
theorem integrable_attenuationFn_line (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) :
    Integrable (fun t : ℝ ↦ G.attenuationFn a₀ aVec (y + t • θ)) volume := by
  have hm : Measurable (fun t : ℝ ↦ G.attenuationFn a₀ aVec (y + t • θ)) :=
    (G.measurable_attenuationFn a₀ aVec).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable
  refine integrable_of_bdd_support hm (max ‖a₀‖ ‖aVec‖) (‖y‖ + G.rOut)
    (fun t ↦ G.norm_attenuationFn_le a₀ aVec _) (fun t ht ↦ ?_)
  exact G.attenuationFn_of_notMem_omegaBall a₀ aVec fun hmem ↦
    ht.not_ge (G.abs_le_of_add_smul_mem_omegaBall hθ hmem)

/-- Integrability of `attenuationFn` along any unit-speed backward line $s \mapsto y - s\theta$. -/
theorem integrable_attenuationFn_sub_line (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) :
    Integrable (fun s : ℝ ↦ G.attenuationFn a₀ aVec (y - s • θ)) volume := by
  have h := G.integrable_attenuationFn_line a₀ aVec y (θ := -θ) (by rw [norm_neg, hθ])
  simpa [smul_neg, sub_eq_add_neg] using h

/-- Integrability of `sourceFn` along any unit-speed line $t \mapsto y + t\theta$. -/
theorem integrable_sourceFn_line (fVec : Fin G.K → ℝ) (y : EuclideanSpace ℝ (Fin 2))
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) :
    Integrable (fun t : ℝ ↦ G.sourceFn fVec (y + t • θ)) volume := by
  have hm : Measurable (fun t : ℝ ↦ G.sourceFn fVec (y + t • θ)) :=
    (G.measurable_sourceFn fVec).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable
  refine integrable_of_bdd_support hm ‖fVec‖ (‖y‖ + G.rOut)
    (fun t ↦ G.norm_sourceFn_le fVec _) (fun t ht ↦ ?_)
  exact G.sourceFn_of_notMem_omegaBall fVec fun hmem ↦
    ht.not_ge (G.abs_le_of_add_smul_mem_omegaBall hθ hmem)

/-- Integrability of the attenuated source integrand
$t \mapsto f(y + t\theta)\,e^{-Da(y + t\theta, \theta)}$ along any unit-speed line. -/
theorem integrable_attenuated_sourceFn_line (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) :
    Integrable (fun t : ℝ ↦ G.sourceFn fVec (y + t • θ) *
      Real.exp (-beamTransform (G.attenuationFn a₀ aVec) (y + t • θ) θ)) volume := by
  let a := G.attenuationFn a₀ aVec
  have ha_line := G.integrable_attenuationFn_line a₀ aVec y hθ
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-beamTransform a (y + t • θ) θ)) := by
    have heq : (fun t : ℝ ↦ Real.exp (-beamTransform a (y + t • θ) θ)) =
        fun t : ℝ ↦ Real.exp (-(beamTransform a y θ - ∫ u in (0 : ℝ)..t, a (y + u • θ))) := by
      ext t; rw [beamTransform_add_smul a y θ t ha_line.integrableOn]
    rw [heq]
    have hprim := intervalIntegral.continuous_primitive
      (fun p q ↦ ha_line.intervalIntegrable) (0 : ℝ)
    exact Real.continuous_exp.comp (continuous_const.sub hprim).neg
  let R := ‖y‖ + G.rOut
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hexp_cont.continuousOn
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-R) R :=
      ⟨by linarith [norm_nonneg y, G.rOut_pos], by linarith [norm_nonneg y, G.rOut_pos]⟩
    exact (norm_nonneg _).trans (hM 0 h0)
  have hm_src : Measurable (fun t : ℝ ↦ G.sourceFn fVec (y + t • θ)) :=
    (G.measurable_sourceFn fVec).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable
  refine integrable_of_bdd_support (hm_src.mul hexp_cont.measurable) (‖fVec‖ * M) R
    (fun t ↦ ?_) (fun t ht ↦ ?_)
  · by_cases htR : t ∈ Set.Icc (-R) R
    · rw [norm_mul]
      exact mul_le_mul (G.norm_sourceFn_le fVec _) (hM t htR) (norm_nonneg _) (norm_nonneg _)
    · have habs : R < |t| := not_le.mp fun hle ↦ htR (abs_le.mp hle)
      have hz : G.sourceFn fVec (y + t • θ) = 0 := G.sourceFn_of_notMem_omegaBall fVec
        fun hmem ↦ habs.not_ge (G.abs_le_of_add_smul_mem_omegaBall hθ hmem)
      rw [hz, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg fVec) hM_nn
  · have hz : G.sourceFn fVec (y + t • θ) = 0 := G.sourceFn_of_notMem_omegaBall fVec
      fun hmem ↦ ht.not_ge (G.abs_le_of_add_smul_mem_omegaBall hθ hmem)
    rw [hz, zero_mul]

/-- Any forward ray from $x(\psi) \in \partial\Omega$ with $\langle x(\psi), \theta \rangle \ge 0$
and $\|\theta\| = 1$ misses $\Omega$. -/
theorem outerPt_add_smul_notMem_omegaBall {ψ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hinner : 0 ≤ ⟪G.outerPt ψ, θ⟫_ℝ) (hθ : ‖θ‖ = 1) {t : ℝ} (ht : 0 < t) :
    G.outerPt ψ + t • θ ∉ G.omegaBall := by
  rw [G.mem_omegaBall_iff]; intro hlt
  have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  rw [norm_add_sq_real, G.norm_outerPt, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right] at hsq
  nlinarith [sq_pos_of_pos ht, mul_nonneg ht.le hinner]

/-- Boundary transport identity $R_a f(x(\psi), \theta) = u(x(\psi), \theta)$ when the forward ray
points outward ($\langle x(\psi), \theta \rangle \ge 0$, $\|\theta\| = 1$). -/
theorem attenuatedXRayTransform_outerPt_eq_transportBackward (a₀ : ℝ)
    (aVec fVec : Fin G.K → ℝ) {ψ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hinner : 0 ≤ ⟪G.outerPt ψ, θ⟫_ℝ) (hθ : ‖θ‖ = 1) :
    attenuatedXRayTransform (G.attenuationFn a₀ aVec) (G.sourceFn fVec) (G.outerPt ψ) θ =
      transportBackward (G.attenuationFn a₀ aVec) (G.sourceFn fVec) (G.outerPt ψ) θ :=
  attenuatedXRayTransform_eq_transportBackward_of_disjoint_ray
    (fun _ hy ↦ G.attenuationFn_of_notMem_omegaBall a₀ aVec hy)
    (fun _ hy ↦ G.sourceFn_of_notMem_omegaBall fVec hy)
    (fun _ ht ↦ G.outerPt_add_smul_notMem_omegaBall hinner hθ ht)
    (G.integrable_attenuationFn_line a₀ aVec (G.outerPt ψ) hθ)
    (G.integrable_attenuated_sourceFn_line a₀ aVec fVec (G.outerPt ψ) hθ)

end RodGeometry
end RayIntegrabilityAndBoundary

section TransportChordSumAndTrace

private lemma volume_ray_mem_sphere_eq_zero (y c : EuclideanSpace ℝ (Fin 2)) (ω R : ℝ) :
    volume {ξ : ℝ | y - ξ • dirVec ω ∈ Metric.sphere c R} = 0 := by
  let S : Set ℝ := {ξ : ℝ | y - ξ • dirVec ω ∈ Metric.sphere c R}
  change volume S = 0
  by_cases hne : S.Nonempty
  · obtain ⟨ξ₀, hξ₀⟩ := hne
    have hsub : S ⊆ {ξ₀, 2 * ⟪y - c, dirVec ω⟫_ℝ - ξ₀} := by
      intro ξ hξ
      have h1 : ‖(y - c) - ξ • dirVec ω‖ = R := by
        simpa [S, Metric.mem_sphere, dist_eq_norm, sub_right_comm] using hξ
      have h0 : ‖(y - c) - ξ₀ • dirVec ω‖ = R := by
        simpa [S, Metric.mem_sphere, dist_eq_norm, sub_right_comm] using hξ₀
      have hsq : ‖(y - c) - ξ • dirVec ω‖ ^ 2 = ‖(y - c) - ξ₀ • dirVec ω‖ ^ 2 := by rw [h1, h0]
      simp only [norm_sub_sq_real, norm_smul, norm_dirVec, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right] at hsq
      have hmul : (ξ - ξ₀) * (ξ - (2 * ⟪y - c, dirVec ω⟫_ℝ - ξ₀)) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hmul with hleft | hright
      · exact Or.inl (sub_eq_zero.mp hleft)
      · exact Or.inr (sub_eq_zero.mp hright)
    exact (((Set.finite_singleton _).insert _).subset hsub).measure_zero volume
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma integral_exp_neg_mul {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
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

private lemma list_eq_of_nodup_pairwise_lt {α : Type*} {r : α → ℝ} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      l₁.Pairwise (fun a b ↦ r a < r b) → l₂.Pairwise (fun a b ↦ r a < r b) → l₁ = l₂
  | [], l₂, _, _, hmem, _, _ => by
      cases l₂ with
      | nil => rfl
      | cons b t => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: t₁, l₂, hnd₁, hnd₂, hmem, hpw₁, hpw₂ => by
      cases l₂ with
      | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
      | cons b t₂ =>
        rw [List.nodup_cons] at hnd₁ hnd₂; rw [List.pairwise_cons] at hpw₁ hpw₂
        have hab : a = b := by
          have hb_mem := (hmem b).mpr List.mem_cons_self
          have ha_mem := (hmem a).mp List.mem_cons_self
          rcases List.mem_cons.mp hb_mem with rfl | hb_t₁
          · rfl
          · rcases List.mem_cons.mp ha_mem with rfl | ha_t₂
            · rfl
            · exact (lt_asymm (hpw₁.1 b hb_t₁) (hpw₂.1 a ha_t₂)).elim
        subst hab
        refine congrArg (a :: ·) (list_eq_of_nodup_pairwise_lt hnd₁.2 hnd₂.2 (fun x ↦ ?_)
          hpw₁.2 hpw₂.2)
        constructor <;> intro hx
        · exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
            fun hxa ↦ hnd₁.1 (hxa ▸ hx)
        · exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
            fun hxa ↦ hnd₂.1 (hxa ▸ hx)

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

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {a b : ℝ} (T : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ T, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ T, f i x) μ a b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd : (fun x ↦ f i x + ∑ j ∈ T, f j x) = f i + fun x ↦ ∑ j ∈ T, f j x := rfl
    rw [hadd]
    exact (hf i (Finset.mem_insert_self i T)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_fun {ι : Type*} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {a b : ℝ} (T : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ T, IntervalIntegrable (f i) μ a b) :
    (∫ x in a..b, ∑ i ∈ T, f i x ∂μ) = ∑ i ∈ T, ∫ x in a..b, f i x ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i T))
      (intervalIntegrable_finset_sum_fun T fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_finset_sum_fun {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (T : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ T, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ T, f i x) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd : (fun x ↦ f i x + ∑ j ∈ T, f j x) = f i + fun x ↦ ∑ j ∈ T, f j x := rfl
    rw [hadd]
    exact (hf i (Finset.mem_insert_self i T)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

namespace RodGeometry
variable (G : RodGeometry)

/-- Accumulated attenuation $\int_0^{d_q(y, \omega)} a(y - \xi\theta(\omega))\,d\xi$ from $y$
to the entry point of rod $B_q$ along $\mathcal{R}(y, \omega)$. -/
noncomputable def accumAttenFrom (a₀ : ℝ) (aVec : Fin G.K → ℝ) (q : Fin G.K)
    (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..G.entryParam q y ω, G.attenuationFn a₀ aVec (y - ξ • dirVec ω)

/-- Function-level unfolding of `RodGeometry.accumAttenFrom`. -/
theorem accumAttenFrom_def (a₀ : ℝ) (aVec : Fin G.K → ℝ) :
    G.accumAttenFrom a₀ aVec = fun q y ω ↦
      ∫ ξ in (0 : ℝ)..G.entryParam q y ω, G.attenuationFn a₀ aVec (y - ξ • dirVec ω) := by rfl

/-- Pointwise evaluation of `RodGeometry.accumAttenFrom`. -/
@[simp, grind =]
theorem accumAttenFrom_apply (a₀ : ℝ) (aVec : Fin G.K → ℝ) (q : Fin G.K)
    (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.accumAttenFrom a₀ aVec q y ω =
      ∫ ξ in (0 : ℝ)..G.entryParam q y ω, G.attenuationFn a₀ aVec (y - ξ • dirVec ω) := by rfl

/-- Accumulated attenuation $\beta_{q,m}(\omega)$ from the tangency point $y_\tau$ of rod $B_m$
to the entry point of rod $B_q$. -/
noncomputable def accumAtten (a₀ : ℝ) (aVec : Fin G.K → ℝ) (m q : Fin G.K)
    (ψ ω₀ ω : ℝ) : ℝ :=
  G.accumAttenFrom a₀ aVec q (G.tangencyPoint m ψ ω₀) ω

/-- Function-level unfolding of `RodGeometry.accumAtten`. -/
theorem accumAtten_def (a₀ : ℝ) (aVec : Fin G.K → ℝ) :
    G.accumAtten a₀ aVec = fun m q ψ ω₀ ω ↦
      G.accumAttenFrom a₀ aVec q (G.tangencyPoint m ψ ω₀) ω := by rfl

/-- Pointwise evaluation of `RodGeometry.accumAtten`. -/
@[simp, grind =]
theorem accumAtten_apply (a₀ : ℝ) (aVec : Fin G.K → ℝ) (m q : Fin G.K) (ψ ω₀ ω : ℝ) :
    G.accumAtten a₀ aVec m q ψ ω₀ ω =
      G.accumAttenFrom a₀ aVec q (G.tangencyPoint m ψ ω₀) ω := by rfl

/-- Single-rod chord source contribution $f_q (1 - e^{-a_q \ell_q(y, \omega)}) / a_q$ from $y$. -/
noncomputable def chordWeightFrom (aVec fVec : Fin G.K → ℝ) (q : Fin G.K)
    (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  fVec q * (1 - Real.exp (-aVec q * G.chordLength q y ω)) / aVec q

/-- Function-level unfolding of `RodGeometry.chordWeightFrom`. -/
theorem chordWeightFrom_def (aVec fVec : Fin G.K → ℝ) :
    G.chordWeightFrom aVec fVec = fun q y ω ↦
      fVec q * (1 - Real.exp (-aVec q * G.chordLength q y ω)) / aVec q := by rfl

/-- Pointwise evaluation of `RodGeometry.chordWeightFrom`. -/
@[simp, grind =]
theorem chordWeightFrom_apply (aVec fVec : Fin G.K → ℝ) (q : Fin G.K)
    (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.chordWeightFrom aVec fVec q y ω =
      fVec q * (1 - Real.exp (-aVec q * G.chordLength q y ω)) / aVec q := by rfl

/-- Single-rod chord weight $W_{q,m}(\omega)$ along $\mathcal{R}(y_\tau, \omega)$. -/
noncomputable def chordWeight (aVec fVec : Fin G.K → ℝ) (m q : Fin G.K)
    (ψ ω₀ ω : ℝ) : ℝ :=
  G.chordWeightFrom aVec fVec q (G.tangencyPoint m ψ ω₀) ω

/-- Function-level unfolding of `RodGeometry.chordWeight`. -/
theorem chordWeight_def (aVec fVec : Fin G.K → ℝ) :
    G.chordWeight aVec fVec = fun m q ψ ω₀ ω ↦
      G.chordWeightFrom aVec fVec q (G.tangencyPoint m ψ ω₀) ω := by rfl

/-- Pointwise evaluation of `RodGeometry.chordWeight`. -/
@[simp, grind =]
theorem chordWeight_apply (aVec fVec : Fin G.K → ℝ) (m q : Fin G.K) (ψ ω₀ ω : ℝ) :
    G.chordWeight aVec fVec m q ψ ω₀ ω =
      G.chordWeightFrom aVec fVec q (G.tangencyPoint m ψ ω₀) ω := by rfl

/-- Self-rod chord length $\ell_m^+(\omega) = 2\max\{\sigma_m(y_\tau, \omega), 0\}$ of
$\mathcal{R}(y_\tau, \omega) \cap B_m$. -/
noncomputable def selfChordLen (m : Fin G.K) (ψ ω₀ ω : ℝ) : ℝ :=
  2 * max (G.sigmaProj m (G.tangencyPoint m ψ ω₀) ω) 0

/-- Function-level unfolding of `RodGeometry.selfChordLen`. -/
theorem selfChordLen_def (m : Fin G.K) :
    G.selfChordLen m = fun ψ ω₀ ω ↦
      2 * max (G.sigmaProj m (G.tangencyPoint m ψ ω₀) ω) 0 := by rfl

/-- Pointwise evaluation of `RodGeometry.selfChordLen`. -/
@[simp, grind =]
theorem selfChordLen_apply (m : Fin G.K) (ψ ω₀ ω : ℝ) :
    G.selfChordLen m ψ ω₀ ω = 2 * max (G.sigmaProj m (G.tangencyPoint m ψ ω₀) ω) 0 := by rfl

/-- Nonnegativity of `RodGeometry.selfChordLen`. -/
theorem selfChordLen_nonneg (m : Fin G.K) (ψ ω₀ ω : ℝ) : 0 ≤ G.selfChordLen m ψ ω₀ ω := by
  rw [selfChordLen_apply]; positivity

/-- Vanishing $\ell_m^+(\omega_0) = 0$ at the tangency direction $\omega_0$. -/
theorem selfChordLen_self (m : Fin G.K) (ψ ω₀ : ℝ) : G.selfChordLen m ψ ω₀ ω₀ = 0 := by
  rw [selfChordLen_apply, G.sigmaProj_tangencyPoint_self, max_self, mul_zero]

/-- Continuity of $\omega \mapsto \ell_m^+(\omega)$ on $\mathbb{R}$. -/
theorem continuous_selfChordLen (m : Fin G.K) (ψ ω₀ : ℝ) :
    Continuous (G.selfChordLen m ψ ω₀) := by
  have hσ : Continuous (fun ω : ℝ ↦ G.sigmaProj m (G.tangencyPoint m ψ ω₀) ω) :=
    continuous_iff_continuousAt.mpr fun ω ↦
      (G.analyticAt_sigmaProj m (G.tangencyPoint m ψ ω₀, ω)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
  rw [show G.selfChordLen m ψ ω₀ =
    fun ω ↦ 2 * max (G.sigmaProj m (G.tangencyPoint m ψ ω₀) ω) 0 from funext fun _ ↦ rfl]
  exact continuous_const.mul (hσ.max continuous_const)

/-- Tangential trace $u_{\mathrm{tan}}[a, f](y_\tau, \theta_\tau) := u(y_\tau, \theta(\omega_0))$
of the backward transport solution at $(y_\tau, \theta(\omega_0))$. -/
noncomputable def tangentialTrace (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (ψ ω₀ : ℝ) : ℝ :=
  transportBackward (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
    (G.tangencyPoint m ψ ω₀) (dirVec ω₀)

/-- Function-level unfolding of `RodGeometry.tangentialTrace`. -/
theorem tangentialTrace_def (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) :
    G.tangentialTrace a₀ aVec fVec = fun m ψ ω₀ ↦
      transportBackward (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω₀) := by rfl

/-- Pointwise evaluation of `RodGeometry.tangentialTrace`. -/
@[simp, grind =]
theorem tangentialTrace_apply (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.tangentialTrace a₀ aVec fVec m ψ ω₀ =
      transportBackward (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω₀) := by rfl

private lemma attenuationFn_eq_add_sum_of_mem_omegaBall (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ G.omegaBall)
    (hsph : ∀ j : Fin G.K, z ∉ Metric.sphere (G.centers j) G.r) :
    G.attenuationFn a₀ aVec z =
      a₀ + ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ aVec j - a₀) z := by
  by_cases hex : ∃ j : Fin G.K, z ∈ G.rodBall j
  · obtain ⟨j, hj⟩ := hex
    rw [G.attenuationFn_of_mem_rodBall a₀ aVec hj, Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem hj]; ring
    · intro k _ hkj
      exact Set.indicator_of_notMem
        (G.notMem_rodBall_of_mem_rodClosedBall_ne hkj (G.rodBall_subset_rodClosedBall j hj)) _
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  · push Not at hex
    have hmod : z ∈ G.moderatorRegion := by
      rw [G.mem_moderatorRegion_iff]; refine ⟨hz, fun j hjc ↦ ?_⟩
      rw [G.mem_rodClosedBall_iff] at hjc
      rcases lt_or_eq_of_le hjc with hlt | heq
      · exact hex j ((G.mem_rodBall_iff j z).mpr hlt)
      · exact hsph j (by rw [Metric.mem_sphere, dist_eq_norm]; exact heq)
    rw [G.attenuationFn_of_mem_moderatorRegion a₀ aVec hmod,
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hex j) _, add_zero]

private lemma integrable_rod_transport_term (a₀ : ℝ) (aVec : Fin G.K → ℝ) (c : ℝ)
    (j : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    Integrable (fun s : ℝ ↦ (G.rodBall j).indicator (fun _ ↦ c) (y - s • dirVec ω) *
      Real.exp (-∫ ξ in (0 : ℝ)..s, G.attenuationFn a₀ aVec (y - ξ • dirVec ω))) volume := by
  have ha_sub := G.integrable_attenuationFn_sub_line a₀ aVec y (norm_dirVec ω)
  have hexp_cont : Continuous (fun s : ℝ ↦
      Real.exp (-∫ ξ in (0 : ℝ)..s, G.attenuationFn a₀ aVec (y - ξ • dirVec ω))) :=
    Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun p q ↦ ha_sub.intervalIntegrable) 0).neg
  let R := ‖y‖ + G.rOut
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hexp_cont.continuousOn
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-R) R :=
      ⟨by linarith [norm_nonneg y, G.rOut_pos], by linarith [norm_nonneg y, G.rOut_pos]⟩
    exact (norm_nonneg _).trans (hM 0 h0)
  have hm_ind : Measurable (fun s : ℝ ↦ (G.rodBall j).indicator (fun _ ↦ c) (y - s • dirVec ω)) :=
    (measurable_const.indicator (G.measurableSet_rodBall j)).comp
      (continuous_const.sub (continuous_id.smul continuous_const)).measurable
  have hsupp_ind : ∀ s : ℝ, R < |s| →
      (G.rodBall j).indicator (fun _ ↦ c) (y - s • dirVec ω) = 0 := fun s hs ↦ by
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    have hω := G.rodBall_subset_omegaBall j hmem
    rw [sub_eq_add_neg, ← neg_smul] at hω
    have hle := G.abs_le_of_add_smul_mem_omegaBall (norm_dirVec ω) hω
    rw [abs_neg] at hle; exact hs.not_ge hle
  refine integrable_of_bdd_support (hm_ind.mul hexp_cont.measurable) (|c| * M) R
    (fun s ↦ ?_) (fun s hs ↦ by rw [hsupp_ind s hs, zero_mul])
  by_cases hsR : s ∈ Set.Icc (-R) R
  · rw [norm_mul]
    have hc_le : ‖(G.rodBall j).indicator (fun _ ↦ c) (y - s • dirVec ω)‖ ≤ |c| := by
      by_cases hm : y - s • dirVec ω ∈ G.rodBall j <;> simp [hm, Real.norm_eq_abs]
    exact mul_le_mul hc_le (hM s hsR) (norm_nonneg _) (abs_nonneg c)
  · rw [hsupp_ind s (not_le.mp fun hle ↦ hsR (abs_le.mp hle)), zero_mul, norm_zero]
    exact mul_nonneg (abs_nonneg c) hM_nn

/-- Chord-sum representation of the backward transport solution at any tangency point $y_\tau$
of rod $B_m$ for nonzero rod attenuations. -/
theorem transportBackward_tangencyPoint_eq_sum_of_ne_zero (a₀ : ℝ) {aVec fVec : Fin G.K → ℝ}
    (ha : ∀ j : Fin G.K, aVec j ≠ 0) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hn : |G.nProjReal m ψ ω₀| = G.r) (ω : ℝ) :
    transportBackward (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω) =
      fVec m * (1 - Real.exp (-aVec m * G.selfChordLen m ψ ω₀ ω)) / aVec m +
        ∑ q ∈ G.crossedRodsFinset (G.tangencyPoint m ψ ω₀) ω,
          G.chordWeight aVec fVec m q ψ ω₀ ω *
            Real.exp (-G.accumAtten a₀ aVec m q ψ ω₀ ω) := by
  classical
  let y := G.tangencyPoint m ψ ω₀
  let a := G.attenuationFn a₀ aVec
  let A : ℝ → ℝ := fun s ↦ ∫ ξ in (0 : ℝ)..s, a (y - ξ • dirVec ω)
  have hy_norm : ‖G.centers m - y‖ = G.r := by
    rw [norm_sub_rev]; exact G.norm_tangencyPoint_sub_center m ψ ω₀ ▸ hn
  have hm_not_crossed : m ∉ G.crossedRods y ω := fun hm ↦
    ((G.mem_crossedRods_iff y ω m).mp hm).1.ne hy_norm.symm
  rw [transportBackward_apply]
  change (∫ s in Set.Ioi (0 : ℝ), G.sourceFn fVec (y - s • dirVec ω) * Real.exp (-A s)) = _
  have hsum_fn : (fun s : ℝ ↦ G.sourceFn fVec (y - s • dirVec ω) * Real.exp (-A s)) =
      fun s : ℝ ↦ ∑ j : Fin G.K,
        (G.rodBall j).indicator (fun _ ↦ fVec j) (y - s • dirVec ω) * Real.exp (-A s) := by
    ext s; rw [G.sourceFn_apply, Finset.sum_mul]
  rw [hsum_fn, setIntegral_finset_sum_fun Finset.univ fun j _ ↦
    (G.integrable_rod_transport_term a₀ aVec (fVec j) j y ω).integrableOn,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  congr 1
  · let L := G.selfChordLen m ψ ω₀ ω
    have hL_nn : 0 ≤ L := G.selfChordLen_nonneg m ψ ω₀ ω
    have hself_mem : ∀ s > (0 : ℝ), y - s • dirVec ω ∈ G.rodBall m ↔ s ∈ Set.Ioo 0 L := by
      intro s hs
      have hiff := G.sub_smul_mem_rodBall_self_iff m hy_norm (ω := ω) (s := s)
      dsimp [L]; rw [G.selfChordLen_apply]
      by_cases hσ : 0 < G.sigmaProj m y ω
      · rw [max_eq_left hσ.le]
        exact ⟨fun hm ↦ (hiff.mp ⟨hs.le, hm⟩).2, fun hI ↦ (hiff.mpr ⟨hσ, hI⟩).2⟩
      · push Not at hσ; rw [max_eq_right hσ, mul_zero]
        exact ⟨fun hm ↦ absurd (hiff.mp ⟨hs.le, hm⟩).1 hσ.not_gt, fun hI ↦ absurd hI.2 hI.1.not_gt⟩
    have hcongr : Set.EqOn
        (fun s : ℝ ↦ (G.rodBall m).indicator (fun _ ↦ fVec m) (y - s • dirVec ω) * Real.exp (-A s))
        ((Set.Ioo 0 L).indicator fun s ↦ fVec m * Real.exp (-aVec m * s)) (Set.Ioi 0) := by
      intro s hs
      dsimp only
      by_cases hsL : s ∈ Set.Ioo 0 L
      · have hm_in : y - s • dirVec ω ∈ G.rodBall m := (hself_mem s hs).mpr hsL
        have hA_eq : A s = aVec m * s := by
          have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc 0 s → a (y - ξ • dirVec ω) = aVec m := by
            have hne_s : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ s := by rw [ae_iff]; simp
            filter_upwards [hne_s] with ξ hξ_ne hξ_mem
            rw [uIoc_of_le hsL.1.le] at hξ_mem
            exact G.attenuationFn_of_mem_rodBall a₀ aVec
              ((hself_mem ξ hξ_mem.1).mpr
                ⟨hξ_mem.1, (lt_of_le_of_ne hξ_mem.2 hξ_ne).trans hsL.2⟩)
          dsimp [A]; rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul, mul_comm]
        rw [Set.indicator_of_mem hm_in, Set.indicator_of_mem hsL, hA_eq, neg_mul]
      · rw [Set.indicator_of_notMem ((hself_mem s hs).not.mpr hsL), zero_mul,
          Set.indicator_of_notMem hsL]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (fun _ (h : _ ∈ Set.Ioo 0 L) ↦ h.1), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hL_nn, intervalIntegral.integral_const_mul,
      integral_exp_neg_mul (ha m) L, mul_div_assoc]
  · have hfilter : G.crossedRodsFinset y ω =
        (Finset.univ.erase m).filter (fun q ↦ q ∈ G.crossedRods y ω) := by
      ext q; simp only [G.mem_crossedRodsFinset_iff, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun hq ↦ ⟨fun hqm ↦ hm_not_crossed (hqm ▸ hq), hq⟩, And.right⟩
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq_er ↦ ?_
    have hqm : q ≠ m := (Finset.mem_erase.mp hq_er).1
    have hq_dist : G.r < ‖G.centers q - y‖ := G.r_lt_norm_center_sub_tangencyPoint hqm hn
    split_ifs with hq
    · have hq' := (G.mem_crossedRods_iff y ω q).mp hq
      let d := G.entryParam q y ω
      let ℓ := G.chordLength q y ω
      have hd_pos : 0 < d := G.entryParam_pos q hq'.1 hq'.2.1.le hq'.2.2
      have hℓ_nn : 0 ≤ ℓ := G.chordLength_nonneg q y ω
      have ha_sub := G.integrable_attenuationFn_sub_line a₀ aVec y (norm_dirVec ω)
      have hcongr_q : Set.EqOn
          (fun s : ℝ ↦
            (G.rodBall q).indicator (fun _ ↦ fVec q) (y - s • dirVec ω) * Real.exp (-A s))
          ((Set.Ioo d (d + ℓ)).indicator fun s ↦ fVec q * Real.exp (-A s)) (Set.Ioi 0) := by
        intro s _
        dsimp only
        by_cases hsI : s ∈ Set.Ioo d (d + ℓ)
        · rw [Set.indicator_of_mem ((G.sub_smul_mem_rodBall_iff q hq'.2.1.le).mpr hsI),
            Set.indicator_of_mem hsI]
        · rw [Set.indicator_of_notMem ((G.sub_smul_mem_rodBall_iff q hq'.2.1.le).not.mpr hsI),
            zero_mul, Set.indicator_of_notMem hsI]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_q,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (fun _ (h : _ ∈ Set.Ioo d (d + ℓ)) ↦ hd_pos.trans h.1),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      have hshift := intervalIntegral.integral_comp_add_left
        (fun s : ℝ ↦ fVec q * Real.exp (-A s)) d (a := 0) (b := ℓ)
      simp only [add_zero] at hshift
      rw [← hshift]
      have hae_κ : ∀ᵐ κ ∂volume, κ ∈ uIoc 0 ℓ →
          fVec q * Real.exp (-A (d + κ)) =
            (fVec q * Real.exp (-G.accumAtten a₀ aVec m q ψ ω₀ ω)) *
              Real.exp (-aVec q * κ) := by
        have hne_ℓ : ∀ᵐ κ : ℝ ∂volume, κ ≠ ℓ := by rw [ae_iff]; simp
        filter_upwards [hne_ℓ] with κ hκ_ne hκ_mem
        rw [uIoc_of_le hℓ_nn] at hκ_mem
        have hκ : κ ∈ Set.Ioo 0 ℓ := ⟨hκ_mem.1, lt_of_le_of_ne hκ_mem.2 hκ_ne⟩
        have hA_split : A (d + κ) = G.accumAtten a₀ aVec m q ψ ω₀ ω + aVec q * κ := by
          dsimp [A]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (a := 0) (b := d) (c := d + κ) ha_sub.intervalIntegrable ha_sub.intervalIntegrable]
          congr 1
          have hae_ξ : ∀ᵐ ξ ∂volume, ξ ∈ uIoc d (d + κ) → a (y - ξ • dirVec ω) = aVec q := by
            have hne_dk : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ d + κ := by rw [ae_iff]; simp
            filter_upwards [hne_dk] with ξ hξ_ne hξ_mem
            rw [uIoc_of_le (by linarith [hκ.1])] at hξ_mem
            exact G.attenuationFn_of_mem_rodBall a₀ aVec
              ((G.sub_smul_mem_rodBall_iff q hq'.2.1.le).mpr
                ⟨hξ_mem.1, (lt_of_le_of_ne hξ_mem.2 hξ_ne).trans (by linarith [hκ.2])⟩)
          rw [intervalIntegral.integral_congr_ae hae_ξ, intervalIntegral.integral_const,
            add_sub_cancel_left, smul_eq_mul, mul_comm]
        rw [hA_split, neg_add, Real.exp_add, neg_mul]; ring
      rw [intervalIntegral.integral_congr_ae hae_κ, intervalIntegral.integral_const_mul,
        integral_exp_neg_mul (ha q) ℓ, chordWeight_apply, chordWeightFrom_apply]
      dsimp [ℓ]; ring
    · refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot_in : y - s • dirVec ω ∉ G.rodBall q :=
        Set.disjoint_left.mp (G.backwardRay_disjoint_rodBall_of_notMem q hq_dist hq)
          ((mem_backwardRay_iff y ω _).mpr ⟨s, hs.le, rfl⟩)
      rw [Set.indicator_of_notMem hnot_in, zero_mul]

/-- Chord-sum representation (`lm:u_tan_as_sum`) of the backward transport solution at $y_\tau$
for admissible parameters in `ParameterBox.coeffSet`. -/
theorem transportBackward_tangencyPoint_eq_sum (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hn : |G.nProjReal m ψ ω₀| = G.r) (ω : ℝ) :
    transportBackward (G.attenuationFn X.a₀ aVec) (G.sourceFn fVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω) =
      fVec m * (1 - Real.exp (-aVec m * G.selfChordLen m ψ ω₀ ω)) / aVec m +
        ∑ q ∈ G.crossedRodsFinset (G.tangencyPoint m ψ ω₀) ω,
          G.chordWeight aVec fVec m q ψ ω₀ ω *
            Real.exp (-G.accumAtten X.a₀ aVec m q ψ ω₀ ω) :=
  G.transportBackward_tangencyPoint_eq_sum_of_ne_zero X.a₀ (X.aVec_ne_zero hp) hn ω

/-- Explicit decomposition of `accumAttenFrom` into moderator length, self-rod chord, and
strictly preceding crossed-rod chords for any boundary point $y \in \partial B_m$ and
$q \in \mathcal{C}(y, \omega)$. -/
theorem accumAttenFrom_eq_moderator_add_rods (a₀ : ℝ) (aVec : Fin G.K → ℝ) {m q : Fin G.K}
    {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ} (hy : y ∈ Metric.sphere (G.centers m) G.r)
    (hq : q ∈ G.crossedRods y ω) :
    G.accumAttenFrom a₀ aVec q y ω =
      a₀ * G.entryParam q y ω +
        (aVec m - a₀) * (2 * max (G.sigmaProj m y ω) 0) +
        ∑ j ∈ (G.crossedRodsFinset y ω).filter
          (fun j ↦ G.entryParam j y ω < G.entryParam q y ω),
          (aVec j - a₀) * G.chordLength j y ω := by
  classical
  have hy_norm : ‖G.centers m - y‖ = G.r := by
    rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hy; exact hy
  have hq' := (G.mem_crossedRods_iff y ω q).mp hq
  have hqm : q ≠ m := fun h ↦ hq'.1.ne (h ▸ hy_norm).symm
  let dq := G.entryParam q y ω
  have hdq_pos : 0 < dq := G.entryParam_pos q hq'.1 hq'.2.1.le hq'.2.2
  have hy_ω : y ∈ G.omegaBall :=
    G.mem_omegaBall_of_mem_rodClosedBall m
      (by rw [G.mem_rodClosedBall_iff, norm_sub_rev, hy_norm])
  have hdq_ω : y - dq • dirVec ω ∈ G.omegaBall :=
    G.chord_mem_omegaBall q y ω hq'.2.1.le ⟨le_rfl, by linarith [G.chordLength_nonneg q y ω]⟩
  have hseg_ω : ∀ ξ ∈ Set.Icc 0 dq, y - ξ • dirVec ω ∈ G.omegaBall := by
    intro ξ hξ
    have hα0 : 0 ≤ ξ / dq := div_nonneg hξ.1 hdq_pos.le
    have hα1 : 0 ≤ 1 - ξ / dq := sub_nonneg.mpr ((div_le_one hdq_pos).mpr hξ.2)
    have hcomb := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) G.rOut)
      (G.omegaBall_def ▸ hy_ω) (G.omegaBall_def ▸ hdq_ω) hα1 hα0 (sub_add_cancel 1 (ξ / dq))
    have hpt : (1 - ξ / dq) • y + (ξ / dq) • (y - dq • dirVec ω) = y - ξ • dirVec ω := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ hdq_pos.ne']; module
    rw [hpt] at hcomb; exact G.omegaBall_def.symm ▸ hcomb
  have hnull : volume (⋃ j : Fin G.K,
      {ξ : ℝ | y - ξ • dirVec ω ∈ Metric.sphere (G.centers j) G.r}) = 0 :=
    measure_iUnion_null fun j ↦ volume_ray_mem_sphere_eq_zero y (G.centers j) ω G.r
  have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc 0 dq →
      G.attenuationFn a₀ aVec (y - ξ • dirVec ω) =
        a₀ + ∑ j : Fin G.K,
          (G.rodBall j).indicator (fun _ ↦ aVec j - a₀) (y - ξ • dirVec ω) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ξ hξ_nsph hξ_mem
    rw [uIoc_of_le hdq_pos.le] at hξ_mem
    exact G.attenuationFn_eq_add_sum_of_mem_omegaBall a₀ aVec
      (hseg_ω ξ ⟨hξ_mem.1.le, hξ_mem.2⟩)
      (fun j hj ↦ hξ_nsph (Set.mem_iUnion.mpr ⟨j, hj⟩))
  have hint_ind : ∀ j : Fin G.K, IntervalIntegrable
      (fun ξ : ℝ ↦ (G.rodBall j).indicator (fun _ ↦ aVec j - a₀) (y - ξ • dirVec ω))
      volume 0 dq := fun j ↦ by
    have hm : Measurable (fun ξ : ℝ ↦
        (G.rodBall j).indicator (fun _ ↦ aVec j - a₀) (y - ξ • dirVec ω)) :=
      (measurable_const.indicator (G.measurableSet_rodBall j)).comp
        (continuous_const.sub (continuous_id.smul continuous_const)).measurable
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hdq_pos.le).mpr ?_
    refine (integrableOn_const (C := |aVec j - a₀|)
      (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    by_cases h : y - ξ • dirVec ω ∈ G.rodBall j <;> simp [h, Real.norm_eq_abs]
  rw [accumAttenFrom_apply]
  change (∫ ξ in (0 : ℝ)..dq, G.attenuationFn a₀ aVec (y - ξ • dirVec ω)) = _
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_finset_sum_fun Finset.univ fun j _ ↦ hint_ind j),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm dq a₀,
    intervalIntegral_finset_sum_fun Finset.univ fun j _ ↦ hint_ind j,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), ← add_assoc]
  congr 1
  · congr 1
    let Lm := 2 * max (G.sigmaProj m y ω) 0
    have hLm_le : Lm ≤ dq := by
      dsimp [Lm]; by_cases hσ : 0 < G.sigmaProj m y ω
      · rw [max_eq_left hσ.le]; by_contra hgt; push Not at hgt
        have hin_m : y - dq • dirVec ω ∈ G.rodBall m :=
          ((G.sub_smul_mem_rodBall_self_iff m hy_norm).mpr ⟨hσ, hdq_pos, hgt⟩).2
        have hin_q : y - dq • dirVec ω ∈ G.rodClosedBall q :=
          (G.sub_smul_mem_rodClosedBall_iff q hq'.2.1.le).mpr
            ⟨le_rfl, by linarith [G.chordLength_nonneg q y ω]⟩
        exact Set.disjoint_left.mp (G.disjoint_rodClosedBall hqm) hin_q
          (G.rodBall_subset_rodClosedBall m hin_m)
      · push Not at hσ; rw [max_eq_right hσ, mul_zero]; exact hdq_pos.le
    have hind_m : (fun ξ : ℝ ↦ (G.rodBall m).indicator (fun _ ↦ aVec m - a₀) (y - ξ • dirVec ω)) =
        {ξ : ℝ | y - ξ • dirVec ω ∈ G.rodBall m}.indicator (fun _ ↦ aVec m - a₀) := by
      ext ξ
      by_cases h : y - ξ • dirVec ω ∈ G.rodBall m
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_ofPred_eq ▸ h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (Set.mem_ofPred_eq ▸ h)]
    have hm_set : MeasurableSet {ξ : ℝ | y - ξ • dirVec ω ∈ G.rodBall m} :=
      (G.measurableSet_rodBall m).preimage
        (continuous_const.sub (continuous_id.smul continuous_const)).measurable
    rw [intervalIntegral.integral_of_le hdq_pos.le,
      setIntegral_congr_fun measurableSet_Ioc (fun ξ _ ↦ congr_fun hind_m ξ),
      setIntegral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_comm _ (aVec m - a₀)]
    congr 1
    have hinter : Set.Ioc 0 dq ∩ {ξ : ℝ | y - ξ • dirVec ω ∈ G.rodBall m} = Set.Ioo 0 Lm := by
      ext ξ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_Ioo]
      dsimp [Lm]
      by_cases hσ : 0 < G.sigmaProj m y ω
      · rw [max_eq_left hσ.le]
        refine ⟨fun ⟨hξ, hm⟩ ↦ ((G.sub_smul_mem_rodBall_self_iff m hy_norm).mp ⟨hξ.1.le, hm⟩).2,
          fun hI ↦ ⟨⟨hI.1, hI.2.le.trans (by simpa [Lm, max_eq_left hσ.le] using hLm_le)⟩,
            ((G.sub_smul_mem_rodBall_self_iff m hy_norm).mpr ⟨hσ, hI⟩).2⟩⟩
      · push Not at hσ; rw [max_eq_right hσ, mul_zero]
        exact ⟨fun ⟨hξ, hm⟩ ↦
          absurd ((G.sub_smul_mem_rodBall_self_iff m hy_norm).mp ⟨hξ.1.le, hm⟩).1 hσ.not_gt,
          fun hI ↦ absurd hI.2 hI.1.not_gt⟩
    rw [hinter, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by dsimp [Lm]; positivity)]
  · have hm_not_crossed : m ∉ G.crossedRods y ω := fun hm ↦
      ((G.mem_crossedRods_iff y ω m).mp hm).1.ne hy_norm.symm
    have hfilt_eq : (G.crossedRodsFinset y ω).filter
        (fun j ↦ G.entryParam j y ω < dq) =
        (Finset.univ.erase m).filter
          (fun j ↦ j ∈ G.crossedRods y ω ∧ G.entryParam j y ω < dq) := by
      ext j; simp only [Finset.mem_filter, G.mem_crossedRodsFinset_iff, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨fun hjm ↦ hm_not_crossed (hjm ▸ hj), hj, hlt⟩,
        fun ⟨_, hj, hlt⟩ ↦ ⟨hj, hlt⟩⟩
    rw [hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj_er ↦ ?_
    have hjm : j ≠ m := (Finset.mem_erase.mp hj_er).1
    have hj_dist : G.r < ‖G.centers j - y‖ := G.r_lt_norm_center_sub_of_mem_sphere hjm hy
    have hind_j : (fun ξ : ℝ ↦ (G.rodBall j).indicator (fun _ ↦ aVec j - a₀) (y - ξ • dirVec ω)) =
        {ξ : ℝ | y - ξ • dirVec ω ∈ G.rodBall j}.indicator (fun _ ↦ aVec j - a₀) := by
      ext ξ
      by_cases h : y - ξ • dirVec ω ∈ G.rodBall j
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_ofPred_eq ▸ h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (Set.mem_ofPred_eq ▸ h)]
    have hj_set : MeasurableSet {ξ : ℝ | y - ξ • dirVec ω ∈ G.rodBall j} :=
      (G.measurableSet_rodBall j).preimage
        (continuous_const.sub (continuous_id.smul continuous_const)).measurable
    rw [intervalIntegral.integral_of_le hdq_pos.le,
      setIntegral_congr_fun measurableSet_Ioc (fun ξ _ ↦ congr_fun hind_j ξ),
      setIntegral_indicator hj_set, setIntegral_const, smul_eq_mul, mul_comm _ (aVec j - a₀)]
    split_ifs with hjc
    · congr 1
      have hj' := (G.mem_crossedRods_iff y ω j).mp hjc.1
      have hjq : j ≠ q := fun h ↦ hjc.2.ne (by subst h; rfl)
      have hexit_lt : G.entryParam j y ω + G.chordLength j y ω < dq := by
        rcases G.exitParam_lt_entryParam_or hjq hjc.1 hq with h1 | h2
        · rwa [G.exitParam_eq_entryParam_add_chordLength] at h1
        · rw [G.exitParam_eq_entryParam_add_chordLength] at h2
          linarith [G.chordLength_pos q hq'.2.1, hjc.2]
      have hdj_pos : 0 < G.entryParam j y ω := G.entryParam_pos j hj'.1 hj'.2.1.le hj'.2.2
      have hinter : Set.Ioc 0 dq ∩ {ξ : ℝ | y - ξ • dirVec ω ∈ G.rodBall j} =
          Set.Ioo (G.entryParam j y ω) (G.entryParam j y ω + G.chordLength j y ω) := by
        ext ξ; rw [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq,
          G.sub_smul_mem_rodBall_iff j hj'.2.1.le, Set.mem_Ioo]
        exact ⟨And.right, fun hI ↦ ⟨⟨hdj_pos.trans hI.1, hI.2.le.trans hexit_lt.le⟩, hI⟩⟩
      rw [hinter, Measure.real_def, Real.volume_Ioo, add_sub_cancel_left,
        ENNReal.toReal_ofReal (G.chordLength_nonneg j y ω)]
    · have hempty : Set.Ioc 0 dq ∩ {ξ : ℝ | y - ξ • dirVec ω ∈ G.rodBall j} = ∅ := by
        ext ξ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hξ hm_in
        by_cases hj_in : j ∈ G.crossedRods y ω
        · have hd_ge : dq ≤ G.entryParam j y ω := not_lt.mp fun hlt ↦ hjc ⟨hj_in, hlt⟩
          have hj' := (G.mem_crossedRods_iff y ω j).mp hj_in
          have hI := (G.sub_smul_mem_rodBall_iff j hj'.2.1.le).mp hm_in
          linarith [hξ.2, hI.1]
        · exact Set.disjoint_left.mp
            (G.backwardRay_disjoint_rodBall_of_notMem j hj_dist hj_in)
            ((mem_backwardRay_iff y ω _).mpr ⟨ξ, hξ.1.le, rfl⟩) hm_in
      rw [hempty, Measure.real_def, measure_empty, ENNReal.toReal_zero, mul_zero]

/-- Specialization of `accumAttenFrom_eq_moderator_add_rods` when $\sigma_m(y, \omega) \le 0$
(in particular when the ray is tangent to $\partial B_m$). -/
theorem accumAttenFrom_eq_moderator_add_rods_of_sigmaProj_nonpos (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    {m q : Fin G.K} {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hy : y ∈ Metric.sphere (G.centers m) G.r) (hσ : G.sigmaProj m y ω ≤ 0)
    (hq : q ∈ G.crossedRods y ω) :
    G.accumAttenFrom a₀ aVec q y ω =
      a₀ * G.entryParam q y ω +
        ∑ j ∈ (G.crossedRodsFinset y ω).filter
          (fun j ↦ G.entryParam j y ω < G.entryParam q y ω),
          (aVec j - a₀) * G.chordLength j y ω := by
  rw [G.accumAttenFrom_eq_moderator_add_rods a₀ aVec hy hq, max_eq_right hσ, mul_zero,
    mul_zero, add_zero]

/-- Explicit moderator-plus-rod decomposition of `accumAtten` at $y_\tau \in \partial B_m$. -/
theorem accumAtten_eq_moderator_add_rods (a₀ : ℝ) (aVec : Fin G.K → ℝ) {m q : Fin G.K}
    {ψ ω₀ ω : ℝ} (hn : |G.nProjReal m ψ ω₀| = G.r)
    (hq : q ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω) :
    G.accumAtten a₀ aVec m q ψ ω₀ ω =
      a₀ * G.entryParam q (G.tangencyPoint m ψ ω₀) ω +
        (aVec m - a₀) * G.selfChordLen m ψ ω₀ ω +
        ∑ j ∈ (G.crossedRodsFinset (G.tangencyPoint m ψ ω₀) ω).filter
          (fun j ↦ G.entryParam j (G.tangencyPoint m ψ ω₀) ω <
            G.entryParam q (G.tangencyPoint m ψ ω₀) ω),
          (aVec j - a₀) * G.chordLength j (G.tangencyPoint m ψ ω₀) ω := by
  rw [accumAtten_apply,
    G.accumAttenFrom_eq_moderator_add_rods a₀ aVec (G.tangencyPoint_mem_sphere m hn) hq,
    selfChordLen_apply]

/-- Tangential trace chord-sum formula at any tangency ($|n_m(\psi, \omega_0)| = r$) for
nonzero rod attenuations. -/
theorem tangentialTrace_eq_sum_of_ne_zero (a₀ : ℝ) {aVec fVec : Fin G.K → ℝ}
    (ha : ∀ j : Fin G.K, aVec j ≠ 0) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hn : |G.nProjReal m ψ ω₀| = G.r) :
    G.tangentialTrace a₀ aVec fVec m ψ ω₀ =
      ∑ q ∈ G.crossedRodsFinset (G.tangencyPoint m ψ ω₀) ω₀,
        G.chordWeight aVec fVec m q ψ ω₀ ω₀ *
          Real.exp (-G.accumAtten a₀ aVec m q ψ ω₀ ω₀) := by
  rw [tangentialTrace_apply, G.transportBackward_tangencyPoint_eq_sum_of_ne_zero a₀ ha hn ω₀,
    G.selfChordLen_self, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_div, zero_add]

/-- Tangential trace chord-sum formula (`eq:u_tan_value`) for admissible parameters in
`ParameterBox.coeffSet`. -/
theorem tangentialTrace_eq_sum (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hn : |G.nProjReal m ψ ω₀| = G.r) :
    G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ =
      ∑ q ∈ G.crossedRodsFinset (G.tangencyPoint m ψ ω₀) ω₀,
        G.chordWeight aVec fVec m q ψ ω₀ ω₀ *
          Real.exp (-G.accumAtten X.a₀ aVec m q ψ ω₀ ω₀) :=
  G.tangentialTrace_eq_sum_of_ne_zero X.a₀ (X.aVec_ne_zero hp) hn

/-- At any simple tangency $\tau = (\psi, \omega_0) \in \mathcal{S}_m$, there is an open angular
interval $(\omega_0 - \eta, \omega_0 + \eta)$ on which $\mathcal{C}(y_\tau, \omega)$, the ordered
crossed-rod list, and all strict entry-parameter inequalities are constant. -/
theorem exists_open_interval_crossedRods_eq {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m) :
    ∃ η : ℝ, 0 < η ∧
      ∀ ω ∈ Set.Ioo (ω₀ - η) (ω₀ + η),
        G.crossedRods (G.tangencyPoint m ψ ω₀) ω =
          G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀ ∧
        G.orderedCrossedRods (G.tangencyPoint m ψ ω₀) ω =
          G.orderedCrossedRods (G.tangencyPoint m ψ ω₀) ω₀ ∧
        ∀ p ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀,
          ∀ q ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀,
            G.entryParam p (G.tangencyPoint m ψ ω₀) ω₀ <
              G.entryParam q (G.tangencyPoint m ψ ω₀) ω₀ →
            G.entryParam p (G.tangencyPoint m ψ ω₀) ω <
              G.entryParam q (G.tangencyPoint m ψ ω₀) ω := by
  obtain ⟨hτ_tan, hsimple⟩ := (G.coe_mem_simpleTangencySet_iff_not_tangent m ψ ω₀).mp hτ
  have hn := (G.coe_mem_tangencySet_iff m ψ ω₀).mp hτ_tan |>.1
  let y := G.tangencyPoint m ψ ω₀
  have hy_norm : ‖G.centers m - y‖ = G.r := by
    rw [norm_sub_rev]; exact G.norm_tangencyPoint_sub_center m ψ ω₀ ▸ hn
  have hev_mem : ∀ q : Fin G.K, ∀ᶠ ω in 𝓝 ω₀,
      (q ∈ G.crossedRods y ω ↔ q ∈ G.crossedRods y ω₀) := by
    intro q
    by_cases hqm : q = m
    · subst hqm
      exact Filter.Eventually.of_forall fun ω ↦ by
        simp [G.mem_crossedRods_iff, hy_norm]
    · have hq_dist : G.r < ‖G.centers q - y‖ := G.r_lt_norm_center_sub_tangencyPoint hqm hn
      have hρ_ne : |G.rhoProj q y ω₀| ≠ G.r := by
        rw [G.rhoProj_tangencyPoint_eq_nProjReal]; exact hsimple q hqm
      have hρ_cont : ContinuousAt (fun ω : ℝ ↦ |G.rhoProj q y ω|) ω₀ :=
        ((G.analyticAt_rhoProj q (y, ω₀)).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt).abs
      have hσ_cont : ContinuousAt (fun ω : ℝ ↦ G.sigmaProj q y ω) ω₀ :=
        (G.analyticAt_sigmaProj q (y, ω₀)).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt
      rcases lt_or_gt_of_ne hρ_ne with hρ_lt | hρ_gt
      · have hσ_ne : G.sigmaProj q y ω₀ ≠ 0 :=
          G.sigmaProj_ne_zero_of_mem_transverseSet q (p := (y, ω₀))
            ((G.mem_transverseSet_iff q (y, ω₀)).mpr ⟨hq_dist, hρ_lt⟩)
        rcases lt_or_gt_of_ne hσ_ne with hσ_neg | hσ_pos
        · have hnot₀ : q ∉ G.crossedRods y ω₀ := fun h ↦
            hσ_neg.not_gt ((G.mem_crossedRods_iff y ω₀ q).mp h).2.2
          filter_upwards [hσ_cont.eventually (gt_mem_nhds hσ_neg)] with ω hω
          exact iff_of_false (fun h ↦ hω.not_gt ((G.mem_crossedRods_iff y ω q).mp h).2.2) hnot₀
        · have hin₀ : q ∈ G.crossedRods y ω₀ :=
            (G.mem_crossedRods_iff y ω₀ q).mpr ⟨hq_dist, hρ_lt, hσ_pos⟩
          filter_upwards [hρ_cont.eventually (gt_mem_nhds hρ_lt),
            hσ_cont.eventually (lt_mem_nhds hσ_pos)] with ω hρω hσω
          exact iff_of_true ((G.mem_crossedRods_iff y ω q).mpr ⟨hq_dist, hρω, hσω⟩) hin₀
      · have hnot₀ : q ∉ G.crossedRods y ω₀ := fun h ↦
          hρ_gt.not_gt ((G.mem_crossedRods_iff y ω₀ q).mp h).2.1
        filter_upwards [hρ_cont.eventually (lt_mem_nhds hρ_gt)] with ω hρω
        exact iff_of_false (fun h ↦ hρω.not_gt ((G.mem_crossedRods_iff y ω q).mp h).2.1) hnot₀
  have hev_set : ∀ᶠ ω in 𝓝 ω₀, G.crossedRods y ω = G.crossedRods y ω₀ := by
    filter_upwards [Filter.eventually_all.mpr hev_mem] with ω hω
    exact Set.ext hω
  have hev_ord_lt : ∀ p : Fin G.K, ∀ q : Fin G.K, ∀ᶠ ω in 𝓝 ω₀,
      p ∈ G.crossedRods y ω₀ → q ∈ G.crossedRods y ω₀ →
        G.entryParam p y ω₀ < G.entryParam q y ω₀ →
        G.entryParam p y ω < G.entryParam q y ω := by
    intro p q
    by_cases hpq : p ∈ G.crossedRods y ω₀ ∧ q ∈ G.crossedRods y ω₀ ∧
        G.entryParam p y ω₀ < G.entryParam q y ω₀
    · obtain ⟨hp₀, hq₀, hlt₀⟩ := hpq
      have hp_tr : (y, ω₀) ∈ G.transverseSet p := (G.mem_transverseSet_iff p (y, ω₀)).mpr
        ⟨((G.mem_crossedRods_iff y ω₀ p).mp hp₀).1, ((G.mem_crossedRods_iff y ω₀ p).mp hp₀).2.1⟩
      have hq_tr : (y, ω₀) ∈ G.transverseSet q := (G.mem_transverseSet_iff q (y, ω₀)).mpr
        ⟨((G.mem_crossedRods_iff y ω₀ q).mp hq₀).1, ((G.mem_crossedRods_iff y ω₀ q).mp hq₀).2.1⟩
      have hp_c : ContinuousAt (fun ω : ℝ ↦ G.entryParam p y ω) ω₀ :=
        (G.analyticAt_entryParam p hp_tr).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt
      have hq_c : ContinuousAt (fun ω : ℝ ↦ G.entryParam q y ω) ω₀ :=
        (G.analyticAt_entryParam q hq_tr).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [(hq_c.sub hp_c).eventually (lt_mem_nhds (sub_pos.mpr hlt₀))]
        with ω hω _ _ _
      exact sub_pos.mp hω
    · exact Filter.Eventually.of_forall fun _ hp₀ hq₀ hlt₀ ↦ (hpq ⟨hp₀, hq₀, hlt₀⟩).elim
  have hev_all : ∀ᶠ ω in 𝓝 ω₀,
      G.crossedRods y ω = G.crossedRods y ω₀ ∧
      ∀ p ∈ G.crossedRods y ω₀, ∀ q ∈ G.crossedRods y ω₀,
        G.entryParam p y ω₀ < G.entryParam q y ω₀ →
        G.entryParam p y ω < G.entryParam q y ω := by
    filter_upwards [hev_set,
      Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr (hev_ord_lt p)] with ω hset hlt
    exact ⟨hset, fun p hp q hq hpq ↦ hlt p q hp hq hpq⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hev_all
  refine ⟨η, hη, fun ω hω ↦ ?_⟩
  have hmem_ball : ω ∈ Metric.ball ω₀ η := Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hω.1], by linarith [hω.2]⟩)
  obtain ⟨hset, hlt⟩ := hball hmem_ball
  refine ⟨hset, ?_, hlt⟩
  have hmem_eq : ∀ q, q ∈ G.orderedCrossedRods y ω ↔ q ∈ G.orderedCrossedRods y ω₀ := by
    intro q; rw [G.mem_orderedCrossedRods_iff, G.mem_orderedCrossedRods_iff, hset]
  have hpw₀ : (G.orderedCrossedRods y ω₀).Pairwise
      (fun p q ↦ G.entryParam p y ω < G.entryParam q y ω) :=
    (G.pairwise_orderedCrossedRods_entryParam_lt y ω₀).imp_of_mem fun {p q} hp hq hpq ↦
      hlt p ((G.mem_orderedCrossedRods_iff y ω₀ p).mp hp)
        q ((G.mem_orderedCrossedRods_iff y ω₀ q).mp hq) hpq
  exact list_eq_of_nodup_pairwise_lt (G.nodup_orderedCrossedRods y ω)
    (G.nodup_orderedCrossedRods y ω₀) hmem_eq
    (G.pairwise_orderedCrossedRods_entryParam_lt y ω) hpw₀

/-- Continuity of $\omega \mapsto d_q(y, \omega)$ on any set $U$ where
$q \in \mathcal{C}(y, \omega)$ throughout $U$. -/
theorem continuousOn_entryParam_of_mem_crossedRods {q : Fin G.K} {y : EuclideanSpace ℝ (Fin 2)}
    {U : Set ℝ} (hq : ∀ ω ∈ U, q ∈ G.crossedRods y ω) :
    ContinuousOn (fun ω ↦ G.entryParam q y ω) U := by
  intro ω hω
  have hq' := (G.mem_crossedRods_iff y ω q).mp (hq ω hω)
  exact ((G.analyticAt_entryParam q (p := (y, ω))
    ((G.mem_transverseSet_iff q (y, ω)).mpr ⟨hq'.1, hq'.2.1⟩)).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- Continuity of $\omega \mapsto \ell_q(y, \omega)$ on any set $U$ where
$q \in \mathcal{C}(y, \omega)$ throughout $U$. -/
theorem continuousOn_chordLength_of_mem_crossedRods {q : Fin G.K} {y : EuclideanSpace ℝ (Fin 2)}
    {U : Set ℝ} (hq : ∀ ω ∈ U, q ∈ G.crossedRods y ω) :
    ContinuousOn (fun ω ↦ G.chordLength q y ω) U := by
  intro ω hω
  have hq' := (G.mem_crossedRods_iff y ω q).mp (hq ω hω)
  exact ((G.analyticAt_chordLength q (p := (y, ω))
    ((G.mem_transverseSet_iff q (y, ω)).mpr ⟨hq'.1, hq'.2.1⟩)).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-- Continuity of `chordWeight` on any set $U$ where $q \in \mathcal{C}(y_\tau, \omega)$
throughout $U$. -/
theorem continuousOn_chordWeight_of_mem_crossedRods (aVec fVec : Fin G.K → ℝ) {m q : Fin G.K}
    {ψ ω₀ : ℝ} {U : Set ℝ}
    (hq : ∀ ω ∈ U, q ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω) :
    ContinuousOn (G.chordWeight aVec fVec m q ψ ω₀) U := by
  have hℓ := G.continuousOn_chordLength_of_mem_crossedRods hq
  rw [show G.chordWeight aVec fVec m q ψ ω₀ = fun ω ↦
    fVec q * (1 - Real.exp (-aVec q * G.chordLength q (G.tangencyPoint m ψ ω₀) ω)) / aVec q from
      funext fun _ ↦ rfl]
  exact (continuousOn_const.mul (continuousOn_const.sub
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hℓ)))).div_const (aVec q)

/-- Continuity of `accumAtten` on any set $U$ where $\mathcal{C}(y_\tau, \omega)$ and its
entry-parameter ordering coincide with those at $\omega_0$. -/
theorem continuousOn_accumAtten_of_crossedRods_eq (a₀ : ℝ) (aVec : Fin G.K → ℝ) {m q : Fin G.K}
    {ψ ω₀ : ℝ} (hn : |G.nProjReal m ψ ω₀| = G.r) {U : Set ℝ}
    (hset : ∀ ω ∈ U,
      G.crossedRods (G.tangencyPoint m ψ ω₀) ω = G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀)
    (hord : ∀ ω ∈ U, ∀ p ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀,
      ∀ r ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀,
        G.entryParam p (G.tangencyPoint m ψ ω₀) ω₀ <
          G.entryParam r (G.tangencyPoint m ψ ω₀) ω₀ →
        G.entryParam p (G.tangencyPoint m ψ ω₀) ω <
          G.entryParam r (G.tangencyPoint m ψ ω₀) ω)
    (hq₀ : q ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀) :
    ContinuousOn (G.accumAtten a₀ aVec m q ψ ω₀) U := by
  let y := G.tangencyPoint m ψ ω₀
  let S₀ := (G.crossedRodsFinset y ω₀).filter (fun j ↦ G.entryParam j y ω₀ < G.entryParam q y ω₀)
  have heq_on : Set.EqOn (G.accumAtten a₀ aVec m q ψ ω₀)
      (fun ω ↦ a₀ * G.entryParam q y ω + (aVec m - a₀) * G.selfChordLen m ψ ω₀ ω +
        ∑ j ∈ S₀, (aVec j - a₀) * G.chordLength j y ω) U := by
    intro ω hω
    have hq_ω : q ∈ G.crossedRods y ω := (hset ω hω).symm ▸ hq₀
    rw [G.accumAtten_eq_moderator_add_rods a₀ aVec hn hq_ω]
    congr 1
    have hfilt : (G.crossedRodsFinset y ω).filter
        (fun j ↦ G.entryParam j y ω < G.entryParam q y ω) = S₀ := by
      ext j
      simp only [S₀, Finset.mem_filter, G.mem_crossedRodsFinset_iff]
      rw [hset ω hω]
      refine and_congr_right fun hj₀ ↦ ?_
      by_cases hjq : j = q
      · subst hjq; simp
      · rcases lt_or_gt_of_ne (G.entryParam_ne_of_ne hjq hj₀ hq₀) with hlt | hgt
        · exact iff_of_true (hord ω hω j hj₀ q hq₀ hlt) hlt
        · exact iff_of_false (hord ω hω q hq₀ j hj₀ hgt).not_gt hgt.not_gt
    rw [hfilt]
  refine ContinuousOn.congr ?_ heq_on
  have hd_cont := G.continuousOn_entryParam_of_mem_crossedRods
    (y := y) (U := U) fun ω hω ↦ (hset ω hω).symm ▸ hq₀
  have hself_cont := (G.continuous_selfChordLen m ψ ω₀).continuousOn (s := U)
  have hsum_cont : ContinuousOn (fun ω ↦ ∑ j ∈ S₀, (aVec j - a₀) * G.chordLength j y ω) U :=
    continuousOn_finset_sum_fun S₀ fun j hj ↦ continuousOn_const.mul
      (G.continuousOn_chordLength_of_mem_crossedRods fun ω hω ↦
        (hset ω hω).symm ▸ (G.mem_crossedRodsFinset_iff y ω₀ j).mp (Finset.mem_filter.mp hj).1)
  exact ((continuousOn_const.mul hd_cont).add (continuousOn_const.mul hself_cont)).add hsum_cont

/-- Local angular constancy, continuity, and tangential trace evaluation (`cor:u_tan_value`)
at a simple tangency $\tau = (\psi, \omega_0) \in \mathcal{S}_m$. -/
theorem exists_open_interval_tangentialTrace (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m) :
    ∃ η : ℝ, 0 < η ∧
      (∀ ω ∈ Set.Ioo (ω₀ - η) (ω₀ + η),
        G.crossedRods (G.tangencyPoint m ψ ω₀) ω =
          G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀ ∧
        G.orderedCrossedRods (G.tangencyPoint m ψ ω₀) ω =
          G.orderedCrossedRods (G.tangencyPoint m ψ ω₀) ω₀) ∧
      (∀ q ∈ G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀,
        ContinuousOn (fun ω ↦ G.entryParam q (G.tangencyPoint m ψ ω₀) ω)
          (Set.Ioo (ω₀ - η) (ω₀ + η)) ∧
        ContinuousOn (fun ω ↦ G.chordLength q (G.tangencyPoint m ψ ω₀) ω)
          (Set.Ioo (ω₀ - η) (ω₀ + η)) ∧
        ContinuousOn (G.accumAtten X.a₀ aVec m q ψ ω₀) (Set.Ioo (ω₀ - η) (ω₀ + η)) ∧
        ContinuousOn (G.chordWeight aVec fVec m q ψ ω₀) (Set.Ioo (ω₀ - η) (ω₀ + η))) ∧
      ContinuousOn (G.selfChordLen m ψ ω₀) (Set.Ioo (ω₀ - η) (ω₀ + η)) ∧
      G.selfChordLen m ψ ω₀ ω₀ = 0 ∧
      ContinuousOn (fun ω ↦ transportBackward (G.attenuationFn X.a₀ aVec) (G.sourceFn fVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω)) (Set.Ioo (ω₀ - η) (ω₀ + η)) ∧
      G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ =
        ∑ q ∈ G.crossedRodsFinset (G.tangencyPoint m ψ ω₀) ω₀,
          G.chordWeight aVec fVec m q ψ ω₀ ω₀ *
            Real.exp (-G.accumAtten X.a₀ aVec m q ψ ω₀ ω₀) := by
  obtain ⟨η, hη, hU⟩ := G.exists_open_interval_crossedRods_eq hτ
  have hn := (G.coe_mem_tangencySet_iff m ψ ω₀).mp
    (G.simpleTangencySet_subset_tangencySet m hτ) |>.1
  let U := Set.Ioo (ω₀ - η) (ω₀ + η)
  let y := G.tangencyPoint m ψ ω₀
  have hset : ∀ ω ∈ U, G.crossedRods y ω = G.crossedRods y ω₀ := fun ω hω ↦ (hU ω hω).1
  have hord : ∀ ω ∈ U, ∀ p ∈ G.crossedRods y ω₀, ∀ q ∈ G.crossedRods y ω₀,
      G.entryParam p y ω₀ < G.entryParam q y ω₀ →
      G.entryParam p y ω < G.entryParam q y ω := fun ω hω ↦ (hU ω hω).2.2
  have hcont_q : ∀ q ∈ G.crossedRods y ω₀,
      ContinuousOn (fun ω ↦ G.entryParam q y ω) U ∧
      ContinuousOn (fun ω ↦ G.chordLength q y ω) U ∧
      ContinuousOn (G.accumAtten X.a₀ aVec m q ψ ω₀) U ∧
      ContinuousOn (G.chordWeight aVec fVec m q ψ ω₀) U := fun q hq₀ ↦
    ⟨G.continuousOn_entryParam_of_mem_crossedRods fun ω hω ↦ (hset ω hω).symm ▸ hq₀,
     G.continuousOn_chordLength_of_mem_crossedRods fun ω hω ↦ (hset ω hω).symm ▸ hq₀,
     G.continuousOn_accumAtten_of_crossedRods_eq X.a₀ aVec hn hset hord hq₀,
     G.continuousOn_chordWeight_of_mem_crossedRods aVec fVec fun ω hω ↦ (hset ω hω).symm ▸ hq₀⟩
  have hself_cont : ContinuousOn (G.selfChordLen m ψ ω₀) U :=
    (G.continuous_selfChordLen m ψ ω₀).continuousOn
  have hu_eq : Set.EqOn
      (fun ω ↦ transportBackward (G.attenuationFn X.a₀ aVec) (G.sourceFn fVec) y (dirVec ω))
      (fun ω ↦ fVec m * (1 - Real.exp (-aVec m * G.selfChordLen m ψ ω₀ ω)) / aVec m +
        ∑ q ∈ G.crossedRodsFinset y ω₀,
          G.chordWeight aVec fVec m q ψ ω₀ ω *
            Real.exp (-G.accumAtten X.a₀ aVec m q ψ ω₀ ω)) U := by
    intro ω hω
    have hfin_eq : G.crossedRodsFinset y ω = G.crossedRodsFinset y ω₀ := by
      ext q; simp only [G.mem_crossedRodsFinset_iff, hset ω hω]
    dsimp only
    rw [G.transportBackward_tangencyPoint_eq_sum X hp hn ω, hfin_eq]
  have hu_cont : ContinuousOn
      (fun ω ↦ transportBackward (G.attenuationFn X.a₀ aVec) (G.sourceFn fVec) y (dirVec ω)) U := by
    refine ContinuousOn.congr ?_ hu_eq
    have h1 : ContinuousOn
        (fun ω ↦ fVec m * (1 - Real.exp (-aVec m * G.selfChordLen m ψ ω₀ ω)) / aVec m) U :=
      (continuousOn_const.mul (continuousOn_const.sub
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hself_cont)))).div_const _
    have h2 : ContinuousOn (fun ω ↦ ∑ q ∈ G.crossedRodsFinset y ω₀,
        G.chordWeight aVec fVec m q ψ ω₀ ω *
          Real.exp (-G.accumAtten X.a₀ aVec m q ψ ω₀ ω)) U :=
      continuousOn_finset_sum_fun _ fun q hq ↦ by
        have hq₀ := (G.mem_crossedRodsFinset_iff y ω₀ q).mp hq
        exact (hcont_q q hq₀).2.2.2.mul
          (Real.continuous_exp.comp_continuousOn (hcont_q q hq₀).2.2.1.neg)
    exact h1.add h2
  exact ⟨η, hη, fun ω hω ↦ ⟨(hU ω hω).1, (hU ω hω).2.1⟩, hcont_q, hself_cont,
    G.selfChordLen_self m ψ ω₀, hu_cont, G.tangentialTrace_eq_sum X hp hn⟩

private lemma sourceFn_nonneg_of_mem_coeffSet (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ G.sourceFn fVec z := by
  by_cases hex : ∃ j : Fin G.K, z ∈ G.rodBall j
  · obtain ⟨j, hj⟩ := hex; rw [G.sourceFn_of_mem_rodBall fVec hj]; exact X.fVec_nonneg hp j
  · push Not at hex; rw [G.sourceFn_of_notMem_rodBall fVec hex]

private lemma attenuationFn_nonneg_of_mem_coeffSet (X : ParameterBox G)
    {aVec fVec : Fin G.K → ℝ} (hp : (aVec, fVec) ∈ X.coeffSet) (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ G.attenuationFn X.a₀ aVec z := by
  by_cases hm : z ∈ G.moderatorRegion
  · rw [G.attenuationFn_of_mem_moderatorRegion X.a₀ aVec hm]; exact X.a₀_pos.le
  · rw [attenuationFn_apply, Set.indicator_of_notMem hm, zero_add, ← G.sourceFn_apply]
    by_cases hex : ∃ j : Fin G.K, z ∈ G.rodBall j
    · obtain ⟨j, hj⟩ := hex; rw [G.sourceFn_of_mem_rodBall aVec hj]; exact (X.aVec_pos hp j).le
    · push Not at hex; rw [G.sourceFn_of_notMem_rodBall aVec hex]

private lemma sourceFn_le_div_mul_attenuationFn (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) (z : EuclideanSpace ℝ (Fin 2)) :
    G.sourceFn fVec z ≤ (X.fMax / X.aMin) * G.attenuationFn X.a₀ aVec z := by
  have hfMax_nn : 0 ≤ X.fMax := X.fMin_nonneg.trans X.fMin_le_fMax
  by_cases hex : ∃ j : Fin G.K, z ∈ G.rodBall j
  · obtain ⟨j, hj⟩ := hex
    have hpj := (X.mem_coeffSet_iff (aVec, fVec)).mp hp j
    rw [G.sourceFn_of_mem_rodBall fVec hj, G.attenuationFn_of_mem_rodBall X.a₀ aVec hj]
    calc fVec j ≤ X.fMax := hpj.2.2
      _ = (X.fMax / X.aMin) * X.aMin := by field_simp [X.aMin_pos.ne']
      _ ≤ (X.fMax / X.aMin) * aVec j :=
          mul_le_mul_of_nonneg_left hpj.1.1 (div_nonneg hfMax_nn X.aMin_pos.le)
  · push Not at hex
    rw [G.sourceFn_of_notMem_rodBall fVec hex]
    exact mul_nonneg (div_nonneg hfMax_nn X.aMin_pos.le)
      (G.attenuationFn_nonneg_of_mem_coeffSet X hp z)

/-- Uniform a priori bound $0 \le u(y, \theta) \le f_{\max} / a_{\min}$ (`eq:u_tan_uniform_bound`)
for the backward transport solution associated with any admissible pair in $X$. -/
theorem transportBackward_mem_Icc (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) (y θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ transportBackward (G.attenuationFn X.a₀ aVec) (G.sourceFn fVec) y θ ∧
      transportBackward (G.attenuationFn X.a₀ aVec) (G.sourceFn fVec) y θ ≤
        X.fMax / X.aMin := by
  refine transportBackward_le_div X.aMin_pos (X.fMin_nonneg.trans X.fMin_le_fMax)
    (fun s _ ↦ G.sourceFn_nonneg_of_mem_coeffSet X hp _)
    (fun s _ ↦ G.sourceFn_le_div_mul_attenuationFn X hp _) (fun T hT ↦ ?_)
  have hm : Measurable (fun s : ℝ ↦ G.attenuationFn X.a₀ aVec (y - s • θ)) :=
    (G.measurable_attenuationFn X.a₀ aVec).comp
      (continuous_const.sub (continuous_id.smul continuous_const)).measurable
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
  exact (integrableOn_const (C := max ‖X.a₀‖ ‖aVec‖)
    (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ G.norm_attenuationFn_le X.a₀ aVec _)

/-- Uniform a priori bound $0 \le u_{\mathrm{tan}}[a, f](y_\tau, \theta_\tau) \le
f_{\max} / a_{\min}$ for the tangential trace. -/
theorem tangentialTrace_mem_Icc (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) (m : Fin G.K) (ψ ω₀ : ℝ) :
    0 ≤ G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ ∧
      G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ ≤ X.fMax / X.aMin := by
  rw [tangentialTrace_apply]
  exact G.transportBackward_mem_Icc X hp (G.tangencyPoint m ψ ω₀) (dirVec ω₀)

end RodGeometry
end TransportChordSumAndTrace

section RayMeasurementAndWitness

namespace RodGeometry
variable (G : RodGeometry)

/-- Boundary attenuated X-ray measurement $R_a f(\psi, \omega) := R_a f(x(\psi), \theta(\omega))$
evaluated at real angles $(\psi, \omega) \in \mathbb{R}^2$. -/
noncomputable def rayTransform (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (ψ ω : ℝ) : ℝ :=
  attenuatedXRayTransform (G.attenuationFn a₀ aVec) (G.sourceFn fVec) (G.outerPt ψ) (dirVec ω)

/-- Function-level unfolding of `RodGeometry.rayTransform`. -/
theorem rayTransform_def (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) :
    G.rayTransform a₀ aVec fVec = fun ψ ω ↦
      attenuatedXRayTransform (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
        (G.outerPt ψ) (dirVec ω) := by rfl

/-- Pointwise evaluation of `RodGeometry.rayTransform`. -/
@[simp, grind =]
theorem rayTransform_apply (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (ψ ω : ℝ) :
    G.rayTransform a₀ aVec fVec ψ ω =
      attenuatedXRayTransform (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
        (G.outerPt ψ) (dirVec ω) := by rfl

/-- Periodicity of `RodGeometry.rayTransform` in $\psi$. -/
theorem rayTransform_add_two_pi_left (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (ψ ω : ℝ) :
    G.rayTransform a₀ aVec fVec (ψ + 2 * Real.pi) ω = G.rayTransform a₀ aVec fVec ψ ω := by
  rw [rayTransform_apply, rayTransform_apply, G.outerPt_add_two_pi]

/-- Periodicity of `RodGeometry.rayTransform` in $\omega$. -/
theorem rayTransform_add_two_pi_right (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (ψ ω : ℝ) :
    G.rayTransform a₀ aVec fVec ψ (ω + 2 * Real.pi) = G.rayTransform a₀ aVec fVec ψ ω := by
  rw [rayTransform_apply, rayTransform_apply, dirVec_add_two_pi]

/-- Equality $R_a f(\psi, \omega) = u(x(\psi), \theta(\omega))$ for outward-pointing rays
$\langle x(\psi), \theta(\omega) \rangle \ge 0$. -/
theorem rayTransform_eq_transportBackward_of_nonneg (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ)
    {ψ ω : ℝ} (hinner : 0 ≤ ⟪G.outerPt ψ, dirVec ω⟫_ℝ) :
    G.rayTransform a₀ aVec fVec ψ ω =
      transportBackward (G.attenuationFn a₀ aVec) (G.sourceFn fVec) (G.outerPt ψ) (dirVec ω) :=
  G.attenuatedXRayTransform_outerPt_eq_transportBackward a₀ aVec fVec hinner (norm_dirVec ω)

/-- Torus lift of `RodGeometry.rayTransform` on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def circleRayTransform (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  attenuatedXRayTransform (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
    (G.circleOuterPt τ.1) (circleDir τ.2)

/-- Function-level unfolding of `RodGeometry.circleRayTransform`. -/
theorem circleRayTransform_def (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) :
    G.circleRayTransform a₀ aVec fVec = fun τ ↦
      attenuatedXRayTransform (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
        (G.circleOuterPt τ.1) (circleDir τ.2) := by rfl

/-- Pointwise evaluation of `RodGeometry.circleRayTransform`. -/
theorem circleRayTransform_apply (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    G.circleRayTransform a₀ aVec fVec τ =
      attenuatedXRayTransform (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
        (G.circleOuterPt τ.1) (circleDir τ.2) := by rfl

/-- Evaluation of `RodGeometry.circleRayTransform` on real angle representatives. -/
@[simp, grind =]
theorem circleRayTransform_coe (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (ψ ω : ℝ) :
    G.circleRayTransform a₀ aVec fVec
        ((ψ : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) =
      G.rayTransform a₀ aVec fVec ψ ω := by
  rw [circleRayTransform_apply, G.circleOuterPt_coe, circleDir_coe, rayTransform_apply]

end RodGeometry

end RayMeasurementAndWitness

end Papers.arxiv_2610_26276
