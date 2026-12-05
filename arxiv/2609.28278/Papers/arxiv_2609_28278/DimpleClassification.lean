module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.ConstrainedVariation
public import Papers.arxiv_2609_28278.IsothermalBranching

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classification of the Logarithmic Dimple (Theorem 3.1) and Pole/Gauss--Bonnet Synthesis

Main synthesis theorem (Theorem 3.1, `\label{thm:main}`, lines 457–466) together with the
ambient-vector opposite-pole force cancellation remark (Section 2.4, line 293) and the
multiplicity-one specialization of the generalized Gauss--Bonnet formula (Section 3.4,
`\eqref{eq:branchedGB}`, lines 477–481) for Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood
Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Opposite-pole ambient vector cancellation with nonzero local residues**:
  `ambient_pole_cancellation_zero_local_nonzero`.
- **Zero branch correction in generalized Gauss--Bonnet**:
  `branchedGaussBonnet_rhs_noo_eq`.
- **Theorem 3.1 (`\label{thm:main}`, Classification of the logarithmic dimple)**:
  `classification_of_logarithmic_dimple`, `nonvacuity_classification_of_logarithmic_dimple`.

## Source correspondence

- Section 2.4 (`\eqref{eq:variationresidue}`, `\eqref{eq:force}`, line 293):
  `ambient_pole_cancellation_zero_local_nonzero`.
- Section 3.3 (Theorem 3.1, `\label{thm:main}`, lines 457–466):
  `classification_of_logarithmic_dimple`.
- Section 3.4 (`\eqref{eq:branchedGB}`, lines 477–481):
  `branchedGaussBonnet_rhs_noo_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Private analytic and geometric helpers -/

private lemma abs_nooQ_lt_one_of_sin_cos {c₀ ρB R : ℝ} {ψ : ℝ → ℝ}
    (hsin : ∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ)
    (hcos : ∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ)) :
    ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1 := by
  intro ρ hρ
  have h1 := Real.sin_sq_add_cos_sq (ψ ρ)
  have hcos2 : 0 < Real.cos (ψ ρ) ^ 2 := sq_pos_of_pos (hcos ρ hρ)
  have hq2 : nooQ c₀ ρB ρ ^ 2 < 1 ^ 2 := by
    rw [one_pow, ← hsin ρ hρ]
    linarith
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hq2 zero_le_one)

private lemma continuousOn_fderiv_nooGraphImmersion {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ContinuousOn (fderiv ℝ (nooGraphImmersion c₀ ρB z₀)) (Metric.ball (0 : Plane2) R) := by
  have hX1 := contDiffOn_one_nooGraphImmersion (z₀ := z₀) hρB hq
  intro x hx
  have hcd := (hX1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 0) (by norm_num)
  exact hcd.continuousAt.continuousWithinAt

private lemma continuousOn_cross_nooGraphImmersion {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ContinuousOn (fun x : Plane2 ↦
      space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1)))
      (Metric.ball (0 : Plane2) R) := by
  have hfd := continuousOn_fderiv_nooGraphImmersion (z₀ := z₀) hρB hq
  have hd0 : ContinuousOn (fun x : Plane2 ↦
      fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0)) (Metric.ball (0 : Plane2) R) :=
    hfd.clm_apply continuousOn_const
  have hd1 : ContinuousOn (fun x : Plane2 ↦
      fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1)) (Metric.ball (0 : Plane2) R) :=
    hfd.clm_apply continuousOn_const
  have hcoord : ∀ (f : Plane2 → Space3) (k : Fin 3),
      ContinuousOn f (Metric.ball (0 : Plane2) R) →
      ContinuousOn (fun x ↦ f x k) (Metric.ball (0 : Plane2) R) := fun f k hf ↦ by
    let p : Space3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    exact p.continuous.comp_continuousOn hf
  have hc00 := hcoord _ 0 hd0
  have hc01 := hcoord _ 1 hd0
  have hc02 := hcoord _ 2 hd0
  have hc10 := hcoord _ 0 hd1
  have hc11 := hcoord _ 1 hd1
  have hc12 := hcoord _ 2 hd1
  have hfun : (fun x : Plane2 ↦
      space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1))) =
      fun x : Plane2 ↦
        ((fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0) 1 *
            fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1) 2 -
          fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0) 2 *
            fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1) 1) •
          space3Vec 1 0 0 +
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0) 2 *
            fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1) 0 -
          fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0) 0 *
            fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1) 2) •
          space3Vec 0 1 0) +
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0) 0 *
            fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1) 1 -
          fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0) 1 *
            fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1) 0) •
          space3Vec 0 0 1 := by
    ext x c
    fin_cases c <;> simp [space3Cross_def]
  rw [hfun]
  exact (((((hc01.mul hc12).sub (hc02.mul hc11)).smul continuousOn_const).add
    (((hc02.mul hc10).sub (hc00.mul hc12)).smul continuousOn_const)).add
    (((hc00.mul hc11).sub (hc01.mul hc10)).smul continuousOn_const))

private lemma integrableOn_areaDensity_noo_ball {c₀ ρB z₀ R r₁ : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (hr₁R : r₁ < R) :
    IntegrableOn (areaDensity (nooGraphImmersion c₀ ρB z₀)) (Metric.ball (0 : Plane2) r₁) := by
  have hcont : ContinuousOn (areaDensity (nooGraphImmersion c₀ ρB z₀))
      (Metric.ball (0 : Plane2) R) := by
    have hfun : areaDensity (nooGraphImmersion c₀ ρB z₀) = fun x : Plane2 ↦
        ‖space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
          (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1))‖ :=
      funext (areaDensity_def (nooGraphImmersion c₀ ρB z₀))
    rw [hfun]
    exact (continuousOn_cross_nooGraphImmersion (z₀ := z₀) hρB hq).norm
  exact ((hcont.mono (Metric.closedBall_subset_ball hr₁R)).integrableOn_compact
    (isCompact_closedBall 0 r₁)).mono_set Metric.ball_subset_closedBall

private lemma integrableOn_orientedVolume_noo_ball {c₀ ρB z₀ R r₁ : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (hr₁R : r₁ < R) :
    IntegrableOn (fun x ↦
      inner ℝ (nooGraphImmersion c₀ ρB z₀ x)
        (space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
          (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1))))
      (Metric.ball (0 : Plane2) r₁) := by
  have hX_cont := (contDiffOn_one_nooGraphImmersion (z₀ := z₀) hρB hq).continuousOn
  have hc_cont := continuousOn_cross_nooGraphImmersion (z₀ := z₀) hρB hq
  have hcont : ContinuousOn (fun x ↦
      inner ℝ (nooGraphImmersion c₀ ρB z₀ x)
        (space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
          (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1))))
      (Metric.ball (0 : Plane2) R) := hX_cont.inner hc_cont
  exact ((hcont.mono (Metric.closedBall_subset_ball hr₁R)).integrableOn_compact
    (isCompact_closedBall 0 r₁)).mono_set Metric.ball_subset_closedBall

private lemma cos_psi_eq_nooCosPsi {c₀ ρB R : ℝ} {ψ : ℝ → ℝ}
    (hsin : ∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ)
    (hcos : ∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ)) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) :
    Real.cos (ψ ρ) = nooCosPsi c₀ ρB ρ := by
  have h1 := Real.sin_sq_add_cos_sq (ψ ρ)
  have hsq : Real.cos (ψ ρ) ^ 2 = 1 - nooQ c₀ ρB ρ ^ 2 := by
    rw [← hsin ρ hρ]
    linarith
  rw [nooCosPsi_def, ← hsq, Real.sqrt_sq (hcos ρ hρ).le]

private lemma meridionalCurvature_eq_of_continuousOn {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ioo 0 R))
    (hsin : ∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ)
    (hcos : ∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ))
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) :
    ∀ ρ ∈ Ioo 0 R,
      axisymMeridionalCurvature ψ ρ = axisymMeridionalCurvature (nooPsi c₀ ρB) ρ := by
  intro ρ hρ
  let θ : ℝ → ℝ := fun t ↦ ψ t - nooPsi c₀ ρB t
  have hθ_cos : ∀ t ∈ Ioo 0 R, Real.cos (θ t) = 1 := by
    intro t ht
    have hcos_t := cos_psi_eq_nooCosPsi hsin hcos ht
    have hnoo_cos : Real.cos (nooPsi c₀ ρB t) = nooCosPsi c₀ ρB t := cos_nooPsi
    have hnoo_sin : Real.sin (nooPsi c₀ ρB t) = nooQ c₀ ρB t := sin_nooPsi (hq t ht).le
    dsimp only [θ]
    rw [Real.cos_sub, hcos_t, hnoo_cos, hsin t ht, hnoo_sin, nooCosPsi_def]
    have hsq_nn : 0 ≤ 1 - nooQ c₀ ρB t ^ 2 := by
      have htq := abs_lt.mp (hq t ht)
      nlinarith
    rw [← sq, Real.sq_sqrt hsq_nn]
    ring
  have hθ_sin : ∀ t ∈ Ioo 0 R, Real.sin (θ t) = 0 := by
    intro t ht
    have h1 := Real.sin_sq_add_cos_sq (θ t)
    rw [hθ_cos t ht, one_pow] at h1
    exact sq_eq_zero_iff.mp (by linarith)
  have hnoo_cont : ContinuousAt (nooPsi c₀ ρB) ρ := by
    have hq_cont : ContinuousAt (nooQ c₀ ρB) ρ := (continuous_nooQ c₀ hρB).continuousAt
    have hfun : nooPsi c₀ ρB = fun t ↦ Real.arcsin (nooQ c₀ ρB t) :=
      funext (nooPsi_def c₀ ρB)
    rw [hfun]
    exact Real.continuous_arcsin.continuousAt.comp hq_cont
  have hθ_cont : ContinuousAt θ ρ :=
    (hψ.continuousAt (isOpen_Ioo.mem_nhds hρ)).sub hnoo_cont
  have hθ_ball : ∀ᶠ t in 𝓝 ρ, |θ t - θ ρ| < 1 := by
    have hnh := hθ_cont.tendsto.eventually (Metric.ball_mem_nhds (θ ρ) zero_lt_one)
    filter_upwards [hnh] with t ht
    rwa [Real.dist_eq] at ht
  have hψ_ev : ψ =ᶠ[𝓝 ρ] fun t ↦ nooPsi c₀ ρB t + θ ρ := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ, hθ_ball] with t ht hbd
    have hsin_sub : Real.sin (θ t - θ ρ) = 0 := by
      rw [Real.sin_sub, hθ_sin t ht, hθ_sin ρ hρ]
      simp
    have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have harc := Real.arcsin_sin (x := θ t - θ ρ)
      (by linarith [abs_lt.mp hbd]) (by linarith [abs_lt.mp hbd])
    rw [hsin_sub, Real.arcsin_zero] at harc
    dsimp only [θ] at harc ⊢
    linarith
  have hderiv_eq : deriv ψ ρ = deriv (nooPsi c₀ ρB) ρ := by
    have h1 : deriv (fun t ↦ nooPsi c₀ ρB t + θ ρ) ρ = deriv (nooPsi c₀ ρB) ρ := by
      simp [deriv_add_const]
    rw [← h1]
    exact hψ_ev.deriv_eq
  rw [axisymMeridionalCurvature_def, axisymMeridionalCurvature_def, hderiv_eq,
    cos_psi_eq_nooCosPsi hsin hcos hρ, cos_nooPsi]

private noncomputable def rotXPi : Space3 →L[ℝ] Space3 :=
  ({ toFun := fun v ↦ space3Vec (v 0) (-v 1) (-v 2)
     map_add' := fun u v ↦ by
       ext i
       fin_cases i <;> simp [add_comm]
     map_smul' := fun r u ↦ by
       ext i
       fin_cases i <;> simp } :
     Space3 →ₗ[ℝ] Space3).toContinuousLinearMap

private lemma rotXPi_apply (v : Space3) : rotXPi v = space3Vec (v 0) (-v 1) (-v 2) := rfl

private lemma rotXPi_involution (v : Space3) : rotXPi (rotXPi v) = v := by
  ext i
  fin_cases i <;> simp [rotXPi_apply]

private lemma rotXPi_inner (u v : Space3) : inner ℝ (rotXPi u) (rotXPi v) = inner ℝ u v := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [rotXPi_apply]

private lemma rotXPi_norm (v : Space3) : ‖rotXPi v‖ = ‖v‖ := by
  have hsq : ‖rotXPi v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotXPi_inner]
  nlinarith [norm_nonneg (rotXPi v), norm_nonneg v]

private lemma rotXPi_cross (u v : Space3) :
    space3Cross (rotXPi u) (rotXPi v) = rotXPi (space3Cross u v) := by
  ext i
  fin_cases i <;> simp [rotXPi_apply, space3Cross_def] <;> ring

private lemma differentiableAt_rotXPi_comp_iff (Y : Plane2 → Space3) (x : Plane2) :
    DifferentiableAt ℝ (rotXPi ∘ Y) x ↔ DifferentiableAt ℝ Y x := by
  constructor
  · intro h
    have heq : Y = rotXPi ∘ (rotXPi ∘ Y) := funext fun y ↦ (rotXPi_involution (Y y)).symm
    rw [heq]
    exact rotXPi.differentiableAt.comp x h
  · intro h
    exact rotXPi.differentiableAt.comp x h

private lemma fderiv_rotXPi_comp (Y : Plane2 → Space3) (x : Plane2) :
    fderiv ℝ (rotXPi ∘ Y) x = rotXPi.comp (fderiv ℝ Y x) := by
  by_cases hY : DifferentiableAt ℝ Y x
  · exact (rotXPi.hasFDerivAt.comp x hY.hasFDerivAt).fderiv
  · have hnY : ¬ DifferentiableAt ℝ (rotXPi ∘ Y) x :=
      fun h ↦ hY ((differentiableAt_rotXPi_comp_iff Y x).mp h)
    rw [fderiv_zero_of_not_differentiableAt hY, fderiv_zero_of_not_differentiableAt hnY,
      ContinuousLinearMap.comp_zero]

private lemma areaDensity_rotXPi_comp (Y : Plane2 → Space3) (x : Plane2) :
    areaDensity (rotXPi ∘ Y) x = areaDensity Y x := by
  rw [areaDensity_def, areaDensity_def, fderiv_rotXPi_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, rotXPi_cross, rotXPi_norm]

private lemma unitNormal_rotXPi_comp (Y : Plane2 → Space3) (x : Plane2) :
    unitNormal (rotXPi ∘ Y) x = rotXPi (unitNormal Y x) := by
  rw [unitNormal_def, unitNormal_def, areaDensity_rotXPi_comp, fderiv_rotXPi_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rotXPi_cross, map_smul]

private lemma immersionMetric_rotXPi_comp (Y : Plane2 → Space3) (x : Plane2) :
    immersionMetric (rotXPi ∘ Y) x = immersionMetric Y x := by
  ext i j
  rw [immersionMetric_apply, immersionMetric_apply, fderiv_rotXPi_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rotXPi_inner]

private lemma secondFundMatrix_rotXPi_comp (Y : Plane2 → Space3) (x : Plane2) :
    secondFundMatrix (rotXPi ∘ Y) x = secondFundMatrix Y x := by
  ext i j
  have hfun : (fun y ↦ fderiv ℝ (rotXPi ∘ Y) y (planeBasisVec j)) =
      rotXPi ∘ fun y ↦ fderiv ℝ Y y (planeBasisVec j) :=
    funext fun y ↦ by rw [fderiv_rotXPi_comp, ContinuousLinearMap.comp_apply]; rfl
  rw [secondFundMatrix_apply, secondFundMatrix_apply, hfun, fderiv_rotXPi_comp,
    ContinuousLinearMap.comp_apply, unitNormal_rotXPi_comp, rotXPi_inner]

private lemma twoMeanCurvature_rotXPi_comp (Y : Plane2 → Space3) (x : Plane2) :
    twoMeanCurvature (rotXPi ∘ Y) x = twoMeanCurvature Y x := by
  rw [twoMeanCurvature_def, twoMeanCurvature_def, shapeMatrix_def, shapeMatrix_def,
    immersionMetric_rotXPi_comp, secondFundMatrix_rotXPi_comp]

private lemma helfrichEnergy_rotXPi_comp (κ c₀ : ℝ) (S : Set Plane2) (Y : Plane2 → Space3) :
    helfrichEnergy κ c₀ S (rotXPi ∘ Y) = helfrichEnergy κ c₀ S Y := by
  rw [helfrichEnergy_def, helfrichEnergy_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [twoMeanCurvature_rotXPi_comp, areaDensity_rotXPi_comp]

private lemma tendsto_abs_nooLog_atTop {ρB : ℝ} (hρB : 0 < ρB) :
    Tendsto (fun ρ : ℝ ↦ |nooLog ρB ρ|) (𝓝[>] 0) atTop := by
  have hbot : Tendsto (nooLog ρB) (𝓝[>] 0) atBot := by
    have hfun : nooLog ρB = fun r ↦ Real.log (r / ρB) := funext (nooLog_def ρB)
    rw [hfun]
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_inf.mpr ⟨?_, ?_⟩
    · simpa using ((continuousAt_id (x := (0 : ℝ))).div_const ρB).tendsto.mono_left
        nhdsWithin_le_nhds
    · exact tendsto_principal.mpr (eventually_nhdsWithin_of_forall fun r hr ↦ div_pos hr hρB)
  exact tendsto_abs_atBot_atTop.comp hbot

/-! ### Section 2.4: Ambient-vector pole cancellation vs. nonzero local residues -/

/-- Opposite-pole ambient cancellation with nonzero local residues (Section 2.4, line 293):
rotating the NOO dimple chart `X` by 180° (`X_bot = rotXPi ∘ X`) gives an opposite pole with
normal `n_bot = unitNormal X_bot 0 = -unitNormal X 0 = -n_top`. The ambient point-force vectors
`(4π κ c₀) • n_top` and `(4π κ c₀) • n_bot` cancel identically in `Space3`, yet each pole has
nonzero force magnitude `4π |κ| |c₀|` and a compactly supported normal variation in
`Metric.ball 0 R` detecting the nonzero local first variation `4π κ c₀ ≠ 0`. -/
theorem ambient_pole_cancellation_zero_local_nonzero {κ c₀ ρB z₀ R : ℝ}
    (hκ : κ ≠ 0) (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) (hR : 0 < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hIntCH : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S) :
    let X := nooGraphImmersion c₀ ρB z₀
    let X_bot : Plane2 → Space3 := fun x ↦ space3Vec (X x 0) (-X x 1) (-X x 2)
    let n_top := unitNormal X 0
    let n_bot := unitNormal X_bot 0
    n_bot = -n_top ∧
    (4 * Real.pi * κ * c₀) • n_top + (4 * Real.pi * κ * c₀) • n_bot = 0 ∧
    ‖(4 * Real.pi * κ * c₀) • n_top‖ = 4 * Real.pi * |κ| * |c₀| ∧
    4 * Real.pi * |κ| * |c₀| ≠ 0 ∧
    ∃ (V_top V_bot : Plane2 → Space3),
      ContDiff ℝ ∞ V_top ∧ HasCompactSupport V_top ∧ tsupport V_top ⊆ Metric.ball (0 : Plane2) R ∧
      ContDiff ℝ ∞ V_bot ∧ HasCompactSupport V_bot ∧ tsupport V_bot ⊆ Metric.ball (0 : Plane2) R ∧
      V_top 0 = n_top ∧ V_bot 0 = n_bot ∧
      4 * Real.pi * κ * c₀ ≠ 0 ∧
      HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V_top t))
        (4 * Real.pi * κ * c₀) 0 ∧
      HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X_bot V_bot t))
        (4 * Real.pi * κ * c₀) 0 := by
  intro X X_bot n_top n_bot
  have hX_bot_eq : X_bot = rotXPi ∘ X := funext fun _ ↦ rfl
  have hn_top_val : n_top = space3Vec 0 0 1 := nooGraphImmersion_unitNormal_zero c₀ hρB z₀
  have hn_bot_eq : n_bot = -n_top := by
    dsimp only [n_bot]
    rw [hX_bot_eq, unitNormal_rotXPi_comp]
    change rotXPi n_top = -n_top
    rw [hn_top_val, rotXPi_apply]
    ext i
    fin_cases i <;> simp
  have hsum0 : (4 * Real.pi * κ * c₀) • n_top + (4 * Real.pi * κ * c₀) • n_bot = 0 := by
    rw [hn_bot_eq, smul_neg, add_neg_cancel]
  have hnorm_force : ‖(4 * Real.pi * κ * c₀) • n_top‖ = 4 * Real.pi * |κ| * |c₀| := by
    have hdens : areaDensity X 0 ≠ 0 := by
      rw [nooGraphImmersion_areaDensity_zero c₀ hρB z₀]
      exact one_ne_zero
    rw [norm_smul, unitNormal_norm_eq_one hdens, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hforce_ne : 4 * Real.pi * |κ| * |c₀| ≠ 0 := by
    have : 0 < 4 * Real.pi * |κ| * |c₀| := by
      refine mul_pos (mul_pos (by positivity) (abs_pos.mpr hκ)) (abs_pos.mpr hc₀)
    exact this.ne'
  obtain ⟨V_top, hV_cd, hcV, hsuppV, hV_ev, _, _, _, hderiv_top⟩ :=
    nooGraphImmersion_not_free_critical_point (κ := κ) (z₀ := z₀) hρB hR hq hS hRS hIntCH
  let V_bot : Plane2 → Space3 := rotXPi ∘ V_top
  have hVb_cd : ContDiff ℝ ∞ V_bot := rotXPi.contDiff.comp hV_cd
  have hVb_supp : Function.support V_bot = Function.support V_top := by
    ext x
    simp only [Function.mem_support, Function.comp_apply, ne_eq, V_bot]
    constructor
    · intro h h0
      exact h (by rw [h0, map_zero])
    · intro h h0
      apply h
      have h1 := congrArg rotXPi h0
      rwa [rotXPi_involution, map_zero] at h1
  have hcVb : HasCompactSupport V_bot := by
    simp only [HasCompactSupport, tsupport, hVb_supp]
    exact hcV
  have hsuppVb : tsupport V_bot ⊆ Metric.ball (0 : Plane2) R := by
    rwa [tsupport, hVb_supp]
  have hV_0 : V_top 0 = n_top := hV_ev.self_of_nhds
  have hVb_0 : V_bot 0 = n_bot := by
    dsimp only [V_bot, Function.comp_apply, n_bot]
    rw [hV_0, hX_bot_eq, unitNormal_rotXPi_comp]
  have hres_ne : 4 * Real.pi * κ * c₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by positivity) hκ) hc₀
  have hderiv_bot : HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X_bot V_bot t))
      (4 * Real.pi * κ * c₀) 0 := by
    have hfun : (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X_bot V_bot t)) =
        fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V_top t) := by
      ext t
      have hvar : additiveVariation X_bot V_bot t = rotXPi ∘ additiveVariation X V_top t := by
        ext x c
        simp [additiveVariation_def, hX_bot_eq, V_bot, map_add, map_smul]
      rw [hvar, helfrichEnergy_rotXPi_comp]
    rwa [hfun]
  exact ⟨hn_bot_eq, hsum0, hnorm_force, hforce_ne, V_top, V_bot, hV_cd, hcV, hsuppV,
    hVb_cd, hcVb, hsuppVb, hV_0, hVb_0, hres_ne, hderiv_top, hderiv_bot⟩

/-! ### Section 3.4: Branched Gauss--Bonnet with multiplicity one -/

/-- Specialization of the branched Gauss--Bonnet identity (`\eqref{eq:branchedGB}`, lines 477–481)
when `p₀ ∈ s` is a logarithmic dimple whose isothermal conformal factor matches
`(mult p₀ - 1) log r(ρ) + w(ρ)` with `w` bounded near `0⁺` and all remaining marked points in
`s` are unbranched: `mult p₀ = 1` and `2π χ + 2π ∑_{j ∈ s} (mult j - 1) = 2π χ`. -/
theorem branchedGaussBonnet_rhs_noo_eq {ι : Type*} (s : Finset ι) (p₀ : ι) (χ : ℤ)
    (mult : ι → ℤ) (c₀ ρB C : ℝ) (hρB : 0 < ρB) (hC : 0 < C) {w : ℝ → ℝ}
    (hw_bdd : ∃ M, ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, |w ρ| ≤ M)
    (hform : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ,
      isothermalConformalFactor c₀ ρB C ρ =
        ((mult p₀ : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ) + w ρ)
    (hother : ∀ j ∈ s, j ≠ p₀ → mult j = 1) :
    mult p₀ = 1 ∧
      2 * Real.pi * (χ : ℝ) + 2 * Real.pi * ∑ j ∈ s, ((mult j : ℝ) - 1) =
        2 * Real.pi * (χ : ℝ) := by
  have hp₀ : mult p₀ = 1 := branchMultiplicity_eq_one hρB hC hw_bdd hform
  refine ⟨hp₀, branchedGaussBonnet_rhs_eq_two_pi_mul_euler s χ mult fun j hj ↦ ?_⟩
  rcases eq_or_ne j p₀ with rfl | hne
  · exact hp₀
  · exact hother j hj hne

/-! ### Section 3.3: Main Theorem (`\label{thm:main}`, Classification of the logarithmic dimple) -/

/-- Theorem 3.1 (`\label{thm:main}`, lines 457–466, **Classification of the logarithmic dimple**):
under `c₀ ≠ 0`, `ρB > 0`, `R > 0`, and any axisymmetric contour `(z, ψ)` right-continuous at `0`
solving `sin(ψ(ρ)) = c₀ ρ log(ρ / ρB)`, `cos(ψ(ρ)) > 0`, and `z'(ρ) = tan(ψ(ρ))` on `(0, R)`:
1. The profile extends across `0` as the nondegenerate `C¹` graph immersion
   `X := nooGraphImmersion c₀ ρB (z 0)`, lying in `W^{2,p}(Ω)` for every finite `1 ≤ p < ∞` and
   in `C^{1,α}(K)` for every `0 < α < 1` and compact `K ⊆ B_R`.
2. `X` is neither `C^{1,1}` nor `C²` nor `W^{2,∞}`, and its principal curvatures diverge
   logarithmically as `ρ → 0⁺`.
3. Its total squared second fundamental form and Canham--Helfrich energy are finite on every
   `B_ε` (`0 < ε < R`) and satisfy `F_CH(B_ε) → 0` as `ε → 0⁺`.
4. Its branch multiplicity is `1`: `dX(x)` has rank `2` everywhere on `B_R` and the isothermal
   conformal factor satisfies `exp(λ(ρ)) → C⁻¹ > 0` (`n = 1` in any branched expansion).
5. `eulerLagrangeCH c₀ X x = 0` classically on `B_R \ {0}`.
6. `distEulerLagrangeCH c₀ ρB (z 0) Ω = (4π c₀) • δ_0` in `𝓓'(Ω, ℝ)` for every open
   neighborhood `Ω` of `0` inside `B_R`.
7. On every open disk `S = B_{r₁}` (`0 < r₁ < R`), `X` is not a free critical point
   (`(d/dt)|_{t=0} F_CH[X + t V₀] = 4π κ c₀ ≠ 0`), area/volume Lagrange multipliers cannot cancel
   the Dirac residue, and exact area/volume-constrained rank-2 variations detect `4π κ c₀ ≠ 0`.
8. `X` is stationary for the point-forced functional with normal force coefficient `4π κ c₀`
   (uniquely characterized by `⟨F, n(0)⟩ = 4π κ c₀`), and stationary under all pinned variations
   with `V(0) = 0`. -/
theorem classification_of_logarithmic_dimple {κ c₀ ρB R : ℝ}
    (hκ : κ ≠ 0) (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) (hR : 0 < R)
    {z ψ : ℝ → ℝ}
    (hz0 : ContinuousWithinAt z (Ici 0) 0)
    (hz' : ∀ ρ ∈ Ioo 0 R, HasDerivAt z (Real.tan (ψ ρ)) ρ)
    (hsin : ∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ)
    (hcos : ∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ)) :
    let X := nooGraphImmersion c₀ ρB (z 0)
    (∀ r ∈ Ico 0 R, z r = nooHeight c₀ ρB (z 0) r) ∧
    (∀ x ∈ Metric.ball (0 : Plane2) R,
      X x = space3Vec (x 0) (x 1) (z ‖x‖) ∧ 0 < areaDensity X x) ∧
    ContDiffOn ℝ 1 X (Metric.ball (0 : Plane2) R) ∧
    (∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      ∀ (Ω : Opens Plane2), (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀ →
      ∀ (p : ℝ≥0), 1 ≤ p → [Fact (1 ≤ (p : ℝ≥0∞))] → ∀ k : Fin 3,
        ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
          TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω] fun x : Plane2 ↦ X x k) ∧
    (∀ (α : ℝ≥0), 0 < α → α < 1 →
      ∀ (K : Set Plane2), IsCompact K → K ⊆ Metric.ball (0 : Plane2) R →
        ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ X) K) ∧
    (∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      ¬ ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ X) (Metric.ball (0 : Plane2) r₀)) ∧
    (¬ ContDiffAt ℝ 2 X (0 : Plane2)) ∧
    (∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      ¬ ∀ i j : Fin 2, MemLp
        (fun x : Plane2 ↦ if x = 0 then 0
          else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB (z 0)) y
            (planeBasisVec j)) x (planeBasisVec i))
        ⊤ (volume.restrict (Metric.ball (0 : Plane2) r₀))) ∧
    (∀ ρ ∈ Ioo 0 R,
      axisymMeridionalCurvature (nooPsi c₀ ρB) ρ = c₀ * (nooLog ρB ρ + 1) ∧
      axisymParallelCurvature ψ ρ = c₀ * nooLog ρB ρ) ∧
    (Tendsto (fun ρ ↦ |axisymMeridionalCurvature (nooPsi c₀ ρB) ρ|) (𝓝[>] 0) atTop ∧
      Tendsto (fun ρ ↦ |axisymParallelCurvature ψ ρ|) (𝓝[>] 0) atTop) ∧
    (ContinuousOn ψ (Ioo 0 R) →
      (∀ ρ ∈ Ioo 0 R, axisymMeridionalCurvature ψ ρ = c₀ * (nooLog ρB ρ + 1)) ∧
      Tendsto (fun ρ ↦ |axisymMeridionalCurvature ψ ρ|) (𝓝[>] 0) atTop) ∧
    (∀ ε : ℝ, 0 < ε → ε < R →
      IntegrableOn (fun x : Plane2 ↦ secondFundNormSq X x * areaDensity X x)
        (Metric.ball (0 : Plane2) ε) ∧
      ∫ x in Metric.ball (0 : Plane2) ε, secondFundNormSq X x * areaDensity X x =
        nooLocalCurvatureIntegral c₀ ρB ε) ∧
    (∀ ε : ℝ, 0 < ε → ε < R →
      IntegrableOn (fun x : Plane2 ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x)
        (Metric.ball (0 : Plane2) ε) ∧
      helfrichEnergy κ c₀ (Metric.ball (0 : Plane2) ε) X =
        nooLocalHelfrichEnergy κ c₀ ρB ε) ∧
    Tendsto (fun ε : ℝ ↦ helfrichEnergy κ c₀ (Metric.ball (0 : Plane2) ε) X) (𝓝[>] 0) (𝓝 0) ∧
    (∀ x ∈ Metric.ball (0 : Plane2) R,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap) = 2) ∧
    (∀ C : ℝ, 0 < C →
      Tendsto (fun ρ ↦ Real.exp (isothermalConformalFactor c₀ ρB C ρ)) (𝓝[>] 0) (𝓝 C⁻¹) ∧
      ∀ (n : ℕ) (w : ℝ → ℝ),
        (∃ M, ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, |w ρ| ≤ M) →
        (∃ δ > 0, ∀ ρ ∈ Ioo 0 δ,
          isothermalConformalFactor c₀ ρB C ρ =
            ((n : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ) + w ρ) →
        n = 1) ∧
    (∀ x ∈ Metric.ball (0 : Plane2) R \ {0}, eulerLagrangeCH c₀ X x = 0) ∧
    (∀ Ω : Opens Plane2, (0 : Plane2) ∈ Ω → (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R →
      distEulerLagrangeCH c₀ ρB (z 0) Ω = (4 * Real.pi * c₀) • Distribution.delta 0) ∧
    (∀ Ω : Opens Plane2, (0 : Plane2) ∈ Ω → (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R →
      ∀ lam p : ℝ,
        κ • distEulerLagrangeCH c₀ ρB (z 0) Ω +
          (-2 * lam) • Distribution.ofFun Ω (meanCurvature X) (nooAreaMeasure c₀ ρB Ω) ⊤ +
          p • Distribution.ofFun Ω (fun _ ↦ (1 : ℝ)) (nooAreaMeasure c₀ ρB Ω) ⊤ ≠ 0) ∧
    (∀ r₁ ∈ Ioo 0 R,
      let S := Metric.ball (0 : Plane2) r₁
      4 * Real.pi * κ * c₀ ≠ 0 ∧
      (∃ V₀ : Plane2 → Space3,
        ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ tsupport V₀ ⊆ Metric.ball (0 : Plane2) r₁ ∧
        inner ℝ (V₀ 0) (unitNormal X 0) = 1 ∧
        HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V₀ t))
          (4 * Real.pi * κ * c₀) 0) ∧
      (∃ (V₀ V₁ V₂ : Plane2 → Space3) (a b : ℝ → ℝ) (Vinit : Plane2 → Space3),
        ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ tsupport V₀ ⊆ Metric.ball (0 : Plane2) r₁ ∧
        ContDiff ℝ 2 V₁ ∧ HasCompactSupport V₁ ∧
        tsupport V₁ ⊆ Metric.ball (0 : Plane2) r₁ \ {0} ∧
        ContDiff ℝ 2 V₂ ∧ HasCompactSupport V₂ ∧
        tsupport V₂ ⊆ Metric.ball (0 : Plane2) r₁ \ {0} ∧
        (constraintMatrix S X V₁ V₂).det ≠ 0 ∧
        Disjoint (tsupport V₀) (tsupport V₁ ∪ tsupport V₂) ∧
        a 0 = 0 ∧ b 0 = 0 ∧ DifferentiableAt ℝ a 0 ∧ DifferentiableAt ℝ b 0 ∧
        Vinit = (fun x ↦ V₀ x + deriv a 0 • V₁ x + deriv b 0 • V₂ x) ∧
        (∀ x : Plane2, HasDerivAt (fun t ↦ threeParamVariation X V₀ V₁ V₂ t (a t) (b t) x)
          (Vinit x) 0) ∧
        inner ℝ (Vinit 0) (unitNormal X 0) = 1 ∧
        (∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
          surfaceArea S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = surfaceArea S X ∧
          orientedVolume S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = orientedVolume S X) ∧
        HasDerivAt
          (fun t ↦ helfrichEnergy κ c₀ S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)))
          (4 * Real.pi * κ * c₀) 0) ∧
      (let F := (4 * Real.pi * κ * c₀) • unitNormal X 0
      (∀ {V : Plane2 → Space3}, ContDiff ℝ 2 V → HasCompactSupport V →
        tsupport V ⊆ Metric.ball (0 : Plane2) r₁ →
        HasDerivAt (fun t ↦ forcedHelfrichEnergy κ c₀ F S (additiveVariation X V t)) 0 0) ∧
      (∀ (F' : Space3) {η₀ : ℝ} {V : Plane2 → Space3}, η₀ ≠ 0 →
        ContDiff ℝ 2 V → HasCompactSupport V → tsupport V ⊆ Metric.ball (0 : Plane2) r₁ →
        V 0 = η₀ • unitNormal X 0 →
        (deriv (fun t ↦ forcedHelfrichEnergy κ c₀ F' S (additiveVariation X V t)) 0 = 0 ↔
          inner ℝ F' (unitNormal X 0) = 4 * Real.pi * κ * c₀))) ∧
      (∀ {V : Plane2 → Space3}, ContDiff ℝ 2 V → HasCompactSupport V →
        tsupport V ⊆ Metric.ball (0 : Plane2) r₁ → V 0 = 0 →
        HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V t)) 0 0)) := by
  intro X
  have hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1 := abs_nooQ_lt_one_of_sin_cos hsin hcos
  have hz_eq : ∀ r ∈ Ico 0 R, z r = nooHeight c₀ ρB (z 0) r :=
    eq_nooHeight_of_hasDerivAt_Ico hρB hz0 hz' hsin hcos
  have hX_graph : ∀ x ∈ Metric.ball (0 : Plane2) R,
      X x = space3Vec (x 0) (x 1) (z ‖x‖) ∧ 0 < areaDensity X x := by
    intro x hx
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hz_mem : ‖x‖ ∈ Ico 0 R := ⟨norm_nonneg x, hxR⟩
    refine ⟨?_, ?_⟩
    · dsimp only [X]
      rw [nooGraphImmersion_def, nooCartesianHeight_def, hz_eq ‖x‖ hz_mem]
    · by_cases hx0 : x = 0
      · subst hx0
        rw [nooGraphImmersion_areaDensity_zero c₀ hρB (z 0)]
        exact zero_lt_one
      · have hxp : 0 < ‖x‖ ∧ ‖x‖ < R := ⟨norm_pos_iff.mpr hx0, hxR⟩
        rw [nooGraphImmersion_areaDensity_eq hρB hq hxp]
        exact div_pos one_pos (nooCosPsi_pos_of_abs_lt_one (hq ‖x‖ hxp))
  have hX_c1 : ContDiffOn ℝ 1 X (Metric.ball (0 : Plane2) R) :=
    contDiffOn_one_nooGraphImmersion hρB hq
  have hWkp : ∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      ∀ (Ω : Opens Plane2), (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀ →
      ∀ (p : ℝ≥0), 1 ≤ p → [Fact (1 ≤ (p : ℝ≥0∞))] → ∀ k : Fin 3,
        ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
          TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω] fun x : Plane2 ↦ X x k :=
    fun r₀ hr₀ hr₀R Ω hΩ p hp _ k ↦ exists_wkp_nooGraphImmersion_coord hρB hr₀ hr₀R hq hΩ hp k
  have hHolder : ∀ (α : ℝ≥0), 0 < α → α < 1 →
      ∀ (K : Set Plane2), IsCompact K → K ⊆ Metric.ball (0 : Plane2) R →
        ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ X) K :=
    fun α hα0 hα1 K hK hKR ↦ exists_holderOnWith_fderiv_nooGraphImmersion hρB hq hα0 hα1 hK hKR
  have hNotLip : ∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      ¬ ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ X) (Metric.ball (0 : Plane2) r₀) :=
    fun r₀ hr₀ hr₀R ↦ not_lipschitzOnWith_fderiv_nooGraphImmersion hc₀ hρB hr₀ hr₀R hq
  have hNotC2 : ¬ ContDiffAt ℝ 2 X (0 : Plane2) :=
    not_contDiffAt_two_nooGraphImmersion hc₀ hρB
  have hNotW2inf : ∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      ¬ ∀ i j : Fin 2, MemLp
        (fun x : Plane2 ↦ if x = 0 then 0
          else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB (z 0)) y
            (planeBasisVec j)) x (planeBasisVec i))
        ⊤ (volume.restrict (Metric.ball (0 : Plane2) r₀)) :=
    fun r₀ hr₀ hr₀R ↦ not_memLp_top_hessian_nooCartesianHeight hc₀ hρB hr₀ hr₀R hq
  have hCurv_eq : ∀ ρ ∈ Ioo 0 R,
      axisymMeridionalCurvature (nooPsi c₀ ρB) ρ = c₀ * (nooLog ρB ρ + 1) ∧
      axisymParallelCurvature ψ ρ = c₀ * nooLog ρB ρ := by
    intro ρ hρ
    refine ⟨(noo_principalCurvatures hρB hq hρ).1, ?_⟩
    rw [axisymParallelCurvature_def, hsin ρ hρ, nooQ_def]
    field_simp [hρ.1.ne']
  have hlog_top := tendsto_abs_nooLog_atTop hρB
  have hCurv_div :
      Tendsto (fun ρ ↦ |axisymMeridionalCurvature (nooPsi c₀ ρB) ρ|) (𝓝[>] 0) atTop ∧
      Tendsto (fun ρ ↦ |axisymParallelCurvature ψ ρ|) (𝓝[>] 0) atTop := by
    have hc2_top : Tendsto (fun ρ ↦ |c₀ * nooLog ρB ρ|) (𝓝[>] 0) atTop := by
      have hm := (tendsto_const_nhds (x := |c₀|)).pos_mul_atTop (abs_pos.mpr hc₀) hlog_top
      exact hm.congr fun ρ ↦ (abs_mul c₀ (nooLog ρB ρ)).symm
    have hc1_top : Tendsto (fun ρ ↦ |c₀ * (nooLog ρB ρ + 1)|) (𝓝[>] 0) atTop := by
      have hlog1 : Tendsto (fun ρ : ℝ ↦ |nooLog ρB ρ + 1|) (𝓝[>] 0) atTop := by
        have hbot : Tendsto (fun ρ : ℝ ↦ nooLog ρB ρ + 1) (𝓝[>] 0) atBot := by
          have hfun : nooLog ρB = fun r ↦ Real.log (r / ρB) := funext (nooLog_def ρB)
          have hl : Tendsto (nooLog ρB) (𝓝[>] 0) atBot := by
            rw [hfun]
            refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_inf.mpr ⟨?_, ?_⟩)
            · simpa using ((continuousAt_id (x := (0 : ℝ))).div_const ρB).tendsto.mono_left
                nhdsWithin_le_nhds
            · exact tendsto_principal.mpr
                (eventually_nhdsWithin_of_forall fun r hr ↦ div_pos hr hρB)
          exact hl.atBot_add tendsto_const_nhds
        exact tendsto_abs_atBot_atTop.comp hbot
      have hm := (tendsto_const_nhds (x := |c₀|)).pos_mul_atTop (abs_pos.mpr hc₀) hlog1
      exact hm.congr fun ρ ↦ (abs_mul c₀ (nooLog ρB ρ + 1)).symm
    refine ⟨?_, ?_⟩
    · refine hc1_top.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
      rw [(hCurv_eq ρ hρ).1]
    · refine hc2_top.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
      rw [(hCurv_eq ρ hρ).2]
  have hCurv_psi : ContinuousOn ψ (Ioo 0 R) →
      (∀ ρ ∈ Ioo 0 R, axisymMeridionalCurvature ψ ρ = c₀ * (nooLog ρB ρ + 1)) ∧
      Tendsto (fun ρ ↦ |axisymMeridionalCurvature ψ ρ|) (𝓝[>] 0) atTop := by
    intro hψ_cont
    have heq : ∀ ρ ∈ Ioo 0 R, axisymMeridionalCurvature ψ ρ = c₀ * (nooLog ρB ρ + 1) := by
      intro ρ hρ
      rw [meridionalCurvature_eq_of_continuousOn hρB hψ_cont hsin hcos hq ρ hρ, (hCurv_eq ρ hρ).1]
    refine ⟨heq, hCurv_div.1.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
    rw [heq ρ hρ, (hCurv_eq ρ hρ).1]
  have hTotCurv : ∀ ε : ℝ, 0 < ε → ε < R →
      IntegrableOn (fun x : Plane2 ↦ secondFundNormSq X x * areaDensity X x)
        (Metric.ball (0 : Plane2) ε) ∧
      ∫ x in Metric.ball (0 : Plane2) ε, secondFundNormSq X x * areaDensity X x =
        nooLocalCurvatureIntegral c₀ ρB ε :=
    fun ε hε hεR ↦ integrableOn_and_integral_nooGraphImmersion_secondFundNormSq hρB hε hεR hq
  have hHelfrich : ∀ ε : ℝ, 0 < ε → ε < R →
      IntegrableOn (fun x : Plane2 ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x)
        (Metric.ball (0 : Plane2) ε) ∧
      helfrichEnergy κ c₀ (Metric.ball (0 : Plane2) ε) X =
        nooLocalHelfrichEnergy κ c₀ ρB ε :=
    fun ε hε hεR ↦ integrableOn_and_helfrichEnergy_nooGraphImmersion hρB hε hεR hq
  have hLim0 : Tendsto (fun ε : ℝ ↦ helfrichEnergy κ c₀ (Metric.ball (0 : Plane2) ε) X)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_helfrichEnergy_nooGraphImmersion_zero κ c₀ (z 0) hρB hR hq
  have hRank2 : ∀ x ∈ Metric.ball (0 : Plane2) R,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap) = 2 := by
    intro x hx
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact finrank_range_fderiv_nooGraphImmersion_eq_two hρB hq hxR
  have hBranch : ∀ C : ℝ, 0 < C →
      Tendsto (fun ρ ↦ Real.exp (isothermalConformalFactor c₀ ρB C ρ)) (𝓝[>] 0) (𝓝 C⁻¹) ∧
      ∀ (n : ℕ) (w : ℝ → ℝ),
        (∃ M, ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, |w ρ| ≤ M) →
        (∃ δ > 0, ∀ ρ ∈ Ioo 0 δ,
          isothermalConformalFactor c₀ ρB C ρ =
            ((n : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ) + w ρ) →
        n = 1 :=
    fun C hC ↦ ⟨tendsto_exp_isothermalConformalFactor c₀ hρB hC,
      fun _ _ hw hf ↦ branchMultiplicity_nat_eq_one hρB hC hw hf⟩
  have hPunc : ∀ x ∈ Metric.ball (0 : Plane2) R \ {0}, eulerLagrangeCH c₀ X x = 0 := by
    intro x hx
    have hxp : 0 < ‖x‖ ∧ ‖x‖ < R :=
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
    exact nooGraphImmersion_eulerLagrangeCH_eq_zero hρB hq hxp
  have hDist : ∀ Ω : Opens Plane2, (0 : Plane2) ∈ Ω →
      (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R →
      distEulerLagrangeCH c₀ ρB (z 0) Ω = (4 * Real.pi * c₀) • Distribution.delta 0 :=
    fun Ω h0 hΩ ↦ distEulerLagrangeCH_eq hρB hq h0 hΩ
  have hMult : ∀ Ω : Opens Plane2, (0 : Plane2) ∈ Ω →
      (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R →
      ∀ lam p : ℝ,
        κ • distEulerLagrangeCH c₀ ρB (z 0) Ω +
          (-2 * lam) • Distribution.ofFun Ω (meanCurvature X) (nooAreaMeasure c₀ ρB Ω) ⊤ +
          p • Distribution.ofFun Ω (fun _ ↦ (1 : ℝ)) (nooAreaMeasure c₀ ρB Ω) ⊤ ≠ 0 := by
    intro Ω h0 hΩ lam p heq
    have hkc : κ * c₀ = 0 := area_volume_multipliers_cannot_cancel_residue hρB hq h0 hΩ heq
    rcases mul_eq_zero.mp hkc with rfl | rfl
    · exact hκ rfl
    · exact hc₀ rfl
  have hVar : ∀ r₁ ∈ Ioo 0 R,
      let S := Metric.ball (0 : Plane2) r₁
      4 * Real.pi * κ * c₀ ≠ 0 ∧
      (∃ V₀ : Plane2 → Space3,
        ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ tsupport V₀ ⊆ Metric.ball (0 : Plane2) r₁ ∧
        inner ℝ (V₀ 0) (unitNormal X 0) = 1 ∧
        HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V₀ t))
          (4 * Real.pi * κ * c₀) 0) ∧
      (∃ (V₀ V₁ V₂ : Plane2 → Space3) (a b : ℝ → ℝ) (Vinit : Plane2 → Space3),
        ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ tsupport V₀ ⊆ Metric.ball (0 : Plane2) r₁ ∧
        ContDiff ℝ 2 V₁ ∧ HasCompactSupport V₁ ∧
        tsupport V₁ ⊆ Metric.ball (0 : Plane2) r₁ \ {0} ∧
        ContDiff ℝ 2 V₂ ∧ HasCompactSupport V₂ ∧
        tsupport V₂ ⊆ Metric.ball (0 : Plane2) r₁ \ {0} ∧
        (constraintMatrix S X V₁ V₂).det ≠ 0 ∧
        Disjoint (tsupport V₀) (tsupport V₁ ∪ tsupport V₂) ∧
        a 0 = 0 ∧ b 0 = 0 ∧ DifferentiableAt ℝ a 0 ∧ DifferentiableAt ℝ b 0 ∧
        Vinit = (fun x ↦ V₀ x + deriv a 0 • V₁ x + deriv b 0 • V₂ x) ∧
        (∀ x : Plane2, HasDerivAt (fun t ↦ threeParamVariation X V₀ V₁ V₂ t (a t) (b t) x)
          (Vinit x) 0) ∧
        inner ℝ (Vinit 0) (unitNormal X 0) = 1 ∧
        (∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
          surfaceArea S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = surfaceArea S X ∧
          orientedVolume S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = orientedVolume S X) ∧
        HasDerivAt
          (fun t ↦ helfrichEnergy κ c₀ S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)))
          (4 * Real.pi * κ * c₀) 0) ∧
      (let F := (4 * Real.pi * κ * c₀) • unitNormal X 0
      (∀ {V : Plane2 → Space3}, ContDiff ℝ 2 V → HasCompactSupport V →
        tsupport V ⊆ Metric.ball (0 : Plane2) r₁ →
        HasDerivAt (fun t ↦ forcedHelfrichEnergy κ c₀ F S (additiveVariation X V t)) 0 0) ∧
      (∀ (F' : Space3) {η₀ : ℝ} {V : Plane2 → Space3}, η₀ ≠ 0 →
        ContDiff ℝ 2 V → HasCompactSupport V → tsupport V ⊆ Metric.ball (0 : Plane2) r₁ →
        V 0 = η₀ • unitNormal X 0 →
        (deriv (fun t ↦ forcedHelfrichEnergy κ c₀ F' S (additiveVariation X V t)) 0 = 0 ↔
          inner ℝ F' (unitNormal X 0) = 4 * Real.pi * κ * c₀))) ∧
      (∀ {V : Plane2 → Space3}, ContDiff ℝ 2 V → HasCompactSupport V →
        tsupport V ⊆ Metric.ball (0 : Plane2) r₁ → V 0 = 0 →
        HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V t)) 0 0) := by
    intro r₁ hr₁ S
    have hq_r₁ : ∀ t ∈ Ioo 0 r₁, |nooQ c₀ ρB t| < 1 :=
      fun t ht ↦ hq t ⟨ht.1, ht.2.trans hr₁.2⟩
    have hIntCH : IntegrableOn (fun x ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) S :=
      (hHelfrich r₁ hr₁.1 hr₁.2).1
    have hIntA : IntegrableOn (areaDensity X) S :=
      integrableOn_areaDensity_noo_ball hρB hq hr₁.2
    have hIntV : IntegrableOn (fun x ↦
        inner ℝ (X x)
          (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)))) S :=
      integrableOn_orientedVolume_noo_ball hρB hq hr₁.2
    have hres_ne : 4 * Real.pi * κ * c₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) hκ) hc₀
    obtain ⟨V₀, hV₀_cd, hcV₀, hsuppV₀, _, hinner1, _, _, hfree⟩ :=
      nooGraphImmersion_not_free_critical_point (κ := κ) (z₀ := z 0) hρB hr₁.1 hq_r₁
        measurableSet_ball Subset.rfl hIntCH
    obtain ⟨V₀', V₁, V₂, a, b, Vinit, hV₀', hcV₀', hsuppV₀', hV₁, hcV₁, hsuppV₁, hV₂, hcV₂,
        hsuppV₂, hM, hdisj, ha0, hb0, ha_d, hb_d, hVi, _, _, _, hγ_d, hinner_Vi, hconstr,
        _, _, hF_constr⟩ :=
      exists_constrained_rank_two_nooGraphImmersion (κ := κ) (z₀ := z 0) hc₀ hρB hr₁.1 hq_r₁
        measurableSet_ball Subset.rfl hIntCH hIntA hIntV
    refine ⟨hres_ne, ⟨V₀, hV₀_cd, hcV₀, hsuppV₀, hinner1, hfree⟩,
      ⟨V₀', V₁, V₂, a, b, Vinit, hV₀', hcV₀', hsuppV₀', hV₁, hcV₁, hsuppV₁, hV₂, hcV₂, hsuppV₂,
        hM, hdisj, ha0, hb0, ha_d, hb_d, hVi, hγ_d, hinner_Vi, hconstr, hF_constr⟩,
      ⟨fun {V} hV hcV hsuppV ↦
        forcedHelfrichEnergy_stationary_of_normalForce hρB hr₁.1 hq_r₁ measurableSet_ball
          Subset.rfl hIntCH hV hcV hsuppV,
       fun F' {η₀} {V} hη₀ hV hcV hsuppV hV0 ↦
        forcedHelfrichEnergy_normal_stationary_iff F' hη₀ hρB hr₁.1 hq_r₁ measurableSet_ball
          Subset.rfl hIntCH hV hcV hsuppV hV0⟩,
      fun {V} hV hcV hsuppV hpin ↦
        hasDerivAt_helfrichEnergy_pinned_additiveVariation_noo hρB hr₁.1 hq_r₁ measurableSet_ball
          Subset.rfl hIntCH hV hcV hsuppV hpin⟩
  exact ⟨hz_eq, hX_graph, hX_c1, hWkp, hHolder, hNotLip, hNotC2, hNotW2inf, hCurv_eq,
    hCurv_div, hCurv_psi, hTotCurv, hHelfrich, hLim0, hRank2, hBranch, hPunc, hDist, hMult, hVar⟩

/-- Unconditional concrete non-vacuity witness for `classification_of_logarithmic_dimple` at the
canonical Appendix C biconcave parameter choice `κ = 1`, `c₀ = -1`, `ρB = 1`, `R = 1` with
`z = nooHeight (-1) 1 0` and `ψ = nooPsi (-1) 1`. -/
theorem nonvacuity_classification_of_logarithmic_dimple :
    let κ : ℝ := 1
    let c₀ : ℝ := -1
    let ρB : ℝ := 1
    let R : ℝ := 1
    let z : ℝ → ℝ := nooHeight c₀ ρB 0
    let ψ : ℝ → ℝ := nooPsi c₀ ρB
    κ ≠ 0 ∧ c₀ ≠ 0 ∧ 0 < ρB ∧ 0 < R ∧
    ContinuousWithinAt z (Ici 0) 0 ∧
    (∀ ρ ∈ Ioo 0 R, HasDerivAt z (Real.tan (ψ ρ)) ρ) ∧
    (∀ ρ ∈ Ioo 0 R, Real.sin (ψ ρ) = nooQ c₀ ρB ρ) ∧
    (∀ ρ ∈ Ioo 0 R, 0 < Real.cos (ψ ρ)) ∧
    ContinuousOn ψ (Ioo 0 R) := by
  intro κ c₀ ρB R z ψ
  have hq : ∀ ρ ∈ Ioo (0 : ℝ) 1, |nooQ (-1) 1 ρ| < 1 :=
    fun ρ hρ ↦ (nooFlux_neg_one_one hρ.1 hρ.2.le).1
  refine ⟨one_ne_zero, by norm_num, zero_lt_one, zero_lt_one,
    (hasDerivAt_nooHeight_zero (-1) zero_lt_one 0).continuousAt.continuousWithinAt,
    fun ρ hρ ↦ ?_, fun ρ hρ ↦ sin_nooPsi (hq ρ hρ).le, fun ρ hρ ↦ ?_, ?_⟩
  · dsimp only [z, ψ, c₀, ρB]
    rw [tan_nooPsi (hq ρ hρ).le]
    exact hasDerivAt_nooHeight zero_lt_one hq hρ
  · dsimp only [ψ, c₀, ρB]
    rw [cos_nooPsi]
    exact nooCosPsi_pos_of_abs_lt_one (hq ρ hρ)
  · have hfun : ψ = Real.arcsin ∘ nooQ (-1) 1 := funext (nooPsi_def (-1) 1)
    rw [hfun]
    exact (Real.continuous_arcsin.comp (continuous_nooQ (-1) zero_lt_one)).continuousOn

end Papers.arxiv_2609_28278
