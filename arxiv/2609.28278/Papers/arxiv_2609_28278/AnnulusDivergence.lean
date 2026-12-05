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

public import Papers.arxiv_2609_28278.GraphRegularity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polar Annulus Divergence Theorem and Weighted Inverse Metric Tensor

Two-dimensional polar divergence theorem on punctured annuli `{x | ε < ‖x‖ ∧ ‖x‖ < R}` and the
closed-form weighted inverse metric tensor `√det g · g⁻¹` for the NOO Cartesian graph
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Polar annulus divergence identity**: `polarPlaneVec`, `norm_polarPlaneVec`,
  `hasDerivAt_polarPlaneVec_fst`, `integral_annulus_div_plane2`.
- **Weighted inverse metric tensor**: `nooGraphImmersion_areaDensity_smul_inv_metric`.

## Source correspondence

- Section 2.4 and Appendix A (`lines 265–283, 511–527`): integration by parts on the annulus
  `D_R \ \overline{D_ε}` via radial-angular divergence reduction and inner `∂D_ε` boundary flux.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### Polar coordinates on `Plane2` and annulus divergence theorem -/

/-- Polar-coordinate point `(ρ cos θ, ρ sin θ) ∈ Plane2`. -/
noncomputable def polarPlaneVec (ρ θ : ℝ) : Plane2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ρ * Real.cos θ, ρ * Real.sin θ]

/-- Defining equation for `polarPlaneVec`. -/
theorem polarPlaneVec_def (ρ θ : ℝ) :
    polarPlaneVec ρ θ =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ρ * Real.cos θ, ρ * Real.sin θ] := by
  rfl

@[simp]
theorem polarPlaneVec_apply_zero (ρ θ : ℝ) : polarPlaneVec ρ θ 0 = ρ * Real.cos θ := by rfl

@[simp]
theorem polarPlaneVec_apply_one (ρ θ : ℝ) : polarPlaneVec ρ θ 1 = ρ * Real.sin θ := by rfl

/-- Norm of `polarPlaneVec ρ θ` equals `ρ` for `0 ≤ ρ`. -/
theorem norm_polarPlaneVec {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖polarPlaneVec ρ θ‖ = ρ := by
  have hsq : ‖polarPlaneVec ρ θ‖ ^ 2 = ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [polarPlaneVec_apply_zero, polarPlaneVec_apply_one, Real.norm_eq_abs, sq_abs]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (polarPlaneVec ρ θ)]

/-- Radial derivative of `r ↦ polarPlaneVec r θ`. -/
theorem hasDerivAt_polarPlaneVec_fst (ρ θ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ polarPlaneVec r θ)
      (Real.cos θ • planeBasisVec 0 + Real.sin θ • planeBasisVec 1) ρ := by
  have hfun : (fun r : ℝ ↦ polarPlaneVec r θ) = fun r ↦
      (r * Real.cos θ) • planeBasisVec 0 + (r * Real.sin θ) • planeBasisVec 1 := by
    ext r i; fin_cases i <;> simp [planeBasisVec_apply]
  rw [hfun]
  have h0 : HasDerivAt (fun r : ℝ ↦ (r * Real.cos θ) • planeBasisVec 0)
      (Real.cos θ • planeBasisVec 0) ρ := by
    simpa using ((hasDerivAt_id ρ).mul_const (Real.cos θ)).smul_const (planeBasisVec 0)
  have h1 : HasDerivAt (fun r : ℝ ↦ (r * Real.sin θ) • planeBasisVec 1)
      (Real.sin θ • planeBasisVec 1) ρ := by
    simpa using ((hasDerivAt_id ρ).mul_const (Real.sin θ)).smul_const (planeBasisVec 1)
  exact h0.add h1

/-- Joint continuity of `(ρ, θ) ↦ polarPlaneVec ρ θ`. -/
theorem continuous_polarPlaneVec_uncurry :
    Continuous (fun p : ℝ × ℝ ↦ polarPlaneVec p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ polarPlaneVec p.1 p.2) = fun p ↦
      (p.1 * Real.cos p.2) • planeBasisVec 0 + (p.1 * Real.sin p.2) • planeBasisVec 1 := by
    ext p i
    fin_cases i <;> simp [planeBasisVec_apply]
  rw [hfun]
  exact ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul continuous_const).add
    ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)

private noncomputable def prodToPlane2DR (p : ℝ × ℝ) : Plane2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

private noncomputable def prodToPlane2ME_DR : ℝ × ℝ ≃ᵐ Plane2 :=
  (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodToPlane2DR_eq_me (p : ℝ × ℝ) : prodToPlane2DR p = prodToPlane2ME_DR p := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_prodToPlane2DR :
    MeasurePreserving prodToPlane2ME_DR volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma prodToPlane2DR_polarCoord_symm (ρ θ : ℝ) :
    prodToPlane2DR (polarCoord.symm (ρ, θ)) = polarPlaneVec ρ θ := by
  ext i
  fin_cases i <;> simp [prodToPlane2DR, polarPlaneVec_def, polarCoord_symm_apply]

private lemma hasDerivAt_polarPlaneVec_snd (ρ θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polarPlaneVec ρ t)
      ((-ρ * Real.sin θ) • planeBasisVec 0 + (ρ * Real.cos θ) • planeBasisVec 1) θ := by
  have hfun : (fun t : ℝ ↦ polarPlaneVec ρ t) = fun t ↦
      (ρ * Real.cos t) • planeBasisVec 0 + (ρ * Real.sin t) • planeBasisVec 1 := by
    ext t i; fin_cases i <;> simp [planeBasisVec_apply]
  rw [hfun]
  have h0 : HasDerivAt (fun t : ℝ ↦ (ρ * Real.cos t) • planeBasisVec 0)
      ((-ρ * Real.sin θ) • planeBasisVec 0) θ := by
    have hc := ((Real.hasDerivAt_cos θ).const_mul ρ).smul_const (planeBasisVec 0)
    refine hc.congr_deriv ?_
    congr 1; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (ρ * Real.sin t) • planeBasisVec 1)
      ((ρ * Real.cos θ) • planeBasisVec 1) θ :=
    ((Real.hasDerivAt_sin θ).const_mul ρ).smul_const (planeBasisVec 1)
  exact h0.add h1

private lemma integral_polar_box_div {ε r₂ R : ℝ} (hε : 0 < ε) (hεr₂ : ε < r₂) (hr₂R : r₂ < R)
    {F₀ F₁ : Plane2 → ℝ}
    (hF₀ : ContDiffOn ℝ 1 F₀ {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R})
    (hF₁ : ContDiffOn ℝ 1 F₁ {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R})
    (houter : ∀ θ : ℝ, F₀ (polarPlaneVec r₂ θ) = 0 ∧ F₁ (polarPlaneVec r₂ θ) = 0) :
    ∫ q in Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi,
        q.1 * (fderiv ℝ F₀ (polarPlaneVec q.1 q.2) (planeBasisVec 0) +
          fderiv ℝ F₁ (polarPlaneVec q.1 q.2) (planeBasisVec 1)) =
      -∫ θ in (-Real.pi)..Real.pi,
        (F₀ (polarPlaneVec ε θ) * Real.cos θ + F₁ (polarPlaneVec ε θ) * Real.sin θ) * ε := by
  let U : Set Plane2 := {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let Gρ : ℝ → ℝ → ℝ := fun ρ θ ↦
    ρ * (F₀ (polarPlaneVec ρ θ) * Real.cos θ + F₁ (polarPlaneVec ρ θ) * Real.sin θ)
  let Gθ : ℝ → ℝ → ℝ := fun ρ θ ↦
    -F₀ (polarPlaneVec ρ θ) * Real.sin θ + F₁ (polarPlaneVec ρ θ) * Real.cos θ
  let dρGρ : ℝ → ℝ → ℝ := fun ρ θ ↦
    (F₀ (polarPlaneVec ρ θ) * Real.cos θ + F₁ (polarPlaneVec ρ θ) * Real.sin θ) +
      ρ * ((fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.sin θ) * Real.cos θ +
        (fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.sin θ) * Real.sin θ)
  let dθGθ : ℝ → ℝ → ℝ := fun ρ θ ↦
    -(F₀ (polarPlaneVec ρ θ) * Real.cos θ + F₁ (polarPlaneVec ρ θ) * Real.sin θ) +
      ρ * ((fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 0) * (-Real.sin θ) +
          fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.cos θ) * (-Real.sin θ) +
        (fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 0) * (-Real.sin θ) +
          fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.cos θ) * Real.cos θ)
  have hbox_U : ∀ q ∈ Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi, polarPlaneVec q.1 q.2 ∈ U := by
    intro q hq
    change 0 < ‖polarPlaneVec q.1 q.2‖ ∧ ‖polarPlaneVec q.1 q.2‖ < R
    rw [norm_polarPlaneVec (hε.le.trans hq.1.1) q.2]
    exact ⟨hε.trans_le hq.1.1, hq.1.2.trans_lt hr₂R⟩
  have hF_cont_box : ContinuousOn (fun q : ℝ × ℝ ↦ F₀ (polarPlaneVec q.1 q.2))
      (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ F₁ (polarPlaneVec q.1 q.2))
        (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) :=
    ⟨hF₀.continuousOn.comp continuous_polarPlaneVec_uncurry.continuousOn hbox_U,
      hF₁.continuousOn.comp continuous_polarPlaneVec_uncurry.continuousOn hbox_U⟩
  have hdf_cont_box : ∀ k : Fin 2,
      ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ F₀ (polarPlaneVec q.1 q.2) (planeBasisVec k))
        (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ F₁ (polarPlaneVec q.1 q.2) (planeBasisVec k))
        (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) := by
    intro k
    have hc₀ : ContinuousOn (fun x : Plane2 ↦ fderiv ℝ F₀ x (planeBasisVec k)) U := fun x hx ↦
      (((hF₀.contDiffAt (hU_open.mem_nhds hx)).fderiv_right (m := 0)
        (by norm_num)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
    have hc₁ : ContinuousOn (fun x : Plane2 ↦ fderiv ℝ F₁ x (planeBasisVec k)) U := fun x hx ↦
      (((hF₁.contDiffAt (hU_open.mem_nhds hx)).fderiv_right (m := 0)
        (by norm_num)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
    exact ⟨hc₀.comp continuous_polarPlaneVec_uncurry.continuousOn hbox_U,
      hc₁.comp continuous_polarPlaneVec_uncurry.continuousOn hbox_U⟩
  have hbox_cpct : IsCompact (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_dρ : ContinuousOn (fun q : ℝ × ℝ ↦ dρGρ q.1 q.2)
      (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) := by
    have hc : ContinuousOn (fun q : ℝ × ℝ ↦ Real.cos q.2)
        (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    have hs : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sin q.2)
        (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    exact ((hF_cont_box.1.mul hc).add (hF_cont_box.2.mul hs)).add
      (continuousOn_fst.mul
        (((((hdf_cont_box 0).1.mul hc).add ((hdf_cont_box 1).1.mul hs)).mul hc).add
          ((((hdf_cont_box 0).2.mul hc).add ((hdf_cont_box 1).2.mul hs)).mul hs)))
  have hcont_dθ : ContinuousOn (fun q : ℝ × ℝ ↦ dθGθ q.1 q.2)
      (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) := by
    have hc : ContinuousOn (fun q : ℝ × ℝ ↦ Real.cos q.2)
        (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    have hs : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sin q.2)
        (Icc ε r₂ ×ˢ Icc (-Real.pi) Real.pi) :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have hns := hs.neg
    exact ((hF_cont_box.1.mul hc).add (hF_cont_box.2.mul hs)).neg.add
      (continuousOn_fst.mul
        (((((hdf_cont_box 0).1.mul hns).add ((hdf_cont_box 1).1.mul hc)).mul hns).add
          ((((hdf_cont_box 0).2.mul hns).add ((hdf_cont_box 1).2.mul hc)).mul hc)))
  have hint_dρ : IntegrableOn (fun q : ℝ × ℝ ↦ dρGρ q.1 q.2)
      (Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hcont_dρ.integrableOn_compact hbox_cpct).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint_dθ : IntegrableOn (fun q : ℝ × ℝ ↦ dθGθ q.1 q.2)
      (Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hcont_dθ.integrableOn_compact hbox_cpct).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpt_id : ∀ ρ θ : ℝ, dρGρ ρ θ + dθGθ ρ θ =
      ρ * (fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 0) +
        fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 1)) := by
    intro ρ θ
    dsimp only [dρGρ, dθGθ]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (ρ * fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 0) +
      ρ * fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 1)) * hsc
  have hderiv_ρ : ∀ (θ : ℝ) (ρ : ℝ), ρ ∈ Icc ε r₂ →
      HasDerivAt (fun r ↦ Gρ r θ) (dρGρ ρ θ) ρ := by
    intro θ ρ hρ
    have hU_mem : polarPlaneVec ρ θ ∈ U := by
      change 0 < ‖polarPlaneVec ρ θ‖ ∧ ‖polarPlaneVec ρ θ‖ < R
      rw [norm_polarPlaneVec (hε.le.trans hρ.1) θ]
      exact ⟨hε.trans_le hρ.1, hρ.2.trans_lt hr₂R⟩
    have hp := hasDerivAt_polarPlaneVec_fst ρ θ
    have hdF₀ : HasDerivAt (fun r ↦ F₀ (polarPlaneVec r θ))
        (fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.sin θ) ρ := by
      have hc := ((hF₀.contDiffAt (hU_open.mem_nhds hU_mem)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt ρ hp
      refine hc.congr_deriv ?_
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have hdF₁ : HasDerivAt (fun r ↦ F₁ (polarPlaneVec r θ))
        (fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.sin θ) ρ := by
      have hc := ((hF₁.contDiffAt (hU_open.mem_nhds hU_mem)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt ρ hp
      refine hc.congr_deriv ?_
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have hsum := (hdF₀.mul_const (Real.cos θ)).add (hdF₁.mul_const (Real.sin θ))
    have hmul := (hasDerivAt_id ρ).mul hsum
    refine hmul.congr_deriv ?_
    dsimp only [dρGρ]
    simp only [Pi.add_apply, id_eq, one_mul]
  have hderiv_θ : ∀ (ρ : ℝ) (θ : ℝ), ρ ∈ Ioo ε r₂ → θ ∈ Icc (-Real.pi) Real.pi →
      HasDerivAt (fun t ↦ Gθ ρ t) (dθGθ ρ θ) θ := by
    intro ρ θ hρ _
    have hU_mem : polarPlaneVec ρ θ ∈ U := by
      change 0 < ‖polarPlaneVec ρ θ‖ ∧ ‖polarPlaneVec ρ θ‖ < R
      rw [norm_polarPlaneVec (hε.trans hρ.1).le θ]
      exact ⟨hε.trans hρ.1, hρ.2.trans hr₂R⟩
    have hp := hasDerivAt_polarPlaneVec_snd ρ θ
    have hdF₀ : HasDerivAt (fun t ↦ F₀ (polarPlaneVec ρ t))
        (ρ * (fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 0) * (-Real.sin θ) +
          fderiv ℝ F₀ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.cos θ)) θ := by
      have hc := ((hF₀.contDiffAt (hU_open.mem_nhds hU_mem)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt θ hp
      refine hc.congr_deriv ?_
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have hdF₁ : HasDerivAt (fun t ↦ F₁ (polarPlaneVec ρ t))
        (ρ * (fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 0) * (-Real.sin θ) +
          fderiv ℝ F₁ (polarPlaneVec ρ θ) (planeBasisVec 1) * Real.cos θ)) θ := by
      have hc := ((hF₁.contDiffAt (hU_open.mem_nhds hU_mem)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt θ hp
      refine hc.congr_deriv ?_
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have h0 := (hdF₀.neg).mul (Real.hasDerivAt_sin θ)
    have h1 := hdF₁.mul (Real.hasDerivAt_cos θ)
    refine (h0.add h1).congr_deriv ?_
    dsimp only [dθGθ]
    simp only [Pi.neg_apply]
    ring
  have hI₁ : (∫ q in Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi, dρGρ q.1 q.2) =
      -∫ θ in (-Real.pi)..Real.pi, Gρ ε θ := by
    have hswap_int : IntegrableOn (fun q : ℝ × ℝ ↦ dρGρ q.swap.1 q.swap.2)
        (Ioo (-Real.pi) Real.pi ×ˢ Ioo ε r₂) := by
      have hc : ContinuousOn (fun q : ℝ × ℝ ↦ dρGρ q.2 q.1)
          (Icc (-Real.pi) Real.pi ×ˢ Icc ε r₂) :=
        ContinuousOn.comp (f := fun q : ℝ × ℝ ↦ (q.2, q.1))
          (g := fun q : ℝ × ℝ ↦ dρGρ q.1 q.2) hcont_dρ continuous_swap.continuousOn
          fun q hq ↦ ⟨hq.2, hq.1⟩
      exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ioo ε r₂) (Ioo (-Real.pi) Real.pi)
      (fun q : ℝ × ℝ ↦ dρGρ q.1 q.2), setIntegral_prod _ hswap_int]
    simp only [Prod.fst_swap, Prod.snd_swap]
    have hinner : ∀ θ ∈ Icc (-Real.pi) Real.pi,
        (∫ ρ in Ioo ε r₂, dρGρ ρ θ) = -Gρ ε θ := by
      intro θ hθ
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hεr₂.le]
      have hint_r : IntervalIntegrable (fun ρ ↦ dρGρ ρ θ) volume ε r₂ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hεr₂.le]
        have hc : ContinuousOn (fun ρ ↦ dρGρ ρ θ) (Icc ε r₂) :=
          ContinuousOn.comp (f := fun ρ ↦ (ρ, θ)) (g := fun q : ℝ × ℝ ↦ dρGρ q.1 q.2)
            hcont_dρ (continuous_id.prodMk continuous_const).continuousOn fun ρ hρ ↦ ⟨hρ, hθ⟩
        exact hc.integrableOn_Icc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ρ hρ ↦ hderiv_ρ θ ρ (by rwa [uIcc_of_le hεr₂.le] at hρ)) hint_r
      have hr₂_zero : Gρ r₂ θ = 0 := by
        obtain ⟨h0, h1⟩ := houter θ
        simp [Gρ, h0, h1]
      rw [hftc, hr₂_zero, zero_sub]
    have hset : ∫ θ in Ioo (-Real.pi) Real.pi, ∫ ρ in Ioo ε r₂, dρGρ ρ θ =
        ∫ θ in Ioo (-Real.pi) Real.pi, -Gρ ε θ :=
      setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ hinner θ (Ioo_subset_Icc_self hθ)
    rw [hset, integral_neg, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hI₂ : (∫ q in Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi, dθGθ q.1 q.2) = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_dθ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hint_t : IntervalIntegrable (fun θ ↦ dθGθ ρ θ) volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])]
      have hc : ContinuousOn (fun θ ↦ dθGθ ρ θ) (Icc (-Real.pi) Real.pi) :=
        ContinuousOn.comp (f := fun θ ↦ (ρ, θ)) (g := fun q : ℝ × ℝ ↦ dθGθ q.1 q.2)
          hcont_dθ (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ ↦ ⟨Ioo_subset_Icc_self hρ, hθ⟩
      exact hc.integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hderiv_θ ρ θ hρ
        (by rwa [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hθ)) hint_t
    have hper : polarPlaneVec ρ Real.pi = polarPlaneVec ρ (-Real.pi) := by
      ext i
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
        simp [polarPlaneVec_apply_zero, polarPlaneVec_apply_one]
    have hbd : Gθ ρ Real.pi = Gθ ρ (-Real.pi) := by
      simp [Gθ, hper]
    rw [hftc, hbd, sub_self]
  have hsum_eq :
      (∫ q in Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi,
          q.1 * (fderiv ℝ F₀ (polarPlaneVec q.1 q.2) (planeBasisVec 0) +
            fderiv ℝ F₁ (polarPlaneVec q.1 q.2) (planeBasisVec 1))) =
        (∫ q in Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi, dρGρ q.1 q.2) +
          (∫ q in Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi, dθGθ q.1 q.2) := by
    rw [← integral_add hint_dρ hint_dθ]
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q _ ↦
      (hpt_id q.1 q.2).symm
  rw [hsum_eq, hI₁, hI₂, add_zero]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [Gρ]
  ring

/-- Polar divergence identity on the annulus `A_{ε, R} = {x | ε < ‖x‖ ∧ ‖x‖ < R}`:
for any `F₀, F₁` that are `C¹` on `{x | 0 < ‖x‖ ∧ ‖x‖ < R}` and vanish on `{x | r₁ ≤ ‖x‖}` for
some `r₁ ∈ (ε, R)`, `∫_{A_{ε, R}} (∂₀ F₀ + ∂₁ F₁)` equals
`-∫_{-π}^{π} (F₀(ε cos θ, ε sin θ) cos θ + F₁(ε cos θ, ε sin θ) sin θ) ε dθ`. -/
theorem integral_annulus_div_plane2 {ε r₁ R : ℝ} (hε : 0 < ε) (hεr₁ : ε < r₁) (hr₁R : r₁ < R)
    {F₀ F₁ : Plane2 → ℝ}
    (hF₀ : ContDiffOn ℝ 1 F₀ {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R})
    (hF₁ : ContDiffOn ℝ 1 F₁ {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R})
    (hvanish : ∀ x : Plane2, r₁ ≤ ‖x‖ → F₀ x = 0 ∧ F₁ x = 0) :
    ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
        (fderiv ℝ F₀ x (planeBasisVec 0) + fderiv ℝ F₁ x (planeBasisVec 1)) =
      -∫ θ in (-Real.pi)..Real.pi,
        (F₀ (polarPlaneVec ε θ) * Real.cos θ + F₁ (polarPlaneVec ε θ) * Real.sin θ) * ε := by
  classical
  let U : Set Plane2 := {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let r₂ : ℝ := (r₁ + R) / 2
  have hr₁r₂ : r₁ < r₂ := by dsimp [r₂]; linarith
  have hr₂R : r₂ < R := by dsimp [r₂]; linarith
  have hεr₂ : ε < r₂ := hεr₁.trans hr₁r₂
  let divF : Plane2 → ℝ := fun x ↦ fderiv ℝ F₀ x (planeBasisVec 0) + fderiv ℝ F₁ x (planeBasisVec 1)
  have hdivF_cont : ContinuousOn divF U := by
    intro x hx
    have h0 := ((hF₀.contDiffAt (hU_open.mem_nhds hx)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.clm_apply (continuousAt_const (y := planeBasisVec 0))
    have h1 := ((hF₁.contDiffAt (hU_open.mem_nhds hx)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.clm_apply (continuousAt_const (y := planeBasisVec 1))
    exact (h0.add h1).continuousWithinAt
  have hdivF_zero : ∀ x : Plane2, r₁ < ‖x‖ → divF x = 0 := by
    intro x hx
    have hnhds : {y : Plane2 | r₁ < ‖y‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    have hev₀ : F₀ =ᶠ[𝓝 x] 0 := Eventually.mono hnhds fun y hy ↦ (hvanish y hy.le).1
    have hev₁ : F₁ =ᶠ[𝓝 x] 0 := Eventually.mono hnhds fun y hy ↦ (hvanish y hy.le).2
    simp [divF, hev₀.fderiv_eq, hev₁.fderiv_eq]
  let A : Set Plane2 := {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R}
  let A₂ : Set Plane2 := {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < r₂}
  have hA_meas : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hA₂_meas : MeasurableSet A₂ :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hA_eq : ∫ x in A, divF x = ∫ x in A₂, divF x := by
    have hsub : A₂ ⊆ A := fun x hx ↦ ⟨hx.1, hx.2.trans hr₂R⟩
    have hdiff_zero : EqOn divF 0 (A \ A₂) := fun x hx ↦
      hdivF_zero x (lt_of_lt_of_le hr₁r₂ (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1.1, hlt⟩))
    rw [← union_sdiff_cancel hsub]
    have hA₂_int : IntegrableOn divF A₂ := by
      let K : Set Plane2 := {x : Plane2 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
      have hK_cpct : IsCompact K :=
        (isCompact_closedBall (0 : Plane2) r₂).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
          (fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2)
      have hKU : K ⊆ U := fun x hx ↦ ⟨hε.trans_le hx.1, hx.2.trans_lt hr₂R⟩
      exact ((hdivF_cont.mono hKU).integrableOn_compact hK_cpct).mono_set
        fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    have hdiff_int : IntegrableOn divF (A \ A₂) :=
      integrableOn_zero.congr_fun hdiff_zero.symm (hA_meas.diff hA₂_meas)
    rw [setIntegral_union disjoint_sdiff_self_right (hA_meas.diff hA₂_meas) hA₂_int hdiff_int,
      setIntegral_congr_fun (hA_meas.diff hA₂_meas) hdiff_zero]
    simp only [Pi.zero_apply, integral_zero, add_zero]
  have hpolar_eq : ∫ x in A₂, divF x =
      ∫ q in Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi, q.1 * divF (polarPlaneVec q.1 q.2) := by
    let g : ℝ × ℝ → ℝ := fun p ↦
      if prodToPlane2DR p ∈ A₂ then divF (prodToPlane2DR p) else 0
    have hg_int : Integrable g volume := by
      have hF_int : Integrable (A₂.indicator divF) volume := by
        rw [integrable_indicator_iff hA₂_meas]
        let K : Set Plane2 := {x : Plane2 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
        have hK_cpct : IsCompact K :=
          (isCompact_closedBall (0 : Plane2) r₂).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter
              (isClosed_le continuous_norm continuous_const))
            (fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2)
        have hKU : K ⊆ U := fun x hx ↦ ⟨hε.trans_le hx.1, hx.2.trans_lt hr₂R⟩
        exact ((hdivF_cont.mono hKU).integrableOn_compact hK_cpct).mono_set
          fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
      refine ((volume_preserving_prodToPlane2DR.integrable_comp_emb
        prodToPlane2ME_DR.measurableEmbedding).mpr hF_int).congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [g, Function.comp_apply]
      rw [← prodToPlane2DR_eq_me]
      by_cases hp : prodToPlane2DR p ∈ A₂ <;> simp [hp]
    have h1 : ∫ x in A₂, divF x = ∫ p : ℝ × ℝ, g p := by
      rw [← integral_indicator hA₂_meas, ← volume_preserving_prodToPlane2DR.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only [g, Function.comp_apply]
      rw [← prodToPlane2DR_eq_me]
      by_cases hp : prodToPlane2DR p ∈ A₂ <;> simp [hp]
    rw [h1, ← integral_comp_polarCoord_symm g, polarCoord_target]
    let H : ℝ × ℝ → ℝ :=
      (Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun q ↦ q.1 * divF (polarPlaneVec q.1 q.2))
    have hset1 : ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, q.1 • g (polarCoord.symm q) =
        ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, H q := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq ↦ ?_
      have hnorm : ‖prodToPlane2DR (polarCoord.symm q)‖ = q.1 := by
        rw [prodToPlane2DR_polarCoord_symm]; exact norm_polarPlaneVec hq.1.le q.2
      by_cases hmem : q.1 ∈ Ioo ε r₂
      · have hq_mem : q ∈ Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi := ⟨hmem, hq.2⟩
        have hp_mem : polarPlaneVec q.1 q.2 ∈ A₂ := by
          change ε < ‖polarPlaneVec q.1 q.2‖ ∧ ‖polarPlaneVec q.1 q.2‖ < r₂
          rw [norm_polarPlaneVec hq.1.le q.2]; exact hmem
        dsimp only [H, g]
        rw [Set.indicator_of_mem hq_mem, prodToPlane2DR_polarCoord_symm]
        simp only [hp_mem, ↓reduceIte, smul_eq_mul]
      · have hq_nmem : q ∉ Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi := fun hm ↦ hmem hm.1
        have hp_nmem : polarPlaneVec q.1 q.2 ∉ A₂ := fun hm ↦ by
          change ε < ‖polarPlaneVec q.1 q.2‖ ∧ ‖polarPlaneVec q.1 q.2‖ < r₂ at hm
          rw [norm_polarPlaneVec hq.1.le q.2] at hm; exact hmem hm
        dsimp only [H, g]
        rw [Set.indicator_of_notMem hq_nmem, prodToPlane2DR_polarCoord_symm]
        simp only [hp_nmem, ↓reduceIte, smul_zero]
    have hset2 : ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, H q = ∫ q, H q := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
      have hnm : q ∉ Ioo ε r₂ ×ˢ Ioo (-Real.pi) Real.pi :=
        fun hm ↦ hq ⟨hε.trans hm.1.1, hm.2⟩
      simp [H, hnm]
    rw [hset1, hset2]
    exact integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)
  have hr₂_vanish : ∀ θ : ℝ,
      F₀ (polarPlaneVec r₂ θ) = 0 ∧ F₁ (polarPlaneVec r₂ θ) = 0 := fun θ ↦ by
    refine hvanish _ ?_
    rw [norm_polarPlaneVec (hε.trans hεr₂).le θ]
    exact hr₁r₂.le
  rw [hA_eq, hpolar_eq]
  exact integral_polar_box_div hε hεr₂ hr₂R hF₀ hF₁ hr₂_vanish

/-! ### Closed-form weighted inverse metric tensor `√det g · g⁻¹` -/

/-- Closed-form weighted inverse metric tensor
`(√det g · g⁻¹)_{ij}(x) = (δ_{ij} - c₀² L(‖x‖)² x_i x_j) / cos ψ(‖x‖)` on `0 < ‖x‖ < R`. -/
theorem nooGraphImmersion_areaDensity_smul_inv_metric {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    let X := nooGraphImmersion c₀ ρB z₀
    areaDensity X x • (immersionMetric X x)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        (if i = j then 1 / nooCosPsi c₀ ρB ‖x‖ else 0) -
          (c₀ ^ 2 * nooLog ρB ‖x‖ ^ 2 / nooCosPsi c₀ ρB ‖x‖) * (x i * x j) := by
  intro X
  have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ := nooCosPsi_pos_of_abs_lt_one (hq ‖x‖ hx)
  have hρ_x : areaDensity X x = 1 / nooCosPsi c₀ ρB ‖x‖ :=
    nooGraphImmersion_areaDensity_eq hρB hq hx
  have hpartial : ∀ a : Fin 2, fderiv ℝ X x (planeBasisVec a) =
      space3Vec (if a = 0 then 1 else 0) (if a = 1 then 1 else 0)
        (nooZPrimeDivR c₀ ρB ‖x‖ * x a) := by
    intro a
    rw [fderiv_nooGraphImmersion_apply hρB hq hx.2 (planeBasisVec a),
      fderiv_nooCartesianHeight_apply hρB hq hx.2 (planeBasisVec a)]
    have hir : inner ℝ x (planeBasisVec a) = x a := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases a <;> simp [planeBasisVec_apply]
    rw [hir]
    fin_cases a <;> simp [planeBasisVec_apply]
  have hg_x : immersionMetric X x =
      Matrix.of fun a b : Fin 2 ↦
        (if a = b then 1 else 0) +
          (c₀ * nooLog ρB ‖x‖ / nooCosPsi c₀ ρB ‖x‖) ^ 2 * (x a * x b) := by
    ext a b
    rw [immersionMetric_apply, hpartial a, hpartial b, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, mul_comm, space3Vec_apply_zero, space3Vec_apply_one,
      space3Vec_apply_two, Matrix.of_apply, nooZPrimeDivR_def]
    fin_cases a <;> fin_cases b <;> simp <;> ring
  have hcos_sq : nooCosPsi c₀ ρB ‖x‖ ^ 2 = 1 - nooQ c₀ ρB ‖x‖ ^ 2 := by
    rw [nooCosPsi_def, Real.sq_sqrt]
    nlinarith [abs_lt.mp (hq ‖x‖ hx)]
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [sq]
  have hdet_g : (immersionMetric X x).det = (1 / nooCosPsi c₀ ρB ‖x‖) ^ 2 := by
    rw [← areaDensity_sq_eq_det, hρ_x]
  have hginv_formula : (immersionMetric X x)⁻¹ =
      nooCosPsi c₀ ρB ‖x‖ ^ 2 • Matrix.adjugate (immersionMetric X x) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hdet_g]
    congr 1
    field_simp [hcos_pos.ne']
  rw [hρ_x, hginv_formula, smul_smul, show (1 / nooCosPsi c₀ ρB ‖x‖) * nooCosPsi c₀ ρB ‖x‖ ^ 2 =
      nooCosPsi c₀ ρB ‖x‖ by field_simp [hcos_pos.ne']]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hq_id : c₀ ^ 2 * nooLog ρB ‖x‖ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) = nooQ c₀ ρB ‖x‖ ^ 2 := by
    rw [hx_sq, nooQ_def]; ring
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl <;>
    simp only [Matrix.adjugate_fin_two, hg_x, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, zero_ne_one] <;>
    field_simp [hcos_pos.ne'] <;>
    nlinarith [hcos_sq, hq_id]

end Papers.arxiv_2609_28278
