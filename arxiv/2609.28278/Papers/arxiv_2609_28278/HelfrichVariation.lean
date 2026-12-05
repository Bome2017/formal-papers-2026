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

public import Papers.arxiv_2609_28278.FirstVariationIntegrals

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# First Variation of the Canham--Helfrich Bending Energy

Formalization of the first variation formulas for the Canham--Helfrich energy and its
area-and-volume constrained Euler--Lagrange equation in Section 2.1.2 (`\label{sec:variation}`,
lines 127–152) of Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a
Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- `hasDerivAt_helfrichEnergy_normalVariation_raw`: Unintegrated first variation
  `\eqref{eq:firstvar0}` (line 130).
- `hasDerivAt_helfrichEnergy_normalVariation`: Integrated covariant first variation
  `\eqref{eq:firstvar}` (line 134).
- `hasDerivAt_constrainedHelfrich_normalVariation`: First variation of the area-and-volume
  constrained Canham--Helfrich Lagrangian (line 148).
- `constrained_helfrich_eulerLagrange_eq_zero`: Pointwise constrained Euler--Lagrange equation
  `\kappa \E_{\CH} - 2\lambda H + p = 0` (`\eqref{eq:constrained}`, line 150).

## Source correspondence

- Section 2.1.2 (`\label{sec:variation}`, `\eqref{eq:firstvar0}`, `\eqref{eq:firstvar}`,
  `\eqref{eq:constrained}`, lines 127–152).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped Topology

/-! ### Smoothness and differentiation in 2-jets for the bending integrand -/

private abbrev Jet2 := (Fin 2 → Space3) × (Fin 2 → Fin 2 → Space3)

private noncomputable def jetFstProj (i : Fin 2) : Jet2 →L[ℝ] Space3 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → Space3) (Fin 2 → Fin 2 → Space3))

private noncomputable def jetSndProj (i j : Fin 2) : Jet2 →L[ℝ] Space3 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → Space3) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → Space3) (Fin 2 → Fin 2 → Space3)))

private noncomputable def jetCoordProj (i : Fin 2) (c : Fin 3) : Jet2 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp (jetFstProj i)

private noncomputable def jetCross (p : Jet2) : Space3 :=
  space3Cross (p.1 0) (p.1 1)

private noncomputable def jetAreaDensity (p : Jet2) : ℝ :=
  Real.sqrt (inner ℝ (jetCross p) (jetCross p))

private noncomputable def jetNormal (p : Jet2) : Space3 :=
  (jetAreaDensity p)⁻¹ • jetCross p

private noncomputable def jetMetric (p : Jet2) (i j : Fin 2) : ℝ :=
  inner ℝ (p.1 i) (p.1 j)

private noncomputable def jetSecondFund (p : Jet2) (i j : Fin 2) : ℝ :=
  inner ℝ (jetNormal p) (p.2 i j)

private noncomputable def jetTwoH (p : Jet2) : ℝ :=
  ((jetAreaDensity p) ^ 2)⁻¹ *
    (jetMetric p 1 1 * jetSecondFund p 0 0 - jetMetric p 0 1 * jetSecondFund p 1 0 -
      jetMetric p 1 0 * jetSecondFund p 0 1 + jetMetric p 0 0 * jetSecondFund p 1 1)

private noncomputable def jetHelfrichIntegrand (c₀ : ℝ) (p : Jet2) : ℝ :=
  (jetTwoH p - c₀) ^ 2 * jetAreaDensity p

private noncomputable def immersionJet (X : Plane2 → Space3) (x : Plane2) : Jet2 :=
  (fun i ↦ fderiv ℝ X x (planeBasisVec i),
    fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i))

private lemma jetCross_eq (p : Jet2) :
    jetCross p =
      (jetCoordProj 0 1 p * jetCoordProj 1 2 p - jetCoordProj 0 2 p * jetCoordProj 1 1 p) •
        space3Vec 1 0 0 +
      (jetCoordProj 0 2 p * jetCoordProj 1 0 p - jetCoordProj 0 0 p * jetCoordProj 1 2 p) •
        space3Vec 0 1 0 +
      (jetCoordProj 0 0 p * jetCoordProj 1 1 p - jetCoordProj 0 1 p * jetCoordProj 1 0 p) •
        space3Vec 0 0 1 := by
  ext c
  fin_cases c <;> simp [jetCross, jetCoordProj, jetFstProj, space3Cross_def]

private lemma contDiff_jetCross : ContDiff ℝ 2 jetCross := by
  have hfun : jetCross = fun p ↦
      (jetCoordProj 0 1 p * jetCoordProj 1 2 p - jetCoordProj 0 2 p * jetCoordProj 1 1 p) •
        space3Vec 1 0 0 +
      (jetCoordProj 0 2 p * jetCoordProj 1 0 p - jetCoordProj 0 0 p * jetCoordProj 1 2 p) •
        space3Vec 0 1 0 +
      (jetCoordProj 0 0 p * jetCoordProj 1 1 p - jetCoordProj 0 1 p * jetCoordProj 1 0 p) •
        space3Vec 0 0 1 := funext jetCross_eq
  rw [hfun]
  have hc : ∀ i c, ContDiff ℝ 2 (jetCoordProj i c) := fun i c ↦ (jetCoordProj i c).contDiff
  exact ((((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))).smul contDiff_const |>.add
    ((((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))).smul contDiff_const)).add
    ((((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).smul contDiff_const)

private lemma jetAreaDensity_eq_norm (p : Jet2) : jetAreaDensity p = ‖jetCross p‖ := by
  rw [jetAreaDensity, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma contDiffAt_jetHelfrichIntegrand (c₀ : ℝ) {p : Jet2} (hp : jetCross p ≠ 0) :
    ContDiffAt ℝ 2 (jetHelfrichIntegrand c₀) p := by
  have hρ_sq_ne : inner ℝ (jetCross p) (jetCross p) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hρ : ContDiffAt ℝ 2 jetAreaDensity p :=
    (contDiff_jetCross.contDiffAt.inner ℝ contDiff_jetCross.contDiffAt).sqrt hρ_sq_ne
  have hρ_ne : jetAreaDensity p ≠ 0 := by
    rw [jetAreaDensity_eq_norm]; exact norm_ne_zero_iff.mpr hp
  have hn : ContDiffAt ℝ 2 jetNormal p :=
    (hρ.inv hρ_ne).smul contDiff_jetCross.contDiffAt
  have hg : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun q ↦ jetMetric q i j) p := fun i j ↦
    (jetFstProj i).contDiff.contDiffAt.inner ℝ (jetFstProj j).contDiff.contDiffAt
  have hh : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun q ↦ jetSecondFund q i j) p := fun i j ↦
    hn.inner ℝ (jetSndProj i j).contDiff.contDiffAt
  have h2H : ContDiffAt ℝ 2 jetTwoH p := by
    have hdet_ne : jetAreaDensity p ^ 2 ≠ 0 := pow_ne_zero 2 hρ_ne
    exact ((hρ.pow 2).inv hdet_ne).mul
      (((((hg 1 1).mul (hh 0 0)).sub ((hg 0 1).mul (hh 1 0))).sub
        ((hg 1 0).mul (hh 0 1))).add ((hg 0 0).mul (hh 1 1)))
  exact ((h2H.sub contDiffAt_const).pow 2).mul hρ

private lemma immersionJet_areaDensity {X : Plane2 → Space3} {x : Plane2} :
    jetAreaDensity (immersionJet X x) = areaDensity X x := by
  rw [jetAreaDensity_eq_norm, jetCross, areaDensity_def]; rfl

private lemma immersionJet_cross_ne_zero {X : Plane2 → Space3} {x : Plane2}
    (hx : areaDensity X x ≠ 0) :
    jetCross (immersionJet X x) ≠ 0 := by
  intro h0
  apply hx
  rw [← immersionJet_areaDensity, jetAreaDensity_eq_norm, h0, norm_zero]

private lemma immersionJet_helfrich {c₀ : ℝ} {X : Plane2 → Space3} {x : Plane2}
    (_hx : areaDensity X x ≠ 0) :
    jetHelfrichIntegrand c₀ (immersionJet X x) =
      (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x := by
  have hρ : jetAreaDensity (immersionJet X x) = areaDensity X x := immersionJet_areaDensity
  have hnorm : jetNormal (immersionJet X x) = unitNormal X x := by
    rw [jetNormal, hρ, unitNormal_def]; rfl
  have hg : ∀ i j, jetMetric (immersionJet X x) i j = immersionMetric X x i j := fun i j ↦ by
    rw [jetMetric, immersionMetric_apply]; rfl
  have hh : ∀ i j, jetSecondFund (immersionJet X x) i j = secondFundMatrix X x i j :=
    fun i j ↦ by
      rw [jetSecondFund, hnorm, secondFundMatrix_apply]; rfl
  have hdet_sq : (immersionMetric X x).det = areaDensity X x ^ 2 :=
    (areaDensity_sq_eq_det X x).symm
  have h2H : twoMeanCurvature X x = jetTwoH (immersionJet X x) := by
    rw [twoMeanCurvature_def, shapeMatrix_def, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.inv_def,
      Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hdet_sq, jetTwoH, hρ]
    simp only [hg, hh]
    ring
  rw [jetHelfrichIntegrand, h2H, hρ]

private lemma immersionJet_additiveVariation {X V : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (hV : ContDiffAt ℝ 2 V x) (t : ℝ) :
    immersionJet (additiveVariation X V t) x = immersionJet X x + t • immersionJet V x := by
  have hX1 : ContDiffAt ℝ 1 (fderiv ℝ X) x := hX.fderiv_right (m := 1) (by norm_num)
  have hV1 : ContDiffAt ℝ 1 (fderiv ℝ V) x := hV.fderiv_right (m := 1) (by norm_num)
  have hX_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y :=
    ((hX.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hV_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y :=
    ((hV.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hfd_add : ∀ y, DifferentiableAt ℝ X y → DifferentiableAt ℝ V y →
      fderiv ℝ (additiveVariation X V t) y = fderiv ℝ X y + t • fderiv ℝ V y := fun y hXy hVy ↦ by
    have hadd_fun : additiveVariation X V t = fun z ↦ X z + t • V z :=
      funext (additiveVariation_def X V t)
    rw [hadd_fun]
    exact (hXy.hasFDerivAt.add (hVy.hasFDerivAt.const_smul t)).fderiv
  ext1
  · funext i
    simp only [immersionJet, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    rw [hfd_add x hX_ev.self_of_nhds hV_ev.self_of_nhds]
    simp
  · funext i j
    simp only [immersionJet, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    have hev : (fun y ↦ fderiv ℝ (additiveVariation X V t) y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ X y (planeBasisVec j) + t • fderiv ℝ V y (planeBasisVec j) := by
      filter_upwards [hX_ev, hV_ev] with y hXy hVy
      simp [hfd_add y hXy hVy]
    rw [hev.fderiv_eq]
    have hdX : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x :=
      ((hX1.clm_apply contDiffAt_const).differentiableAt one_ne_zero)
    have hdV : DifferentiableAt ℝ (fun y ↦ fderiv ℝ V y (planeBasisVec j)) x :=
      ((hV1.clm_apply contDiffAt_const).differentiableAt one_ne_zero)
    have hfd_fun : fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j) +
          t • fderiv ℝ V y (planeBasisVec j)) x =
        fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x +
          t • fderiv ℝ (fun y ↦ fderiv ℝ V y (planeBasisVec j)) x :=
      (hdX.hasFDerivAt.fun_add (hdV.hasFDerivAt.const_smul t)).fderiv
    simp [hfd_fun]

private lemma continuousOn_immersionJet {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) :
    ContinuousOn (immersionJet X) U := by
  refine ContinuousOn.prodMk ?_ ?_
  · rw [continuousOn_pi]
    intro i x hxU
    have hX1 : ContDiffAt ℝ 1 (fderiv ℝ X) x :=
      (hX.contDiffAt (hU.mem_nhds hxU)).fderiv_right (m := 1) (by norm_num)
    exact (hX1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  · rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j x hxU
    have hX1 : ContDiffAt ℝ 1 (fderiv ℝ X) x :=
      (hX.contDiffAt (hU.mem_nhds hxU)).fderiv_right (m := 1) (by norm_num)
    have h0 : ContDiffAt ℝ 0 (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j))) x :=
      (hX1.clm_apply contDiffAt_const).fderiv_right (m := 0) (by norm_num)
    exact (h0.continuousAt.clm_apply continuousAt_const).continuousWithinAt

/-! ### Unintegrated and integrated first variations of bending energy -/

private lemma hasDerivAt_helfrich_integrand_zero {c₀ : ℝ} {X : Plane2 → Space3}
    {η : Plane2 → ℝ} {x : Plane2} (hX : ContDiffAt ℝ 3 X x) (hη : ContDiffAt ℝ 2 η x)
    (hx : areaDensity X x ≠ 0) :
    HasDerivAt (fun t ↦ (twoMeanCurvature (normalVariation X η t) x - c₀) ^ 2 *
        areaDensity (normalVariation X η t) x)
      (2 * (twoMeanCurvature X x - c₀) *
          (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) * areaDensity X x -
        twoMeanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x * areaDensity X x) 0 := by
  have hX2 : ContDiffAt ℝ 2 X x := hX.of_le (by norm_num)
  have hη1 : DifferentiableAt ℝ η x := hη.differentiableAt (by norm_num)
  have h2H := hasDerivAt_twoMeanCurvature_normalVariation hX hη hx
  have hρ := hasDerivAt_areaDensity_normalVariation hX2 hη1 hx
  have hsub : HasDerivAt (fun t ↦ twoMeanCurvature (normalVariation X η t) x - c₀)
      (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) 0 := h2H.sub_const c₀
  have hsq : HasDerivAt (fun t ↦ (twoMeanCurvature (normalVariation X η t) x - c₀) ^ 2)
      (2 * (twoMeanCurvature X x - c₀) *
        (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x)) 0 := by
    have h := (hasDerivAt_pow 2 (twoMeanCurvature (normalVariation X η 0) x - c₀)).comp 0 hsub
    refine h.congr_deriv ?_
    simp only [normalVariation_zero, Nat.cast_ofNat]
    ring
  refine (hsq.mul hρ).congr_deriv ?_
  simp only [normalVariation_zero]
  ring

private lemma continuousOn_areaDensity_of_contDiffOn {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContinuousOn (areaDensity X) U := by
  have hX_s : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  exact (contDiffOn_areaDensity hU hX_s hx).continuousOn

private lemma continuousOn_secondFundMatrix_of_contDiffOn {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ∀ i j : Fin 2, ContinuousOn (fun y ↦ secondFundMatrix X y i j) U := by
  intro i j y hyU
  have hyN := hU.mem_nhds hyU
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ X) y := (hX.contDiffAt hyN).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ X z (planeBasisVec j)) y :=
    h1.clm_apply contDiffAt_const
  have h3 : ContDiffAt ℝ 0 (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j))) y :=
    h2.fderiv_right (by norm_num)
  have hX_s : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  have hn := (contDiffOn_unitNormal hU hX_s hx).continuousOn y hyU
  have hsf : (fun z ↦ secondFundMatrix X z i j) = fun z ↦
      inner ℝ (unitNormal X z)
        (fderiv ℝ (fun w ↦ fderiv ℝ X w (planeBasisVec j)) z (planeBasisVec i)) :=
    funext fun z ↦ secondFundMatrix_apply X z i j
  rw [hsf]
  exact hn.inner (h3.continuousAt.clm_apply continuousAt_const).continuousWithinAt

private lemma continuousOn_gaussCurvature_of_contDiffOn {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContinuousOn (gaussCurvature X) U := by
  have hginv := fun i j ↦ (contDiffOn_inv_immersionMetric hU hX hx i j).continuousOn
  have hh := continuousOn_secondFundMatrix_of_contDiffOn hU hX hx
  have hsh : ∀ i j : Fin 2, ContinuousOn (fun y ↦ shapeMatrix X y i j) U := fun i j ↦ by
    have hsf : (fun y ↦ shapeMatrix X y i j) = fun y ↦
        (immersionMetric X y)⁻¹ i 0 * secondFundMatrix X y 0 j +
          (immersionMetric X y)⁻¹ i 1 * secondFundMatrix X y 1 j :=
      funext fun y ↦ by simp [shapeMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hsf]
    exact ((hginv i 0).mul (hh 0 j)).add ((hginv i 1).mul (hh 1 j))
  have hfun : gaussCurvature X = fun y ↦
      shapeMatrix X y 0 0 * shapeMatrix X y 1 1 - shapeMatrix X y 0 1 * shapeMatrix X y 1 0 :=
    funext fun y ↦ by rw [gaussCurvature_def, Matrix.det_fin_two]
  rw [hfun]
  exact ((hsh 0 0).mul (hsh 1 1)).sub ((hsh 0 1).mul (hsh 1 0))

private lemma continuousOn_secondFundNormSq_of_contDiffOn {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContinuousOn (secondFundNormSq X) U := by
  have hfun : secondFundNormSq X = fun y ↦
      twoMeanCurvature X y ^ 2 - 2 * gaussCurvature X y :=
    funext fun y ↦ by rw [secondFundNormSq_eq, meanCurvature_def]; ring
  rw [hfun]
  exact ((continuousOn_twoMeanCurvature hU hX hx).pow 2).sub
    (continuousOn_const.mul (continuousOn_gaussCurvature_of_contDiffOn hU hX hx))

private lemma continuousOn_immersionLaplaceBeltrami {X : Plane2 → Space3} {f : Plane2 → ℝ}
    {U : Set Plane2} (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    (hx : ∀ x ∈ U, areaDensity X x ≠ 0) (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (immersionLaplaceBeltrami X f) U := by
  intro y hyU
  have hyN := hU.mem_nhds hyU
  have hX_s : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  have hρc : ContinuousAt (areaDensity X) y :=
    (continuousOn_areaDensity_of_contDiffOn hU hX hx).continuousAt hyN
  let flux : Fin 2 → Plane2 → ℝ := fun i w ↦
    areaDensity X w * ∑ j : Fin 2, (immersionMetric X w)⁻¹ i j * fderiv ℝ f w (planeBasisVec j)
  have hflux_cd : ∀ i : Fin 2, ContDiffAt ℝ 1 (flux i) y := fun i ↦ by
    have hρ1 := (contDiffOn_areaDensity hU hX_s hx).contDiffAt hyN
    have hinv1 := fun j ↦ (contDiffOn_inv_immersionMetric hU hX hx i j).contDiffAt hyN
    have hdf : ∀ j : Fin 2, ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ f z (planeBasisVec j)) y :=
      fun j ↦ ((hf.contDiffAt hyN).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact hρ1.mul (ContDiffAt.sum fun j _ ↦ (hinv1 j).mul (hdf j))
  have ht : ∀ i : Fin 2, ContinuousAt (fun z ↦ fderiv ℝ (flux i) z (planeBasisVec i)) y :=
    fun i ↦
      ((hflux_cd i).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hsum_cont : ContinuousAt
      (fun z ↦ ∑ i : Fin 2, fderiv ℝ (flux i) z (planeBasisVec i)) y := by
    simp_rw [Fin.sum_univ_two]
    exact (ht 0).add (ht 1)
  have hfun : immersionLaplaceBeltrami X f = fun z ↦
      (areaDensity X z)⁻¹ * ∑ i : Fin 2, fderiv ℝ (flux i) z (planeBasisVec i) :=
    funext (immersionLaplaceBeltrami_def X f)
  rw [hfun]
  exact ((hρc.inv₀ (hx y hyU)).mul hsum_cont).continuousWithinAt

private lemma continuousOn_eulerLagrangeCH {c₀ : ℝ} {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 4 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContinuousOn (eulerLagrangeCH c₀ X) U := by
  have hX2 : ContDiffOn ℝ 2 X U := hX.of_le (by norm_num)
  have h2H_cd := contDiffOn_twoMeanCurvature hU hX hx
  have h2H_cont := h2H_cd.continuousOn
  have hK_cont := continuousOn_gaussCurvature_of_contDiffOn hU hX2 hx
  have hlap := continuousOn_immersionLaplaceBeltrami hU hX2 hx h2H_cd
  have hfun : eulerLagrangeCH c₀ X = fun y ↦
      immersionLaplaceBeltrami X (twoMeanCurvature X) y +
        (twoMeanCurvature X y - c₀) *
          (2 * (twoMeanCurvature X y / 2) ^ 2 - 2 * gaussCurvature X y +
            c₀ * (twoMeanCurvature X y / 2)) :=
    funext fun y ↦ by rw [eulerLagrangeCH_def, meanCurvature_def]
  rw [hfun]
  exact hlap.add ((h2H_cont.sub continuousOn_const).mul
    (((continuousOn_const.mul ((h2H_cont.div_const 2).pow 2)).sub
      (continuousOn_const.mul hK_cont)).add (continuousOn_const.mul (h2H_cont.div_const 2))))

private lemma integrableOn_of_continuousOn_zero_outside {U K : Set Plane2}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {φ : Plane2 → ℝ}
    (hφc : ContinuousOn φ U) (hφ0 : ∀ x ∉ K, φ x = 0) :
    IntegrableOn φ U := by
  have hIntK : IntegrableOn φ K := (hφc.mono hKU).integrableOn_compact hK
  have hIntDiff : IntegrableOn φ (U \ K) :=
    integrableOn_zero.congr_fun (fun x hx ↦ (hφ0 x hx.2).symm)
      (hU.sdiff hK.isClosed).measurableSet
  simpa [Set.union_sdiff_self, Set.union_eq_self_of_subset_left hKU] using hIntK.union hIntDiff

/-- Unintegrated first variation of the Canham--Helfrich bending energy (`\eqref{eq:firstvar0}`,
line 130):
`δ_η F_CH = κ ∫_U [(2H - c₀)(Δ_g η + |A|² η) - H (2H - c₀)² η] dA`. -/
theorem hasDerivAt_helfrichEnergy_normalVariation_raw {κ c₀ : ℝ} {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 3 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {η : Plane2 → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ U)
    (hInt : IntegrableOn (fun x ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) S) :
    HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (normalVariation X η t))
      (κ * ∫ x in U,
        ((twoMeanCurvature X x - c₀) *
          (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) -
          meanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x) *
        areaDensity X x) 0 := by
  classical
  let V : Plane2 → Space3 := fun y ↦ η y • unitNormal X y
  have hX_sum : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  have hV_cd : ContDiff ℝ 2 V := contDiff_normalVec hU hX_sum hx hη hsupp
  have hV_supp : HasCompactSupport V := hasCompactSupport_normalVec hc
  have hV_tsupp : tsupport V ⊆ U := (tsupport_normalVec_subset X η).trans hsupp
  let K := tsupport V
  have hK : IsCompact K := hV_supp.isCompact
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by norm_num)
  have hV1 : ContDiff ℝ 1 V := hV_cd.of_le (by norm_num)
  obtain ⟨δ, hδ_pos, m₀, hm₀_pos, _, _, hm₀_bd, _⟩ :=
    exists_pos_delta_additiveVariation hU hK hV_tsupp hX1 hx hV1
  let G : ℝ → Plane2 → ℝ := fun t x ↦
    (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
      areaDensity (additiveVariation X V t) x
  let Gt : ℝ → Plane2 → ℝ := fun t x ↦
    fderiv ℝ (jetHelfrichIntegrand c₀) (immersionJet X x + t • immersionJet V x)
      (immersionJet V x)
  have hG_eq : ∀ x ∉ K, ∀ t : ℝ, G t x = G 0 x := by
    intro x hxK t
    have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    have hev : additiveVariation X V t =ᶠ[𝓝 x] X := by
      filter_upwards [hV0] with y hy
      simp [additiveVariation_def, hy]
    have hev0 : additiveVariation X V 0 = X := additiveVariation_zero X V
    have hfd : ∀ᶠ y in 𝓝 x, fderiv ℝ (additiveVariation X V t) y = fderiv ℝ X y :=
      hev.eventuallyEq_nhds.mono fun _ h ↦ h.fderiv_eq
    have hρ_eq : areaDensity (additiveVariation X V t) x = areaDensity X x := by
      simp only [areaDensity_def, hev.fderiv_eq]
    have hg_eq : immersionMetric (additiveVariation X V t) x = immersionMetric X x := by
      ext i j; simp only [immersionMetric_apply, hev.fderiv_eq]
    have hn_eq : unitNormal (additiveVariation X V t) x = unitNormal X x := by
      simp only [unitNormal_def, hρ_eq, hev.fderiv_eq]
    have hh_eq : secondFundMatrix (additiveVariation X V t) x = secondFundMatrix X x := by
      ext i j
      rw [secondFundMatrix_apply, secondFundMatrix_apply, hn_eq]
      have hp : (fun y ↦ fderiv ℝ (additiveVariation X V t) y (planeBasisVec j)) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ X y (planeBasisVec j) := hfd.mono fun _ h ↦ by simp [h]
      rw [hp.fderiv_eq]
    have h2H_eq : twoMeanCurvature (additiveVariation X V t) x = twoMeanCurvature X x := by
      simp only [twoMeanCurvature_def, shapeMatrix_def, hg_eq, hh_eq]
    simp only [G, h2H_eq, hρ_eq, hev0]
  have hGt_zero : ∀ x ∈ U, x ∉ K → Gt 0 x = 0 := by
    intro x _ hxK
    have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    have hfdV : fderiv ℝ V =ᶠ[𝓝 x] 0 := by
      filter_upwards [hV0.eventuallyEq_nhds] with y hy
      simp [hy.fderiv_eq]
    have hjet0 : immersionJet V x = 0 := by
      ext1
      · ext i; simp [immersionJet, hfdV.self_of_nhds]
      · ext i j
        have hev_j : (fun y ↦ fderiv ℝ V y (planeBasisVec j)) =ᶠ[𝓝 x] 0 :=
          hfdV.mono fun _ h ↦ by simp [h]
        simp [immersionJet, hev_j.fderiv_eq]
    simp [Gt, hjet0]
  have hX2 : ContDiffOn ℝ 2 X U := hX.of_le (by norm_num)
  have hV2 : ContDiffOn ℝ 2 V U := hV_cd.contDiffOn
  have hJetX_cont : ContinuousOn (immersionJet X) U := continuousOn_immersionJet hU hX2
  have hJetV_cont : ContinuousOn (immersionJet V) U := continuousOn_immersionJet hU hV2
  have hne_mem : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ,
      areaDensity (additiveVariation X V t) x ≠ 0 := fun x hxK t ht ↦
    (hm₀_pos.trans_le (hm₀_bd x hxK t ht)).ne'
  have hG_cont : ∀ t ∈ Ioo (-δ) δ, ContinuousOn (G t) U := by
    intro t ht x hxU
    by_cases hxK : x ∈ K
    · have hc_jet : ContinuousWithinAt
          (fun y ↦ jetHelfrichIntegrand c₀ (immersionJet X y + t • immersionJet V y)) U x := by
        have hcross_ne : jetCross (immersionJet X x + t • immersionJet V x) ≠ 0 := by
          have hXat := (hX.contDiffAt (hU.mem_nhds hxU)).of_le (m := 2) (by norm_num)
          have hVat := hV_cd.contDiffAt (x := x)
          rw [← immersionJet_additiveVariation hXat hVat t]
          exact immersionJet_cross_ne_zero (hne_mem x hxK t ht)
        have hf_cont : ContinuousAt (jetHelfrichIntegrand c₀)
            (immersionJet X x + t • immersionJet V x) :=
          (contDiffAt_jetHelfrichIntegrand c₀ hcross_ne).continuousAt
        have hsum_cont : ContinuousWithinAt
            (fun y ↦ immersionJet X y + t • immersionJet V y) U x :=
          (hJetX_cont x hxU).add ((hJetV_cont x hxU).const_smul t)
        exact hf_cont.continuousWithinAt.comp
          (f := fun y : Plane2 ↦ immersionJet X y + t • immersionJet V y)
          hsum_cont (mapsTo_univ _ _)
      have hGt_eq_on : ∀ y ∈ U,
          jetHelfrichIntegrand c₀ (immersionJet X y + t • immersionJet V y) = G t y := by
        intro y hyU
        by_cases hyK : y ∈ K
        · have hXat := (hX.contDiffAt (hU.mem_nhds hyU)).of_le (m := 2) (by norm_num)
          have hVat := hV_cd.contDiffAt (x := y)
          rw [← immersionJet_additiveVariation hXat hVat t]
          exact immersionJet_helfrich (hne_mem y hyK t ht)
        · have hV0 : V =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyK
          have hjetV0 : immersionJet V y = 0 := by
            have hfdV : fderiv ℝ V =ᶠ[𝓝 y] 0 := by
              filter_upwards [hV0.eventuallyEq_nhds] with z hz
              simp [hz.fderiv_eq]
            ext1
            · ext i; simp [immersionJet, hfdV.self_of_nhds]
            · ext i j
              have hj : (fun z ↦ fderiv ℝ V z (planeBasisVec j)) =ᶠ[𝓝 y] 0 :=
                hfdV.mono fun _ h ↦ by simp [h]
              simp [immersionJet, hj.fderiv_eq]
          rw [hjetV0, smul_zero, add_zero, immersionJet_helfrich (hx y hyU), hG_eq y hyK t]
          simp [G, additiveVariation_zero]
      refine hc_jet.congr (fun y hyU ↦ (hGt_eq_on y hyU).symm) (hGt_eq_on x hxU).symm
    · have hU_compl : U ∩ Kᶜ ∈ 𝓝 x :=
        (hU.inter (isClosed_tsupport V).isOpen_compl).mem_nhds ⟨hxU, hxK⟩
      have hev_G : G t =ᶠ[𝓝 x] fun y ↦ (twoMeanCurvature X y - c₀) ^ 2 * areaDensity X y := by
        filter_upwards [hU_compl] with y hy
        rw [hG_eq y hy.2 t]
        simp [G, additiveVariation_zero]
      have hG0_cont : ContinuousAt
          (fun y ↦ (twoMeanCurvature X y - c₀) ^ 2 * areaDensity X y) x := by
        have h2H_cont := (continuousOn_twoMeanCurvature hU hX2 hx).continuousAt (hU.mem_nhds hxU)
        have hρ_cont :=
          (continuousOn_areaDensity_of_contDiffOn hU hX2 hx).continuousAt (hU.mem_nhds hxU)
        exact ((h2H_cont.sub continuousAt_const).pow 2).mul hρ_cont
      exact (hG0_cont.congr_of_eventuallyEq hev_G).continuousWithinAt
  have hderiv : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun s ↦ G s x) (Gt t x) t := by
    intro x hxK t ht
    have hxU := hV_tsupp hxK
    have hXat := (hX.contDiffAt (hU.mem_nhds hxU)).of_le (m := 2) (by norm_num)
    have hVat := hV_cd.contDiffAt (x := x)
    have hcross_ne : jetCross (immersionJet X x + t • immersionJet V x) ≠ 0 := by
      rw [← immersionJet_additiveVariation hXat hVat t]
      exact immersionJet_cross_ne_zero (hne_mem x hxK t ht)
    have hf_cd := (contDiffAt_jetHelfrichIntegrand c₀ hcross_ne).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ ↦ immersionJet X x + s • immersionJet V x)
        (immersionJet V x) t := by
      simpa using ((hasDerivAt_id t).smul_const (immersionJet V x)).const_add (immersionJet X x)
    have hcomp0 : HasDerivAt
        ((jetHelfrichIntegrand c₀) ∘ fun s : ℝ ↦ immersionJet X x + s • immersionJet V x)
        (Gt t x) t :=
      hf_cd.hasFDerivAt.comp_hasDerivAt t hline
    have hcomp : HasDerivAt
        (fun s ↦ jetHelfrichIntegrand c₀ (immersionJet X x + s • immersionJet V x))
        (Gt t x) t := hcomp0
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [← immersionJet_additiveVariation hXat hVat s]
    exact (immersionJet_helfrich (hne_mem x hxK s hs)).symm
  have hGt_cont_prod : ContinuousOn (fun p : ℝ × Plane2 ↦ Gt p.1 p.2)
      (Icc (-(δ / 2)) (δ / 2) ×ˢ K) := by
    intro ⟨t, x⟩ ⟨ht, hxK⟩
    have ht_ioo : t ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hxU := hV_tsupp hxK
    have hXat := (hX.contDiffAt (hU.mem_nhds hxU)).of_le (m := 2) (by norm_num)
    have hVat := hV_cd.contDiffAt (x := x)
    have hcross_ne : jetCross (immersionJet X x + t • immersionJet V x) ≠ 0 := by
      rw [← immersionJet_additiveVariation hXat hVat t]
      exact immersionJet_cross_ne_zero (hne_mem x hxK t ht_ioo)
    have hcd1 : ContDiffAt ℝ 1 (jetHelfrichIntegrand c₀)
        (immersionJet X x + t • immersionJet V x) :=
      (contDiffAt_jetHelfrichIntegrand c₀ hcross_ne).of_le (by norm_num)
    have hfd_cont : ContinuousAt (fderiv ℝ (jetHelfrichIntegrand c₀))
        (immersionJet X x + t • immersionJet V x) :=
      (hcd1.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hmaps : MapsTo (Prod.snd : ℝ × Plane2 → Plane2)
        (Icc (-(δ / 2)) (δ / 2) ×ˢ K) U := fun _ h ↦ hV_tsupp h.2
    have hX_snd : ContinuousWithinAt ((immersionJet X) ∘ Prod.snd)
        (Icc (-(δ / 2)) (δ / 2) ×ˢ K) (t, x) :=
      (hJetX_cont x hxU).comp continuousWithinAt_snd hmaps
    have hV_snd : ContinuousWithinAt ((immersionJet V) ∘ Prod.snd)
        (Icc (-(δ / 2)) (δ / 2) ×ˢ K) (t, x) :=
      (hJetV_cont x hxU).comp continuousWithinAt_snd hmaps
    have hp_cont : ContinuousWithinAt
        (fun p : ℝ × Plane2 ↦ immersionJet X p.2 + p.1 • immersionJet V p.2)
        (Icc (-(δ / 2)) (δ / 2) ×ˢ K) (t, x) :=
      hX_snd.fun_add (continuousWithinAt_fst.fun_smul hV_snd)
    have hfd_comp : ContinuousWithinAt
        (fun p : ℝ × Plane2 ↦
          fderiv ℝ (jetHelfrichIntegrand c₀) (immersionJet X p.2 + p.1 • immersionJet V p.2))
        (Icc (-(δ / 2)) (δ / 2) ×ˢ K) (t, x) :=
      hfd_cont.continuousWithinAt.comp
        (f := fun p : ℝ × Plane2 ↦ immersionJet X p.2 + p.1 • immersionJet V p.2)
        hp_cont (mapsTo_univ _ _)
    exact hfd_comp.clm_apply hV_snd
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hGt_cont_prod
  have hGt0_eq : ∀ x ∈ U, Gt 0 x =
      2 * (twoMeanCurvature X x - c₀) *
          (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) * areaDensity X x -
        twoMeanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x * areaDensity X x := by
    intro x hxU
    have h0_add : HasDerivAt (fun t ↦ G t x)
        (2 * (twoMeanCurvature X x - c₀) *
            (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) * areaDensity X x -
          twoMeanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x * areaDensity X x) 0 := by
      have h0 := hasDerivAt_helfrich_integrand_zero (c₀ := c₀)
        (hX.contDiffAt (hU.mem_nhds hxU)) hη.contDiffAt (hx x hxU)
      have hG_norm : (fun t ↦ G t x) = fun t ↦
          (twoMeanCurvature (normalVariation X η t) x - c₀) ^ 2 *
            areaDensity (normalVariation X η t) x := by
        ext t
        have hV_eq : additiveVariation X V t = normalVariation X η t := by
          ext y; simp [additiveVariation_def, normalVariation_def, V]
        simp [G, hV_eq]
      rwa [hG_norm]
    have hXat := (hX.contDiffAt (hU.mem_nhds hxU)).of_le (m := 2) (by norm_num)
    have hVat := hV_cd.contDiffAt (x := x)
    have hcross_ne : jetCross (immersionJet X x) ≠ 0 :=
      immersionJet_cross_ne_zero (hx x hxU)
    have hf_cd := (contDiffAt_jetHelfrichIntegrand c₀ hcross_ne).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ ↦ immersionJet X x + s • immersionJet V x)
        (immersionJet V x) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (immersionJet V x)).const_add
        (immersionJet X x)
    have hf_at : HasFDerivAt (jetHelfrichIntegrand c₀)
        (fderiv ℝ (jetHelfrichIntegrand c₀) (immersionJet X x + (0 : ℝ) • immersionJet V x))
        (immersionJet X x + (0 : ℝ) • immersionJet V x) := by
      simpa using hf_cd.hasFDerivAt
    have hcomp0 : HasDerivAt
        ((jetHelfrichIntegrand c₀) ∘ fun s : ℝ ↦ immersionJet X x + s • immersionJet V x)
        (Gt 0 x) (0 : ℝ) :=
      hf_at.comp_hasDerivAt (0 : ℝ) hline
    have hcomp : HasDerivAt
        (fun s ↦ jetHelfrichIntegrand c₀ (immersionJet X x + s • immersionJet V x))
        (Gt 0 x) (0 : ℝ) := hcomp0
    have hρ_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), areaDensity (additiveVariation X V s) x ≠ 0 := by
      have hρ_cont : ContinuousAt
          (fun s : ℝ ↦ jetAreaDensity (immersionJet X x + s • immersionJet V x)) (0 : ℝ) := by
        have hc : ContinuousAt
            (fun q : Jet2 ↦ Real.sqrt (inner ℝ (jetCross q) (jetCross q)))
            (immersionJet X x) :=
          (contDiff_jetCross.continuous.continuousAt.inner
            contDiff_jetCross.continuous.continuousAt).sqrt
        exact hc.comp_of_eq hline.continuousAt (by simp)
      have hρ_pos : 0 < jetAreaDensity (immersionJet X x + (0 : ℝ) • immersionJet V x) := by
        rw [zero_smul, add_zero, immersionJet_areaDensity]
        have hnn : 0 ≤ areaDensity X x := by rw [areaDensity_def]; exact norm_nonneg _
        exact hnn.lt_of_ne' (hx x hxU)
      filter_upwards [hρ_cont.eventually_ne hρ_pos.ne'] with s hs
      rwa [← immersionJet_additiveVariation hXat hVat s, immersionJet_areaDensity] at hs
    have hderiv_gt0 : HasDerivAt (fun s : ℝ ↦ G s x) (Gt 0 x) (0 : ℝ) := by
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hρ_ev] with s hs
      rw [← immersionJet_additiveVariation hXat hVat s]
      exact (immersionJet_helfrich hs).symm
    exact hderiv_gt0.unique h0_add
  have hGt0_cont : ContinuousOn (Gt 0) U := by
    have h2H_cont := continuousOn_twoMeanCurvature hU hX2 hx
    have hρ_cont := continuousOn_areaDensity_of_contDiffOn hU hX2 hx
    have hA2_cont := continuousOn_secondFundNormSq_of_contDiffOn hU hX2 hx
    have hlap_cont := continuousOn_immersionLaplaceBeltrami hU hX2 hx hη.contDiffOn
    refine ContinuousOn.congr ?_ hGt0_eq
    have hη_cont : ContinuousOn η U := hη.continuous.continuousOn
    exact ((((continuousOn_const.mul (h2H_cont.sub continuousOn_const)).mul
      (hlap_cont.add (hA2_cont.mul hη_cont))).mul hρ_cont).sub
      ((((h2H_cont.mul ((h2H_cont.sub continuousOn_const).pow 2)).mul hη_cont).mul hρ_cont)))
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  have hderiv2 : ∀ x ∈ K, ∀ t ∈ Ioo (-(δ / 2)) (δ / 2), HasDerivAt (fun s ↦ G s x) (Gt t x) t :=
    fun x hxK t ht ↦ hderiv x hxK t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbound2 : ∀ x ∈ K, ∀ t ∈ Ioo (-(δ / 2)) (δ / 2), ‖Gt t x‖ ≤ B :=
    fun x hxK t ht ↦ hB (t, x) ⟨⟨ht.1.le, ht.2.le⟩, hxK⟩
  have hparam := hasDerivAt_setIntegral_compactSupport hU hS hUS hK hV_tsupp hδ2_pos
    (by simpa [G, additiveVariation_zero] using hInt) hG_eq hGt_zero (fun t ht ↦
      hG_cont t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hGt0_cont hderiv2 hbound2
  have hsurf : (fun t ↦ helfrichEnergy κ c₀ S (normalVariation X η t)) =
      fun t ↦ (κ / 2) * ∫ x in S, G t x := by
    ext t
    have hV_eq : additiveVariation X V t = normalVariation X η t := by
      ext y; simp [additiveVariation_def, normalVariation_def, V]
    rw [helfrichEnergy_def]
    simp [G, hV_eq]
  rw [hsurf]
  refine (hparam.const_mul (κ / 2)).congr_deriv ?_
  have hint_eq : ∫ x in U, Gt 0 x =
      2 * ∫ x in U,
        ((twoMeanCurvature X x - c₀) *
          (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) -
          meanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x) *
        areaDensity X x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hU.measurableSet fun x hxU ↦ ?_
    rw [hGt0_eq x hxU, meanCurvature_def]
    ring
  rw [hint_eq]
  ring

private lemma immersionLaplaceBeltrami_sub_const {X : Plane2 → Space3} {f : Plane2 → ℝ}
    (c : ℝ) {x : Plane2} :
    immersionLaplaceBeltrami X (fun y ↦ f y - c) x = immersionLaplaceBeltrami X f x := by
  have hfd : ∀ y, fderiv ℝ (fun z ↦ f z - c) y = fderiv ℝ f y := fun y ↦ by
    have hev : (fun z ↦ f z - c) = fun z ↦ f z + (-c) := rfl
    rw [hev, fderiv_add_const]
  simp only [immersionLaplaceBeltrami_def, hfd]

/-- Integrated covariant first variation of the Canham--Helfrich bending energy
(`\eqref{eq:firstvar}`, line 134): `δ_η F_CH = κ ∫_U E_CH η dA`. -/
theorem hasDerivAt_helfrichEnergy_normalVariation {κ c₀ : ℝ} {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 4 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {η : Plane2 → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ U)
    (hInt : IntegrableOn (fun x ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) S) :
    HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (normalVariation X η t))
      (κ * ∫ x in U, eulerLagrangeCH c₀ X x * η x * areaDensity X x) 0 := by
  have hX3 : ContDiffOn ℝ 3 X U := hX.of_le (by norm_num)
  have hX2 : ContDiffOn ℝ 2 X U := hX.of_le (by norm_num)
  have hraw := hasDerivAt_helfrichEnergy_normalVariation_raw (κ := κ) hU hS hUS hX3 hx hη hc hsupp
    hInt
  have h2H_cd : ContDiffOn ℝ 2 (twoMeanCurvature X) U := contDiffOn_twoMeanCurvature hU hX hx
  have hibp := integral_laplaceBeltrami_mul_eq_of_tsupport_subset hU hX2 hx
    (h2H_cd.sub (contDiffOn_const (c := c₀))) hη hc hsupp
  simp_rw [immersionLaplaceBeltrami_sub_const c₀] at hibp
  have hK : IsCompact (tsupport η) := hc.isCompact
  have hρ_cont := continuousOn_areaDensity_of_contDiffOn hU hX2 hx
  have h2H_cont := h2H_cd.continuousOn
  have hK_cont := continuousOn_gaussCurvature_of_contDiffOn hU hX2 hx
  have hA2_cont := continuousOn_secondFundNormSq_of_contDiffOn hU hX2 hx
  have hlap2H_cont := continuousOn_immersionLaplaceBeltrami hU hX2 hx h2H_cd
  have hlapη_cont := continuousOn_immersionLaplaceBeltrami hU hX2 hx hη.contDiffOn
  have hη_cont : ContinuousOn η U := hη.continuous.continuousOn
  have hη_out : ∀ x ∉ tsupport η, η x = 0 := fun x hxK ↦ image_eq_zero_of_notMem_tsupport hxK
  have hlapη_out : ∀ x ∉ tsupport η, immersionLaplaceBeltrami X η x = 0 := fun x hxK ↦ by
    have hη0 : η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    have hfdη : fderiv ℝ η =ᶠ[𝓝 x] 0 := by
      filter_upwards [hη0.eventuallyEq_nhds] with y hy
      simp [hy.fderiv_eq]
    have hev : (fun y ↦ areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ 0 j *
        fderiv ℝ η y (planeBasisVec j)) =ᶠ[𝓝 x] 0 :=
      hfdη.mono fun _ h ↦ by simp [h]
    have hev1 : (fun y ↦ areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ 1 j *
        fderiv ℝ η y (planeBasisVec j)) =ᶠ[𝓝 x] 0 :=
      hfdη.mono fun _ h ↦ by simp [h]
    rw [immersionLaplaceBeltrami_def, Fin.sum_univ_two, hev.fderiv_eq, hev1.fderiv_eq]
    simp
  have hI1 : IntegrableOn (fun x ↦
      (twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x * areaDensity X x) U :=
    integrableOn_of_continuousOn_zero_outside hU hK hsupp
      (((h2H_cont.sub continuousOn_const).mul hlapη_cont).mul hρ_cont)
      fun x hxK ↦ by simp [hlapη_out x hxK]
  have hI2 : IntegrableOn (fun x ↦
      ((twoMeanCurvature X x - c₀) * secondFundNormSq X x * η x -
        meanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x) * areaDensity X x) U :=
    integrableOn_of_continuousOn_zero_outside hU hK hsupp
      ((((((h2H_cont.sub (continuousOn_const (c := c₀))).mul hA2_cont).mul hη_cont).sub
        (((h2H_cont.div_const 2).mul ((h2H_cont.sub (continuousOn_const (c := c₀))).pow 2)).mul
          hη_cont)).mul hρ_cont).congr fun x _ ↦ by
            simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, meanCurvature_def])
      fun x hxK ↦ by simp [hη_out x hxK]
  have hI3 : IntegrableOn (fun x ↦
      immersionLaplaceBeltrami X (twoMeanCurvature X) x * η x * areaDensity X x) U :=
    integrableOn_of_continuousOn_zero_outside hU hK hsupp
      ((hlap2H_cont.mul hη_cont).mul hρ_cont) fun x hxK ↦ by simp [hη_out x hxK]
  have hI4 : IntegrableOn (fun x ↦
      (twoMeanCurvature X x - c₀) * (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x +
        c₀ * meanCurvature X x) * η x * areaDensity X x) U :=
    integrableOn_of_continuousOn_zero_outside hU hK hsupp
      ((((((h2H_cont.sub (continuousOn_const (c := c₀))).mul
        ((((continuousOn_const (c := 2)).mul ((h2H_cont.div_const 2).pow 2)).sub
          ((continuousOn_const (c := 2)).mul hK_cont)).add
          ((continuousOn_const (c := c₀)).mul (h2H_cont.div_const 2)))).mul
          hη_cont).mul hρ_cont)).congr fun x _ ↦ by
            simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, meanCurvature_def])
      fun x hxK ↦ by simp [hη_out x hxK]
  refine hraw.congr_deriv ?_
  have hsplit1 : (∫ x in U,
      ((twoMeanCurvature X x - c₀) *
        (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) -
        meanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x) * areaDensity X x) =
      (∫ x in U, (twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x * areaDensity X x) +
      (∫ x in U, ((twoMeanCurvature X x - c₀) * secondFundNormSq X x * η x -
        meanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x) * areaDensity X x) := by
    rw [← integral_add hI1 hI2]
    refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ by ring
  have hsplit2 : (∫ x in U, eulerLagrangeCH c₀ X x * η x * areaDensity X x) =
      (∫ x in U, immersionLaplaceBeltrami X (twoMeanCurvature X) x * η x * areaDensity X x) +
      (∫ x in U, (twoMeanCurvature X x - c₀) *
        (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x) *
        η x * areaDensity X x) := by
    rw [← integral_add hI3 hI4]
    refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
    rw [eulerLagrangeCH_def]; ring
  have halg : (∫ x in U, ((twoMeanCurvature X x - c₀) * secondFundNormSq X x * η x -
        meanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2 * η x) * areaDensity X x) =
      (∫ x in U, (twoMeanCurvature X x - c₀) *
        (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x) *
        η x * areaDensity X x) := by
    refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
    have halg_pt := eulerLagrangeCH_algebra (meanCurvature X x) (gaussCurvature X x) c₀
    have h2H_pt : twoMeanCurvature X x = 2 * meanCurvature X x := by
      rw [meanCurvature_def]; ring
    have hA2_pt : secondFundNormSq X x =
        4 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x := secondFundNormSq_eq X x
    rw [hA2_pt, h2H_pt]
    nlinarith [halg_pt]
  rw [hsplit1, hsplit2, hibp, halg]

/-- First variation of the area-and-volume constrained Canham--Helfrich Lagrangian
`F_CH[X] + λ (A[X] - A₀) + p (Vol[X] - V₀)` along normal variations (line 148):
`δ_η (F_CH + λ (A - A₀) + p (Vol - V₀)) = ∫_U (κ E_CH - 2λ H + p) η dA`. -/
theorem hasDerivAt_constrainedHelfrich_normalVariation {κ c₀ lam p A₀ V₀ : ℝ} {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 4 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {η : Plane2 → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ U)
    (hIntCH : IntegrableOn (fun x ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) S)
    (hIntA : IntegrableOn (areaDensity X) S)
    (hIntV : IntegrableOn (fun x ↦
      inner ℝ (X x) (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))))
      S) :
    HasDerivAt
      (fun t ↦ helfrichEnergy κ c₀ S (normalVariation X η t) +
        lam * (surfaceArea S (normalVariation X η t) - A₀) +
        p * (orientedVolume S (normalVariation X η t) - V₀))
      (∫ x in U, (κ * eulerLagrangeCH c₀ X x - 2 * lam * meanCurvature X x + p) *
        η x * areaDensity X x) 0 := by
  have hX2 : ContDiffOn ℝ 2 X U := hX.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hCH := hasDerivAt_helfrichEnergy_normalVariation (κ := κ) hU hS hUS hX hx hη hc hsupp
    hIntCH
  have hA := ((hasDerivAt_surfaceArea_normalVariation hU hS hUS hX2 hx hη1 hc hsupp hIntA).sub_const
    A₀).const_mul lam
  have hV :=
    ((hasDerivAt_orientedVolume_normalVariation hU hS hUS hX2 hx hη1 hc hsupp hIntV).sub_const
      V₀).const_mul p
  refine ((hCH.add hA).add hV).congr_deriv ?_
  have hK : IsCompact (tsupport η) := hc.isCompact
  have hρ_cont := continuousOn_areaDensity_of_contDiffOn hU hX2 hx
  have h2H_cont := (contDiffOn_twoMeanCurvature hU hX hx).continuousOn
  have hECH_cont := continuousOn_eulerLagrangeCH (c₀ := c₀) hU hX hx
  have hη_cont : ContinuousOn η U := hη.continuous.continuousOn
  have hη_out : ∀ x ∉ tsupport η, η x = 0 := fun x hxK ↦ image_eq_zero_of_notMem_tsupport hxK
  have hI_CH : IntegrableOn (fun x ↦ eulerLagrangeCH c₀ X x * η x * areaDensity X x) U :=
    integrableOn_of_continuousOn_zero_outside hU hK hsupp ((hECH_cont.mul hη_cont).mul hρ_cont)
      fun x hxK ↦ by simp [hη_out x hxK]
  have hI_A : IntegrableOn (fun x ↦ twoMeanCurvature X x * η x * areaDensity X x) U :=
    integrableOn_of_continuousOn_zero_outside hU hK hsupp ((h2H_cont.mul hη_cont).mul hρ_cont)
      fun x hxK ↦ by simp [hη_out x hxK]
  have hI_V : IntegrableOn (fun x ↦ η x * areaDensity X x) U :=
    integrableOn_of_continuousOn_zero_outside hU hK hsupp (hη_cont.mul hρ_cont)
      fun x hxK ↦ by simp [hη_out x hxK]
  have hI_12 : IntegrableOn (fun x ↦
      κ * (eulerLagrangeCH c₀ X x * η x * areaDensity X x) +
        (-lam) * (twoMeanCurvature X x * η x * areaDensity X x)) U :=
    (hI_CH.const_mul κ).add (hI_A.const_mul (-lam))
  calc
    κ * (∫ x in U, eulerLagrangeCH c₀ X x * η x * areaDensity X x) +
        lam * (-∫ x in U, twoMeanCurvature X x * η x * areaDensity X x) +
        p * ∫ x in U, η x * areaDensity X x
      = (∫ x in U, κ * (eulerLagrangeCH c₀ X x * η x * areaDensity X x)) +
          (∫ x in U, (-lam) * (twoMeanCurvature X x * η x * areaDensity X x)) +
          ∫ x in U, p * (η x * areaDensity X x) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
          ring
    _ = (∫ x in U, κ * (eulerLagrangeCH c₀ X x * η x * areaDensity X x) +
          (-lam) * (twoMeanCurvature X x * η x * areaDensity X x)) +
          ∫ x in U, p * (η x * areaDensity X x) := by
          rw [← integral_add (hI_CH.const_mul κ) (hI_A.const_mul (-lam))]
    _ = ∫ x in U, (κ * (eulerLagrangeCH c₀ X x * η x * areaDensity X x) +
          (-lam) * (twoMeanCurvature X x * η x * areaDensity X x)) +
          p * (η x * areaDensity X x) := by
          rw [← integral_add hI_12 (hI_V.const_mul p)]
    _ = ∫ x in U, (κ * eulerLagrangeCH c₀ X x - 2 * lam * meanCurvature X x + p) *
          η x * areaDensity X x := by
          refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
          rw [meanCurvature_def]
          ring

/-- Pointwise constrained Euler--Lagrange equation (`\eqref{eq:constrained}`, line 150):
stationarity of `F_CH + λ (A - A₀) + p (Vol - V₀)` against all `C_c^2(U)` normal variations
implies `κ E_CH - 2 λ H + p = 0` on `U`. -/
theorem constrained_helfrich_eulerLagrange_eq_zero {κ c₀ lam p A₀ V₀ : ℝ} {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 4 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    (hIntCH : IntegrableOn (fun x ↦ (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) S)
    (hIntA : IntegrableOn (areaDensity X) S)
    (hIntV : IntegrableOn (fun x ↦
      inner ℝ (X x) (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))))
      S)
    (hstat : ∀ η : Plane2 → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ U →
      deriv (fun t ↦ helfrichEnergy κ c₀ S (normalVariation X η t) +
        lam * (surfaceArea S (normalVariation X η t) - A₀) +
        p * (orientedVolume S (normalVariation X η t) - V₀)) 0 = 0) :
    ∀ x ∈ U, κ * eulerLagrangeCH c₀ X x - 2 * lam * meanCurvature X x + p = 0 := by
  classical
  let φ : Plane2 → ℝ := fun x ↦ κ * eulerLagrangeCH c₀ X x - 2 * lam * meanCurvature X x + p
  have hX2 : ContDiffOn ℝ 2 X U := hX.of_le (by norm_num)
  have hφ_cont : ContinuousOn φ U :=
    (((continuousOn_const (c := κ)).mul (continuousOn_eulerLagrangeCH (c₀ := c₀) hU hX hx)).sub
      ((continuousOn_const (c := 2 * lam)).mul
        ((contDiffOn_twoMeanCurvature hU hX hx).continuousOn.div_const 2))).add
      (continuousOn_const (c := p)) |>.congr fun x _ ↦ by
        simp only [φ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, meanCurvature_def]
  intro x hxU
  by_contra hne
  have hint_zero : ∀ η : Plane2 → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ U →
      ∫ y in U, φ y * η y * areaDensity X y = 0 := fun η hη hc hsupp ↦ by
    have hd := hasDerivAt_constrainedHelfrich_normalVariation
      (κ := κ) (c₀ := c₀) (lam := lam) (p := p) (A₀ := A₀) (V₀ := V₀)
      hU hS hUS hX hx hη hc hsupp hIntCH hIntA hIntV
    have hd_eq : ∫ y in U, φ y * η y * areaDensity X y =
        deriv (fun t ↦ helfrichEnergy κ c₀ S (normalVariation X η t) +
          lam * (surfaceArea S (normalVariation X η t) - A₀) +
          p * (orientedVolume S (normalVariation X η t) - V₀)) 0 := by
      simpa only [φ] using hd.deriv.symm
    rw [hd_eq]
    exact hstat η hη hc hsupp
  have hρ_pos : ∀ y ∈ U, 0 < areaDensity X y := fun y hyU ↦
    (by rw [areaDensity_def]; exact norm_nonneg _ : 0 ≤ areaDensity X y).lt_of_ne' (hx y hyU)
  have h_pos_false : ∀ ψ : Plane2 → ℝ, ContinuousOn ψ U →
      (∀ η : Plane2 → ℝ, ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ U →
        ∫ y in U, ψ y * η y * areaDensity X y = 0) →
      0 < ψ x → False := by
    intro ψ hψ_cont hψ_zero hψ_pos
    have hψ_at : ContinuousAt ψ x := hψ_cont.continuousAt (hU.mem_nhds hxU)
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hU.mem_nhds hxU) (hψ_at.eventually (Ioi_mem_nhds hψ_pos)))
    have hK_sub : ({x} : Set Plane2) ⊆ Metric.ball x r0 :=
      singleton_subset_iff.mpr (Metric.mem_ball_self hr0_pos)
    obtain ⟨η, hη_inf, hη_range, hη_one, hη_supp, hη_tsupp⟩ :=
      isCompact_singleton.exists_contDiff_cutoff Metric.isOpen_ball hK_sub
    have hη_tsuppU : tsupport η ⊆ U := hη_tsupp.trans fun y hy ↦ (hr0_sub hy).1
    have hη_nonneg : ∀ y, 0 ≤ η y := fun y ↦ (hη_range ⟨y, rfl⟩).1
    have hηx : η x = 1 := by
      have : x ∈ η ⁻¹' {1} := interior_subset (hη_one (mem_singleton x))
      exact this
    have hint_pos : 0 < ∫ y in U, ψ y * η y * areaDensity X y := by
      have hK : IsCompact (tsupport η) := hη_supp.isCompact
      have hf_cont : ContinuousOn (fun y ↦ ψ y * η y * areaDensity X y) U :=
        (hψ_cont.mul hη_inf.continuous.continuousOn).mul
          (continuousOn_areaDensity_of_contDiffOn hU hX2 hx)
      have hf_int : IntegrableOn (fun y ↦ ψ y * η y * areaDensity X y) U :=
        integrableOn_of_continuousOn_zero_outside hU hK hη_tsuppU hf_cont
          fun y hyK ↦ by simp [image_eq_zero_of_notMem_tsupport hyK]
      have hf_nonneg : ∀ y ∈ U, 0 ≤ ψ y * η y * areaDensity X y := by
        intro y hyU
        by_cases hyB : y ∈ Metric.ball x r0
        · exact mul_nonneg (mul_nonneg (hr0_sub hyB).2.le (hη_nonneg y))
            (by rw [areaDensity_def]; exact norm_nonneg _)
        · have hy_not : y ∉ tsupport η := fun hm ↦ hyB (hη_tsupp hm)
          simp [image_eq_zero_of_notMem_tsupport hy_not]
      have hf_x_pos : 0 < ψ x * η x * areaDensity X x := by
        rw [hηx, mul_one]
        exact mul_pos hψ_pos (hρ_pos x hxU)
      have hf_supp : 0 < volume (Function.support (fun y ↦ ψ y * η y * areaDensity X y) ∩ U) := by
        have hg_cont : ContinuousAt (fun y ↦ ψ y * η y * areaDensity X y) x :=
          hf_cont.continuousAt (hU.mem_nhds hxU)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (hU.mem_nhds hxU) (hg_cont.eventually (Ioi_mem_nhds hf_x_pos)))
        have hball_sub : Metric.ball x r ⊆
            Function.support (fun y ↦ ψ y * η y * areaDensity X y) ∩ U := fun y hy ↦
          ⟨(hr_sub hy).2.ne', (hr_sub hy).1⟩
        exact (Metric.measure_ball_pos volume x hr_pos).trans_le (measure_mono hball_sub)
      exact (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hU.measurableSet hf_nonneg) hf_int).mpr hf_supp
    have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    linarith [hψ_zero η (hη_inf.of_le h2le) hη_supp hη_tsuppU]
  rcases lt_trichotomy (φ x) 0 with hneg | h0 | hpos
  · exact h_pos_false (-φ) hφ_cont.neg (fun η hη hc hsupp ↦ by
      simp [Pi.neg_apply, integral_neg, hint_zero η hη hc hsupp]) (neg_pos.mpr hneg)
  · exact hne h0
  · exact h_pos_false φ hφ_cont hint_zero hpos

end Papers.arxiv_2609_28278
