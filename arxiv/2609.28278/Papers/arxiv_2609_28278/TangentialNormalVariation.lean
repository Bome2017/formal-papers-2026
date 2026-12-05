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

public import Papers.arxiv_2609_28278.AdditiveVariationDomination

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tangential--Normal Decomposition and Pointwise Divergence Identity for Additive Variations

Pointwise tangential--normal decomposition of an additive variation `X_t = X + t V` on the
punctured NOO domain `0 < ‖x‖ < R`, expressing the pointwise `t = 0` derivative of the Helfrich
energy density `(2H - c₀)² √det g` as an exact two-dimensional divergence
`∂₀ F₀ + ∂₁ F₁` for Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a
Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Tangential projection**: `tangField`, `tangField_apply`.
- **Pointwise divergence identity**: `deriv_helfrichDensity_additiveVariation_noo_eq_div`.

## Source correspondence

- Section 2.1.2 & Section 2.4 (`\eqref{eq:variationresidue}`, lines 116–143, 285–293) and
  Appendix A (lines 511–527): tangential diffeomorphism covariance + normal Green divergence.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Tangential projection field -/

/-- Tangential coordinate vector field `ξ^i(x) = ∑_j g^{ij}(x) ⟨V(x), ∂_j X(x)⟩` for the
tangential--normal decomposition `V = dX(ξ) + ⟨V, n⟩ n`. -/
noncomputable def tangField (X V : Plane2 → Space3) (x : Plane2) : Plane2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![∑ j : Fin 2, (immersionMetric X x)⁻¹ 0 j * inner ℝ (V x) (fderiv ℝ X x (planeBasisVec j)),
      ∑ j : Fin 2, (immersionMetric X x)⁻¹ 1 j * inner ℝ (V x) (fderiv ℝ X x (planeBasisVec j))]

/-- Coordinate evaluation of `tangField`. -/
theorem tangField_apply (X V : Plane2 → Space3) (x : Plane2) (i : Fin 2) :
    tangField X V x i =
      ∑ j : Fin 2, (immersionMetric X x)⁻¹ i j *
        inner ℝ (V x) (fderiv ℝ X x (planeBasisVec j)) := by
  fin_cases i <;> rfl

/-! ### Private 2-jet calculus and Lagrange basis decomposition -/

private abbrev AfJet1 := Fin 2 → Space3
private abbrev AfJet2 := AfJet1 × (Fin 2 → Fin 2 → Space3)

private noncomputable def afProj (i : Fin 2) : AfJet1 →L[ℝ] Space3 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) i

private noncomputable def afCoordProj (i : Fin 2) (c : Fin 3) : AfJet1 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp (afProj i)

private noncomputable def afCross (u : AfJet1) : Space3 :=
  space3Cross (u 0) (u 1)

private noncomputable def afArea (u : AfJet1) : ℝ :=
  Real.sqrt (inner ℝ (afCross u) (afCross u))

private noncomputable def afNormal (u : AfJet1) : Space3 :=
  (afArea u)⁻¹ • afCross u

private noncomputable def afCoeff (u : AfJet1) (i j : Fin 2) : Space3 :=
  let s : ℝ := match i, j with
    | 0, 0 => inner ℝ (u 1) (u 1)
    | 0, 1 => -inner ℝ (u 0) (u 1)
    | 1, 0 => -inner ℝ (u 1) (u 0)
    | 1, 1 => inner ℝ (u 0) (u 0)
  (((afArea u) ^ 2)⁻¹ * s) • afNormal u

private noncomputable def afTwoH (p : AfJet2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, inner ℝ (afCoeff p.1 i j) (p.2 j i)

private noncomputable def afDensity (c₀ : ℝ) (p : AfJet2) : ℝ :=
  (afTwoH p - c₀) ^ 2 * afArea p.1

private noncomputable def afImmJet (X : Plane2 → Space3) (x : Plane2) : AfJet2 :=
  (fun i ↦ fderiv ℝ X x (planeBasisVec i),
    fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i))

private lemma hasDerivAt_pi_fin {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : ℝ → ∀ i, F i} {f' : ∀ i, F i} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  let _ := Fintype.ofFinite ι
  rw [hasDerivAt_iff_hasFDerivAt]
  exact hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt

private lemma afArea_eq_norm (u : AfJet1) : afArea u = ‖afCross u‖ := by
  rw [afArea, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma afDensity_immJet (c₀ : ℝ) (X : Plane2 → Space3) (x : Plane2) :
    afDensity c₀ (afImmJet X x) = (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x := by
  have hρ : afArea (afImmJet X x).1 = areaDensity X x := by
    rw [afArea_eq_norm, afCross, afImmJet, areaDensity_def]
  have hn : afNormal (afImmJet X x).1 = unitNormal X x := by
    rw [afNormal, hρ, afCross, afImmJet, unitNormal_def]
  have hdet : (immersionMetric X x).det = (afArea (afImmJet X x).1) ^ 2 := by
    rw [hρ, areaDensity_sq_eq_det]
  have h2H : afTwoH (afImmJet X x) = twoMeanCurvature X x := by
    rw [afTwoH, twoMeanCurvature_def, shapeMatrix_def, Matrix.trace_fin_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.inv_def, Matrix.adjugate_fin_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Ring.inverse_eq_inv', hdet, afCoeff, hn,
      real_inner_smul_left, secondFundMatrix_apply, immersionMetric_apply]
    simp only [afImmJet]
  rw [afDensity, h2H, hρ]

private lemma contDiffAt_afDensity (c₀ : ℝ) {p : AfJet2} (hp : afCross p.1 ≠ 0) :
    ContDiffAt ℝ 2 (afDensity c₀) p := by
  have hcr : ContDiff ℝ 2 afCross := by
    have hfun : afCross = fun u ↦
        (afCoordProj 0 1 u * afCoordProj 1 2 u - afCoordProj 0 2 u * afCoordProj 1 1 u) •
          space3Vec 1 0 0 +
        (afCoordProj 0 2 u * afCoordProj 1 0 u - afCoordProj 0 0 u * afCoordProj 1 2 u) •
          space3Vec 0 1 0 +
        (afCoordProj 0 0 u * afCoordProj 1 1 u - afCoordProj 0 1 u * afCoordProj 1 0 u) •
          space3Vec 0 0 1 := by
      ext u c; fin_cases c <;> simp [afCross, afCoordProj, afProj, space3Cross_def]
    rw [hfun]
    have hc : ∀ i c, ContDiff ℝ 2 (afCoordProj i c) := fun i c ↦ (afCoordProj i c).contDiff
    exact ((((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))).smul contDiff_const |>.add
      ((((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))).smul contDiff_const)).add
      ((((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).smul contDiff_const)
  have hne : inner ℝ (afCross p.1) (afCross p.1) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hρ_u : ContDiffAt ℝ 2 afArea p.1 :=
    (hcr.contDiffAt.inner ℝ hcr.contDiffAt).sqrt hne
  have hρ_ne : afArea p.1 ≠ 0 := by rw [afArea_eq_norm]; exact norm_ne_zero_iff.mpr hp
  have hn_u : ContDiffAt ℝ 2 afNormal p.1 := (hρ_u.inv hρ_ne).smul hcr.contDiffAt
  have hinv_u : ContDiffAt ℝ 2 (fun v ↦ ((afArea v) ^ 2)⁻¹) p.1 :=
    (hρ_u.pow 2).inv (pow_ne_zero 2 hρ_ne)
  have hfst : ContDiffAt ℝ 2 (fun q : AfJet2 ↦ q.1) p :=
    (ContinuousLinearMap.fst ℝ AfJet1 (Fin 2 → Fin 2 → Space3)).contDiff.contDiffAt
  have hρ : ContDiffAt ℝ 2 (fun q : AfJet2 ↦ afArea q.1) p := hρ_u.comp p hfst
  have h2H : ContDiffAt ℝ 2 afTwoH p := by
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
    have hc_u : ContDiffAt ℝ 2 (fun v ↦ afCoeff v i j) p.1 := by
      have hp0 : ContDiffAt ℝ 2 (fun v : AfJet1 ↦ afProj 0 v) p.1 := (afProj 0).contDiff.contDiffAt
      have hp1 : ContDiffAt ℝ 2 (fun v : AfJet1 ↦ afProj 1 v) p.1 := (afProj 1).contDiff.contDiffAt
      fin_cases i <;> fin_cases j <;> dsimp only [afCoeff]
      · exact (hinv_u.mul (hp1.inner ℝ hp1)).smul hn_u
      · exact (hinv_u.mul (hp0.inner ℝ hp1).neg).smul hn_u
      · exact (hinv_u.mul (hp1.inner ℝ hp0).neg).smul hn_u
      · exact (hinv_u.mul (hp0.inner ℝ hp0)).smul hn_u
    have hs : ContDiffAt ℝ 2 (fun q : AfJet2 ↦ q.2 j i) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) i).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → Space3) j).comp
          (ContinuousLinearMap.snd ℝ AfJet1 (Fin 2 → Fin 2 → Space3)))).contDiff.contDiffAt
    exact (hc_u.comp p hfst).inner ℝ hs
  exact ((h2H.sub contDiffAt_const).pow 2).mul hρ

private lemma afImmJet_additiveVariation {X V : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (hV : ContDiffAt ℝ 2 V x) (t : ℝ) :
    afImmJet (additiveVariation X V t) x = afImmJet X x + t • afImmJet V x := by
  have hX1 := hX.fderiv_right (m := 1) (by norm_num)
  have hV1 := hV.fderiv_right (m := 1) (by norm_num)
  have hadd_f : ∀ᶠ y in 𝓝 x,
      fderiv ℝ (additiveVariation X V t) y = fderiv ℝ X y + t • fderiv ℝ V y := by
    have hXd := hX.eventually (by norm_num)
    have hVd := hV.eventually (by norm_num)
    filter_upwards [hXd, hVd] with y hyX hyV
    have h1 := (hyX.differentiableAt (by norm_num)).hasFDerivAt
    have h2 := ((hyV.differentiableAt (by norm_num)).hasFDerivAt).const_smul t
    have h3 : HasFDerivAt (additiveVariation X V t) (fderiv ℝ X y + t • fderiv ℝ V y) y :=
      (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ additiveVariation_def X V t z)
    exact h3.fderiv
  refine Prod.ext ?_ ?_
  · ext i; simp [afImmJet, hadd_f.self_of_nhds]
  · ext i j
    have hev : (fun y ↦ fderiv ℝ (additiveVariation X V t) y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ X y (planeBasisVec j) + t • fderiv ℝ V y (planeBasisVec j) := by
      filter_upwards [hadd_f] with y hy; simp [hy]
    have h1 :=
      ((hX1.clm_apply (contDiffAt_const (c := planeBasisVec j))).differentiableAt
        one_ne_zero).hasFDerivAt
    have h2 :=
      (((hV1.clm_apply (contDiffAt_const (c := planeBasisVec j))).differentiableAt
        one_ne_zero).hasFDerivAt).const_smul t
    have hfd := (h1.add h2).congr_of_eventuallyEq hev
    simp [afImmJet, hfd.fderiv]

private lemma afImmJet_add {V₁ V₂ : Plane2 → Space3} {x : Plane2}
    (hV₁ : ContDiffAt ℝ 2 V₁ x) (hV₂ : ContDiffAt ℝ 2 V₂ x) :
    afImmJet (fun y ↦ V₁ y + V₂ y) x = afImmJet V₁ x + afImmJet V₂ x := by
  have heq : (fun y ↦ V₁ y + V₂ y) = additiveVariation V₁ V₂ 1 := by
    ext y; simp [additiveVariation_def]
  rw [heq]
  simpa using afImmJet_additiveVariation hV₁ hV₂ 1

private lemma hasDerivAt_helfrichDensity_of_jet (c₀ : ℝ) {Y : ℝ → Plane2 → Space3}
    {X : Plane2 → Space3} {x : Plane2} {J' : AfJet2}
    (hx : areaDensity X x ≠ 0) (hY0 : afImmJet (Y 0) x = afImmJet X x)
    (hJ : HasDerivAt (fun t ↦ afImmJet (Y t) x) J' 0) :
    HasDerivAt
      (fun t ↦ (twoMeanCurvature (Y t) x - c₀) ^ 2 * areaDensity (Y t) x)
      (fderiv ℝ (afDensity c₀) (afImmJet X x) J') 0 := by
  have hcr : afCross (afImmJet X x).1 ≠ 0 := by
    rw [afCross, afImmJet]
    exact norm_ne_zero_iff.mp (by rwa [← areaDensity_def])
  have hf : HasFDerivAt (afDensity c₀) (fderiv ℝ (afDensity c₀) (afImmJet X x))
      (afImmJet (Y 0) x) := by
    rw [hY0]
    exact ((contDiffAt_afDensity c₀ hcr).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt 0 hJ
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  exact (afDensity_immJet c₀ (Y t) x).symm

private lemma hasDerivAt_helfrichDensity_additive_eq_jet (c₀ : ℝ) {X V : Plane2 → Space3}
    {x : Plane2} (hX : ContDiffAt ℝ 2 X x) (hV : ContDiffAt ℝ 2 V x)
    (hx : areaDensity X x ≠ 0) :
    HasDerivAt
      (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
        areaDensity (additiveVariation X V t) x)
      (fderiv ℝ (afDensity c₀) (afImmJet X x) (afImmJet V x)) 0 := by
  refine hasDerivAt_helfrichDensity_of_jet c₀ hx (by simp [additiveVariation_zero]) ?_
  have hfun : (fun t : ℝ ↦ afImmJet (additiveVariation X V t) x) =
      fun t ↦ afImmJet X x + t • afImmJet V x :=
    funext (afImmJet_additiveVariation hX hV)
  rw [hfun]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const (afImmJet V x)).const_add (afImmJet X x)).congr_deriv
    (one_smul ℝ (afImmJet V x))

private lemma space3_lagrange_decomp (a b w : Space3) :
    ‖space3Cross a b‖ ^ 2 • w =
      (inner ℝ b b * inner ℝ w a - inner ℝ a b * inner ℝ w b) • a +
      (-inner ℝ a b * inner ℝ w a + inner ℝ a a * inner ℝ w b) • b +
      inner ℝ w (space3Cross a b) • space3Cross a b := by
  rw [← real_inner_self_eq_norm_sq]
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, space3Cross_apply_zero,
      space3Cross_apply_one, space3Cross_apply_two]
    ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, space3Cross_apply_zero,
      space3Cross_apply_one, space3Cross_apply_two]
    ring
  · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, space3Cross_apply_zero,
      space3Cross_apply_one, space3Cross_apply_two]
    ring

private lemma vector_decomp_tang_normal {X V : Plane2 → Space3} {x : Plane2}
    (hx : areaDensity X x ≠ 0) :
    V x = fderiv ℝ X x (tangField X V x) +
      inner ℝ (V x) (unitNormal X x) • unitNormal X x := by
  let a := fderiv ℝ X x (planeBasisVec 0)
  let b := fderiv ℝ X x (planeBasisVec 1)
  have hdet : (immersionMetric X x).det = ‖space3Cross a b‖ ^ 2 := by
    rw [← areaDensity_sq_eq_det, areaDensity_def]
  have hne : ‖space3Cross a b‖ ^ 2 ≠ 0 := by
    rw [← areaDensity_def]; exact pow_ne_zero 2 hx
  have hξ_vec : tangField X V x =
      tangField X V x 0 • planeBasisVec 0 + tangField X V x 1 • planeBasisVec 1 := by
    ext k; fin_cases k <;> simp [planeBasisVec_apply]
  have htan : fderiv ℝ X x (tangField X V x) =
      tangField X V x 0 • a + tangField X V x 1 • b := by
    conv_lhs => rw [hξ_vec]
    rw [map_add, map_smul, map_smul]
  have hξ0 : tangField X V x 0 =
      (‖space3Cross a b‖ ^ 2)⁻¹ *
        (inner ℝ b b * inner ℝ (V x) a - inner ℝ a b * inner ℝ (V x) b) := by
    rw [tangField_apply, Fin.sum_univ_two, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Ring.inverse_eq_inv',
      hdet, immersionMetric_apply, a, b]
    ring
  have hξ1 : tangField X V x 1 =
      (‖space3Cross a b‖ ^ 2)⁻¹ *
        (-inner ℝ a b * inner ℝ (V x) a + inner ℝ a a * inner ℝ (V x) b) := by
    rw [tangField_apply, Fin.sum_univ_two, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Ring.inverse_eq_inv',
      hdet, immersionMetric_apply, a, b]
    rw [real_inner_comm b a]
    ring
  have hnorm : inner ℝ (V x) (unitNormal X x) • unitNormal X x =
      (‖space3Cross a b‖ ^ 2)⁻¹ • (inner ℝ (V x) (space3Cross a b) • space3Cross a b) := by
    rw [unitNormal_def, areaDensity_def, real_inner_smul_right, smul_smul, smul_smul]
    congr 1
    dsimp only [a, b]
    field_simp
  have hlag := space3_lagrange_decomp a b (V x)
  have hscaled := congrArg ((‖space3Cross a b‖ ^ 2)⁻¹ • ·) hlag
  simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_add] at hscaled
  rw [htan, hξ0, hξ1, hnorm]
  simpa [smul_smul] using hscaled

/-- `C²` regularity of `tangField X V` on an open nondegenerate `C³` immersion domain. -/
theorem contDiffAt_tangField {X V : Plane2 → Space3} {U : Set Plane2} (hU : IsOpen U)
    (hX : ContDiffOn ℝ 3 X U) (hx_ne : ∀ y ∈ U, areaDensity X y ≠ 0)
    (hV : ContDiff ℝ 2 V) {x : Plane2} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (tangField X V) x := by
  have hxU := hU.mem_nhds hx
  have hginv : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun y ↦ (immersionMetric X y)⁻¹ i j) x := by
    intro i j
    have hX2_at := hX.contDiffAt hxU
    have hX1_at := hX2_at.fderiv_right (m := 2) (by norm_num)
    have hmet : ∀ a b : Fin 2, ContDiffAt ℝ 2 (fun y ↦ immersionMetric X y a b) x := fun a b ↦ by
      have hfun : (fun y ↦ immersionMetric X y a b) = fun y ↦
          inner ℝ (fderiv ℝ X y (planeBasisVec a)) (fderiv ℝ X y (planeBasisVec b)) :=
        funext fun y ↦ immersionMetric_apply X y a b
      rw [hfun]
      exact (hX1_at.clm_apply contDiffAt_const).inner ℝ (hX1_at.clm_apply contDiffAt_const)
    have hdet_cd : ContDiffAt ℝ 2 (fun y ↦ (immersionMetric X y).det) x := by
      have hfun : (fun y ↦ (immersionMetric X y).det) = fun y ↦
          immersionMetric X y 0 0 * immersionMetric X y 1 1 -
            immersionMetric X y 0 1 * immersionMetric X y 1 0 :=
        funext fun y ↦ Matrix.det_fin_two _
      rw [hfun]
      exact ((hmet 0 0).mul (hmet 1 1)).sub ((hmet 0 1).mul (hmet 1 0))
    have hdet_ne : (immersionMetric X x).det ≠ 0 :=
      ((det_immersionMetric_pos_iff X x).mpr (hx_ne x hx)).ne'
    have hfun : (fun y ↦ (immersionMetric X y)⁻¹ i j) = fun y ↦
        ((immersionMetric X y).det)⁻¹ * Matrix.adjugate (immersionMetric X y) i j := by
      ext y; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hfun]
    refine (hdet_cd.inv hdet_ne).mul ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    · exact hmet 1 1
    · exact (hmet 0 1).neg
    · exact (hmet 1 0).neg
    · exact hmet 0 0
  have hcomp : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun y ↦ tangField X V y i) x := by
    intro i
    have hfun : (fun y ↦ tangField X V y i) = fun y ↦
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          inner ℝ (V y) (fderiv ℝ X y (planeBasisVec j)) := funext fun y ↦ tangField_apply X V y i
    rw [hfun]
    refine ContDiffAt.sum fun j _ ↦ (hginv i j).mul ?_
    have hdX := (hX.contDiffAt hxU).fderiv_right (m := 2) (by norm_num)
    exact hV.contDiffAt.inner ℝ (hdX.clm_apply contDiffAt_const)
  have hvec : tangField X V = fun y ↦
      tangField X V y 0 • planeBasisVec 0 + tangField X V y 1 • planeBasisVec 1 := by
    ext y k; fin_cases k <;> simp [planeBasisVec_apply]
  rw [hvec]
  exact ((hcomp 0).smul contDiffAt_const).add ((hcomp 1).smul contDiffAt_const)

/-- `C²` regularity of the scalar normal trace `⟨V, n⟩` on an open nondegenerate `C³` domain. -/
theorem contDiffAt_normalTrace {X V : Plane2 → Space3} {U : Set Plane2} (hU : IsOpen U)
    (hX : ContDiffOn ℝ 3 X U) (hx_ne : ∀ y ∈ U, areaDensity X y ≠ 0)
    (hV : ContDiff ℝ 2 V) {x : Plane2} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (fun y ↦ inner ℝ (V y) (unitNormal X y)) x := by
  have hxU := hU.mem_nhds hx
  have hX_sum : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  have hn := (contDiffOn_unitNormal hU hX_sum hx_ne).contDiffAt hxU
  exact hV.contDiffAt.inner ℝ hn

/-! ### Tangential variation via diffeomorphism flow `Φ_t(y) = y + t • ξ(y)` -/

private lemma hasDerivAt_immJet_flow {X : Plane2 → Space3} {ξ : Plane2 → Plane2} {x : Plane2}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 2 ξ x) :
    HasDerivAt
      (fun t : ℝ ↦ afImmJet (fun y ↦ X (y + t • ξ y)) x)
      (afImmJet (fun y ↦ fderiv ℝ X y (ξ y)) x) 0 := by
  let Φ : ℝ → Plane2 → Plane2 := fun t y ↦ y + t • ξ y
  have hX2 : ContDiffAt ℝ 2 X x := hX.of_le (by norm_num)
  have hX1 : ContDiffAt ℝ 1 X x := hX.of_le (by norm_num)
  have hdX2 : ContDiffAt ℝ 2 (fderiv ℝ X) x := hX.fderiv_right (m := 2) (by norm_num)
  have hdX1 : ContDiffAt ℝ 1 (fderiv ℝ X) x := hdX2.of_le (by norm_num)
  have hddX1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ X)) x := hdX2.fderiv_right (m := 1) (by norm_num)
  have hξ1 : ContDiffAt ℝ 1 ξ x := hξ.of_le (by norm_num)
  have hdξ1 : ContDiffAt ℝ 1 (fderiv ℝ ξ) x := hξ.fderiv_right (m := 1) (by norm_num)
  have hΦ_fderiv : ∀ t : ℝ, ∀ᶠ y in 𝓝 x,
      fderiv ℝ (Φ t) y = ContinuousLinearMap.id ℝ Plane2 + t • fderiv ℝ ξ y := by
    intro t
    filter_upwards [hξ1.eventually (by norm_num)] with y hy
    have h1 := hasFDerivAt_id (𝕜 := ℝ) y
    have h2 := (hy.differentiableAt one_ne_zero).hasFDerivAt.const_smul t
    exact (h1.add h2).fderiv
  have hΦ_cont_t : ContinuousAt (fun t : ℝ ↦ Φ t x) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hΦ0 : Φ 0 x = x := by simp [Φ]
  have hΦ_hasD : HasDerivAt (fun t : ℝ ↦ Φ t x) (ξ x) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (ξ x)).const_add x).congr_deriv (one_smul ℝ (ξ x))
  have hcomp_fderiv : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x,
      fderiv ℝ (X ∘ Φ t) y =
        (fderiv ℝ X (Φ t y)).comp (ContinuousLinearMap.id ℝ Plane2 + t • fderiv ℝ ξ y) := by
    have hXev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ X z :=
      (hX1.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hXev
    have hΦ_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Φ t x ∈ U :=
      hΦ_cont_t.preimage_mem_nhds (by rw [hΦ0]; exact hU_open.mem_nhds hxU)
    filter_upwards [hΦ_nhds] with t ht
    have hΦ_cont_y : ContinuousAt (Φ t) x :=
      continuousAt_id.add (hξ1.continuousAt.const_smul t)
    have hyU : ∀ᶠ y in 𝓝 x, Φ t y ∈ U := hΦ_cont_y.preimage_mem_nhds (hU_open.mem_nhds ht)
    filter_upwards [hyU, hΦ_fderiv t, hξ1.eventually (by norm_num)] with y hyU' _ hξy
    have h1 : HasFDerivAt X (fderiv ℝ X (Φ t y)) (Φ t y) := (hU_sub hyU').hasFDerivAt
    have h2 : HasFDerivAt (Φ t) (ContinuousLinearMap.id ℝ Plane2 + t • fderiv ℝ ξ y) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).add ((hξy.differentiableAt one_ne_zero).hasFDerivAt.const_smul t)
    exact (h1.comp y h2).fderiv
  have hVtan_fderiv : ∀ᶠ y in 𝓝 x, ∀ v : Plane2,
      fderiv ℝ (fun z ↦ fderiv ℝ X z (ξ z)) y v =
        fderiv ℝ (fderiv ℝ X) y v (ξ y) + fderiv ℝ X y (fderiv ℝ ξ y v) := by
    filter_upwards [hdX1.eventually (by norm_num), hξ1.eventually (by norm_num)] with y hyX hyξ v
    have h1 := (hyX.differentiableAt one_ne_zero).hasFDerivAt
    have h2 := (hyξ.differentiableAt one_ne_zero).hasFDerivAt
    rw [(h1.clm_apply h2).fderiv]
    simp [add_comm]
  have h1st : HasDerivAt (fun t : ℝ ↦ (afImmJet (fun y ↦ X (Φ t y)) x).1)
      (afImmJet (fun y ↦ fderiv ℝ X y (ξ y)) x).1 0 := by
    refine hasDerivAt_pi_fin fun i ↦ ?_
    have hev : (fun t : ℝ ↦ (afImmJet (fun y ↦ X (Φ t y)) x).1 i) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ fderiv ℝ X (Φ t x) (planeBasisVec i + t • fderiv ℝ ξ x (planeBasisVec i)) := by
      filter_upwards [hcomp_fderiv] with t ht
      change fderiv ℝ (X ∘ Φ t) x (planeBasisVec i) = _
      rw [ht.self_of_nhds]
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
        smul_apply]
    have hA : HasDerivAt (fun t : ℝ ↦ fderiv ℝ X (Φ t x)) (fderiv ℝ (fderiv ℝ X) x (ξ x)) 0 := by
      have hfd : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) x) (Φ 0 x) := by
        rw [hΦ0]; exact (hdX1.differentiableAt one_ne_zero).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hΦ_hasD
    have hB : HasDerivAt (fun t : ℝ ↦ planeBasisVec i + t • fderiv ℝ ξ x (planeBasisVec i))
        (fderiv ℝ ξ x (planeBasisVec i)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
    have hclm := hA.clm_apply hB
    rw [hΦ0, zero_smul, add_zero] at hclm
    have hsym : fderiv ℝ (fderiv ℝ X) x (ξ x) (planeBasisVec i) =
        fderiv ℝ (fderiv ℝ X) x (planeBasisVec i) (ξ x) :=
      (hX2.isSymmSndFDerivAt (by norm_num)).eq (ξ x) (planeBasisVec i)
    refine (hclm.congr_of_eventuallyEq hev).congr_deriv ?_
    change _ = fderiv ℝ (fun z ↦ fderiv ℝ X z (ξ z)) x (planeBasisVec i)
    rw [hVtan_fderiv.self_of_nhds (planeBasisVec i), hsym, add_comm]
  have h2nd : HasDerivAt (fun t : ℝ ↦ (afImmJet (fun y ↦ X (Φ t y)) x).2)
      (afImmJet (fun y ↦ fderiv ℝ X y (ξ y)) x).2 0 := by
    refine hasDerivAt_pi_fin fun i ↦ hasDerivAt_pi_fin fun j ↦ ?_
    have hev : (fun t : ℝ ↦ (afImmJet (fun y ↦ X (Φ t y)) x).2 i j) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦
          fderiv ℝ (fderiv ℝ X) (Φ t x)
            (planeBasisVec i + t • fderiv ℝ ξ x (planeBasisVec i))
            (planeBasisVec j + t • fderiv ℝ ξ x (planeBasisVec j)) +
          fderiv ℝ X (Φ t x)
            (t • fderiv ℝ (fun y ↦ fderiv ℝ ξ y (planeBasisVec j)) x (planeBasisVec i)) := by
      have hdXev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ X) z :=
        (hdX1.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hdXev
      have hΦ_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Φ t x ∈ U :=
        hΦ_cont_t.preimage_mem_nhds (by rw [hΦ0]; exact hU_open.mem_nhds hxU)
      filter_upwards [hcomp_fderiv, hΦ_nhds] with t ht htU
      have hsub : (fun y ↦ fderiv ℝ (X ∘ Φ t) y (planeBasisVec j)) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ X (Φ t y) (planeBasisVec j + t • fderiv ℝ ξ y (planeBasisVec j)) := by
        filter_upwards [ht] with y hy
        rw [hy]
        simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
          smul_apply]
      have hΦx : HasFDerivAt (Φ t)
          (ContinuousLinearMap.id ℝ Plane2 + t • fderiv ℝ ξ x) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).add
          ((hξ1.differentiableAt one_ne_zero).hasFDerivAt.const_smul t)
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ X (Φ t y))
          ((fderiv ℝ (fderiv ℝ X) (Φ t x)).comp
            (ContinuousLinearMap.id ℝ Plane2 + t • fderiv ℝ ξ x)) x :=
        ((hU_sub htU).hasFDerivAt).comp x hΦx
      have h2 : HasFDerivAt (fun y ↦ planeBasisVec j + t • fderiv ℝ ξ y (planeBasisVec j))
          (t • fderiv ℝ (fun y ↦ fderiv ℝ ξ y (planeBasisVec j)) x) x := by
        have hξj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ξ y (planeBasisVec j)) x :=
          (hdξ1.clm_apply (contDiffAt_const (c := planeBasisVec j))).differentiableAt one_ne_zero
        have hraw := (hasFDerivAt_const (planeBasisVec j) x).add (hξj.hasFDerivAt.const_smul t)
        rw [zero_add] at hraw
        exact hraw.congr_of_eventuallyEq
          (show (fun y ↦ planeBasisVec j + t • fderiv ℝ ξ y (planeBasisVec j)) =ᶠ[𝓝 x] _ from
            Eventually.of_forall fun _ ↦ rfl)
      have hclm := (h1.clm_apply h2).congr_of_eventuallyEq hsub
      change fderiv ℝ (fun y ↦ fderiv ℝ (X ∘ Φ t) y (planeBasisVec j)) x (planeBasisVec i) = _
      rw [hclm.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
      rw [add_comm]
    have hA0 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ X) (Φ t x))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x (ξ x)) 0 := by
      have hfd : HasFDerivAt (fderiv ℝ (fderiv ℝ X))
          (fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x) (Φ 0 x) := by
        rw [hΦ0]; exact (hddX1.differentiableAt one_ne_zero).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hΦ_hasD
    have hBi : HasDerivAt (fun t : ℝ ↦ planeBasisVec i + t • fderiv ℝ ξ x (planeBasisVec i))
        (fderiv ℝ ξ x (planeBasisVec i)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
    have hBj : HasDerivAt (fun t : ℝ ↦ planeBasisVec j + t • fderiv ℝ ξ x (planeBasisVec j))
        (fderiv ℝ ξ x (planeBasisVec j)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
    have hT1 := (hA0.clm_apply hBi).clm_apply hBj
    rw [hΦ0, zero_smul, add_zero, zero_smul, add_zero] at hT1
    have hA1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ X (Φ t x)) (fderiv ℝ (fderiv ℝ X) x (ξ x)) 0 := by
      have hfd : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) x) (Φ 0 x) := by
        rw [hΦ0]; exact (hdX1.differentiableAt one_ne_zero).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hΦ_hasD
    have hB1 : HasDerivAt
        (fun t : ℝ ↦ t • fderiv ℝ (fun y ↦ fderiv ℝ ξ y (planeBasisVec j)) x (planeBasisVec i))
        (fderiv ℝ (fun y ↦ fderiv ℝ ξ y (planeBasisVec j)) x (planeBasisVec i)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const _).congr_deriv (one_smul ℝ _)
    have hT2 := hA1.clm_apply hB1
    rw [hΦ0, zero_smul, map_zero, zero_add] at hT2
    have hsum := (hT1.add hT2).congr_of_eventuallyEq hev
    have hV2_ev : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ X z (ξ z)) y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ X) y (planeBasisVec j) (ξ y) +
          fderiv ℝ X y (fderiv ℝ ξ y (planeBasisVec j)) := by
      filter_upwards [hVtan_fderiv] with y hy; exact hy (planeBasisVec j)
    have hV2_1_val :
        fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ X) y (planeBasisVec j) (ξ y)) x (planeBasisVec i) =
          fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x (planeBasisVec i) (planeBasisVec j) (ξ x) +
          fderiv ℝ (fderiv ℝ X) x (planeBasisVec j) (fderiv ℝ ξ x (planeBasisVec i)) := by
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ X) y (planeBasisVec j))
          ((ContinuousLinearMap.apply ℝ (Plane2 →L[ℝ] Space3) (planeBasisVec j)).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x)) x :=
        (ContinuousLinearMap.apply ℝ (Plane2 →L[ℝ] Space3) (planeBasisVec j)).hasFDerivAt.comp x
          (hddX1.differentiableAt one_ne_zero).hasFDerivAt
      have h2 := (hξ1.differentiableAt one_ne_zero).hasFDerivAt
      rw [(h1.clm_apply h2).fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.flip_apply]
      rw [add_comm]
    have hV2_2_val :
        fderiv ℝ (fun y ↦ fderiv ℝ X y (fderiv ℝ ξ y (planeBasisVec j))) x (planeBasisVec i) =
          fderiv ℝ (fderiv ℝ X) x (planeBasisVec i) (fderiv ℝ ξ x (planeBasisVec j)) +
          fderiv ℝ X x (fderiv ℝ (fun y ↦ fderiv ℝ ξ y (planeBasisVec j)) x (planeBasisVec i)) := by
      have h1 := (hdX1.differentiableAt one_ne_zero).hasFDerivAt
      have h2 :=
        ((hdξ1.clm_apply (contDiffAt_const (c := planeBasisVec j))).differentiableAt
          one_ne_zero).hasFDerivAt
      rw [(h1.clm_apply h2).fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      rw [add_comm]
    have hV2_total : (afImmJet (fun y ↦ fderiv ℝ X y (ξ y)) x).2 i j =
        fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x (planeBasisVec i) (planeBasisVec j) (ξ x) +
        fderiv ℝ (fderiv ℝ X) x (planeBasisVec j) (fderiv ℝ ξ x (planeBasisVec i)) +
        fderiv ℝ (fderiv ℝ X) x (planeBasisVec i) (fderiv ℝ ξ x (planeBasisVec j)) +
        fderiv ℝ X x (fderiv ℝ (fun y ↦ fderiv ℝ ξ y (planeBasisVec j)) x (planeBasisVec i)) := by
      have hd1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ X) y (planeBasisVec j) (ξ y)) x :=
        ((hddX1.clm_apply (contDiffAt_const (c := planeBasisVec j))).differentiableAt
          one_ne_zero).clm_apply (hξ1.differentiableAt one_ne_zero)
      have hd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X y (fderiv ℝ ξ y (planeBasisVec j))) x :=
        (hdX1.differentiableAt one_ne_zero).clm_apply
          ((hdξ1.clm_apply (contDiffAt_const (c := planeBasisVec j))).differentiableAt one_ne_zero)
      have hfd := (hd1.hasFDerivAt.add hd2.hasFDerivAt).congr_of_eventuallyEq hV2_ev
      rw [afImmJet]
      change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ X z (ξ z)) y (planeBasisVec j)) x
        (planeBasisVec i) = _
      rw [hfd.fderiv]
      simp only [add_apply, hV2_1_val, hV2_2_val]
      abel
    have hsym2 : fderiv ℝ (fderiv ℝ X) x (fderiv ℝ ξ x (planeBasisVec i)) (planeBasisVec j) =
        fderiv ℝ (fderiv ℝ X) x (planeBasisVec j) (fderiv ℝ ξ x (planeBasisVec i)) :=
      (hX2.isSymmSndFDerivAt (by norm_num)).eq _ _
    have hsym3_12 :
        fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x (ξ x) (planeBasisVec i) (planeBasisVec j) =
          fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x (planeBasisVec i) (ξ x) (planeBasisVec j) := by
      have h := (hdX2.isSymmSndFDerivAt (by norm_num)).eq (ξ x) (planeBasisVec i)
      exact congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec j)) h
    have hsym3_23 :
        fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x (planeBasisVec i) (ξ x) (planeBasisVec j) =
          fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x (planeBasisVec i) (planeBasisVec j) (ξ x) := by
      have hev_sym : (fun y ↦ fderiv ℝ (fderiv ℝ X) y (ξ x) (planeBasisVec j)) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fderiv ℝ X) y (planeBasisVec j) (ξ x) := by
        filter_upwards [hX2.eventually (by norm_num)] with y hy
        exact (hy.isSymmSndFDerivAt (by norm_num)).eq (ξ x) (planeBasisVec j)
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ X) y (ξ x) (planeBasisVec j))
          (((ContinuousLinearMap.apply ℝ Space3 (planeBasisVec j)).comp
            (ContinuousLinearMap.apply ℝ (Plane2 →L[ℝ] Space3) (ξ x))).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x)) x :=
        ((ContinuousLinearMap.apply ℝ Space3 (planeBasisVec j)).comp
          (ContinuousLinearMap.apply ℝ (Plane2 →L[ℝ] Space3) (ξ x))).hasFDerivAt.comp x
          (hddX1.differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ X) y (planeBasisVec j) (ξ x))
          (((ContinuousLinearMap.apply ℝ Space3 (ξ x)).comp
            (ContinuousLinearMap.apply ℝ (Plane2 →L[ℝ] Space3) (planeBasisVec j))).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ X)) x)) x :=
        ((ContinuousLinearMap.apply ℝ Space3 (ξ x)).comp
          (ContinuousLinearMap.apply ℝ (Plane2 →L[ℝ] Space3) (planeBasisVec j))).hasFDerivAt.comp x
          (hddX1.differentiableAt one_ne_zero).hasFDerivAt
      have heq := (h1.congr_of_eventuallyEq hev_sym.symm).unique h2
      simpa using congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec i)) heq
    refine hsum.congr_deriv ?_
    rw [hV2_total, ← hsym2, ← hsym3_23, ← hsym3_12]
    simp only [add_apply]
  exact h1st.prodMk h2nd

private lemma hasDerivAt_helfrichDensity_tangential (c₀ : ℝ) {X : Plane2 → Space3}
    {ξ : Plane2 → Plane2} {x : Plane2} (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 2 ξ x)
    (hx : areaDensity X x ≠ 0) :
    let e := fun y ↦ (twoMeanCurvature X y - c₀) ^ 2 * areaDensity X y
    HasDerivAt
      (fun t : ℝ ↦ (twoMeanCurvature (additiveVariation X (fun y ↦ fderiv ℝ X y (ξ y)) t) x -
          c₀) ^ 2 *
        areaDensity (additiveVariation X (fun y ↦ fderiv ℝ X y (ξ y)) t) x)
      (fderiv ℝ (fun y ↦ e y * ξ y 0) x (planeBasisVec 0) +
        fderiv ℝ (fun y ↦ e y * ξ y 1) x (planeBasisVec 1)) 0 := by
  intro e
  let Vtan : Plane2 → Space3 := fun y ↦ fderiv ℝ X y (ξ y)
  have hVtan_cd : ContDiffAt ℝ 2 Vtan x :=
    (hX.fderiv_right (m := 2) (by norm_num)).clm_apply hξ
  have h1 := hasDerivAt_helfrichDensity_additive_eq_jet c₀ (hX.of_le (by norm_num)) hVtan_cd hx
  let Φ : ℝ → Plane2 → Plane2 := fun t y ↦ y + t • ξ y
  have h2 := hasDerivAt_helfrichDensity_of_jet c₀ (Y := fun t ↦ X ∘ Φ t) hx
    (by simp [Φ, Function.comp_def]) (hasDerivAt_immJet_flow hX hξ)
  have hξ1 : ContDiffAt ℝ 1 ξ x := hξ.of_le (by norm_num)
  have hdet_eq : ∀ t : ℝ, (jacobianMatrix (Φ t) x).det =
      (1 + t * fderiv ℝ ξ x (planeBasisVec 0) 0) * (1 + t * fderiv ℝ ξ x (planeBasisVec 1) 1) -
      (t * fderiv ℝ ξ x (planeBasisVec 1) 0) * (t * fderiv ℝ ξ x (planeBasisVec 0) 1) := by
    intro t
    have hΦ_fd : fderiv ℝ (Φ t) x = ContinuousLinearMap.id ℝ Plane2 + t • fderiv ℝ ξ x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).add
        ((hξ1.differentiableAt one_ne_zero).hasFDerivAt.const_smul t)).fderiv
    rw [Matrix.det_fin_two]
    simp only [jacobianMatrix_apply, hΦ_fd, add_apply, ContinuousLinearMap.id_apply, smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeBasisVec_apply]
    norm_num
  have hdet_hasD : HasDerivAt (fun t : ℝ ↦ (jacobianMatrix (Φ t) x).det)
      (fderiv ℝ ξ x (planeBasisVec 0) 0 + fderiv ℝ ξ x (planeBasisVec 1) 1) 0 := by
    rw [funext hdet_eq]
    have ha : HasDerivAt (fun t : ℝ ↦ 1 + t * fderiv ℝ ξ x (planeBasisVec 0) 0)
        (fderiv ℝ ξ x (planeBasisVec 0) 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ ξ x (planeBasisVec 0) 0)).const_add 1
    have hb : HasDerivAt (fun t : ℝ ↦ 1 + t * fderiv ℝ ξ x (planeBasisVec 1) 1)
        (fderiv ℝ ξ x (planeBasisVec 1) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ ξ x (planeBasisVec 1) 1)).const_add 1
    have hc : HasDerivAt (fun t : ℝ ↦ t * fderiv ℝ ξ x (planeBasisVec 1) 0)
        (fderiv ℝ ξ x (planeBasisVec 1) 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ ξ x (planeBasisVec 1) 0)
    have hd : HasDerivAt (fun t : ℝ ↦ t * fderiv ℝ ξ x (planeBasisVec 0) 1)
        (fderiv ℝ ξ x (planeBasisVec 0) 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ ξ x (planeBasisVec 0) 1)
    exact ((ha.mul hb).sub (hc.mul hd)).congr_deriv (by ring)
  have hdet0 : (jacobianMatrix (Φ 0) x).det = 1 := by rw [hdet_eq]; ring
  have hdet_pos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < (jacobianMatrix (Φ t) x).det :=
    hdet_hasD.continuousAt.eventually (by dsimp only; rw [hdet0]; exact Ioi_mem_nhds zero_lt_one)
  have hΦ_cont_t : ContinuousAt (fun t : ℝ ↦ Φ t x) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hΦ0 : Φ 0 x = x := by simp [Φ]
  have hX_cd2_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 X (Φ t x) := by
    have h := (hX.of_le (by norm_num) : ContDiffAt ℝ 2 X x).eventually (by norm_num)
    exact hΦ_cont_t.eventually (by dsimp only; rwa [hΦ0])
  have hρ_ne_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), areaDensity X (Φ t x) ≠ 0 := by
    have hρ_cont : ContinuousAt (areaDensity X) x := by
      have hfun_ad : areaDensity X = fun y ↦
          ‖space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1))‖ :=
        funext (areaDensity_def X)
      rw [hfun_ad]
      have h1 := (hX.fderiv_right (m := 1) (by norm_num)).continuousAt
      have hcr : Continuous (fun p : Space3 × Space3 ↦ space3Cross p.1 p.2) := by
        have hfun : (fun p : Space3 × Space3 ↦ space3Cross p.1 p.2) = fun p ↦
            (p.1 1 * p.2 2 - p.1 2 * p.2 1) • space3Vec 1 0 0 +
            (p.1 2 * p.2 0 - p.1 0 * p.2 2) • space3Vec 0 1 0 +
            (p.1 0 * p.2 1 - p.1 1 * p.2 0) • space3Vec 0 0 1 := by
          ext p c; fin_cases c <;> simp [space3Cross_def]
        rw [hfun]
        have hc : ∀ (f : Space3 × Space3 → Space3) (_ : Continuous f) (c : Fin 3),
            Continuous (fun p ↦ f p c) := fun f hf c ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
            (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.comp hf
        exact ((((hc _ continuous_fst 1).mul (hc _ continuous_snd 2)).sub
          ((hc _ continuous_fst 2).mul (hc _ continuous_snd 1))).smul continuous_const |>.add
          ((((hc _ continuous_fst 2).mul (hc _ continuous_snd 0)).sub
            ((hc _ continuous_fst 0).mul (hc _ continuous_snd 2))).smul continuous_const)).add
          ((((hc _ continuous_fst 0).mul (hc _ continuous_snd 1)).sub
            ((hc _ continuous_fst 1).mul (hc _ continuous_snd 0))).smul continuous_const)
      exact (hcr.continuousAt.comp
        ((h1.clm_apply continuousAt_const).prodMk (h1.clm_apply continuousAt_const))).norm
    have hρ_ev : ∀ᶠ y in 𝓝 x, areaDensity X y ≠ 0 :=
      hρ_cont.eventually (isOpen_ne.mem_nhds hx)
    exact hΦ_cont_t.eventually (by dsimp only; rwa [hΦ0])
  have hcov_ev :
      (fun t : ℝ ↦ (twoMeanCurvature (X ∘ Φ t) x - c₀) ^ 2 * areaDensity (X ∘ Φ t) x) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ e (Φ t x) * (jacobianMatrix (Φ t) x).det := by
    filter_upwards [hdet_pos, hX_cd2_ev, hρ_ne_ev] with t ht_det htX htρ
    have hΦ2 : ContDiffAt ℝ 2 (Φ t) x := contDiffAt_id.add (hξ.const_smul t)
    have h2H := pullback_twoMeanCurvature_eq htX hΦ2 htρ ht_det
    have hA := pullback_areaDensity_eq (htX.differentiableAt (by norm_num))
      (hΦ2.differentiableAt (by norm_num)) ht_det
    dsimp only [e]
    rw [h2H, hA]
    ring
  have he_cd : ContDiffAt ℝ 1 e x := by
    have he_eq : e = fun y ↦ afDensity c₀ (afImmJet X y) :=
      funext fun y ↦ (afDensity_immJet c₀ X y).symm
    rw [he_eq]
    have hcr : afCross (afImmJet X x).1 ≠ 0 := by
      rw [afCross, afImmJet]; exact norm_ne_zero_iff.mp (by rwa [← areaDensity_def])
    have hJ_cd : ContDiffAt ℝ 1 (afImmJet X) x := by
      have hd1 := hX.fderiv_right (m := 2) (by norm_num)
      refine ContDiffAt.prodMk ?_ ?_
      · rw [contDiffAt_pi]; intro i; exact (hd1.of_le (by norm_num)).clm_apply contDiffAt_const
      · rw [contDiffAt_pi]; intro i; rw [contDiffAt_pi]; intro j
        exact ((hd1.clm_apply contDiffAt_const).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const
    exact ((contDiffAt_afDensity c₀ hcr).of_le (by norm_num)).comp x hJ_cd
  have hΦ_hasD : HasDerivAt (fun t : ℝ ↦ Φ t x) (ξ x) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (ξ x)).const_add x).congr_deriv (one_smul ℝ (ξ x))
  have he_comp : HasDerivAt (fun t : ℝ ↦ e (Φ t x)) (fderiv ℝ e x (ξ x)) 0 := by
    have hfd : HasFDerivAt e (fderiv ℝ e x) (Φ 0 x) := by
      rw [hΦ0]; exact (he_cd.differentiableAt one_ne_zero).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hΦ_hasD
  have hprod :
      HasDerivAt (fun t : ℝ ↦ (twoMeanCurvature (X ∘ Φ t) x - c₀) ^ 2 * areaDensity (X ∘ Φ t) x)
        (fderiv ℝ e x (ξ x) * 1 +
          e x * (fderiv ℝ ξ x (planeBasisVec 0) 0 + fderiv ℝ ξ x (planeBasisVec 1) 1)) 0 := by
    have hm := he_comp.mul hdet_hasD
    rw [hΦ0, hdet0] at hm
    exact hm.congr_of_eventuallyEq hcov_ev
  rw [mul_one] at hprod
  have hval := h2.unique hprod
  refine h1.congr_deriv ?_
  rw [hval]
  have hξ_sum : ξ x = ξ x 0 • planeBasisVec 0 + ξ x 1 • planeBasisVec 1 := by
    ext k; fin_cases k <;> simp [planeBasisVec_apply]
  have hfe : fderiv ℝ e x (ξ x) =
      ξ x 0 * fderiv ℝ e x (planeBasisVec 0) + ξ x 1 * fderiv ℝ e x (planeBasisVec 1) := by
    conv_lhs => rw [hξ_sum]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcoord : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ e y * ξ y i) x (planeBasisVec i) =
        fderiv ℝ e x (planeBasisVec i) * ξ x i + e x * fderiv ℝ ξ x (planeBasisVec i) i := by
    intro i
    let proj_i : Plane2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
    have h1 := (he_cd.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ ξ y i) (proj_i.comp (fderiv ℝ ξ x)) x :=
      proj_i.hasFDerivAt.comp x (hξ1.differentiableAt one_ne_zero).hasFDerivAt
    have hmul : HasFDerivAt (fun y ↦ e y * ξ y i)
        (e x • (proj_i.comp (fderiv ℝ ξ x)) + ξ x i • fderiv ℝ e x) x :=
      (h1.mul h2).congr_of_eventuallyEq
        (show (fun y ↦ e y * ξ y i) =ᶠ[𝓝 x] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [hmul.fderiv]
    simp [proj_i]
    ring
  rw [hcoord 0, hcoord 1, hfe]
  ring

/-! ### Normal variation divergence identity on the punctured NOO domain -/

private lemma hasDerivAt_helfrichDensity_normal_noo {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {η : Plane2 → ℝ} {x : Plane2}
    (hx : 0 < ‖x‖ ∧ ‖x‖ < R) (hη : ContDiffAt ℝ 2 η x) :
    let X := nooGraphImmersion c₀ ρB z₀
    HasDerivAt
      (fun t : ℝ ↦ (twoMeanCurvature (normalVariation X η t) x - c₀) ^ 2 *
        areaDensity (normalVariation X η t) x)
      (2 * ((twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x -
        η x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x) 0 := by
  intro X
  let U : Set Plane2 := {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hX3 : ContDiffAt ℝ 3 X x :=
    (contDiffOn_nooGraphImmersion hρB hq 3).contDiffAt (hU_open.mem_nhds hx)
  have hx_ne : areaDensity X x ≠ 0 := nooGraphImmersion_areaDensity_ne_zero hρB hq hx.2
  have h2H := hasDerivAt_twoMeanCurvature_normalVariation hX3 hη hx_ne
  have hA := hasDerivAt_areaDensity_normalVariation (hX3.of_le (by norm_num))
    (hη.differentiableAt (by norm_num)) hx_ne
  have hsq : HasDerivAt (fun t ↦ (twoMeanCurvature (normalVariation X η t) x - c₀) ^ 2)
      (2 * (twoMeanCurvature X x - c₀) *
        (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x)) 0 := by
    have h := (h2H.sub_const c₀).pow 2
    rw [normalVariation_zero] at h
    refine h.congr_deriv ?_
    rw [Nat.cast_ofNat]; ring
  have hmul := hsq.mul hA
  rw [normalVariation_zero] at hmul
  have hECH0 : immersionLaplaceBeltrami X (twoMeanCurvature X) x +
      (twoMeanCurvature X x - c₀) *
        (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x) = 0 := by
    simpa only [X, eulerLagrangeCH_def] using
      nooGraphImmersion_eulerLagrangeCH_eq_zero (c₀ := c₀) (z₀ := z₀) hρB hq hx
  have hA2 := secondFundNormSq_eq X x
  have halg := eulerLagrangeCH_algebra (meanCurvature X x) (gaussCurvature X x) c₀
  have h2H_eq : twoMeanCurvature X x = 2 * meanCurvature X x := by
    rw [meanCurvature_def]; ring
  refine hmul.congr_deriv ?_
  calc
    2 * (twoMeanCurvature X x - c₀) *
        (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) * areaDensity X x +
      (twoMeanCurvature X x - c₀) ^ 2 * (-twoMeanCurvature X x * η x * areaDensity X x)
      = 2 * ((twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x +
          ((twoMeanCurvature X x - c₀) * secondFundNormSq X x -
            meanCurvature X x * (twoMeanCurvature X x - c₀) ^ 2) * η x) * areaDensity X x := by
          rw [h2H_eq]; ring
    _ = 2 * ((twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x +
          ((twoMeanCurvature X x - c₀) *
            (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x)) *
            η x) * areaDensity X x := by
          rw [hA2, h2H_eq, halg]
    _ = 2 * ((twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x -
          η x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x := by
          have hsub : (twoMeanCurvature X x - c₀) *
              (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x) =
              -immersionLaplaceBeltrami X (twoMeanCurvature X) x := by linarith [hECH0]
          rw [hsub]; ring

private lemma normal_green_div_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {η : Plane2 → ℝ} {x : Plane2}
    (hx : 0 < ‖x‖ ∧ ‖x‖ < R) (hη : ContDiffAt ℝ 2 η x) :
    let X := nooGraphImmersion c₀ ρB z₀
    let W : Fin 2 → Plane2 → ℝ := fun i y ↦
      areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
        ((twoMeanCurvature X y - c₀) * fderiv ℝ η y (planeBasisVec j) -
          η y * fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j))
    ((twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x -
      η x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x =
      fderiv ℝ (W 0) x (planeBasisVec 0) + fderiv ℝ (W 1) x (planeBasisVec 1) := by
  intro X W
  let U : Set Plane2 := {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hxU := hU_open.mem_nhds hx
  have hX4 : ContDiffOn ℝ 4 X U := contDiffOn_nooGraphImmersion hρB hq 4
  have hX2 : ContDiffOn ℝ 2 X U := hX4.of_le (by norm_num)
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX2; norm_num
  have hx_ne : ∀ y ∈ U, areaDensity X y ≠ 0 := fun y hy ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq hy.2
  have h2H_cd : ContDiffAt ℝ 2 (twoMeanCurvature X) x :=
    (contDiffOn_twoMeanCurvature hU_open hX4 hx_ne).contDiffAt hxU
  have hρ_cd : ContDiffAt ℝ 1 (areaDensity X) x :=
    (contDiffOn_areaDensity hU_open hX_sum hx_ne).contDiffAt hxU
  have hginv_cd : ∀ i j : Fin 2, ContDiffAt ℝ 1 (fun y ↦ (immersionMetric X y)⁻¹ i j) x :=
    fun i j ↦ (contDiffOn_inv_immersionMetric hU_open hX2 hx_ne i j).contDiffAt hxU
  have hA_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ areaDensity X y *
      ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j)) x := fun i ↦
    (hρ_cd.mul (ContDiffAt.sum fun j _ ↦ (hginv_cd i j).mul
      ((hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))).differentiableAt
      one_ne_zero
  have hB_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ areaDensity X y *
      ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
        fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)) x := fun i ↦
    (hρ_cd.mul (ContDiffAt.sum fun j _ ↦ (hginv_cd i j).mul
      ((h2H_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))).differentiableAt
      one_ne_zero
  have h2H_d : DifferentiableAt ℝ (fun y ↦ twoMeanCurvature X y - c₀) x :=
    ((h2H_cd.of_le (by norm_num)).sub contDiffAt_const).differentiableAt one_ne_zero
  have hη_d : DifferentiableAt ℝ η x := (hη.of_le (by norm_num)).differentiableAt one_ne_zero
  have hW_eq : ∀ i : Fin 2, W i = fun y ↦
      (twoMeanCurvature X y - c₀) *
        (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          fderiv ℝ η y (planeBasisVec j)) -
      η y *
        (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)) := by
    intro i; ext y; dsimp only [W]; simp only [Finset.mul_sum]; ring_nf
    simp only [Finset.sum_sub_distrib, mul_assoc, mul_left_comm, mul_comm]
  have hW_fd : ∀ i : Fin 2, fderiv ℝ (W i) x (planeBasisVec i) =
      (twoMeanCurvature X x - c₀) * fderiv ℝ (fun y ↦ areaDensity X y *
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j)) x
        (planeBasisVec i) -
      η x * fderiv ℝ (fun y ↦ areaDensity X y *
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)) x (planeBasisVec i) +
      areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ i j *
        (fderiv ℝ (twoMeanCurvature X) x (planeBasisVec i) * fderiv ℝ η x (planeBasisVec j) -
         fderiv ℝ η x (planeBasisVec i) * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j)) := by
    intro i
    rw [hW_eq i]
    have h1 := h2H_d.hasFDerivAt.mul (hA_d i).hasFDerivAt
    have h2 := hη_d.hasFDerivAt.mul (hB_d i).hasFDerivAt
    have hsub : HasFDerivAt (fun y ↦
        (twoMeanCurvature X y - c₀) *
          (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
            fderiv ℝ η y (planeBasisVec j)) -
        η y *
          (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
            fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j))) _ x :=
      (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hsub.fderiv]
    have hd_sub : fderiv ℝ (fun y ↦ twoMeanCurvature X y - c₀) x (planeBasisVec i) =
        fderiv ℝ (twoMeanCurvature X) x (planeBasisVec i) := by
      have h : HasFDerivAt (fun y ↦ twoMeanCurvature X y - c₀) _ x :=
        (((h2H_cd.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.sub
          (hasFDerivAt_const c₀ x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [h.fderiv]; simp
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hd_sub,
      Fin.sum_univ_two]
    ring
  have hginv_sym : (immersionMetric X x)⁻¹ 0 1 = (immersionMetric X x)⁻¹ 1 0 := by
    have hsym := immersionMetric_symm X x
    have hinv_sym : Matrix.transpose (immersionMetric X x)⁻¹ = (immersionMetric X x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsym]
    simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym 1) 0
  rw [hW_fd 0, hW_fd 1, immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def]
  have hne : areaDensity X x ≠ 0 := hx_ne x hx
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hginv_sym]
  field_simp [hne]
  ring

/-! ### Combined pointwise divergence theorem on the punctured NOO domain -/

/-- Pointwise divergence identity for the `t = 0` variation of the Helfrich energy density along
an additive variation `X_t = X + t V` (`V ∈ C²`) on the punctured NOO domain `0 < ‖x‖ < R`:
`∂_t|_{t=0} [(2H(X + t V) - c₀)² √det g(X + t V)] = ∂₀ F₀ + ∂₁ F₁`, where `F` combines the
tangential diffeomorphism flux `e(X) ξ` and twice the normal Green flux `W`. -/
theorem deriv_helfrichDensity_additiveVariation_noo_eq_div {c₀ ρB z₀ R : ℝ}
    (hρB : 0 < ρB) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    let X := nooGraphImmersion c₀ ρB z₀
    let ξ := tangField X V
    let η : Plane2 → ℝ := fun y ↦ inner ℝ (V y) (unitNormal X y)
    let e : Plane2 → ℝ := fun y ↦ (twoMeanCurvature X y - c₀) ^ 2 * areaDensity X y
    let F : Fin 2 → Plane2 → ℝ := fun i y ↦
      e y * ξ y i +
      2 * (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
        ((twoMeanCurvature X y - c₀) * fderiv ℝ η y (planeBasisVec j) -
          η y * fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)))
    deriv (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
        areaDensity (additiveVariation X V t) x) 0 =
      fderiv ℝ (F 0) x (planeBasisVec 0) + fderiv ℝ (F 1) x (planeBasisVec 1) := by
  intro X ξ η e F
  let U : Set Plane2 := {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hxU := hU_open.mem_nhds hx
  have hX4 : ContDiffOn ℝ 4 X U := contDiffOn_nooGraphImmersion hρB hq 4
  have hX3 : ContDiffOn ℝ 3 X U := hX4.of_le (by norm_num)
  have hX2 : ContDiffOn ℝ 2 X U := hX4.of_le (by norm_num)
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX2; norm_num
  have hx_ne : ∀ y ∈ U, areaDensity X y ≠ 0 := fun y hy ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq hy.2
  have hX3_at := hX3.contDiffAt hxU
  have hX2_at := hX2.contDiffAt hxU
  have hξ_cd := contDiffAt_tangField hU_open hX3 hx_ne hV hx
  have hη_cd := contDiffAt_normalTrace hU_open hX3 hx_ne hV hx
  let Vtan : Plane2 → Space3 := fun y ↦ fderiv ℝ X y (ξ y)
  let Vnorm : Plane2 → Space3 := fun y ↦ η y • unitNormal X y
  have hVtan_cd : ContDiffAt ℝ 2 Vtan x :=
    (hX3_at.fderiv_right (m := 2) (by norm_num)).clm_apply hξ_cd
  have hVnorm_cd : ContDiffAt ℝ 2 Vnorm x := by
    have hX_s2 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) X U := by convert hX3; norm_num
    exact hη_cd.smul ((contDiffOn_unitNormal hU_open hX_s2 hx_ne).contDiffAt hxU)
  have hV_eq_sum : V =ᶠ[𝓝 x] fun y ↦ Vtan y + Vnorm y := by
    filter_upwards [hxU] with y hy
    exact vector_decomp_tang_normal (hx_ne y hy)
  have hJ_V : afImmJet V x = afImmJet Vtan x + afImmJet Vnorm x := by
    have hcongr : afImmJet V x = afImmJet (fun y ↦ Vtan y + Vnorm y) x := by
      refine Prod.ext ?_ ?_
      · ext i; simp [afImmJet, hV_eq_sum.fderiv_eq]
      · ext i j
        have hev2 : (fun y ↦ fderiv ℝ V y (planeBasisVec j)) =ᶠ[𝓝 x]
            fun y ↦ fderiv ℝ (fun z ↦ Vtan z + Vnorm z) y (planeBasisVec j) := by
          filter_upwards [hV_eq_sum.fderiv (𝕜 := ℝ)] with y hy; rw [hy]
        simp [afImmJet, hev2.fderiv_eq]
    rw [hcongr, afImmJet_add hVtan_cd hVnorm_cd]
  have hD_V := hasDerivAt_helfrichDensity_additive_eq_jet c₀ hX2_at hV.contDiffAt (hx_ne x hx)
  have hD_tan_jet := hasDerivAt_helfrichDensity_additive_eq_jet c₀ hX2_at hVtan_cd (hx_ne x hx)
  have hD_norm_jet := hasDerivAt_helfrichDensity_additive_eq_jet c₀ hX2_at hVnorm_cd (hx_ne x hx)
  have hD_tan := hasDerivAt_helfrichDensity_tangential c₀ hX3_at hξ_cd (hx_ne x hx)
  have hD_norm_raw := hasDerivAt_helfrichDensity_normal_noo (z₀ := z₀) hρB hq hx hη_cd
  have hD_norm : HasDerivAt
      (fun t ↦ (twoMeanCurvature (additiveVariation X Vnorm t) x - c₀) ^ 2 *
        areaDensity (additiveVariation X Vnorm t) x)
      (2 * ((twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x -
        η x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x) 0 := by
    have hfun : (fun t ↦ additiveVariation X Vnorm t) = normalVariation X η := by
      ext t y k; simp [additiveVariation_def, normalVariation_def, Vnorm]
    simpa only [hfun] using hD_norm_raw
  have hval_tan := hD_tan_jet.unique hD_tan
  have hval_norm := hD_norm_jet.unique hD_norm
  rw [hD_V.deriv, hJ_V, map_add, hval_tan, hval_norm]
  have hgreen := normal_green_div_eq (z₀ := z₀) hρB hq hx hη_cd
  let W : Fin 2 → Plane2 → ℝ := fun i y ↦
    areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
      ((twoMeanCurvature X y - c₀) * fderiv ℝ η y (planeBasisVec j) -
        η y * fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j))
  have hF_fd : ∀ i : Fin 2, fderiv ℝ (F i) x (planeBasisVec i) =
      fderiv ℝ (fun y ↦ e y * ξ y i) x (planeBasisVec i) +
        2 * fderiv ℝ (W i) x (planeBasisVec i) := by
    intro i
    have h1 : DifferentiableAt ℝ (fun y ↦ e y * ξ y i) x := by
      have hρ_cd := (contDiffOn_areaDensity hU_open hX_sum hx_ne).contDiffAt hxU
      have h2H_cd := (contDiffOn_twoMeanCurvature hU_open hX4 hx_ne).contDiffAt hxU
      let proj_i : Plane2 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
      exact ((((h2H_cd.of_le (by norm_num)).sub contDiffAt_const).pow 2).mul hρ_cd).mul
        (proj_i.contDiff.contDiffAt.comp x (hξ_cd.of_le (by norm_num))) |>.differentiableAt
        one_ne_zero
    have h2 : DifferentiableAt ℝ (W i) x := by
      have hρ_cd := (contDiffOn_areaDensity hU_open hX_sum hx_ne).contDiffAt hxU
      have h2H_cd := (contDiffOn_twoMeanCurvature hU_open hX4 hx_ne).contDiffAt hxU
      have hginv := fun j ↦ (contDiffOn_inv_immersionMetric hU_open hX2 hx_ne i j).contDiffAt hxU
      exact (hρ_cd.mul (ContDiffAt.sum fun j _ ↦
        (hginv j).mul ((((h2H_cd.of_le (by norm_num)).sub contDiffAt_const).mul
          ((hη_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)).sub
          ((hη_cd.of_le (by norm_num)).mul ((h2H_cd.fderiv_right (m := 1)
            (by norm_num)).clm_apply contDiffAt_const))))).differentiableAt one_ne_zero
    have hsum : HasFDerivAt (F i)
        (fderiv ℝ (fun y ↦ e y * ξ y i) x + (2 : ℝ) • fderiv ℝ (W i) x) x :=
      (h1.hasFDerivAt.add (h2.hasFDerivAt.const_mul 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hsum.fderiv]
    simp
  rw [hF_fd 0, hF_fd 1]
  have hgr2 : 2 * ((twoMeanCurvature X x - c₀) * immersionLaplaceBeltrami X η x -
      η x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x =
      2 * (fderiv ℝ (W 0) x (planeBasisVec 0) + fderiv ℝ (W 1) x (planeBasisVec 1)) := by
    linarith [hgreen]
  linarith [hgr2]

end Papers.arxiv_2609_28278
