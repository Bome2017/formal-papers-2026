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

public import Papers.arxiv_2609_28278.DistributionalResidue
public import Papers.arxiv_2609_28278.HelfrichVariation

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Additive Variation Stability, Dominated Differentiation, and Tangential Divergence

Sobolev `W^{2,p}` and nondegeneracy stability along additive `C_c²` variations of the NOO graph
immersion and logarithmic-squared dominated differentiation reducing the first variation of
`helfrichEnergy` to the annulus limit `ε → 0⁺` for Hao Wu, *The Naito--Okuda--Ouyang Biconcave
Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **`W^{2,p}` and immersion stability**: `exists_wkp_additiveVariation_nooGraphImmersion`,
  `exists_pos_areaDensity_additiveVariation_nooGraphImmersion`.
- **Dominated differentiation and annulus reduction**:
  `hasDerivAt_helfrichEnergy_additiveVariation_of_tendsto`.

## Source correspondence

- Section 2.4 (lines 289–290) and Lemma 2.2 (`\label{lem:constraintbump}`, line 334):
  `W^{2,p}` immersion stability under small additive perturbations.
- Section 2.4–2.5 (lines 285–355) and Appendix A: dominated differentiation across `0` and
  tangential diffeomorphism divergence.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Sobolev `W^{2,p}` and nondegeneracy stability under additive variations -/

private lemma exists_wkp_of_contDiff_ball {f : Plane2 → ℝ} (hf : ContDiff ℝ 2 f) {r₀ : ℝ}
    {Ω : Opens Plane2} (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀)
    {p : ℝ≥0} (_hp : 1 ≤ p) [Fact (1 ≤ (p : ℝ≥0∞))] :
    ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
      TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω] f := by
  have hK : IsCompact (Metric.closedBall (0 : Plane2) r₀) := isCompact_closedBall 0 r₀
  have hΩK : (Ω : Set Plane2) ⊆ Metric.closedBall (0 : Plane2) r₀ :=
    hΩ.trans Metric.ball_subset_closedBall
  obtain ⟨u₁, hu₁_val, hu₁_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := (p : ℝ≥0∞))
      isOpen_univ (hf.of_le (by norm_num)).contDiffOn hK hΩK (subset_univ _)
  let b : OrthonormalBasis (Fin 2) ℝ Plane2 := EuclideanSpace.basisFun (Fin 2) ℝ
  have : IsFiniteMeasure (volume.restrict (Ω : Set Plane2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hΩ).trans_lt measure_ball_lt_top⟩
  have hweak2 : ∀ i j : Fin 2, ∃ g : Lp ℝ (p : ℝ≥0∞) (volume.restrict Ω),
      TauCeti.HasWeakLineDerivOn volume Ω
        (fun x : Plane2 ↦ ⟪TauCeti.W1p.gradient u₁ x, b j⟫_ℝ) g (b i) := by
    intro i j
    let d1 : Plane2 → ℝ := fun x ↦ fderiv ℝ f x (b j)
    let d2 : Plane2 → ℝ := fun x ↦ fderiv ℝ d1 x (b i)
    have hd1_cd : ContDiff ℝ 1 d1 :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hd2_cont : Continuous d2 :=
      ((hd1_cd.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane2) r₀).exists_bound_of_continuousOn
      hd2_cont.continuousOn
    have hd2_mem : MemLp d2 (p : ℝ≥0∞) (volume.restrict Ω) := by
      refine (memLp_const C).mono' hd2_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact hC x (hΩK hx)
    refine ⟨hd2_mem.toLp d2, ?_⟩
    have hw_d1 : TauCeti.HasWeakLineDerivOn volume Ω d1 d2 (b i) := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hd1_cd.continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
        (hd2_cont.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun x _ ↦ ?_
      exact ((hd1_cd.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b i))
    have hleft_ae : d1 =ᵐ[volume.restrict Ω]
        fun x : Plane2 ↦ ⟪TauCeti.W1p.gradient u₁ x, b j⟫_ℝ := by
      filter_upwards [hu₁_grad] with x hx
      rw [hx, inner_gradient_left]
    exact (hw_d1.congr_ae hleft_ae).congr_ae_deriv hd2_mem.coeFn_toLp.symm
  obtain ⟨U, hU⟩ := TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u₁ b hweak2
  refine ⟨U, ?_⟩
  rw [← TauCeti.Wkp.value_lowerOrder_one U, hU]
  exact hu₁_val

/-- Every coordinate of `additiveVariation (nooGraphImmersion c₀ ρB z₀) V t` lies in
`W^{2,p}(Ω)` for every finite `1 ≤ p < ∞` and any open `Ω ⊆ Metric.ball 0 r₀` (`0 < r₀ < R`). -/
theorem exists_wkp_additiveVariation_nooGraphImmersion {c₀ ρB z₀ R r₀ t : ℝ} (hρB : 0 < ρB)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hq : ∀ s ∈ Ioo 0 R, |nooQ c₀ ρB s| < 1)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V)
    {Ω : Opens Plane2} (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀)
    {p : ℝ≥0} (hp : 1 ≤ p) [Fact (1 ≤ (p : ℝ≥0∞))] (k : Fin 3) :
    ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
      TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω]
        fun x : Plane2 ↦ additiveVariation (nooGraphImmersion c₀ ρB z₀) V t x k := by
  let projk : Space3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  obtain ⟨UX, hUX⟩ := exists_wkp_nooGraphImmersion_coord (z₀ := z₀) hρB hr₀ hr₀R hq hΩ hp k
  obtain ⟨UV, hUV⟩ := exists_wkp_of_contDiff_ball (projk.contDiff.comp hV) hΩ hp
  refine ⟨UX + t • UV, ?_⟩
  rw [TauCeti.Wkp.value_add, TauCeti.Wkp.value_smul]
  have h_add := Lp.coeFn_add (TauCeti.Wkp.value 2 UX) (t • TauCeti.Wkp.value 2 UV)
  have h_smul := Lp.coeFn_smul t (TauCeti.Wkp.value 2 UV)
  filter_upwards [hUX, hUV, h_add, h_smul] with x hxX hxV hadd hsmul
  change (TauCeti.Wkp.value 2 UX + t • TauCeti.Wkp.value 2 UV) x =
    additiveVariation (nooGraphImmersion c₀ ρB z₀) V t x k
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hxX, hxV]
  simp [additiveVariation_def, projk]

/-- For any `C¹` variation `V` and subradius `0 < r₀ < R`,
`additiveVariation (nooGraphImmersion ...)` remains a nondegenerate immersion (`m₀ ≤ areaDensity`,
rank `2`) on `Metric.closedBall 0 r₀` for all sufficiently small `|t| < δ`. -/
theorem exists_pos_areaDensity_additiveVariation_nooGraphImmersion {c₀ ρB z₀ R r₀ : ℝ}
    (hρB : 0 < ρB) (_hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hq : ∀ s ∈ Ioo 0 R, |nooQ c₀ ρB s| < 1)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 1 V) :
    ∃ δ > 0, ∃ m₀ > 0,
      ∀ x ∈ Metric.closedBall (0 : Plane2) r₀, ∀ t ∈ Ioo (-δ) δ,
        m₀ ≤ areaDensity (additiveVariation (nooGraphImmersion c₀ ρB z₀) V t) x := by
  have hK : IsCompact (Metric.closedBall (0 : Plane2) r₀) := isCompact_closedBall 0 r₀
  have hKR : Metric.closedBall (0 : Plane2) r₀ ⊆ Metric.ball (0 : Plane2) R :=
    Metric.closedBall_subset_ball hr₀R
  have hX1 := contDiffOn_one_nooGraphImmersion (c₀ := c₀) (ρB := ρB) (z₀ := z₀) hρB hq
  have hx_ne : ∀ x ∈ Metric.ball (0 : Plane2) R,
      areaDensity (nooGraphImmersion c₀ ρB z₀) x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  obtain ⟨δ, hδ, m₀, hm₀, _, _, hbd, _⟩ :=
    exists_pos_delta_additiveVariation Metric.isOpen_ball hK hKR hX1 hx_ne hV
  exact ⟨δ, hδ, m₀, hm₀, hbd⟩

/-! ### Private 2-jet calculus for dominated differentiation and tangential divergence -/

private abbrev Jet1 := Fin 2 → Space3
private abbrev Jet2 := Jet1 × (Fin 2 → Fin 2 → Space3)

private noncomputable def j1Proj (i : Fin 2) : Jet1 →L[ℝ] Space3 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) i

private noncomputable def j1CoordProj (i : Fin 2) (c : Fin 3) : Jet1 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp (j1Proj i)

private noncomputable def j1Cross (u : Jet1) : Space3 :=
  space3Cross (u 0) (u 1)

private noncomputable def j1Area (u : Jet1) : ℝ :=
  Real.sqrt (inner ℝ (j1Cross u) (j1Cross u))

private noncomputable def j1Normal (u : Jet1) : Space3 :=
  (j1Area u)⁻¹ • j1Cross u

private noncomputable def j1Coeff (u : Jet1) (i j : Fin 2) : Space3 :=
  let s : ℝ := match i, j with
    | 0, 0 => inner ℝ (u 1) (u 1)
    | 0, 1 => -inner ℝ (u 0) (u 1)
    | 1, 0 => -inner ℝ (u 1) (u 0)
    | 1, 1 => inner ℝ (u 0) (u 0)
  (((j1Area u) ^ 2)⁻¹ * s) • j1Normal u

private noncomputable def jetTwoH (p : Jet2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, inner ℝ (j1Coeff p.1 i j) (p.2 i j)

private noncomputable def jetHelfrich (c₀ : ℝ) (p : Jet2) : ℝ :=
  (jetTwoH p - c₀) ^ 2 * j1Area p.1

private noncomputable def immJet (X : Plane2 → Space3) (x : Plane2) : Jet2 :=
  (fun i ↦ fderiv ℝ X x (planeBasisVec i),
    fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i))

private lemma j1Area_eq_norm (u : Jet1) : j1Area u = ‖j1Cross u‖ := by
  rw [j1Area, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma j1Cross_eq (u : Jet1) :
    j1Cross u =
      (j1CoordProj 0 1 u * j1CoordProj 1 2 u - j1CoordProj 0 2 u * j1CoordProj 1 1 u) •
        space3Vec 1 0 0 +
      (j1CoordProj 0 2 u * j1CoordProj 1 0 u - j1CoordProj 0 0 u * j1CoordProj 1 2 u) •
        space3Vec 0 1 0 +
      (j1CoordProj 0 0 u * j1CoordProj 1 1 u - j1CoordProj 0 1 u * j1CoordProj 1 0 u) •
        space3Vec 0 0 1 := by
  ext c
  fin_cases c <;> simp [j1Cross, j1CoordProj, j1Proj, space3Cross_def]

private lemma contDiff_j1Cross : ContDiff ℝ 2 j1Cross := by
  have hfun : j1Cross = fun u ↦
      (j1CoordProj 0 1 u * j1CoordProj 1 2 u - j1CoordProj 0 2 u * j1CoordProj 1 1 u) •
        space3Vec 1 0 0 +
      (j1CoordProj 0 2 u * j1CoordProj 1 0 u - j1CoordProj 0 0 u * j1CoordProj 1 2 u) •
        space3Vec 0 1 0 +
      (j1CoordProj 0 0 u * j1CoordProj 1 1 u - j1CoordProj 0 1 u * j1CoordProj 1 0 u) •
        space3Vec 0 0 1 := funext j1Cross_eq
  rw [hfun]
  have hc : ∀ i c, ContDiff ℝ 2 (j1CoordProj i c) := fun i c ↦ (j1CoordProj i c).contDiff
  exact ((((hc 0 1).mul (hc 1 2)).sub ((hc 0 2).mul (hc 1 1))).smul contDiff_const |>.add
    ((((hc 0 2).mul (hc 1 0)).sub ((hc 0 0).mul (hc 1 2))).smul contDiff_const)).add
    ((((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).smul contDiff_const)

private lemma contDiffAt_j1Area {u : Jet1} (hu : j1Cross u ≠ 0) : ContDiffAt ℝ 2 j1Area u := by
  have hne : inner ℝ (j1Cross u) (j1Cross u) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  exact (contDiff_j1Cross.contDiffAt.inner ℝ contDiff_j1Cross.contDiffAt).sqrt hne

private lemma contDiffAt_j1Coeff {u : Jet1} (hu : j1Cross u ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ 2 (fun v ↦ j1Coeff v i j) u := by
  have hρ := contDiffAt_j1Area hu
  have hρ_ne : j1Area u ≠ 0 := by rw [j1Area_eq_norm]; exact norm_ne_zero_iff.mpr hu
  have hn : ContDiffAt ℝ 2 j1Normal u := (hρ.inv hρ_ne).smul contDiff_j1Cross.contDiffAt
  have hinv : ContDiffAt ℝ 2 (fun v ↦ ((j1Area v) ^ 2)⁻¹) u :=
    (hρ.pow 2).inv (pow_ne_zero 2 hρ_ne)
  have hp0 : ContDiffAt ℝ 2 (fun v : Jet1 ↦ j1Proj 0 v) u := (j1Proj 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 2 (fun v : Jet1 ↦ j1Proj 1 v) u := (j1Proj 1).contDiff.contDiffAt
  fin_cases i <;> fin_cases j <;> dsimp only [j1Coeff]
  · exact (hinv.mul (hp1.inner ℝ hp1)).smul hn
  · exact (hinv.mul (hp0.inner ℝ hp1).neg).smul hn
  · exact (hinv.mul (hp1.inner ℝ hp0).neg).smul hn
  · exact (hinv.mul (hp0.inner ℝ hp0)).smul hn

private lemma contDiffAt_jetHelfrich (c₀ : ℝ) {p : Jet2} (hp : j1Cross p.1 ≠ 0) :
    ContDiffAt ℝ 2 (jetHelfrich c₀) p := by
  have hfst : ContDiffAt ℝ 2 (fun q : Jet2 ↦ q.1) p :=
    (ContinuousLinearMap.fst ℝ Jet1 (Fin 2 → Fin 2 → Space3)).contDiff.contDiffAt
  have hρ : ContDiffAt ℝ 2 (fun q : Jet2 ↦ j1Area q.1) p := (contDiffAt_j1Area hp).comp p hfst
  have h2H : ContDiffAt ℝ 2 jetTwoH p := by
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
    have hc := (contDiffAt_j1Coeff hp i j).comp p hfst
    have hs : ContDiffAt ℝ 2 (fun q : Jet2 ↦ q.2 i j) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → Space3) i).comp
          (ContinuousLinearMap.snd ℝ Jet1 (Fin 2 → Fin 2 → Space3)))).contDiff.contDiffAt
    exact hc.inner ℝ hs
  exact ((h2H.sub contDiffAt_const).pow 2).mul hρ

private lemma immJet_area {X : Plane2 → Space3} {x : Plane2} :
    j1Area (immJet X x).1 = areaDensity X x := by
  rw [j1Area_eq_norm, j1Cross, areaDensity_def]; rfl

private lemma immJet_cross_ne_zero {X : Plane2 → Space3} {x : Plane2}
    (hx : areaDensity X x ≠ 0) : j1Cross (immJet X x).1 ≠ 0 := by
  intro h0
  apply hx
  rw [← immJet_area, j1Area_eq_norm, h0, norm_zero]

private lemma immJet_helfrich {c₀ : ℝ} {X : Plane2 → Space3} {x : Plane2} :
    jetHelfrich c₀ (immJet X x) = (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x := by
  have hρ : j1Area (immJet X x).1 = areaDensity X x := immJet_area
  have hnorm : j1Normal (immJet X x).1 = unitNormal X x := by
    rw [j1Normal, hρ, unitNormal_def]; rfl
  have hdet_sq : (immersionMetric X x).det = areaDensity X x ^ 2 :=
    (areaDensity_sq_eq_det X x).symm
  have h2H : twoMeanCurvature X x = jetTwoH (immJet X x) := by
    rw [twoMeanCurvature_def, shapeMatrix_def, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.inv_def,
      Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      immersionMetric_apply, secondFundMatrix_apply]
    rw [hdet_sq, jetTwoH, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [j1Coeff, hρ, hnorm]
    dsimp only [immJet]
    simp only [real_inner_smul_left]
    rw [real_inner_comm (fderiv ℝ X x (planeBasisVec 1)) (fderiv ℝ X x (planeBasisVec 0))]
    ring
  rw [jetHelfrich, h2H, hρ]

private lemma immJet_additiveVariation {X V : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (hV : ContDiffAt ℝ 2 V x) (t : ℝ) :
    immJet (additiveVariation X V t) x = immJet X x + t • immJet V x := by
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
    simp only [immJet, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    rw [hfd_add x hX_ev.self_of_nhds hV_ev.self_of_nhds]
    simp
  · funext i j
    simp only [immJet, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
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

private lemma partial_additiveVariation_1 {X V : Plane2 → Space3} {x : Plane2}
    (hX : DifferentiableAt ℝ X x) (hV : DifferentiableAt ℝ V x) (t : ℝ) (i : Fin 2) :
    fderiv ℝ (additiveVariation X V t) x (planeBasisVec i) =
      fderiv ℝ X x (planeBasisVec i) + t • fderiv ℝ V x (planeBasisVec i) := by
  have hfun : additiveVariation X V t = X + t • V := by
    ext z; simp [additiveVariation_def]
  rw [hfun, (hX.hasFDerivAt.add (hV.hasFDerivAt.const_smul t)).fderiv]
  rfl

private lemma norm_immJet_noo_snd_le {c₀ ρB z₀ R r₀ : ℝ} (hρB : 0 < ρB) (hr₀ : 0 < r₀)
    (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ∃ C ≥ 0, ∀ {x : Plane2}, x ≠ 0 → ‖x‖ < r₀ → ∀ i j : Fin 2,
      ‖(immJet (nooGraphImmersion c₀ ρB z₀) x).2 i j‖ ≤ C * (1 + |Real.log ‖x‖|) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_hessian_nooCartesianHeight (z₀ := z₀) hρB hr₀ hr₀R hq
  refine ⟨C, hC_nn, fun {x} hx0 hxr₀ i j ↦ ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hopen : IsOpen {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hnhds : {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} ∈ 𝓝 x :=
    hopen.mem_nhds ⟨hnx, hxr₀.trans hr₀R⟩
  let u := nooCartesianHeight c₀ ρB z₀
  have hu_cd2 :=
    (contDiffOn_nooCartesianHeight (c₀ := c₀) (ρB := ρB) (z₀ := z₀) hρB hq 2).contDiffAt hnhds
  have hev : (fun y ↦ fderiv ℝ (nooGraphImmersion c₀ ρB z₀) y (planeBasisVec j)) =ᶠ[𝓝 x]
      fun y ↦ space3Vec (planeBasisVec j 0) (planeBasisVec j 1) 0 +
        fderiv ℝ u y (planeBasisVec j) • space3Vec 0 0 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hxr₀.trans hr₀R))] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [fderiv_nooGraphImmersion_apply hρB hq hy]
    ext c; fin_cases c <;> simp [u]
  have hd_u : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (planeBasisVec j)) x :=
    ((hu_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hfd : fderiv ℝ (fun y ↦ fderiv ℝ (nooGraphImmersion c₀ ρB z₀) y (planeBasisVec j)) x =
      (fderiv ℝ (fun y ↦ fderiv ℝ u y (planeBasisVec j)) x).smulRight (space3Vec 0 0 1) := by
    rw [hev.fderiv_eq,
      ((hasFDerivAt_const _ x).fun_add (hd_u.hasFDerivAt.smul_const (space3Vec 0 0 1))).fderiv,
      zero_add]
  dsimp only [immJet]
  rw [hfd, ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs,
    show ‖space3Vec 0 0 1‖ = 1 by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Fin.sum_univ_three], mul_one]
  have hbi : ‖planeBasisVec i‖ = 1 := by simp [planeBasisVec_def]
  have hbj : ‖planeBasisVec j‖ = 1 := by simp [planeBasisVec_def]
  simpa only [hbi, hbj, mul_one] using hC hx0 hxr₀ (planeBasisVec j) (planeBasisVec i)

private lemma jetHelfrich_line_hasDerivAt {c₀ : ℝ} {p q : Jet2} (hp : j1Cross p.1 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ jetHelfrich c₀ (p + t • q))
      (fderiv ℝ (jetHelfrich c₀) p q) 0 := by
  have hd : HasFDerivAt (jetHelfrich c₀) (fderiv ℝ (jetHelfrich c₀) p) (p + (0 : ℝ) • q) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_jetHelfrich c₀ hp).differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • q) q 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p).congr_deriv (one_smul ℝ q)
  exact hd.comp_hasDerivAt 0 hline

private lemma jetHelfrich_deriv_formula {c₀ : ℝ} {p q : Jet2} (hp : j1Cross p.1 ≠ 0) :
    fderiv ℝ (jetHelfrich c₀) p q =
      2 * (jetTwoH p - c₀) *
          (∑ i : Fin 2, ∑ j : Fin 2,
            (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
              inner ℝ (j1Coeff p.1 i j) (q.2 i j))) *
          j1Area p.1 +
        (jetTwoH p - c₀) ^ 2 * fderiv ℝ j1Area p.1 q.1 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p.1 + t • q.1) q.1 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const q.1).const_add p.1).congr_deriv (one_smul ℝ q.1)
  have hρ_at : HasFDerivAt j1Area (fderiv ℝ j1Area p.1) (p.1 + (0 : ℝ) • q.1) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_j1Area hp).differentiableAt (by norm_num)).hasFDerivAt
  have hρ_d : HasDerivAt (fun t : ℝ ↦ j1Area (p + t • q).1)
      (fderiv ℝ j1Area p.1 q.1) 0 :=
    (hρ_at.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp)
  have hterm : ∀ i j : Fin 2, HasDerivAt
      (fun t : ℝ ↦ inner ℝ (j1Coeff (p + t • q).1 i j) ((p + t • q).2 i j))
      (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
        inner ℝ (j1Coeff p.1 i j) (q.2 i j)) 0 := by
    intro i j
    have hc_at : HasFDerivAt (fun u ↦ j1Coeff u i j)
        (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1) (p.1 + (0 : ℝ) • q.1) := by
      rw [zero_smul, add_zero]
      exact ((contDiffAt_j1Coeff hp i j).differentiableAt (by norm_num)).hasFDerivAt
    have hc_d : HasDerivAt (fun t : ℝ ↦ j1Coeff (p + t • q).1 i j)
        (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) 0 :=
      (hc_at.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp)
    have h2_d : HasDerivAt (fun t : ℝ ↦ (p + t • q).2 i j) (q.2 i j) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const (q.2 i j)).const_add (p.2 i j)).congr_deriv
        (one_smul ℝ (q.2 i j))).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp)
    refine (hc_d.inner ℝ h2_d).congr_deriv ?_
    rw [add_comm, zero_smul, add_zero]
  have h2H_d : HasDerivAt (fun t : ℝ ↦ jetTwoH (p + t • q))
      (∑ i : Fin 2, ∑ j : Fin 2,
        (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
          inner ℝ (j1Coeff p.1 i j) (q.2 i j))) 0 := by
    simp only [jetTwoH, Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  have hsq_d : HasDerivAt (fun t : ℝ ↦ (jetTwoH (p + t • q) - c₀) ^ 2)
      (2 * (jetTwoH p - c₀) *
        ∑ i : Fin 2, ∑ j : Fin 2,
          (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
            inner ℝ (j1Coeff p.1 i j) (q.2 i j))) 0 := by
    have h := (h2H_d.sub_const c₀).pow 2
    refine h.congr_deriv ?_
    rw [zero_smul, add_zero, Nat.cast_ofNat]
    ring
  have hmul := hsq_d.mul hρ_d
  change HasDerivAt (fun t ↦ jetHelfrich c₀ (p + t • q)) _ 0 at hmul
  rw [zero_smul, add_zero] at hmul
  exact (jetHelfrich_line_hasDerivAt hp).unique hmul

/-! ### Dominated differentiation across the singularity and annulus limit reduction -/

/-- Dominated differentiation of `helfrichEnergy` along an additive variation
`additiveVariation (nooGraphImmersion c₀ ρB z₀) V t` when `V ∈ C_c²(B_R)`:
reduces `HasDerivAt` at `t = 0` to the `ε → 0⁺` limit of the punctured annulus integral
`(κ / 2) * ∫_{A_{ε, R}} ∂_t|_{t=0} [(2H(X + t V) - c₀)² dA(X + t V)]`. -/
theorem hasDerivAt_helfrichEnergy_additiveVariation_of_tendsto {κ c₀ ρB z₀ R L : ℝ}
    (hρB : 0 < ρB) (_hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hInt : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V) (hcV : HasCompactSupport V)
    (hsuppV : tsupport V ⊆ Metric.ball (0 : Plane2) R)
    (hlim : Tendsto (fun ε : ℝ ↦ (κ / 2) *
      ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
        deriv (fun t ↦ (twoMeanCurvature (additiveVariation (nooGraphImmersion c₀ ρB z₀) V t) x -
            c₀) ^ 2 *
          areaDensity (additiveVariation (nooGraphImmersion c₀ ρB z₀) V t) x) 0)
      (𝓝[>] 0) (𝓝 L)) :
    HasDerivAt
      (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation (nooGraphImmersion c₀ ρB z₀) V t)) L 0 := by
  classical
  let X := nooGraphImmersion c₀ ρB z₀
  let U : Set Plane2 := Metric.ball (0 : Plane2) R
  let K := tsupport V
  have hK : IsCompact K := hcV.isCompact
  have hX1 : ContDiffOn ℝ 1 X U := contDiffOn_one_nooGraphImmersion hρB hq
  have hx_ne : ∀ x ∈ U, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [U, Metric.mem_ball, dist_zero_right] using hx)
  rcases K.eq_empty_or_nonempty with hK_emp | hKne
  · have hV0 : V = 0 := by
      funext x
      have hxK : x ∉ K := by simp [hK_emp]
      exact image_eq_zero_of_notMem_tsupport hxK
    have hconst : (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V t)) =
        fun _ ↦ helfrichEnergy κ c₀ S X := by
      ext t
      have hX_eq : additiveVariation X V t = X := by
        ext y; simp [additiveVariation_def, hV0]
      rw [hX_eq]
    have hlim0 : ∀ ε : ℝ, (κ / 2) * ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
        deriv (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
          areaDensity (additiveVariation X V t) x) 0 = 0 := fun ε ↦ by
      have hX_eq : ∀ t, additiveVariation X V t = X := fun t ↦ by
        ext y; simp [additiveVariation_def, hV0]
      simp [hX_eq]
    change Tendsto (fun ε : ℝ ↦ (κ / 2) * ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
        deriv (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
          areaDensity (additiveVariation X V t) x) 0) (𝓝[>] 0) (𝓝 L) at hlim
    rw [show (fun ε : ℝ ↦ (κ / 2) * ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
        deriv (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
          areaDensity (additiveVariation X V t) x) 0) = fun _ ↦ 0 from funext hlim0] at hlim
    have hL0 : L = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [hL0, hconst]
    exact hasDerivAt_const 0 _
  obtain ⟨r₀, ⟨hr₀_pos, hr₀R⟩, hKr₀⟩ :=
    exists_ball_radius_of_compact_subset hK hsuppV hKne
  obtain ⟨δ, hδ_pos, m₀, hm₀_pos, _, _, hm₀_bd, _⟩ :=
    exists_pos_delta_additiveVariation Metric.isOpen_ball hK hsuppV hX1 hx_ne
      (hV.of_le (by norm_num))
  let δ₂ : ℝ := min (δ / 2) 1
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδ_pos) zero_lt_one
  have hne_mem : ∀ x ∈ K, ∀ t ∈ Icc (-δ₂) δ₂, areaDensity (additiveVariation X V t) x ≠ 0 :=
    fun x hxK t ht ↦ by
      have ht' : t ∈ Ioo (-δ) δ :=
        ⟨by linarith [ht.1, min_le_left (δ / 2) 1], by linarith [ht.2, min_le_left (δ / 2) 1]⟩
      exact (hm₀_pos.trans_le (hm₀_bd x hxK t ht')).ne'
  let jX1 : Plane2 → Jet1 := fun x i ↦ fderiv ℝ X x (planeBasisVec i)
  let jV1 : Plane2 → Jet1 := fun x i ↦ fderiv ℝ V x (planeBasisVec i)
  have hjX1_cont : ContinuousOn jX1 K := by
    rw [continuousOn_pi]
    intro i x hxK
    have hx1 := (hX1.contDiffAt (Metric.isOpen_ball.mem_nhds (hsuppV hxK))).fderiv_right
      (m := 0) (by norm_num)
    exact (hx1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hjV1_cont : ContinuousOn jV1 K := by
    rw [continuousOn_pi]
    intro i
    exact ((hV.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn
  let uProd : ℝ × Plane2 → Jet1 := fun q ↦ jX1 q.2 + q.1 • jV1 q.2
  have hsnd_map : MapsTo (Prod.snd : ℝ × Plane2 → Plane2) (Icc (-δ₂) δ₂ ×ˢ K) K :=
    fun _ h ↦ h.2
  have hsndV : ContinuousOn (fun q : ℝ × Plane2 ↦ jV1 q.2) (Icc (-δ₂) δ₂ ×ˢ K) :=
    hjV1_cont.comp continuousOn_snd hsnd_map
  have huProd_cont : ContinuousOn uProd (Icc (-δ₂) δ₂ ×ˢ K) :=
    (hjX1_cont.comp continuousOn_snd hsnd_map).fun_add
      (continuousOn_fst.fun_smul hsndV)
  have huProd_eq : ∀ (t : ℝ) (x : Plane2), x ∈ K →
      uProd (t, x) = fun i ↦ fderiv ℝ (additiveVariation X V t) x (planeBasisVec i) := by
    intro t x hxK
    ext i c
    have hX_d : DifferentiableAt ℝ X x :=
      (hX1.contDiffAt (Metric.isOpen_ball.mem_nhds (hsuppV hxK))).differentiableAt one_ne_zero
    have hV_d : DifferentiableAt ℝ V x := hV.differentiable (by norm_num) x
    simp [uProd, jX1, jV1, partial_additiveVariation_1 hX_d hV_d t i]
  have huProd_cross : ∀ q ∈ Icc (-δ₂) δ₂ ×ˢ K, j1Cross (uProd q) ≠ 0 := by
    intro ⟨t, x⟩ ⟨ht, hxK⟩ h0
    apply hne_mem x hxK t ht
    rw [areaDensity_def]
    change ‖j1Cross (fun i ↦ fderiv ℝ (additiveVariation X V t) x (planeBasisVec i))‖ = 0
    rw [← huProd_eq t x hxK, h0, norm_zero]
  have hcpct : IsCompact (Icc (-δ₂) δ₂ ×ˢ K) := isCompact_Icc.prod hK
  have h_area_cont : ContinuousOn (fun q ↦ j1Area (uProd q)) (Icc (-δ₂) δ₂ ×ˢ K) := by
    intro q hqK
    have hc := (contDiffAt_j1Area (huProd_cross q hqK)).continuousAt
    exact hc.continuousWithinAt.comp (huProd_cont q hqK) (mapsTo_univ _ _)
  obtain ⟨B_area, hB_area⟩ := hcpct.exists_bound_of_continuousOn h_area_cont
  have h_darea_cont : ContinuousOn (fun q ↦ fderiv ℝ j1Area (uProd q) (jV1 q.2))
      (Icc (-δ₂) δ₂ ×ˢ K) := by
    intro q hqK
    have h1 := ((contDiffAt_j1Area (huProd_cross q hqK)).fderiv_right (m := 1)
      (by norm_num)).continuousAt
    exact (h1.continuousWithinAt.comp (huProd_cont q hqK) (mapsTo_univ _ _)).clm_apply
      (hsndV q hqK)
  obtain ⟨B_darea, hB_darea⟩ := hcpct.exists_bound_of_continuousOn h_darea_cont
  have h_coeff_bd : ∀ i j : Fin 2, ∃ B : ℝ, ∀ q ∈ Icc (-δ₂) δ₂ ×ˢ K,
      ‖j1Coeff (uProd q) i j‖ ≤ B := fun i j ↦ by
    refine hcpct.exists_bound_of_continuousOn fun q hqK ↦ ?_
    have hc := (contDiffAt_j1Coeff (huProd_cross q hqK) i j).continuousAt
    exact hc.continuousWithinAt.comp (huProd_cont q hqK) (mapsTo_univ _ _)
  choose B_c hB_c using h_coeff_bd
  have h_dcoeff_bd : ∀ i j : Fin 2, ∃ B : ℝ, ∀ q ∈ Icc (-δ₂) δ₂ ×ˢ K,
      ‖fderiv ℝ (fun u ↦ j1Coeff u i j) (uProd q) (jV1 q.2)‖ ≤ B := fun i j ↦ by
    refine hcpct.exists_bound_of_continuousOn fun q hqK ↦ ?_
    have h1 := ((contDiffAt_j1Coeff (huProd_cross q hqK) i j).fderiv_right (m := 1)
      (by norm_num)).continuousAt
    exact (h1.continuousWithinAt.comp (huProd_cont q hqK) (mapsTo_univ _ _)).clm_apply
      (hsndV q hqK)
  choose B_dc hB_dc using h_dcoeff_bd
  have hV2_cont : ∀ i j : Fin 2,
      ContinuousOn (fun x ↦ (immJet V x).2 i j) K := fun i j x _ ↦ by
    dsimp only [immJet]
    have h1 := (hV.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)
    have h2 := (h1.clm_apply (contDiffAt_const (c := planeBasisVec j))).fderiv_right
      (m := 0) (by norm_num)
    exact (h2.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hV2_bd : ∀ i j : Fin 2, ∃ B : ℝ, ∀ x ∈ K, ‖(immJet V x).2 i j‖ ≤ B := fun i j ↦
    hK.exists_bound_of_continuousOn (hV2_cont i j)
  choose B_v2 hB_v2 using hV2_bd
  obtain ⟨C_X, hC_X_nn, hC_X⟩ := norm_immJet_noo_snd_le (z₀ := z₀) hρB hr₀_pos hr₀R hq
  let M_c : ℝ := max (max (B_c 0 0) (B_c 0 1)) (max (B_c 1 0) (B_c 1 1))
  let M_dc : ℝ := max (max (B_dc 0 0) (B_dc 0 1)) (max (B_dc 1 0) (B_dc 1 1))
  let M_v2 : ℝ := max (max (B_v2 0 0) (B_v2 0 1)) (max (B_v2 1 0) (B_v2 1 1))
  let M_p2 : ℝ := C_X + max M_v2 0
  let M_2H : ℝ := 4 * max M_c 0 * M_p2 + |c₀|
  let M_d2H : ℝ := 4 * (max M_dc 0 * M_p2 + max M_c 0 * max M_v2 0)
  let B_dom : ℝ := 2 * M_2H * M_d2H * max B_area 0 + M_2H ^ 2 * max B_darea 0
  let G : ℝ → Plane2 → ℝ := fun t x ↦
    (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
      areaDensity (additiveVariation X V t) x
  let Gt : ℝ → Plane2 → ℝ := fun t x ↦
    if x = 0 then 0
    else fderiv ℝ (jetHelfrich c₀) (immJet X x + t • immJet V x) (immJet V x)
  have hopen_punc : IsOpen (U \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hX4_punc : ContDiffOn ℝ 4 X (U \ {0}) := by
    refine (contDiffOn_nooGraphImmersion hρB hq 4).mono fun x hx ↦ ?_
    rw [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff] at hx
    exact ⟨norm_pos_iff.mpr hx.2, hx.1⟩
  have hX2_punc : ContDiffOn ℝ 2 X (U \ {0}) := hX4_punc.of_le (by norm_num)
  have hG_eq : ∀ x ∉ K, ∀ t : ℝ, G t x = G 0 x := fun x hxK t ↦ by
    have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    have hev : additiveVariation X V t =ᶠ[𝓝 x] X := by
      filter_upwards [hV0] with y hy; simp [additiveVariation_def, hy]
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
  have hGt_zero : ∀ x ∈ U \ {0}, x ∉ K → Gt 0 x = 0 := fun x hx hK ↦ by
    have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hK
    have hfdV : fderiv ℝ V =ᶠ[𝓝 x] 0 :=
      hV0.eventuallyEq_nhds.mono fun y hy ↦ by rw [hy.fderiv_eq]; simp
    have hj0 : immJet V x = 0 := by
      ext1
      · ext i; simp [immJet, hfdV.self_of_nhds]
      · ext i j
        have hev_j : (fun y ↦ fderiv ℝ V y (planeBasisVec j)) =ᶠ[𝓝 x] 0 :=
          hfdV.mono fun _ h ↦ by simp [h]
        simp [immJet, hev_j.fderiv_eq]
    simp [Gt, hj0]
  have hdom : ∀ x ∈ K, x ≠ 0 → ∀ t ∈ Ioo (-δ₂) δ₂, ‖Gt t x‖ ≤ B_dom * (1 + |Real.log ‖x‖|) ^ 2 :=
    fun x hxK hx0 t ht ↦ by
      have ht_icc : t ∈ Icc (-δ₂) δ₂ := ⟨ht.1.le, ht.2.le⟩
      have hx_ball : ‖x‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hKr₀ hxK
      have h1_log : (1 : ℝ) ≤ 1 + |Real.log ‖x‖| := le_add_of_nonneg_right (abs_nonneg _)
      let p : Jet2 := immJet X x + t • immJet V x
      let q : Jet2 := immJet V x
      have hp1_eq : p.1 = uProd (t, x) := by
        ext i c
        simp [p, uProd, jX1, jV1, immJet]
      have hcross_ne : j1Cross p.1 ≠ 0 := by
        rw [hp1_eq]; exact huProd_cross (t, x) ⟨ht_icc, hxK⟩
      have hGt_eq : Gt t x = fderiv ℝ (jetHelfrich c₀) p q := by
        simp [Gt, hx0, p, q]
      rw [hGt_eq, jetHelfrich_deriv_formula hcross_ne]
      have hp2_bd : ∀ i j : Fin 2, ‖p.2 i j‖ ≤ M_p2 * (1 + |Real.log ‖x‖|) := fun i j ↦ by
        have hX_bd := hC_X hx0 hx_ball i j
        have hV_bd : ‖(immJet V x).2 i j‖ ≤ max M_v2 0 := by
          fin_cases i <;> fin_cases j
          · exact (hB_v2 0 0 x hxK).trans
              (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
          · exact (hB_v2 0 1 x hxK).trans
              (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
          · exact (hB_v2 1 0 x hxK).trans
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
          · exact (hB_v2 1 1 x hxK).trans
              (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
        have htabs : |t| ≤ 1 := (abs_lt.mpr ht).le.trans (min_le_right _ _)
        dsimp only [p]
        rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, Prod.smul_snd, Pi.smul_apply,
          Pi.smul_apply]
        calc ‖(immJet X x).2 i j + t • (immJet V x).2 i j‖
            ≤ ‖(immJet X x).2 i j‖ + |t| * ‖(immJet V x).2 i j‖ := by
              have htri := norm_add_le ((immJet X x).2 i j) (t • (immJet V x).2 i j)
              rwa [norm_smul, Real.norm_eq_abs] at htri
          _ ≤ C_X * (1 + |Real.log ‖x‖|) + 1 * (max M_v2 0 * (1 + |Real.log ‖x‖|)) := by
              refine add_le_add hX_bd ?_
              have h1 := mul_le_mul htabs hV_bd (norm_nonneg _) zero_le_one
              rw [one_mul] at h1 ⊢
              exact h1.trans (le_mul_of_one_le_right (le_max_right _ _) h1_log)
          _ = M_p2 * (1 + |Real.log ‖x‖|) := by dsimp [M_p2]; ring
      have hc_bd : ∀ i j : Fin 2, ‖j1Coeff p.1 i j‖ ≤ max M_c 0 := fun i j ↦ by
        rw [hp1_eq]
        fin_cases i <;> fin_cases j
        · exact (hB_c 0 0 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        · exact (hB_c 0 1 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        · exact (hB_c 1 0 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
        · exact (hB_c 1 1 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      have hdc_bd : ∀ i j : Fin 2,
          ‖fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1‖ ≤ max M_dc 0 := fun i j ↦ by
        have hq1 : q.1 = jV1 x := rfl
        rw [hp1_eq, hq1]
        fin_cases i <;> fin_cases j
        · exact (hB_dc 0 0 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        · exact (hB_dc 0 1 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        · exact (hB_dc 1 0 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
        · exact (hB_dc 1 1 (t, x) ⟨ht_icc, hxK⟩).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      have hq2_bd : ∀ i j : Fin 2, ‖q.2 i j‖ ≤ max M_v2 0 := fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact (hB_v2 0 0 x hxK).trans
            (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        · exact (hB_v2 0 1 x hxK).trans
            (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        · exact (hB_v2 1 0 x hxK).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
        · exact (hB_v2 1 1 x hxK).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      have h2H_le : |jetTwoH p - c₀| ≤ M_2H * (1 + |Real.log ‖x‖|) := by
        have hsum_le : |jetTwoH p| ≤ (4 * max M_c 0 * M_p2) * (1 + |Real.log ‖x‖|) := by
          rw [jetTwoH, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          have hterm : ∀ i j : Fin 2,
              |inner ℝ (j1Coeff p.1 i j) (p.2 i j)| ≤
                (max M_c 0 * M_p2) * (1 + |Real.log ‖x‖|) := fun i j ↦ by
            have hcs := abs_real_inner_le_norm (j1Coeff p.1 i j) (p.2 i j)
            have h1 := mul_le_mul (hc_bd i j) (hp2_bd i j) (norm_nonneg _) (le_max_right _ _)
            exact hcs.trans (h1.trans_eq (by ring))
          have h00 := hterm 0 0
          have h01 := hterm 0 1
          have h10 := hterm 1 0
          have h11 := hterm 1 1
          have htri : |inner ℝ (j1Coeff p.1 0 0) (p.2 0 0) + inner ℝ (j1Coeff p.1 0 1) (p.2 0 1) +
              (inner ℝ (j1Coeff p.1 1 0) (p.2 1 0) + inner ℝ (j1Coeff p.1 1 1) (p.2 1 1))| ≤
              |inner ℝ (j1Coeff p.1 0 0) (p.2 0 0)| + |inner ℝ (j1Coeff p.1 0 1) (p.2 0 1)| +
                (|inner ℝ (j1Coeff p.1 1 0) (p.2 1 0)| + |inner ℝ (j1Coeff p.1 1 1) (p.2 1 1)|) :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
          linarith
        calc |jetTwoH p - c₀| ≤ |jetTwoH p| + |c₀| := abs_sub _ _
          _ ≤ (4 * max M_c 0 * M_p2) * (1 + |Real.log ‖x‖|) +
                |c₀| * (1 + |Real.log ‖x‖|) := by
              gcongr
              exact le_mul_of_one_le_right (abs_nonneg _) h1_log
          _ = M_2H * (1 + |Real.log ‖x‖|) := by dsimp [M_2H]; ring
      have hd2H_le : |∑ i : Fin 2, ∑ j : Fin 2,
          (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
            inner ℝ (j1Coeff p.1 i j) (q.2 i j))| ≤ M_d2H * (1 + |Real.log ‖x‖|) := by
        have hterm : ∀ i j : Fin 2,
            |inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
              inner ℝ (j1Coeff p.1 i j) (q.2 i j)| ≤
              (max M_dc 0 * M_p2 + max M_c 0 * max M_v2 0) * (1 + |Real.log ‖x‖|) := fun i j ↦ by
          have ha : |inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j)| ≤
              (max M_dc 0 * M_p2) * (1 + |Real.log ‖x‖|) :=
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul (hdc_bd i j) (hp2_bd i j) (norm_nonneg _) (le_max_right _ _)).trans_eq
                (by ring))
          have hb : |inner ℝ (j1Coeff p.1 i j) (q.2 i j)| ≤
              (max M_c 0 * max M_v2 0) * (1 + |Real.log ‖x‖|) := by
            have h1 := (abs_real_inner_le_norm (j1Coeff p.1 i j) (q.2 i j)).trans
              (mul_le_mul (hc_bd i j) (hq2_bd i j) (norm_nonneg _) (le_max_right _ _))
            exact h1.trans (le_mul_of_one_le_right (by positivity) h1_log)
          exact (abs_add_le _ _).trans (by linarith)
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        have h00 := hterm 0 0
        have h01 := hterm 0 1
        have h10 := hterm 1 0
        have h11 := hterm 1 1
        have htri : |inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 0 0) p.1 q.1) (p.2 0 0) +
              inner ℝ (j1Coeff p.1 0 0) (q.2 0 0) +
            (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 0 1) p.1 q.1) (p.2 0 1) +
              inner ℝ (j1Coeff p.1 0 1) (q.2 0 1)) +
            ((inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 1 0) p.1 q.1) (p.2 1 0) +
              inner ℝ (j1Coeff p.1 1 0) (q.2 1 0)) +
            (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 1 1) p.1 q.1) (p.2 1 1) +
              inner ℝ (j1Coeff p.1 1 1) (q.2 1 1)))| ≤
            |inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 0 0) p.1 q.1) (p.2 0 0) +
              inner ℝ (j1Coeff p.1 0 0) (q.2 0 0)| +
            |inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 0 1) p.1 q.1) (p.2 0 1) +
              inner ℝ (j1Coeff p.1 0 1) (q.2 0 1)| +
            (|inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 1 0) p.1 q.1) (p.2 1 0) +
              inner ℝ (j1Coeff p.1 1 0) (q.2 1 0)| +
            |inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u 1 1) p.1 q.1) (p.2 1 1) +
              inner ℝ (j1Coeff p.1 1 1) (q.2 1 1)|) :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        dsimp only [M_d2H]
        linarith
      have ha_le : |j1Area p.1| ≤ max B_area 0 := by
        rw [hp1_eq, ← Real.norm_eq_abs]
        exact (hB_area (t, x) ⟨ht_icc, hxK⟩).trans (le_max_left _ _)
      have hda_le : |fderiv ℝ j1Area p.1 q.1| ≤ max B_darea 0 := by
        have hq1 : q.1 = jV1 x := rfl
        rw [hp1_eq, hq1, ← Real.norm_eq_abs]
        exact (hB_darea (t, x) ⟨ht_icc, hxK⟩).trans (le_max_left _ _)
      have hM_p2_nn : 0 ≤ M_p2 := add_nonneg hC_X_nn (le_max_right _ _)
      have hM_2H_nn : 0 ≤ M_2H := by dsimp [M_2H]; positivity
      have hM_d2H_nn : 0 ≤ M_d2H := by dsimp [M_d2H]; positivity
      rw [Real.norm_eq_abs]
      have ht1 : |2 * (jetTwoH p - c₀) *
          (∑ i : Fin 2, ∑ j : Fin 2,
            (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
              inner ℝ (j1Coeff p.1 i j) (q.2 i j))) *
          j1Area p.1| ≤ (2 * M_2H * M_d2H * max B_area 0) * (1 + |Real.log ‖x‖|) ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h12 : 2 * |jetTwoH p - c₀| *
            |∑ i : Fin 2, ∑ j : Fin 2,
              (inner ℝ (fderiv ℝ (fun u ↦ j1Coeff u i j) p.1 q.1) (p.2 i j) +
                inner ℝ (j1Coeff p.1 i j) (q.2 i j))| ≤
            (2 * M_2H * M_d2H) * (1 + |Real.log ‖x‖|) ^ 2 := by
          have hmul_le := mul_le_mul (mul_le_mul_of_nonneg_left h2H_le (by norm_num : (0 : ℝ) ≤ 2))
            hd2H_le (abs_nonneg _) (by positivity)
          exact hmul_le.trans_eq (by ring)
        have h3 := mul_le_mul h12 ha_le (abs_nonneg _) (by positivity)
        exact h3.trans_eq (by ring)
      have ht2 : |(jetTwoH p - c₀) ^ 2 * fderiv ℝ j1Area p.1 q.1| ≤
          (M_2H ^ 2 * max B_darea 0) * (1 + |Real.log ‖x‖|) ^ 2 := by
        rw [abs_mul, abs_pow]
        have hsq : |jetTwoH p - c₀| ^ 2 ≤ M_2H ^ 2 * (1 + |Real.log ‖x‖|) ^ 2 :=
          (pow_le_pow_left₀ (abs_nonneg _) h2H_le 2).trans_eq (by ring)
        exact (mul_le_mul hsq hda_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by dsimp [B_dom]; linarith)
  have hJX : ContinuousOn (immJet X) (U \ {0}) := by
    refine ContinuousOn.prodMk ?_ ?_
    · rw [continuousOn_pi]
      intro i y hy
      have h1 := (hX2_punc.contDiffAt (hopen_punc.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)
      exact (h1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    · rw [continuousOn_pi]
      intro i
      rw [continuousOn_pi]
      intro j y hy
      have h1 := (hX2_punc.contDiffAt (hopen_punc.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)
      have h0 := (h1.clm_apply (contDiffAt_const (c := planeBasisVec j))).fderiv_right
        (m := 0) (by norm_num)
      exact (h0.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hJV : ContinuousOn (immJet V) (U \ {0}) := by
    refine ContinuousOn.prodMk ?_ ?_
    · rw [continuousOn_pi]
      intro i
      exact ((hV.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn
    · rw [continuousOn_pi]
      intro i
      rw [continuousOn_pi]
      intro j y _
      have h1 := (hV.contDiffAt (x := y)).fderiv_right (m := 1) (by norm_num)
      have h0 := (h1.clm_apply (contDiffAt_const (c := planeBasisVec j))).fderiv_right
        (m := 0) (by norm_num)
      exact (h0.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hK_punc : K \ {0} ⊆ U \ {0} := fun x hx ↦ ⟨hsuppV hx.1, hx.2⟩
  have hK_punc_meas : MeasurableSet (K \ {0}) :=
    hK.isClosed.measurableSet.diff (measurableSet_singleton 0)
  have hS_punc_meas : MeasurableSet (S \ {0}) := hS.diff (measurableSet_singleton 0)
  have hset_ae : (S \ {0} : Set Plane2) =ᵐ[volume] S := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
  let F : ℝ → Plane2 → ℝ := fun t x ↦ G t x - G 0 x
  let F' : ℝ → Plane2 → ℝ := fun t x ↦ if x ∈ K then Gt t x else 0
  let bnd : Plane2 → ℝ := fun x ↦ if x ∈ K then max B_dom 0 * (1 + |Real.log ‖x‖|) ^ 2 else 0
  have hG0_cont : ContinuousOn (G 0) (U \ {0}) := by
    have h2H := continuousOn_twoMeanCurvature hopen_punc hX2_punc (fun y hy ↦ hx_ne y hy.1)
    have hX_s : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X (U \ {0}) := by convert hX2_punc; norm_num
    have hρ := (contDiffOn_areaDensity hopen_punc hX_s (fun y hy ↦ hx_ne y hy.1)).continuousOn
    have hfn : G 0 = fun y ↦ (twoMeanCurvature X y - c₀) ^ 2 * areaDensity X y := by
      ext y; simp [G, additiveVariation_zero]
    rw [hfn]
    exact ((h2H.sub continuousOn_const).pow 2).mul hρ
  have hF_aesm : ∀ t ∈ Ioo (-δ₂) δ₂, AEStronglyMeasurable (F t) (volume.restrict S) := by
    intro t ht
    have hGt_cont : ContinuousOn (G t) (U \ {0}) := by
      intro x hx
      by_cases hxK : x ∈ K
      · have hxU := hsuppV hxK
        have ht_icc : t ∈ Icc (-δ₂) δ₂ := ⟨ht.1.le, ht.2.le⟩
        have hcross_ne : j1Cross (immJet X x + t • immJet V x).1 ≠ 0 := by
          have hp1 : (immJet X x + t • immJet V x).1 = uProd (t, x) := by
            ext i c; simp [uProd, jX1, jV1, immJet]
          rw [hp1]
          exact huProd_cross (t, x) ⟨ht_icc, hxK⟩
        have hcd_j := (contDiffAt_jetHelfrich c₀ hcross_ne).continuousAt
        have hJ_cont : ContinuousOn (fun y ↦ immJet X y + t • immJet V y) (U \ {0}) :=
          hJX.add (hJV.const_smul t)
        have hcomp := hcd_j.continuousWithinAt.comp
          (f := fun y ↦ immJet X y + t • immJet V y) (hJ_cont x hx) (mapsTo_univ _ _)
        have hev_G : (fun y ↦ jetHelfrich c₀ (immJet X y + t • immJet V y)) =ᶠ[𝓝 x] G t := by
          filter_upwards [hopen_punc.mem_nhds hx] with y hy
          have hXy := hX2_punc.contDiffAt (hopen_punc.mem_nhds hy)
          rw [← immJet_additiveVariation hXy (hV.contDiffAt (x := y)) t]
          exact immJet_helfrich
        exact hcomp.congr_of_eventuallyEq
          (hev_G.symm.filter_mono nhdsWithin_le_nhds) hev_G.eq_of_nhds.symm
      · have hnhds : (U \ {0}) ∩ Kᶜ ∈ 𝓝 x :=
          (hopen_punc.inter hK.isClosed.isOpen_compl).mem_nhds ⟨hx, hxK⟩
        have hev : G t =ᶠ[𝓝 x] G 0 := by
          filter_upwards [hnhds] with y hy
          exact hG_eq y hy.2 t
        exact ((hG0_cont.continuousAt (hopen_punc.mem_nhds hx)).congr_of_eventuallyEq
          hev).continuousWithinAt
    have hF_cont_punc : ContinuousOn (F t) (U \ {0}) := hGt_cont.sub hG0_cont
    have hF_ind : (S \ {0}).indicator (F t) = (K \ {0}).indicator (F t) := by
      ext x
      by_cases hxK0 : x ∈ K \ {0}
      · have hxS0 : x ∈ S \ {0} := ⟨hRS (hsuppV hxK0.1), hxK0.2⟩
        simp [hxK0, hxS0]
      · by_cases hxS0 : x ∈ S \ {0}
        · have hxnK : x ∉ K := fun hm ↦ hxK0 ⟨hm, hxS0.2⟩
          simp [hxK0, hxS0, F, hG_eq x hxnK t]
        · simp [hxK0, hxS0]
    have hm_K : AEStronglyMeasurable ((K \ {0}).indicator (F t)) volume :=
      (aestronglyMeasurable_indicator_iff hK_punc_meas).mpr
        ((hF_cont_punc.mono hK_punc).aestronglyMeasurable hK_punc_meas)
    rw [← hF_ind, aestronglyMeasurable_indicator_iff hS_punc_meas] at hm_K
    rwa [← Measure.restrict_congr_set hset_ae]
  have hs : Ioo (-δ₂) δ₂ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ₂_pos) hδ₂_pos
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (volume.restrict S) :=
    Eventually.mono hs hF_aesm
  have hF_int0 : Integrable (F 0) (volume.restrict S) := by
    have h0 : F 0 = 0 := by ext x; simp [F]
    rw [h0]
    exact integrable_zero _ _ _
  have hGt0_cont_punc : ContinuousOn (Gt 0) (U \ {0}) := by
    intro x hx
    have hcross_ne : j1Cross (immJet X x).1 ≠ 0 := immJet_cross_ne_zero (hx_ne x hx.1)
    have h1 := ((contDiffAt_jetHelfrich c₀ hcross_ne).fderiv_right (m := 1)
      (by norm_num)).continuousAt
    have hcomp := (h1.continuousWithinAt.comp (f := immJet X) (hJX x hx) (mapsTo_univ _ _)
      ).clm_apply (hJV x hx)
    refine hcomp.congr (fun y hy ↦ ?_) ?_
    · by_cases h0 : y = 0
      · exact absurd h0 hy.2
      · simp only [Gt, h0, ↓reduceIte, zero_smul, add_zero]; rfl
    · by_cases h0 : x = 0
      · exact absurd h0 hx.2
      · simp only [Gt, h0, ↓reduceIte, zero_smul, add_zero]; rfl
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict S) := by
    have hF'0_ind : (K \ {0}).indicator (Gt 0) = F' 0 := by
      ext x
      by_cases hxK : x ∈ K
      · by_cases hx0 : x = 0
        · simp [F', Gt, hx0]
        · simp [F', hxK, hx0]
      · simp [F', hxK]
    have hm : AEStronglyMeasurable (F' 0) volume := by
      rw [← hF'0_ind, aestronglyMeasurable_indicator_iff hK_punc_meas]
      exact (hGt0_cont_punc.mono hK_punc).aestronglyMeasurable hK_punc_meas
    exact hm.restrict
  have hbound_int : Integrable bnd (volume.restrict S) := by
    have hball_int : IntegrableOn (fun x : Plane2 ↦ max B_dom 0 * (1 + |Real.log ‖x‖|) ^ 2)
        (Metric.ball (0 : Plane2) r₀) := by
      have h0 : IntegrableOn (fun x : Plane2 ↦ max B_dom 0 * (1 + |Real.log ‖x‖|) ^ (2 : ℝ))
          (Metric.ball (0 : Plane2) r₀) :=
        (integrableOn_ball_one_add_abs_log_rpow hr₀_pos (by norm_num : (0 : ℝ) ≤ 2)).const_mul
          (max B_dom 0)
      refine h0.congr_fun (fun x _ ↦ ?_) Metric.isOpen_ball.measurableSet
      simp only [Real.rpow_two]
    have hK_bnd : IntegrableOn bnd K := by
      refine (hball_int.mono_set hKr₀).congr_fun (fun x hxK ↦ ?_) hK.isClosed.measurableSet
      simp only [bnd, hxK, ↓reduceIte]
    have hSK_bnd : IntegrableOn bnd (S \ K) := by
      refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) (hS.diff hK.isClosed.measurableSet)
      simp only [bnd, hx.2, ↓reduceIte]
    have hunion : K ∪ (S \ K) = S := union_sdiff_cancel (hsuppV.trans hRS)
    change IntegrableOn bnd S
    rw [← hunion]
    exact hK_bnd.union hSK_bnd
  have h_bound : ∀ᵐ x ∂volume.restrict S, ∀ t ∈ Ioo (-δ₂) δ₂, ‖F' t x‖ ≤ bnd x := by
    rw [← Measure.restrict_congr_set hset_ae]
    filter_upwards [ae_restrict_mem hS_punc_meas] with x hx t ht
    dsimp only [F', bnd]
    split_ifs with hxK
    · exact (hdom x hxK hx.2 t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left B_dom 0) (sq_nonneg _))
    · simp only [norm_zero, le_rfl]
  have h_diff : ∀ᵐ x ∂volume.restrict S, ∀ t ∈ Ioo (-δ₂) δ₂, HasDerivAt (F · x) (F' t x) t := by
    rw [← Measure.restrict_congr_set hset_ae]
    filter_upwards [ae_restrict_mem hS_punc_meas] with x hx t ht
    dsimp only [F']
    split_ifs with hxK
    · have hxU : x ∈ U \ {0} := ⟨hsuppV hxK, hx.2⟩
      have hX2_at := hX2_punc.contDiffAt (hopen_punc.mem_nhds hxU)
      have hV2_at := hV.contDiffAt (x := x)
      let p : Jet2 := immJet X x + t • immJet V x
      have hp1 : p.1 = uProd (t, x) := by ext i c; simp [p, uProd, jX1, jV1, immJet]
      have hcross_ne : j1Cross p.1 ≠ 0 := by
        rw [hp1]; exact huProd_cross (t, x) ⟨⟨ht.1.le, ht.2.le⟩, hxK⟩
      have hf_at : HasFDerivAt (jetHelfrich c₀) (fderiv ℝ (jetHelfrich c₀) p)
          (immJet X x + t • immJet V x) :=
        ((contDiffAt_jetHelfrich c₀ hcross_ne).differentiableAt (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ immJet X x + s • immJet V x) (immJet V x) t := by
        simpa using ((hasDerivAt_id t).smul_const (immJet V x)).const_add (immJet X x)
      have hcomp : HasDerivAt (fun s ↦ jetHelfrich c₀ (immJet X x + s • immJet V x))
          (Gt t x) t := by
        by_cases h0 : x = 0
        · exact absurd h0 hx.2
        · dsimp only [Gt]
          simp only [h0, ↓reduceIte]
          exact hf_at.comp_hasDerivAt t hline
      have hev : (fun s ↦ F s x) =ᶠ[𝓝 t]
          fun s ↦ jetHelfrich c₀ (immJet X x + s • immJet V x) - G 0 x := by
        refine Eventually.of_forall fun s ↦ ?_
        dsimp only [F, G]
        rw [← immJet_additiveVariation hX2_at hV2_at s, immJet_helfrich]
      exact (hcomp.sub_const (G 0 x)).congr_of_eventuallyEq hev
    · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp [F, hG_eq x hxK s]
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int0 hF'_meas
    h_bound hbound_int h_diff
  have hF_int : ∀ t ∈ Ioo (-δ₂) δ₂, Integrable (F t) (volume.restrict S) := fun t ht ↦ by
    refine hbound_int.mono' (hF_aesm t ht) ?_
    filter_upwards [h_diff, h_bound] with x hx_diff hx_bnd
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨neg_lt_zero.mpr hδ₂_pos, hδ₂_pos⟩
    have hmvt := (convex_Ioo (-δ₂) δ₂).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hx_diff s hs).differentiableAt)
      (fun s hs ↦ by rw [(hx_diff s hs).deriv]; exact hx_bnd s hs) h0_mem ht
    have hF0 : F 0 x = 0 := by simp [F]
    have htabs : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs]
      exact (abs_lt.mpr ht).le.trans (min_le_right _ _)
    have hbnd_nn : 0 ≤ bnd x := by dsimp only [bnd]; split_ifs <;> positivity
    rw [hF0, sub_zero] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right hbnd_nn htabs)
  have hIntG0 : Integrable (G 0) (volume.restrict S) := by
    refine hInt.congr_fun_ae (ae_of_all _ fun x ↦ ?_)
    simp [G, additiveVariation_zero, X]
  have hadd := hparam.2.add_const (∫ x in S, G 0 x)
  have hev_int : (fun t ↦ ∫ x in S, G t x) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (∫ x in S, F t x) + ∫ x in S, G 0 x := by
    filter_upwards [Eventually.mono hs hF_int] with t ht
    rw [← integral_add ht hIntG0]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [F, Pi.add_apply]
    ring
  have hderiv_S : HasDerivAt
      (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V t))
      ((κ / 2) * ∫ x in S, F' 0 x) 0 := by
    have hfun : (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V t)) =
        fun t ↦ (κ / 2) * ∫ x in S, G t x := by
      ext t; rw [helfrichEnergy_def]
    rw [hfun]
    exact (hadd.congr_of_eventuallyEq hev_int).const_mul (κ / 2)
  have hderiv_pt : ∀ x ∈ U \ {0}, deriv (fun t ↦ G t x) 0 = F' 0 x := by
    intro x hx
    by_cases hxK : x ∈ K
    · have hX2_at := hX2_punc.contDiffAt (hopen_punc.mem_nhds hx)
      have hV2_at := hV.contDiffAt (x := x)
      have hcross_ne : j1Cross (immJet X x + (0 : ℝ) • immJet V x).1 ≠ 0 := by
        have hp1 : (immJet X x + (0 : ℝ) • immJet V x).1 = uProd (0, x) := by
          ext i c; simp [uProd, jX1, jV1, immJet]
        rw [hp1]
        exact huProd_cross (0, x) ⟨⟨by linarith, hδ₂_pos.le⟩, hxK⟩
      have hf_at : HasFDerivAt (jetHelfrich c₀)
          (fderiv ℝ (jetHelfrich c₀) (immJet X x + (0 : ℝ) • immJet V x))
          (immJet X x + (0 : ℝ) • immJet V x) :=
        ((contDiffAt_jetHelfrich c₀ hcross_ne).differentiableAt (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ immJet X x + s • immJet V x)
          (immJet V x) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (immJet V x)).const_add
          (immJet X x)).congr_deriv (one_smul ℝ (immJet V x))
      have hcomp : HasDerivAt (fun s ↦ G s x) (Gt 0 x) 0 := by
        have hc : HasDerivAt (fun s ↦ G s x)
            (fderiv ℝ (jetHelfrich c₀) (immJet X x + (0 : ℝ) • immJet V x) (immJet V x)) 0 :=
          (hf_at.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by
              dsimp only [G, Function.comp_apply]
              rw [← immJet_additiveVariation hX2_at hV2_at s, immJet_helfrich])
        by_cases h0 : x = 0
        · exact absurd h0 hx.2
        · dsimp only [Gt]
          simp only [h0, ↓reduceIte]
          exact hc
      simp [F', hxK, hcomp.deriv]
    · have hconst_G : (fun t ↦ G t x) = fun _ ↦ G 0 x := funext fun t ↦ hG_eq x hxK t
      simp [F', hxK, hconst_G]
  have hF'0_int : Integrable (F' 0) (volume.restrict S) := hparam.1
  let A : ℝ → Set Plane2 := fun ε ↦ {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R}
  have hA_meas : ∀ ε : ℝ, MeasurableSet (A ε) := fun ε ↦
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hA_lim : Tendsto (fun ε : ℝ ↦ ∫ x in S, (A ε).indicator (F' 0) x)
      (𝓝[>] 0) (𝓝 (∫ x in S, F' 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F' 0 x‖)
      (Eventually.of_forall fun ε ↦ hF'_meas.indicator (hA_meas ε))
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ A ε
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
      hF'0_int.norm ?_
    rw [← Measure.restrict_congr_set hset_ae]
    filter_upwards [ae_restrict_mem hS_punc_meas] with x hx
    by_cases hxU : x ∈ U
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      have hxR : ‖x‖ < R := by simpa [U, Metric.mem_ball, dist_zero_right] using hxU
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (A ε).indicator (F' 0) x = F' 0 x := by
        filter_upwards [Ioo_mem_nhdsGT hnx] with ε hε
        have hxA : x ∈ A ε := ⟨hε.2, hxR⟩
        rw [Set.indicator_of_mem hxA]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hxnK : x ∉ K := fun hm ↦ hxU (hsuppV hm)
      have h0 : F' 0 x = 0 := by simp [F', hxnK]
      have hfn : (fun ε : ℝ ↦ (A ε).indicator (F' 0) x) = fun _ ↦ 0 := funext fun ε ↦ by
        by_cases hmem : x ∈ A ε
        · rw [Set.indicator_of_mem hmem, h0]
        · rw [Set.indicator_of_notMem hmem]
      rw [h0, hfn]
      exact tendsto_const_nhds
  have hlim2 : Tendsto (fun ε : ℝ ↦ (κ / 2) * ∫ x in A ε, deriv (fun t ↦ G t x) 0)
      (𝓝[>] 0) (𝓝 ((κ / 2) * ∫ x in S, F' 0 x)) := by
    refine (hA_lim.const_mul (κ / 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hA_sub_U : A ε ⊆ U \ {0} := fun x hx ↦
      ⟨by simpa [U, Metric.mem_ball, dist_zero_right] using hx.2,
        norm_pos_iff.mp (hε.trans hx.1)⟩
    have hSA : S ∩ A ε = A ε := inter_eq_right.mpr (hA_sub_U.trans fun _ h ↦ hRS h.1)
    rw [setIntegral_indicator (hA_meas ε), hSA]
    congr 1
    exact setIntegral_congr_fun (hA_meas ε) fun x hx ↦ (hderiv_pt x (hA_sub_U hx)).symm
  have hL_eq : (κ / 2) * ∫ x in S, F' 0 x = L := tendsto_nhds_unique hlim2 hlim
  rwa [hL_eq] at hderiv_S

end Papers.arxiv_2609_28278
