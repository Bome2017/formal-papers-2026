module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.BaireMeasures

import PaperLib.Topology.Compactification.Realcompact

/-!
# Multiplication of Signed Baire Measures by Bounded Continuous Functions and Variation Duality

Establishes the continuous action $h \mapsto h\mu$ of $C_b(X, \mathbb{R})$ on
$\mathcal{M}_s(X)$ and the dual variation characterization of $|\mu|(f)$ and $\|\mu\|$ in
David Preiss's note *"A note on Rainwater's Theorem"* (`arXiv:2609.36306`, Section 1):

- `withDensityBaire`: the linear operator $\mu \mapsto h\mu$ on `WeakSignedMeasure X`, characterized
  by $(h\mu)(\varphi) = \mu(h\varphi)$ (`evalBCF_withDensityBaire`) and weak* continuous for
  each $h \in C_b(X, \mathbb{R})$ (`continuous_withDensityBaire`).
- Exact total variation $|h\mu| = |h|\,|\mu|$ (`totalVariation_withDensityBaire`), norm bound
  $\|h\mu\| \le \|h\|\,\|\mu\|$ (`radonNorm_withDensityBaire_le`), preservation of mutual
  singularity (`mutuallySingular_withDensityBaire_left`, `mutuallySingular_withDensityBaire_right`),
  and the negative-part inequality $2\|(h\nu)^-\| \le \|\nu\| - \nu(h)$ for $h \in C(X, [-1, 1])$
  (`two_mul_negPart_withDensityBaire_le`).
- Dual variation formulas $|\mu|(f) = \sup\{\mu(g) : g \in C_b(X), |g| \le f\}$ for nonnegative
  $f \in C_b(X)$ (`isLUB_evalBCF_abs_le`) and $\|\mu\| = \sup\{\mu(h) : h \in C(X, [-1, 1])\}$
  (`isLUB_evalBCF_unitBall`).

## Main declarations

- `withDensityBaire`, `evalBCF_withDensityBaire`, `continuous_withDensityBaire`: multiplication
  of signed Baire measures by bounded continuous functions.
- `totalVariation_withDensityBaire`, `radonNorm_withDensityBaire`, `radonNorm_withDensityBaire_le`:
  total variation and norm of $h\mu$.
- `two_mul_negPart_withDensityBaire_le`: negative-part bound for $h \in C(X, [-1, 1])$.
- `isLUB_evalBCF_abs_le`, `isLUB_evalBCF_unitBall`: dual variation formulas on $C_b(X)$.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:69-70` (Preliminaries): `withDensityBaire`,
  `withDensityBaire_apply`.
- `Remark_on_Rainwaters_Theorem.tex:76-78` (Preliminaries): `isLUB_evalBCF_abs_le`,
  `isLUB_evalBCF_unitBall`.
- `Remark_on_Rainwaters_Theorem.tex:362-363` (Proof of Corollary `T-1`):
  `two_mul_negPart_withDensityBaire_le`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

section WithDensityAndVariation

variable {X : Type*} [TopologicalSpace X]

private noncomputable def signedWithDensityᵥ (h : X →ᵇ ℝ)
    (σ : @SignedMeasure X (TauCeti.baire X)) : @SignedMeasure X (TauCeti.baire X) :=
  let _ : MeasurableSpace X := TauCeti.baire X
  σ.toJordanDecomposition.posPart.withDensityᵥ (fun x ↦ h x) -
    σ.toJordanDecomposition.negPart.withDensityᵥ (fun x ↦ h x)

private lemma evalBCF_withDensityᵥ_sub (h : X →ᵇ ℝ)
    (σ : @SignedMeasure X (TauCeti.baire X)) (φ : X →ᵇ ℝ) :
    baireSignedIntegral (signedWithDensityᵥ h σ) φ = baireSignedIntegral σ (h * φ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let νp := σ.toJordanDecomposition.posPart
  let νn := σ.toJordanDecomposition.negPart
  have hp : Integrable (fun x ↦ h x) νp := integrable_bcf_of_isFiniteMeasure νp h
  have hn : Integrable (fun x ↦ h x) νn := integrable_bcf_of_isFiniteMeasure νn h
  have hφp : (νp.withDensityᵥ (fun x ↦ h x)).Integrable (fun x ↦ φ x) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound
      (integrable_bcf_of_isFiniteMeasure νp φ).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)
  have hφn : (νn.withDensityᵥ (fun x ↦ h x)).Integrable (fun x ↦ φ x) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound
      (integrable_bcf_of_isFiniteMeasure νn φ).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)
  change baireSignedIntegral
      (νp.withDensityᵥ (fun x ↦ h x) - νn.withDensityᵥ (fun x ↦ h x)) φ = _
  rw [baireSignedIntegral_eq_vectorIntegral, VectorMeasure.integral_sub_vectorMeasure hφp hφn,
    VectorMeasure.integral_mul_withDensityᵥ hp, VectorMeasure.integral_mul_withDensityᵥ hn,
    baireSignedIntegral_def]
  congr 1
  all_goals exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Multiplication of a signed Baire measure $\mu$ by a bounded continuous function $h$,
given setwise by $(h\mu)(E) = \int_E h\, d\mu$. -/
noncomputable def withDensityBaire (h : X →ᵇ ℝ) :
    WeakSignedMeasure X →ₗ[ℝ] WeakSignedMeasure X where
  toFun μ := (toSignedMeasureEquiv X).symm (signedWithDensityᵥ h (toSignedMeasureEquiv X μ))
  map_add' μ₁ μ₂ := by
    apply bairePairing_injective
    ext φ
    change evalBCF ((toSignedMeasureEquiv X).symm _) φ =
      evalBCF ((toSignedMeasureEquiv X).symm _ + (toSignedMeasureEquiv X).symm _) φ
    rw [evalBCF_add]
    change baireSignedIntegral (toSignedMeasureEquiv X ((toSignedMeasureEquiv X).symm _)) φ =
      baireSignedIntegral (toSignedMeasureEquiv X ((toSignedMeasureEquiv X).symm _)) φ +
        baireSignedIntegral (toSignedMeasureEquiv X ((toSignedMeasureEquiv X).symm _)) φ
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine (evalBCF_withDensityᵥ_sub h (toSignedMeasureEquiv X (μ₁ + μ₂)) φ).trans ?_
    rw [evalBCF_withDensityᵥ_sub, evalBCF_withDensityᵥ_sub]
    exact evalBCF_add μ₁ μ₂ (h * φ)
  map_smul' c μ := by
    apply bairePairing_injective
    ext φ
    simp only [RingHom.id_apply]
    change evalBCF ((toSignedMeasureEquiv X).symm _) φ =
      evalBCF (c • (toSignedMeasureEquiv X).symm _) φ
    rw [evalBCF_smul]
    change baireSignedIntegral (toSignedMeasureEquiv X ((toSignedMeasureEquiv X).symm _)) φ =
      c * baireSignedIntegral (toSignedMeasureEquiv X ((toSignedMeasureEquiv X).symm _)) φ
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine (evalBCF_withDensityᵥ_sub h (toSignedMeasureEquiv X (c • μ)) φ).trans ?_
    rw [evalBCF_withDensityᵥ_sub]
    exact evalBCF_smul c μ (h * φ)

private lemma toSignedMeasureEquiv_withDensityBaire (h : X →ᵇ ℝ) (μ : WeakSignedMeasure X) :
    toSignedMeasureEquiv X (withDensityBaire h μ) =
      signedWithDensityᵥ h (toSignedMeasureEquiv X μ) :=
  LinearEquiv.apply_symm_apply _ _

@[simp, grind =]
theorem evalBCF_withDensityBaire (h : X →ᵇ ℝ) (μ : WeakSignedMeasure X) (φ : X →ᵇ ℝ) :
    evalBCF (withDensityBaire h μ) φ = evalBCF μ (h * φ) := by
  change baireSignedIntegral (toSignedMeasureEquiv X (withDensityBaire h μ)) φ = _
  rw [toSignedMeasureEquiv_withDensityBaire, evalBCF_withDensityᵥ_sub]
  rfl

/-- Multiplication by a fixed $h \in C_b(X, \mathbb{R})$ is weak*-continuous on
`WeakSignedMeasure X`. -/
@[fun_prop]
theorem continuous_withDensityBaire (h : X →ᵇ ℝ) :
    Continuous (withDensityBaire h : WeakSignedMeasure X → WeakSignedMeasure X) := by
  rw [continuous_weakSignedMeasure_iff]
  intro φ
  simpa only [evalBCF_withDensityBaire] using continuous_evalBCF (h * φ)

@[simp]
theorem withDensityBaire_one (μ : WeakSignedMeasure X) :
    withDensityBaire (1 : X →ᵇ ℝ) μ = μ := by
  apply bairePairing_injective
  ext φ
  change evalBCF (withDensityBaire (1 : X →ᵇ ℝ) μ) φ = evalBCF μ φ
  rw [evalBCF_withDensityBaire, one_mul]

theorem withDensityBaire_mul (h₁ h₂ : X →ᵇ ℝ) (μ : WeakSignedMeasure X) :
    withDensityBaire h₁ (withDensityBaire h₂ μ) = withDensityBaire (h₁ * h₂) μ := by
  apply bairePairing_injective
  ext φ
  change evalBCF (withDensityBaire h₁ (withDensityBaire h₂ μ)) φ =
    evalBCF (withDensityBaire (h₁ * h₂) μ) φ
  rw [evalBCF_withDensityBaire, evalBCF_withDensityBaire, evalBCF_withDensityBaire,
    mul_left_comm, mul_assoc]

/-- Setwise evaluation of `withDensityBaire h μ` on any Baire measurable set $E$. -/
theorem withDensityBaire_apply (h : X →ᵇ ℝ) (μ : WeakSignedMeasure X) {E : Set X}
    (hE : MeasurableSet[TauCeti.baire X] E) :
    (toSignedMeasureEquiv X (withDensityBaire h μ)) E =
      (@MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        ((@JordanDecomposition.posPart X (TauCeti.baire X)
          (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
            (toSignedMeasureEquiv X μ))).restrict E) h) -
      (@MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        ((@JordanDecomposition.negPart X (TauCeti.baire X)
          (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
            (toSignedMeasureEquiv X μ))).restrict E) h) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let σ := toSignedMeasureEquiv X μ
  have hp := integrable_bcf_of_isFiniteMeasure σ.toJordanDecomposition.posPart h
  have hn := integrable_bcf_of_isFiniteMeasure σ.toJordanDecomposition.negPart h
  rw [toSignedMeasureEquiv_withDensityBaire]
  change (σ.toJordanDecomposition.posPart.withDensityᵥ (fun x ↦ h x) -
    σ.toJordanDecomposition.negPart.withDensityᵥ (fun x ↦ h x)) E = _
  rw [sub_apply, withDensityᵥ_apply hp hE, withDensityᵥ_apply hn hE]

/-- Exact total-variation measure of `withDensityBaire h μ`: $|h\mu| = |h|\, |\mu|$. -/
theorem totalVariation_withDensityBaire (h : X →ᵇ ℝ) (μ : WeakSignedMeasure X) :
    @SignedMeasure.totalVariation X (TauCeti.baire X)
        (toSignedMeasureEquiv X (withDensityBaire h μ)) =
      @MeasureTheory.Measure.withDensity X (TauCeti.baire X)
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ))
        (fun x ↦ ‖h x‖ₑ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let σ := toSignedMeasureEquiv X μ
  let νp := σ.toJordanDecomposition.posPart
  let νn := σ.toJordanDecomposition.negPart
  have hp := integrable_bcf_of_isFiniteMeasure νp h
  have hn := integrable_bcf_of_isFiniteMeasure νn h
  let sp : SignedMeasure X := νp.withDensityᵥ (fun x ↦ h x)
  let sn : SignedMeasure X := νn.withDensityᵥ (fun x ↦ h x)
  have hsing : sp ⟂ᵥ -sn := by
    rw [SignedMeasure.mutuallySingular_iff]
    have h1 : sp.totalVariation ≪ νp := by
      rw [SignedMeasure.totalVariation_eq_variation]
      exact Measure.variation_withDensityᵥ_absolutelyContinuous νp (fun x ↦ h x)
    have h2 : (-sn).totalVariation ≪ νn := by
      rw [SignedMeasure.totalVariation_neg, SignedMeasure.totalVariation_eq_variation]
      exact Measure.variation_withDensityᵥ_absolutelyContinuous νn (fun x ↦ h x)
    exact σ.toJordanDecomposition.mutuallySingular.mono_ac h1 h2
  rw [toSignedMeasureEquiv_withDensityBaire]
  change (sp - sn).totalVariation = (νp + νn).withDensity (fun x ↦ ‖h x‖ₑ)
  rw [sub_eq_add_neg, SignedMeasure.totalVariation_add_of_mutuallySingular hsing,
    SignedMeasure.totalVariation_neg, SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hp,
    Measure.variation_withDensityᵥ hn, withDensity_add_measure]

/-- Total-variation norm of `withDensityBaire h μ`: $\|h\mu\| = \int |h|\, d|\mu|$. -/
theorem radonNorm_withDensityBaire (h : X →ᵇ ℝ) (μ : WeakSignedMeasure X) :
    @SignedMeasure.radonNorm X (TauCeti.baire X)
        (toSignedMeasureEquiv X (withDensityBaire h μ)) =
      @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ))
        (fun x ↦ |h x|) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [SignedMeasure.radonNorm_def, totalVariation_withDensityBaire, measureReal_def,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← integral_norm_eq_lintegral_eNorm
      (integrable_bcf_totalVariation (toSignedMeasureEquiv X μ) h).aestronglyMeasurable]
  simp [Real.norm_eq_abs]

/-- Norm bound $\|h\mu\| \le \|h\| \, \|\mu\|$. -/
theorem radonNorm_withDensityBaire_le (h : X →ᵇ ℝ) (μ : WeakSignedMeasure X) :
    @SignedMeasure.radonNorm X (TauCeti.baire X)
        (toSignedMeasureEquiv X (withDensityBaire h μ)) ≤
      ‖h‖ * @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [radonNorm_withDensityBaire]
  calc @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        (toSignedMeasureEquiv X μ).totalVariation (fun x ↦ |h x|)
      ≤ @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
          (toSignedMeasureEquiv X μ).totalVariation (fun _ ↦ ‖h‖) := by
        refine integral_mono (integrable_bcf_totalVariation _ h).abs (integrable_const ‖h‖)
          fun x ↦ ?_
        simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
    _ = ‖h‖ * (toSignedMeasureEquiv X μ).radonNorm := by
        rw [integral_const, smul_eq_mul, SignedMeasure.radonNorm_def, mul_comm]

/-- If $\mu \perp \nu$, then $h\mu \perp \nu$ for every $h \in C_b(X, \mathbb{R})$. -/
theorem mutuallySingular_withDensityBaire_left (h : X →ᵇ ℝ)
    {μ ν : WeakSignedMeasure X}
    (hperp : toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    toSignedMeasureEquiv X (withDensityBaire h μ) ⟂ᵥ toSignedMeasureEquiv X ν := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [SignedMeasure.mutuallySingular_iff] at hperp ⊢
  have hac : (toSignedMeasureEquiv X (withDensityBaire h μ)).totalVariation ≪
      (toSignedMeasureEquiv X μ).totalVariation := by
    rw [totalVariation_withDensityBaire]
    exact withDensity_absolutelyContinuous _ _
  exact hperp.mono_ac hac Measure.AbsolutelyContinuous.rfl

/-- If $\mu \perp \nu$, then $\mu \perp h\nu$ for every $h \in C_b(X, \mathbb{R})$. -/
theorem mutuallySingular_withDensityBaire_right (h : X →ᵇ ℝ)
    {μ ν : WeakSignedMeasure X}
    (hperp : toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X (withDensityBaire h ν) :=
  (mutuallySingular_withDensityBaire_left h hperp.symm).symm

/-- For $h \in C(X, [-1, 1])$ and any $\nu \in \mathcal{M}_s(X)$,
$2\|(h\nu)^-\| = \|h\nu\| - \nu(h) \le \|\nu\| - \nu(h)$. -/
theorem two_mul_negPart_withDensityBaire_le {h : X →ᵇ ℝ} (hh : ∀ x, |h x| ≤ 1)
    (ν : WeakSignedMeasure X) :
    2 * (@JordanDecomposition.negPart X (TauCeti.baire X)
          (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
            (toSignedMeasureEquiv X (withDensityBaire h ν)))).real Set.univ ≤
        @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν) -
          evalBCF ν h := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let σ := toSignedMeasureEquiv X (withDensityBaire h ν)
  have hnorm_σ : σ.radonNorm =
      σ.toJordanDecomposition.posPart.real Set.univ +
        σ.toJordanDecomposition.negPart.real Set.univ := by
    rw [SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, measureReal_add_apply]
  have huniv_σ : σ Set.univ =
      σ.toJordanDecomposition.posPart.real Set.univ -
        σ.toJordanDecomposition.negPart.real Set.univ :=
    σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
  have heval : σ Set.univ = evalBCF ν h := by
    rw [← baireSignedIntegral_const_one]
    change evalBCF (withDensityBaire h ν) 1 = evalBCF ν h
    rw [evalBCF_withDensityBaire, mul_one]
  have hnorm_le : σ.radonNorm ≤ (toSignedMeasureEquiv X ν).radonNorm := by
    have hnorm_h : ‖h‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr
      fun x ↦ by simpa [Real.norm_eq_abs] using hh x
    calc σ.radonNorm ≤ ‖h‖ * (toSignedMeasureEquiv X ν).radonNorm :=
          radonNorm_withDensityBaire_le h ν
      _ ≤ 1 * (toSignedMeasureEquiv X ν).radonNorm :=
          mul_le_mul_of_nonneg_right hnorm_h (SignedMeasure.radonNorm_nonneg _)
      _ = (toSignedMeasureEquiv X ν).radonNorm := one_mul _
  linarith

/-- For any $\mu \in \mathcal{M}_s(X)$, any nonnegative $f \in C_b(X, \mathbb{R})$, and any
$\varepsilon > 0$, there exists $g \in C_b(X, \mathbb{R})$ with $|g| \le f$ pointwise and
$\mu(g) > |\mu|(f) - \varepsilon$. -/
theorem exists_bcf_abs_le_integral_gt (μ : WeakSignedMeasure X) {f : X →ᵇ ℝ}
    (hf : ∀ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ᵇ ℝ, (∀ x, |g x| ≤ f x) ∧
      @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
          (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) f - ε <
        evalBCF μ g := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let σ := toSignedMeasureEquiv X μ
  let νp := σ.toJordanDecomposition.posPart
  let νn := σ.toJordanDecomposition.negPart
  by_cases hf0 : ‖f‖ = 0
  · refine ⟨0, fun x ↦ by simp [hf x], ?_⟩
    have hfzero : f = 0 := norm_eq_zero.mp hf0
    have h0 : evalBCF μ (0 : X →ᵇ ℝ) = 0 := by
      simpa using evalBCF_smul_bcf μ (0 : ℝ) 0
    have hint0 : @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X) σ.totalVariation f = 0 := by
      simp [hfzero]
    linarith
  · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let δ : ℝ≥0∞ := ENNReal.ofReal (ε / (5 * ‖f‖))
    have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
    have hjp : (@Measure.toSignedMeasure X (TauCeti.baire X) νp _).totalVariation = νp := by
      have hjd := SignedMeasure.toJordanDecomposition_eq
        (s := @Measure.toSignedMeasure X (TauCeti.baire X) νp _)
        (j := (⟨νp, 0, Measure.MutuallySingular.zero_right⟩ : JordanDecomposition X))
        (by simp [JordanDecomposition.toSignedMeasure])
      simp [SignedMeasure.totalVariation, hjd]
    have hjn : (@Measure.toSignedMeasure X (TauCeti.baire X) νn _).totalVariation = νn := by
      have hjd := SignedMeasure.toJordanDecomposition_eq
        (s := @Measure.toSignedMeasure X (TauCeti.baire X) νn _)
        (j := (⟨νn, 0, Measure.MutuallySingular.zero_right⟩ : JordanDecomposition X))
        (by simp [JordanDecomposition.toSignedMeasure])
      simp [SignedMeasure.totalVariation, hjd]
    have hperp : (@Measure.toSignedMeasure X (TauCeti.baire X) νp _) ⟂ᵥ
        (@Measure.toSignedMeasure X (TauCeti.baire X) νn _) := by
      rw [SignedMeasure.mutuallySingular_iff, hjp, hjn]
      exact σ.toJordanDecomposition.mutuallySingular
    obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hdisj, hZ₁_lt, hZ₂_lt⟩ :=
      exists_disjoint_zeroSets_of_mutuallySingular hperp hδ
    change (@Measure.toSignedMeasure X (TauCeti.baire X) νp _).totalVariation Z₁ᶜ < δ at hZ₁_lt
    change (@Measure.toSignedMeasure X (TauCeti.baire X) νn _).totalVariation Z₂ᶜ < δ at hZ₂_lt
    rw [hjp] at hZ₁_lt
    rw [hjn] at hZ₂_lt
    obtain ⟨u₁, hu₁⟩ := TopologicalSpace.mem_zeroSets_iff_exists_unitInterval.mp hZ₁
    obtain ⟨u₂, hu₂⟩ := TopologicalSpace.mem_zeroSets_iff_exists_unitInterval.mp hZ₂
    have hden_pos : ∀ x : X, 0 < (u₁ x : ℝ) + (u₂ x : ℝ) := fun x ↦ by
      have h1 : (0 : ℝ) ≤ (u₁ x : ℝ) := (u₁ x).2.1
      have h2 : (0 : ℝ) ≤ (u₂ x : ℝ) := (u₂ x).2.1
      by_contra hle
      push Not at hle
      have hsum0 : (u₁ x : ℝ) + (u₂ x : ℝ) = 0 := le_antisymm hle (add_nonneg h1 h2)
      have hu10 : (u₁ x : ℝ) = 0 := by linarith
      have hu20 : (u₂ x : ℝ) = 0 := by linarith
      have hx1 : x ∈ Z₁ := by rw [hu₁]; exact Subtype.ext hu10
      have hx2 : x ∈ Z₂ := by rw [hu₂]; exact Subtype.ext hu20
      exact hdisj.notMem_of_mem_left hx1 hx2
    let hcont : C(X, ℝ) :=
      ⟨fun x ↦ ((u₂ x : ℝ) - (u₁ x : ℝ)) / ((u₁ x : ℝ) + (u₂ x : ℝ)),
        ((continuous_subtype_val.comp u₂.continuous).sub
          (continuous_subtype_val.comp u₁.continuous)).div
          ((continuous_subtype_val.comp u₁.continuous).add
            (continuous_subtype_val.comp u₂.continuous))
          fun x ↦ (hden_pos x).ne'⟩
    have hh_abs : ∀ x : X, |hcont x| ≤ 1 := fun x ↦ by
      dsimp only [hcont, ContinuousMap.coe_mk]
      have h1 : (0 : ℝ) ≤ (u₁ x : ℝ) := (u₁ x).2.1
      have h2 : (0 : ℝ) ≤ (u₂ x : ℝ) := (u₂ x).2.1
      have hd : 0 < (u₁ x : ℝ) + (u₂ x : ℝ) := hden_pos x
      rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
      constructor <;> linarith
    let h : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound hcont 2 fun x y ↦ by
      rw [Real.dist_eq]
      have hx := hh_abs x
      have hy := hh_abs y
      exact (abs_sub _ _).trans (by linarith)
    have hh_val : ∀ x, h x = hcont x := fun x ↦ rfl
    have hh_on_Z₁ : ∀ x ∈ Z₁, h x = 1 := fun x hx ↦ by
      rw [hu₁, mem_preimage, mem_singleton_iff] at hx
      have hux : (u₁ x : ℝ) = 0 := congrArg Subtype.val hx
      have hd : 0 < (u₂ x : ℝ) := by simpa [hux] using hden_pos x
      simp [hh_val, hcont, hux, div_self hd.ne']
    have hh_on_Z₂ : ∀ x ∈ Z₂, h x = -1 := fun x hx ↦ by
      rw [hu₂, mem_preimage, mem_singleton_iff] at hx
      have hux : (u₂ x : ℝ) = 0 := congrArg Subtype.val hx
      have hd : 0 < (u₁ x : ℝ) := by simpa [hux] using hden_pos x
      simp only [hh_val, hcont, ContinuousMap.coe_mk, hux, zero_sub, add_zero]
      rw [neg_div, div_self hd.ne']
    refine ⟨f * h, fun x ↦ ?_, ?_⟩
    · simp only [FunLike.coe_mul, Pi.mul_apply, abs_mul, abs_of_nonneg (hf x)]
      exact mul_le_of_le_one_right (hf x) (hh_abs x)
    · have hp_int := integrable_bcf_of_isFiniteMeasure νp f
      have hn_int := integrable_bcf_of_isFiniteMeasure νn f
      have hfp_int := integrable_bcf_of_isFiniteMeasure νp (f * h)
      have hfn_int := integrable_bcf_of_isFiniteMeasure νn (f * h)
      have hZ₁_meas : MeasurableSet Z₁ := measurableSet_baire_of_mem_zeroSets hZ₁
      have hZ₂_meas : MeasurableSet Z₂ := measurableSet_baire_of_mem_zeroSets hZ₂
      have hdiff_p : (∫ x, f x ∂νp) - ∫ x, (f * h) x ∂νp ≤ 2 * ‖f‖ * νp.real Z₁ᶜ := by
        rw [← integral_sub hp_int hfp_int]
        have hbd_sub : ∀ x : X, f x - (f * h) x ≤
            (2 * ‖f‖) * Z₁ᶜ.indicator 1 x := fun x ↦ by
          by_cases hx : x ∈ Z₁
          · simp [hx, hh_on_Z₁ x hx]
          · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
            have hfx_le : f x ≤ ‖f‖ := by
              simpa [Real.norm_eq_abs, abs_of_nonneg (hf x)] using f.norm_coe_le_norm x
            have hh_ge : -1 ≤ h x := (abs_le.mp (hh_abs x)).1
            have : f x - f x * h x = f x * (1 - h x) := by ring
            rw [FunLike.coe_mul, Pi.mul_apply, this]
            nlinarith [hf x]
        calc ∫ x, f x - (f * h) x ∂νp
            ≤ ∫ x, (2 * ‖f‖) * Z₁ᶜ.indicator 1 x ∂νp :=
              integral_mono (hp_int.sub hfp_int)
                (((integrable_const (1 : ℝ)).indicator hZ₁_meas.compl).const_mul _) hbd_sub
          _ = 2 * ‖f‖ * νp.real Z₁ᶜ := by
              rw [integral_const_mul, integral_indicator_one hZ₁_meas.compl]
      have hdiff_n : (∫ x, f x ∂νn) + ∫ x, (f * h) x ∂νn ≤ 2 * ‖f‖ * νn.real Z₂ᶜ := by
        rw [← integral_add hn_int hfn_int]
        have hbd_add : ∀ x : X, f x + (f * h) x ≤
            (2 * ‖f‖) * Z₂ᶜ.indicator 1 x := fun x ↦ by
          by_cases hx : x ∈ Z₂
          · simp [hx, hh_on_Z₂ x hx]
          · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
            have hfx_le : f x ≤ ‖f‖ := by
              simpa [Real.norm_eq_abs, abs_of_nonneg (hf x)] using f.norm_coe_le_norm x
            have hh_le : h x ≤ 1 := (abs_le.mp (hh_abs x)).2
            have : f x + f x * h x = f x * (1 + h x) := by ring
            rw [FunLike.coe_mul, Pi.mul_apply, this]
            nlinarith [hf x]
        calc ∫ x, f x + (f * h) x ∂νn
            ≤ ∫ x, (2 * ‖f‖) * Z₂ᶜ.indicator 1 x ∂νn :=
              integral_mono (hn_int.add hfn_int)
                (((integrable_const (1 : ℝ)).indicator hZ₂_meas.compl).const_mul _) hbd_add
          _ = 2 * ‖f‖ * νn.real Z₂ᶜ := by
              rw [integral_const_mul, integral_indicator_one hZ₂_meas.compl]
      have hνp_lt : νp.real Z₁ᶜ < ε / (5 * ‖f‖) := by
        rw [measureReal_def, ← ENNReal.ofReal_lt_ofReal_iff (by positivity),
          ENNReal.ofReal_toReal (measure_ne_top νp Z₁ᶜ)]
        exact hZ₁_lt
      have hνn_lt : νn.real Z₂ᶜ < ε / (5 * ‖f‖) := by
        rw [measureReal_def, ← ENNReal.ofReal_lt_ofReal_iff (by positivity),
          ENNReal.ofReal_toReal (measure_ne_top νn Z₂ᶜ)]
        exact hZ₂_lt
      have htot_eq : (∫ x, f x ∂σ.totalVariation) =
          (∫ x, f x ∂νp) + ∫ x, f x ∂νn := by
        have htv : σ.totalVariation = νp + νn := rfl
        rw [htv, integral_add_measure hp_int hn_int]
      have heval_eq : evalBCF μ (f * h) =
          (∫ x, (f * h) x ∂νp) - ∫ x, (f * h) x ∂νn := rfl
      have h21 : 2 * ‖f‖ * νp.real Z₁ᶜ < 2 * ε / 5 := by
        calc 2 * ‖f‖ * νp.real Z₁ᶜ < 2 * ‖f‖ * (ε / (5 * ‖f‖)) := by gcongr
          _ = 2 * ε / 5 := by field_simp
      have h22 : 2 * ‖f‖ * νn.real Z₂ᶜ < 2 * ε / 5 := by
        calc 2 * ‖f‖ * νn.real Z₂ᶜ < 2 * ‖f‖ * (ε / (5 * ‖f‖)) := by gcongr
          _ = 2 * ε / 5 := by field_simp
      linarith

/-- Dual variation formula: for every nonnegative $f \in C_b(X, \mathbb{R})$ and
$\mu \in \mathcal{M}_s(X)$, $|\mu|(f) = \sup\{\mu(g) : g \in C_b(X), |g| \le f\}$. -/
theorem isLUB_evalBCF_abs_le (μ : WeakSignedMeasure X) {f : X →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) :
    IsLUB {y : ℝ | ∃ g : X →ᵇ ℝ, (∀ x, |g x| ≤ f x) ∧ evalBCF μ g = y}
      (@MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) f) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  constructor
  · rintro y ⟨g, hg, rfl⟩
    calc evalBCF μ g
        ≤ |evalBCF μ g| := le_abs_self _
      _ ≤ ∫ x, |g x| ∂(toSignedMeasureEquiv X μ).totalVariation :=
          abs_baireSignedIntegral_le_totalVariation _ (integrable_bcf_totalVariation _ g)
      _ ≤ ∫ x, f x ∂(toSignedMeasureEquiv X μ).totalVariation :=
          integral_mono (integrable_bcf_totalVariation _ g).abs
            (integrable_bcf_totalVariation _ f) hg
  · intro u hu
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g, hg, hgt⟩ := exists_bcf_abs_le_integral_gt μ hf hε
    have hgu : evalBCF μ g ≤ u := hu ⟨g, hg, rfl⟩
    linarith

/-- Total-variation norm as a supremum over $C(X, [-1, 1])$:
$\|\mu\| = \sup\{\mu(h) : h \in C(X, [-1, 1])\}$. -/
theorem isLUB_evalBCF_unitBall (μ : WeakSignedMeasure X) :
    IsLUB {y : ℝ | ∃ h : X →ᵇ ℝ, (∀ x, h x ∈ Set.Icc (-1) 1) ∧ evalBCF μ h = y}
      (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have heq : (toSignedMeasureEquiv X μ).radonNorm =
      @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        (toSignedMeasureEquiv X μ).totalVariation (1 : X →ᵇ ℝ) := by
    rw [SignedMeasure.radonNorm_def]
    change _ = ∫ _ : X, (1 : ℝ) ∂_
    simp
  rw [heq]
  simpa only [FunLike.coe_one, Pi.one_apply, abs_le, Set.mem_Icc] using
    isLUB_evalBCF_abs_le μ (f := 1) fun _ ↦ zero_le_one

end WithDensityAndVariation

end Papers.arxiv_2609_36306
