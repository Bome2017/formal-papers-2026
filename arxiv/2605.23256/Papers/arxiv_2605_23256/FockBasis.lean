module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.OrthogonalBergman
public import PaperLib.Analysis.Harmonic.SubMeanValue

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Ambient Gaussian Measures and Holomorphic Fock Spaces on $\mathbb{C}^n$

This module sets up the ambient Euclidean space `EuclideanSpace ℂ (Fin n)`, the weighted Gaussian
probability measures `gaussianMeasure α p n` defining $L_\alpha^p(\mathbb{C}^n)$, and the
holomorphic Fock spaces $\mathcal{F}_\alpha^p(\mathbb{C}^n)$ and
$\mathcal{F}_\alpha^2(\mathbb{C}^n)$:

1. **Ambient Euclidean structure**: `finrank_real_euclideanSpace_complex` and volume-preserving
   identifications between `EuclideanSpace ℂ (Fin n)` and `Fin n → ℂ`, plus global harmonicity
   of entire and anti-entire functions (`differentiable_complex_harmonicOnNhd`,
   `differentiable_conj_comp_harmonicOnNhd`).
2. **Gaussian probability measures `gaussianMeasure α p n`**: density
   `(p / (2 * π * α)) ^ n * exp (-p * ‖z‖ ^ 2 / (2 * α))`, bridged to
   `Complex.gaussianPiMeasure (p / (2 * α)) n`, together with radial invariance, $L^p$ norm
   identities, and the mean-value property for integrable entire functions.
3. **Holomorphic Fock spaces**: `holomorphicFockSubmodule α p n`, the Hilbert space
   `HolomorphicFock α n` ($\mathcal{F}_\alpha^2(\mathbb{C}^n)$) isometrically isomorphic to
   `Complex.MultiBargmannFockSpace (1 / α) n`, its reproducing kernel `fockKernel α n z`, and its
   monomial Hilbert basis `fockMonomialBasis α n`.

## Source correspondence

From `Pluriharmonic-Fock-spaces.tex`:

* Section 1 (`Introduction`, L89–98): $L_\alpha^p$, $\|f\|_{p,\alpha}$, $\mathcal{F}_\alpha^p$,
  and reproducing kernel $K_\alpha(z,w) = e^{z\bar w / \alpha}$.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2605_23256

/-! ### 1. Ambient $\mathbb{C}^n$ Euclidean Structure and Volume Bridge -/

section Ambient

private def complexToRealEuclideanIso (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun z := WithLp.toLp 2 (Sum.elim (fun r ↦ (z r).re) (fun r ↦ (z r).im))
  invFun x := WithLp.toLp 2 (fun r ↦ ⟨x (Sum.inl r), x (Sum.inr r)⟩)
  map_add' _ _ := by ext s; cases s <;> simp
  map_smul' _ _ := by ext s; cases s <;> simp
  left_inv _ := by ext r; simp
  right_inv _ := by ext s; cases s <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Fintype.sum_sum_type, Complex.sq_norm, Complex.normSq_apply, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real dimension of `EuclideanSpace ℂ (Fin n)` is `2 * n`. -/
theorem finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [(complexToRealEuclideanIso n).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
    Fintype.card_sum, Fintype.card_fin]
  ring

/-- `EuclideanSpace.equiv (Fin n) ℂ` preserves Lebesgue `volume`. -/
theorem volume_preserving_euclideanSpace_equiv (n : ℕ) :
    MeasurePreserving (EuclideanSpace.equiv (Fin n) ℂ) volume volume := by
  have h1 := (complexToRealEuclideanIso n).measurePreserving
  have h2 := (TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin n)).symm
    (TauCeti.complexToRealEuclidean (Fin n)).toHomeomorph.toMeasurableEquiv
  have hcomp : ⇑(EuclideanSpace.equiv (Fin n) ℂ) =
      ⇑(TauCeti.complexToRealEuclidean (Fin n)).symm ∘ ⇑(complexToRealEuclideanIso n) := by
    ext z i
    apply Complex.ext <;> simp [complexToRealEuclideanIso]
  rw [hcomp]
  exact h2.comp h1

/-- `WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)` preserves Lebesgue `volume`. -/
theorem volume_preserving_withLp_toLp (n : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → ℂ)) volume volume := by
  let e : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℂ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  have he : MeasurePreserving e.symm volume volume := volume_preserving_euclideanSpace_equiv n
  exact he.symm

/-- Every entire function on `EuclideanSpace ℂ (Fin n)` is globally harmonic. -/
theorem differentiable_complex_harmonicOnNhd {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Differentiable ℂ g) : HarmonicOnNhd g univ := by
  let b := Pi.orthonormalBasis (fun _ : Fin n ↦ Complex.orthonormalBasisOneI)
  have h2 : ContDiff ℂ 2 g := hg.contDiff_of_finiteDimensional
  have hcont : ContDiff ℝ 2 g := h2.restrict_scalars ℝ
  refine fun x _ ↦ ⟨hcont.contDiffAt, Eventually.of_forall fun y ↦ ?_⟩
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  have hiter : ∀ v : EuclideanSpace ℂ (Fin n),
      iteratedFDeriv ℝ 2 g y ![Complex.I • v, Complex.I • v] =
        -iteratedFDeriv ℝ 2 g y ![v, v] := fun v ↦ by
    have hc2 : ContDiffAt ℂ 2 g y := h2.contDiffAt
    have hfun : iteratedFDeriv ℝ 2 g y = (iteratedFDeriv ℂ 2 g y).restrictScalars ℝ :=
      (hc2.restrictScalars_iteratedFDeriv (𝕜 := ℝ)).symm
    rw [hfun]
    change (iteratedFDeriv ℂ 2 g y) ![Complex.I • v, Complex.I • v] =
      -(iteratedFDeriv ℂ 2 g y) ![v, v]
    have hiv : (fun i : Fin 2 ↦ Complex.I • ![v, v] i) = ![Complex.I • v, Complex.I • v] := by
      ext i; fin_cases i <;> rfl
    rw [← hiv, (iteratedFDeriv ℂ 2 g y).map_smul_univ (fun _ ↦ Complex.I) ![v, v]]
    simp [Complex.I_sq]
  have hpair (j : Fin n) :
      iteratedFDeriv ℝ 2 g y ![b ⟨j, (0 : Fin 2)⟩, b ⟨j, (0 : Fin 2)⟩] +
        iteratedFDeriv ℝ 2 g y ![b ⟨j, (1 : Fin 2)⟩, b ⟨j, (1 : Fin 2)⟩] = 0 := by
    have h0 : b ⟨j, (0 : Fin 2)⟩ = EuclideanSpace.single j (1 : ℂ) := by
      ext k
      simp [b, Pi.orthonormalBasis_apply, Complex.orthonormalBasisOneI, PiLp.single_apply]
    have h1 : b ⟨j, (1 : Fin 2)⟩ = Complex.I • EuclideanSpace.single j (1 : ℂ) := by
      ext k
      simp [b, Pi.orthonormalBasis_apply, Complex.orthonormalBasisOneI, PiLp.single_apply]
    rw [h0, h1, hiter, add_neg_cancel]
  simp only [Fintype.sum_sigma]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Fin.sum_univ_two, hpair j]

/-- The complex conjugate of an entire function on `EuclideanSpace ℂ (Fin n)` is globally
harmonic. -/
theorem differentiable_conj_comp_harmonicOnNhd {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : Differentiable ℂ h) : HarmonicOnNhd (fun z ↦ conj (h z)) univ :=
  (differentiable_complex_harmonicOnNhd hh).comp_CLM Complex.conjCLE.toContinuousLinearMap

end Ambient

/-! ### 2. Gaussian Weight Measures $d\lambda_{p,\alpha}$ -/

section GaussianMeasure

/-- Gaussian weight density `(p / (2 * π * α)) ^ n * exp (-p * ‖z‖ ^ 2 / (2 * α))` on `ℂⁿ`. -/
@[expose] def gaussianDensity (α p : ℝ) (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)))

theorem gaussianDensity_def (α p : ℝ) (n : ℕ) :
    gaussianDensity α p n = fun z ↦
      ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) := rfl

@[simp]
theorem gaussianDensity_apply (α p : ℝ) (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    gaussianDensity α p n z =
      ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) := rfl

@[fun_prop]
theorem measurable_gaussianDensity (α p : ℝ) (n : ℕ) : Measurable (gaussianDensity α p n) := by
  unfold gaussianDensity; fun_prop

theorem gaussianDensity_lt_top (α p : ℝ) (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    gaussianDensity α p n z < ∞ := ENNReal.ofReal_lt_top

theorem gaussianDensity_pos {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : 0 < gaussianDensity α p n z := by
  rw [gaussianDensity_apply, ENNReal.ofReal_pos]; positivity

theorem toReal_gaussianDensity {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (gaussianDensity α p n z).toReal =
      (p / (2 * Real.pi * α)) ^ n * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) := by
  rw [gaussianDensity_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Gaussian probability measure `dλ_{p,α}` on `EuclideanSpace ℂ (Fin n)` defining `L^p_α`. -/
@[expose] def gaussianMeasure (α p : ℝ) (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  volume.withDensity (gaussianDensity α p n)

theorem gaussianMeasure_def (α p : ℝ) (n : ℕ) :
    gaussianMeasure α p n = volume.withDensity (gaussianDensity α p n) := rfl

/-- `gaussianMeasure α p n` is the pushforward of `Complex.gaussianPiMeasure (p / (2 * α)) n`
under `WithLp.toLp 2`. -/
theorem gaussianMeasure_eq_map_gaussianPiMeasure {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (n : ℕ) :
    gaussianMeasure α p n =
      (Complex.gaussianPiMeasure (p / (2 * α)) n).map (@WithLp.toLp 2 (Fin n → ℂ)) := by
  have hκ : 0 < p / (2 * α) := by positivity
  let e : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℂ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  have hemp : MeasurePreserving e volume volume := volume_preserving_withLp_toLp n
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hs, gaussianMeasure_def,
    withDensity_apply _ hs, Complex.gaussianPiMeasure_eq_withDensity hκ n,
    withDensity_apply _ ((PiLp.continuous_toLp 2 _).measurable hs)]
  have heq : ∀ w : Fin n → ℂ,
      ENNReal.ofReal ((p / (2 * α) / Real.pi) ^ n *
        Real.exp (-(p / (2 * α)) * ∑ i : Fin n, ‖w i‖ ^ 2)) =
      gaussianDensity α p n (e w) := fun w ↦ by
    simp only [gaussianDensity_apply, e, MeasurableEquiv.toLp_apply, EuclideanSpace.norm_sq_eq]
    congr 2 <;> ring_nf
  simp_rw [heq]
  exact (hemp.setLIntegral_comp_preimage_emb e.measurableEmbedding (gaussianDensity α p n) s).symm

/-- Total mass of `gaussianMeasure α p n` is `1` when `0 < α` and `0 < p`. -/
theorem gaussianMeasure_univ {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (n : ℕ) :
    gaussianMeasure α p n univ = 1 := by
  rw [gaussianMeasure_eq_map_gaussianPiMeasure hα hp n,
    Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ, preimage_univ,
    Complex.gaussianPiMeasure_univ (by positivity) n]

instance instIsProbabilityMeasureGaussianMeasure (α p : ℝ) [hα : Fact (0 < α)] [hp : Fact (0 < p)]
    (n : ℕ) : IsProbabilityMeasure (gaussianMeasure α p n) :=
  ⟨gaussianMeasure_univ hα.out hp.out n⟩

/-- `gaussianMeasure α p n` is strictly positive on nonempty open sets. -/
theorem isOpenPosMeasure_gaussianMeasure {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (n : ℕ) :
    (gaussianMeasure α p n).IsOpenPosMeasure := by
  have hvol : (volume : Measure (EuclideanSpace ℂ (Fin n))).IsOpenPosMeasure := by
    rw [← (volume_preserving_withLp_toLp n).map_eq]
    exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)
  refine ⟨fun U hUo hUne ↦ ?_⟩
  rw [gaussianMeasure_def, withDensity_apply _ hUo.measurableSet]
  intro h0
  rw [setLIntegral_eq_zero_iff hUo.measurableSet (measurable_gaussianDensity α p n)] at h0
  have hU0 : (volume : Measure (EuclideanSpace ℂ (Fin n))) U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with z hz hzu
    exact (gaussianDensity_pos hα hp n z).ne' (hz hzu)
  exact (hUo.measure_pos volume hUne).ne' hU0

/-- `gaussianMeasure α p n` is orthogonal-invariant on `EuclideanSpace ℂ (Fin n)`. -/
theorem isOrthogonalInvariantMeasure_gaussianMeasure (α p : ℝ) (n : ℕ) :
    IsOrthogonalInvariantMeasure (gaussianMeasure α p n) := by
  rw [gaussianMeasure_def, gaussianDensity_def]
  exact (isOrthogonalInvariantMeasure_of_isAddHaarMeasure volume).withDensity_norm
    (fun r ↦ ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n * Real.exp (-p * r ^ 2 / (2 * α))))

/-- Lebesgue `volume` is absolutely continuous wrt `gaussianMeasure α p n` for `α, p > 0`. -/
theorem volume_absolutelyContinuous_gaussianMeasure {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) ≪ gaussianMeasure α p n := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [gaussianMeasure_def, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff hs (measurable_gaussianDensity α p n)] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0] with z hz hzs
  exact (gaussianDensity_pos hα hp n z).ne' (hz hzs)

/-- Integrability wrt `gaussianMeasure α p n` in terms of Lebesgue `volume`. -/
theorem integrable_gaussianMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (n : ℕ) {f : EuclideanSpace ℂ (Fin n) → F} :
    Integrable f (gaussianMeasure α p n) ↔
      Integrable (fun z ↦ Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) • f z) volume := by
  rw [gaussianMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianDensity α p n) (ae_of_all _ (gaussianDensity_lt_top α p n))]
  have heq : (fun z ↦ (gaussianDensity α p n z).toReal • f z) =
      fun z ↦ (p / (2 * Real.pi * α)) ^ n • (Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) • f z) := by
    ext z; rw [toReal_gaussianDensity hα.le hp.le, mul_smul]
  rw [heq]
  exact integrable_smul_iff (pow_ne_zero n (by positivity)) _

/-- Bochner integral wrt `gaussianMeasure α p n` in terms of Lebesgue `volume`. -/
theorem integral_gaussianMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → F) :
    (∫ z, f z ∂gaussianMeasure α p n) =
      (p / (2 * Real.pi * α)) ^ n • ∫ z, Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) • f z := by
  rw [gaussianMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianDensity α p n) (ae_of_all _ (gaussianDensity_lt_top α p n)),
    ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [toReal_gaussianDensity hα.le hp.le, mul_smul])

/-- Density of `gaussianMeasure α 2 n` simplifies to `(1 / (π * α)) ^ n * exp (-‖z‖ ^ 2 / α)`. -/
theorem toReal_gaussianDensity_two {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (gaussianDensity α 2 n z).toReal = (1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α) := by
  rw [toReal_gaussianDensity hα (by positivity)]
  congr 2 <;> ring

/-- Every integrable entire function integrates to its value at `0` against `gaussianMeasure`. -/
theorem integral_entire_gaussianMeasure_eq_zero {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g)
    (hint : Integrable g (gaussianMeasure α p n)) :
    (∫ z, g z ∂gaussianMeasure α p n) = g 0 := by
  have : Fact (0 < α) := ⟨hα⟩
  have : Fact (0 < p) := ⟨hp⟩
  have h := (differentiable_complex_harmonicOnNhd hg)
    |>.integral_eq_measureReal_univ_smul_zero_of_isOrthogonalInvariantMeasure
      (isOrthogonalInvariantMeasure_gaussianMeasure α p n) hint
  simpa [measureReal_def, gaussianMeasure_univ hα hp n] using h

/-- `eLpNorm` wrt `gaussianMeasure α p n` expressed via Lebesgue `lintegral` of weighted
`‖f‖ ^ p`. -/
theorem eLpNorm_rpow_gaussianMeasure_eq_lintegral {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f (gaussianMeasure α p n)) :
    eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p =
      ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) *
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) := by
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf_vol : AEStronglyMeasurable f volume :=
    hf.mono_ac (volume_absolutelyContinuous_gaussianMeasure hα hp n)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hptop hf, ENNReal.toReal_ofReal hp.le,
    one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one,
    gaussianMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_gaussianDensity α p n).aemeasurable (hf_vol.eNorm.pow_const p),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  rw [Pi.mul_apply, gaussianDensity_apply, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- For `f ∈ L^p(gaussianMeasure α p n)`, `‖f‖_{p,α}^p` equals the exact weighted Lebesgue
integral from Section 1 of the paper. -/
theorem eLpNorm_toReal_rpow_gaussianMeasure {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ^ p =
      (p / (2 * Real.pi * α)) ^ n *
        ∫ z, ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) := by
  have hac := volume_absolutelyContinuous_gaussianMeasure hα hp n
  have hfm : AEStronglyMeasurable f volume := hm.aestronglyMeasurable.mono_ac hac
  have hmeas : AEStronglyMeasurable
      (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) volume :=
    ((hfm.norm.aemeasurable.pow_const p).mul (by fun_prop)).aestronglyMeasurable
  have hlt : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) < ∞ := by
    have hpow : eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hp.le hm.eLpNorm_lt_top.ne
    rw [eLpNorm_rpow_gaussianMeasure_eq_lintegral hα hp hm.aestronglyMeasurable] at hpow
    have hc0 : ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le_of_gt (by positivity)
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, ENNReal.mul_top hc0] at hpow
    exact lt_irrefl ∞ hpow
  have hint : Integrable (fun z ↦ ‖f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) volume :=
    ⟨hmeas, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))]
        using hlt⟩
  have heq := congrArg ENNReal.toReal
    (eLpNorm_rpow_gaussianMeasure_eq_lintegral hα hp hm.aestronglyMeasurable)
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))
      hmeas] at heq
  exact heq

/-- `MemLp` against `gaussianMeasure α p n` characterizes Lebesgue `MemLp` of
`z ↦ f z * exp (-‖z‖ ^ 2 / (2 * α))`. -/
theorem memLp_gaussianMeasure_iff_weighted {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) ↔
      MemLp (fun z ↦ f z * ((Real.exp (-‖z‖ ^ 2 / (2 * α)) : ℝ) : ℂ))
        (ENNReal.ofReal p) volume := by
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_iff : AEStronglyMeasurable f (gaussianMeasure α p n) ↔
      AEStronglyMeasurable (fun z ↦ f z * ((Real.exp (-‖z‖ ^ 2 / (2 * α)) : ℝ) : ℂ))
        volume := by
    constructor
    · intro h
      exact (h.mono_ac (volume_absolutelyContinuous_gaussianMeasure hα hp n)).mul
        (by fun_prop : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
          ((Real.exp (-‖z‖ ^ 2 / (2 * α)) : ℝ) : ℂ)).aestronglyMeasurable
    · intro h
      have hac : gaussianMeasure α p n ≪ volume := withDensity_absolutelyContinuous _ _
      have h1 := h.mono_ac hac
      have h2 := h1.mul (by fun_prop : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
        ((Real.exp (‖z‖ ^ 2 / (2 * α)) : ℝ) : ℂ)).aestronglyMeasurable
      refine h2.congr (ae_of_all _ fun z ↦ ?_)
      rw [Pi.mul_apply, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf; simp
  have heq_of (hf : AEStronglyMeasurable f (gaussianMeasure α p n)) :
      eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p =
        ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) *
          eLpNorm (fun z ↦ f z * ((Real.exp (-‖z‖ ^ 2 / (2 * α)) : ℝ) : ℂ))
            (ENNReal.ofReal p) volume ^ p := by
    rw [eLpNorm_rpow_gaussianMeasure_eq_lintegral hα hp hf,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hptop (hmeas_iff.mp hf),
      ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
      ENNReal.rpow_one]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hp.le,
      Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
    exact congrArg (fun t ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp t)) (by ring)
  constructor
  · intro h
    have hpow : eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hp.le h.eLpNorm_lt_top.ne
    rw [heq_of h.aestronglyMeasurable] at hpow
    have hc0 : ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le_of_gt (by positivity)
    rw [MemLp, lt_top_iff_ne_top]
    intro htop
    have htopp : eLpNorm (fun z ↦ f z * ((Real.exp (-‖z‖ ^ 2 / (2 * α)) : ℝ) : ℂ))
        (ENNReal.ofReal p) volume ^ p = ∞ := by
      rw [htop, ENNReal.top_rpow_of_pos hp]
    rw [htopp, ENNReal.mul_top hc0] at hpow
    exact lt_irrefl ∞ hpow
  · intro h
    have hfm : AEStronglyMeasurable f (gaussianMeasure α p n) :=
      hmeas_iff.mpr h.aestronglyMeasurable
    have hpow : eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p < ∞ := by
      rw [heq_of hfm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp.le h.eLpNorm_lt_top.ne)
    rw [MemLp, lt_top_iff_ne_top]
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hpow
    exact lt_irrefl ∞ hpow

end GaussianMeasure

/-! ### 3. Holomorphic Fock Spaces $\mathcal{F}_\alpha^p$ and $\mathcal{F}_\alpha^2$ -/

section HolomorphicFock

/-- Subspace $\mathcal{F}_\alpha^p(\mathbb{C}^n) \subseteq L_\alpha^p(\mathbb{C}^n)$ of classes
admitting an entire representative. -/
@[expose] def holomorphicFockSubmodule (α p : ℝ) (n : ℕ) :
    Submodule ℂ (Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)) where
  carrier := {u | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
    Differentiable ℂ f ∧ u =ᵐ[gaussianMeasure α p n] f}
  zero_mem' := ⟨0, differentiable_const 0,
    (Lp.coeFn_zero ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)).trans (ae_of_all _ fun _ ↦ rfl)⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

@[simp]
theorem mem_holomorphicFockSubmodule_iff {α p : ℝ} {n : ℕ}
    {u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)} :
    u ∈ holomorphicFockSubmodule α p n ↔
      ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, Differentiable ℂ f ∧ u =ᵐ[gaussianMeasure α p n] f :=
  Iff.rfl

/-- Hilbert submodule $\mathcal{F}_\alpha^2(\mathbb{C}^n) \subseteq L_\alpha^2(\mathbb{C}^n)$. -/
@[expose] def holomorphicFockL2Submodule (α : ℝ) (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (gaussianMeasure α 2 n)) where
  carrier := {u | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
    Differentiable ℂ f ∧ u =ᵐ[gaussianMeasure α 2 n] f}
  zero_mem' := ⟨0, differentiable_const 0,
    (Lp.coeFn_zero ℂ 2 (gaussianMeasure α 2 n)).trans (ae_of_all _ fun _ ↦ rfl)⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

@[simp]
theorem mem_holomorphicFockL2Submodule_iff {α : ℝ} {n : ℕ}
    {u : Lp ℂ 2 (gaussianMeasure α 2 n)} :
    u ∈ holomorphicFockL2Submodule α n ↔
      ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, Differentiable ℂ f ∧ u =ᵐ[gaussianMeasure α 2 n] f :=
  Iff.rfl

/-- Hilbert Fock space $\mathcal{F}_\alpha^2(\mathbb{C}^n)$ on `EuclideanSpace ℂ (Fin n)`. -/
@[expose] def HolomorphicFock (α : ℝ) (n : ℕ) : Type := ↥(holomorphicFockL2Submodule α n)

namespace HolomorphicFock

instance instNormedAddCommGroup (α : ℝ) (n : ℕ) : NormedAddCommGroup (HolomorphicFock α n) :=
  inferInstanceAs (NormedAddCommGroup ↥(holomorphicFockL2Submodule α n))

instance instInnerProductSpace (α : ℝ) (n : ℕ) : InnerProductSpace ℂ (HolomorphicFock α n) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(holomorphicFockL2Submodule α n))

/-- Embedding of `HolomorphicFock α n` into ambient `L²(ℂⁿ, gaussianMeasure α 2 n)`. -/
@[expose] def toLp {α : ℝ} {n : ℕ} (f : HolomorphicFock α n) :
    Lp ℂ 2 (gaussianMeasure α 2 n) :=
  f.1

theorem toLp_injective {α : ℝ} {n : ℕ} :
    Function.Injective (toLp (α := α) (n := n)) := fun _ _ h ↦ Subtype.ext h

@[simp] theorem toLp_zero (α : ℝ) (n : ℕ) : (0 : HolomorphicFock α n).toLp = 0 := rfl
@[simp] theorem toLp_neg {α : ℝ} {n : ℕ} (f : HolomorphicFock α n) : (-f).toLp = -f.toLp := rfl
@[simp] theorem norm_toLp {α : ℝ} {n : ℕ} (f : HolomorphicFock α n) : ‖f.toLp‖ = ‖f‖ := rfl
@[simp] theorem toLp_add {α : ℝ} {n : ℕ} (f g : HolomorphicFock α n) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_sub {α : ℝ} {n : ℕ} (f g : HolomorphicFock α n) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_smul {α : ℝ} {n : ℕ} (c : ℂ) (f : HolomorphicFock α n) :
    (c • f).toLp = c • f.toLp := rfl
@[simp] theorem inner_toLp {α : ℝ} {n : ℕ} (f g : HolomorphicFock α n) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- Construct an element of `HolomorphicFock α n` from an entire `L²` function. -/
@[expose] def ofEntire {α : ℝ} {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianMeasure α 2 n)) : HolomorphicFock α n :=
  ⟨hm.toLp f, mem_holomorphicFockL2Submodule_iff.mpr ⟨f, hf, hm.coeFn_toLp⟩⟩

theorem ofEntire_def {α : ℝ} {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianMeasure α 2 n)) :
    ofEntire hf hm = ⟨hm.toLp f, mem_holomorphicFockL2Submodule_iff.mpr ⟨f, hf, hm.coeFn_toLp⟩⟩ :=
  rfl

@[simp]
theorem toLp_ofEntire {α : ℝ} {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianMeasure α 2 n)) :
    (ofEntire hf hm).toLp = hm.toLp f := rfl

instance instFunLike (α : ℝ) (n : ℕ) :
    FunLike (HolomorphicFock α n) (EuclideanSpace ℂ (Fin n)) ℂ where
  coe f := (mem_holomorphicFockL2Submodule_iff.mp f.2).choose
  coe_injective f g hfg := toLp_injective <| Lp.ext <| by
    filter_upwards [(mem_holomorphicFockL2Submodule_iff.mp f.2).choose_spec.2,
      (mem_holomorphicFockL2Submodule_iff.mp g.2).choose_spec.2] with z hf hg
    have hz : (mem_holomorphicFockL2Submodule_iff.mp f.2).choose z =
        (mem_holomorphicFockL2Submodule_iff.mp g.2).choose z := congrFun hfg z
    change (f.1 : EuclideanSpace ℂ (Fin n) → ℂ) z = (g.1 : EuclideanSpace ℂ (Fin n) → ℂ) z
    rw [hf, hg, hz]

section FunLikeAPI

variable {α : ℝ} {n : ℕ}

@[ext]
theorem ext {f g : HolomorphicFock α n} (h : ∀ z, f z = g z) : f = g := DFunLike.ext f g h

@[fun_prop]
theorem differentiable (f : HolomorphicFock α n) :
    Differentiable ℂ (f : EuclideanSpace ℂ (Fin n) → ℂ) :=
  (mem_holomorphicFockL2Submodule_iff.mp f.2).choose_spec.1

@[fun_prop]
theorem continuous (f : HolomorphicFock α n) :
    Continuous (f : EuclideanSpace ℂ (Fin n) → ℂ) := (differentiable f).continuous

theorem coeFn_ae_eq (f : HolomorphicFock α n) :
    f.toLp =ᵐ[gaussianMeasure α 2 n] (f : EuclideanSpace ℂ (Fin n) → ℂ) := by
  change f.1 =ᵐ[gaussianMeasure α 2 n] _
  exact (mem_holomorphicFockL2Submodule_iff.mp f.2).choose_spec.2

theorem memLp (f : HolomorphicFock α n) :
    MemLp (f : EuclideanSpace ℂ (Fin n) → ℂ) 2 (gaussianMeasure α 2 n) :=
  (Lp.memLp f.toLp).ae_eq (coeFn_ae_eq f)

theorem inner_eq_integral (f g : HolomorphicFock α n) :
    ⟪f, g⟫_ℂ = ∫ z, conj (f z) * g z ∂gaussianMeasure α 2 n := by
  rw [← inner_toLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(f.toLp : EuclideanSpace ℂ (Fin n) → ℂ) z,
    (g.toLp : EuclideanSpace ℂ (Fin n) → ℂ) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

theorem norm_sq_eq_integral (f : HolomorphicFock α n) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂gaussianMeasure α 2 n := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f.toLp f.toLp)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f] with z hz
  change RCLike.re ⟪(f.toLp : EuclideanSpace ℂ (Fin n) → ℂ) z,
    (f.toLp : EuclideanSpace ℂ (Fin n) → ℂ) z⟫_ℂ = ‖f z‖ ^ 2
  rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast

section PosAlpha

variable [hα : Fact (0 < α)]

theorem eq_of_ae_eq (f : HolomorphicFock α n) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : Differentiable ℂ g) (hu : f.toLp =ᵐ[gaussianMeasure α 2 n] g) :
    (f : EuclideanSpace ℂ (Fin n) → ℂ) = g := by
  have := isOpenPosMeasure_gaussianMeasure hα.out two_pos n
  exact Measure.eq_of_ae_eq ((coeFn_ae_eq f).symm.trans hu) (continuous f) hg.continuous

@[simp] theorem ofEntire_apply {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianMeasure α 2 n)) (z : EuclideanSpace ℂ (Fin n)) :
    ofEntire hf hm z = f z :=
  congrFun (eq_of_ae_eq (ofEntire hf hm) hf
    (by rw [toLp_ofEntire]; exact hm.coeFn_toLp)) z

@[simp] theorem zero_apply (z : EuclideanSpace ℂ (Fin n)) : (0 : HolomorphicFock α n) z = 0 :=
  congrFun (eq_of_ae_eq 0 (differentiable_const 0)
    (by rw [toLp_zero]; exact (Lp.coeFn_zero ℂ 2 _).trans (ae_of_all _ fun _ ↦ rfl))) z

@[simp] theorem neg_apply (f : HolomorphicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (-f) z = -f z :=
  congrFun (eq_of_ae_eq (-f) f.differentiable.neg
    (by rw [toLp_neg]; exact (Lp.coeFn_neg f.toLp).trans f.coeFn_ae_eq.neg)) z

@[simp] theorem add_apply (f g : HolomorphicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (f + g) z = f z + g z :=
  congrFun (eq_of_ae_eq (f + g) (f.differentiable.add g.differentiable)
    (by
      rw [toLp_add]
      exact (Lp.coeFn_add f.toLp g.toLp).trans (f.coeFn_ae_eq.add g.coeFn_ae_eq))) z

@[simp] theorem sub_apply (f g : HolomorphicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (f - g) z = f z - g z :=
  congrFun (eq_of_ae_eq (f - g) (f.differentiable.sub g.differentiable)
    (by
      rw [toLp_sub]
      exact (Lp.coeFn_sub f.toLp g.toLp).trans (f.coeFn_ae_eq.sub g.coeFn_ae_eq))) z

@[simp] theorem smul_apply (c : ℂ) (f : HolomorphicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    (c • f) z = c * f z :=
  congrFun (eq_of_ae_eq (c • f) (f.differentiable.const_smul c)
    (by
      rw [toLp_smul]
      exact (Lp.coeFn_smul c f.toLp).trans (f.coeFn_ae_eq.const_smul c))) z

end PosAlpha

end FunLikeAPI

end HolomorphicFock

private lemma measurePreserving_toLp_gaussianMeasure {α : ℝ} (hα : 0 < α) (n : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → ℂ))
      (Complex.gaussianPiMeasure (1 / α) n) (gaussianMeasure α 2 n) := by
  have heq : 1 / α = 2 / (2 * α) := by ring
  rw [heq, gaussianMeasure_eq_map_gaussianPiMeasure hα two_pos n]
  exact (PiLp.continuous_toLp 2 _).measurable.measurePreserving _

private lemma measurePreserving_ofLp_gaussianMeasure {α : ℝ} (hα : 0 < α) (n : ℕ) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℂ))
      (gaussianMeasure α 2 n) (Complex.gaussianPiMeasure (1 / α) n) := by
  let e : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℂ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  have hemp : MeasurePreserving e
      (Complex.gaussianPiMeasure (1 / α) n) (gaussianMeasure α 2 n) :=
    measurePreserving_toLp_gaussianMeasure hα n
  exact hemp.symm

private def lpToPi (α : ℝ) (hα : 0 < α) (n : ℕ) :
    Lp ℂ 2 (gaussianMeasure α 2 n) →ₗᵢ[ℂ] Lp ℂ 2 (Complex.gaussianPiMeasure (1 / α) n) :=
  Lp.compMeasurePreservingₗᵢ (E := ℂ) (𝕜 := ℂ) (@WithLp.toLp 2 (Fin n → ℂ))
    (measurePreserving_toLp_gaussianMeasure hα n)

private def lpOfPi (α : ℝ) (hα : 0 < α) (n : ℕ) :
    Lp ℂ 2 (Complex.gaussianPiMeasure (1 / α) n) →ₗᵢ[ℂ] Lp ℂ 2 (gaussianMeasure α 2 n) :=
  Lp.compMeasurePreservingₗᵢ (E := ℂ) (𝕜 := ℂ) (@WithLp.ofLp 2 (Fin n → ℂ))
    (measurePreserving_ofLp_gaussianMeasure hα n)

private lemma lpOfPi_lpToPi {α : ℝ} (hα : 0 < α) {n : ℕ}
    (u : Lp ℂ 2 (gaussianMeasure α 2 n)) :
    lpOfPi α hα n (lpToPi α hα n u) = u := by
  refine Lp.ext ?_
  have h1 : (lpOfPi α hα n (lpToPi α hα n u) : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[gaussianMeasure α 2 n] fun z ↦ (lpToPi α hα n u : (Fin n → ℂ) → ℂ) z.ofLp :=
    Lp.coeFn_compMeasurePreserving (lpToPi α hα n u) (measurePreserving_ofLp_gaussianMeasure hα n)
  have h2 : (lpToPi α hα n u : (Fin n → ℂ) → ℂ) =ᵐ[Complex.gaussianPiMeasure (1 / α) n]
      fun w ↦ (u : EuclideanSpace ℂ (Fin n) → ℂ) (WithLp.toLp 2 w) :=
    Lp.coeFn_compMeasurePreserving u (measurePreserving_toLp_gaussianMeasure hα n)
  exact h1.trans
    ((measurePreserving_ofLp_gaussianMeasure hα n).quasiMeasurePreserving.ae_eq_comp h2)

private lemma lpToPi_lpOfPi {α : ℝ} (hα : 0 < α) {n : ℕ}
    (v : Lp ℂ 2 (Complex.gaussianPiMeasure (1 / α) n)) :
    lpToPi α hα n (lpOfPi α hα n v) = v := by
  refine Lp.ext ?_
  have h1 : (lpToPi α hα n (lpOfPi α hα n v) : (Fin n → ℂ) → ℂ)
      =ᵐ[Complex.gaussianPiMeasure (1 / α) n]
      fun w ↦ (lpOfPi α hα n v : EuclideanSpace ℂ (Fin n) → ℂ) (WithLp.toLp 2 w) :=
    Lp.coeFn_compMeasurePreserving (lpOfPi α hα n v) (measurePreserving_toLp_gaussianMeasure hα n)
  have h2 : (lpOfPi α hα n v : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[gaussianMeasure α 2 n]
      fun z ↦ (v : (Fin n → ℂ) → ℂ) z.ofLp :=
    Lp.coeFn_compMeasurePreserving v (measurePreserving_ofLp_gaussianMeasure hα n)
  exact h1.trans
    ((measurePreserving_toLp_gaussianMeasure hα n).quasiMeasurePreserving.ae_eq_comp h2)

/-- Linear isometric equivalence identifying `HolomorphicFock α n` with
`Complex.MultiBargmannFockSpace (1 / α) n`. -/
def holomorphicFockEquivMultiBargmann (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) :
    HolomorphicFock α n ≃ₗᵢ[ℂ] Complex.MultiBargmannFockSpace (1 / α) n :=
  { toFun := fun f ↦ ⟨lpToPi α hα.out n f.toLp,
      ⟨fun w ↦ f (WithLp.toLp 2 w),
        f.differentiable.comp (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiable,
        (Lp.coeFn_compMeasurePreserving f.toLp
          (measurePreserving_toLp_gaussianMeasure hα.out n)).trans
          ((measurePreserving_toLp_gaussianMeasure hα.out n).quasiMeasurePreserving.ae_eq_comp
            f.coeFn_ae_eq)⟩⟩
    invFun := fun g ↦ ⟨lpOfPi α hα.out n g.toLp, mem_holomorphicFockL2Submodule_iff.mpr
      ⟨fun z ↦ g z.ofLp, g.differentiable.comp (EuclideanSpace.equiv (Fin n) ℂ).differentiable,
        (Lp.coeFn_compMeasurePreserving g.toLp
          (measurePreserving_ofLp_gaussianMeasure hα.out n)).trans
          ((measurePreserving_ofLp_gaussianMeasure hα.out n).quasiMeasurePreserving.ae_eq_comp
            g.coeFn_ae_eq)⟩⟩
    map_add' := fun f g ↦ Subtype.ext ((lpToPi α hα.out n).map_add f.toLp g.toLp)
    map_smul' := fun c f ↦ Subtype.ext ((lpToPi α hα.out n).map_smul c f.toLp)
    left_inv := fun f ↦ HolomorphicFock.toLp_injective (lpOfPi_lpToPi hα.out f.toLp)
    right_inv := fun g ↦ Complex.MultiBargmannFockSpace.toLp_injective (lpToPi_lpOfPi hα.out g.toLp)
    norm_map' := fun f ↦ by
      change ‖lpToPi α hα.out n f.toLp‖ = ‖f‖
      rw [(lpToPi α hα.out n).norm_map, HolomorphicFock.norm_toLp] }

@[simp]
theorem holomorphicFockEquivMultiBargmann_apply {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (f : HolomorphicFock α n) (w : Fin n → ℂ) :
    holomorphicFockEquivMultiBargmann α n f w = f (WithLp.toLp 2 w) := by
  have hpos : 0 < α := hα.out
  have : Fact (0 < 1 / α) := ⟨one_div_pos.mpr hpos⟩
  let g := holomorphicFockEquivMultiBargmann α n f
  have hdiff : Differentiable ℂ (fun w : Fin n → ℂ ↦ f (WithLp.toLp 2 w)) :=
    f.differentiable.comp (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiable
  have hae : g.toLp =ᵐ[Complex.gaussianPiMeasure (1 / α) n] fun w ↦ f (WithLp.toLp 2 w) := by
    change (lpToPi α hpos n f.toLp : (Fin n → ℂ) → ℂ) =ᵐ[Complex.gaussianPiMeasure (1 / α) n] _
    exact (Lp.coeFn_compMeasurePreserving f.toLp
      (measurePreserving_toLp_gaussianMeasure hpos n)).trans
      ((measurePreserving_toLp_gaussianMeasure hpos n).quasiMeasurePreserving.ae_eq_comp
        f.coeFn_ae_eq)
  exact congrFun (Complex.MultiBargmannFockSpace.eq_of_ae_eq g hdiff hae) w

@[simp]
theorem holomorphicFockEquivMultiBargmann_symm_apply {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (g : Complex.MultiBargmannFockSpace (1 / α) n) (z : EuclideanSpace ℂ (Fin n)) :
    (holomorphicFockEquivMultiBargmann α n).symm g z = g z.ofLp := by
  have heq : (holomorphicFockEquivMultiBargmann α n)
      ((holomorphicFockEquivMultiBargmann α n).symm g) = g :=
    (holomorphicFockEquivMultiBargmann α n).apply_symm_apply g
  have h := congrArg (fun u ↦ u z.ofLp) heq
  simpa only [holomorphicFockEquivMultiBargmann_apply, WithLp.toLp_ofLp] using h

/-- `holomorphicFockL2Submodule α n` is closed in `Lp ℂ 2 (gaussianMeasure α 2 n)`. -/
theorem isClosed_holomorphicFockL2Submodule {α : ℝ} (hα : 0 < α) (n : ℕ) :
    IsClosed (holomorphicFockL2Submodule α n : Set (Lp ℂ 2 (gaussianMeasure α 2 n))) := by
  have h1α : 0 < 1 / α := one_div_pos.mpr hα
  have hset : (holomorphicFockL2Submodule α n : Set (Lp ℂ 2 (gaussianMeasure α 2 n))) =
      (lpToPi α hα n) ⁻¹' (Complex.multiBargmannFockSubmodule (1 / α) n :
        Set (Lp ℂ 2 (Complex.gaussianPiMeasure (1 / α) n))) := by
    ext u
    simp only [SetLike.mem_coe, mem_preimage, mem_holomorphicFockL2Submodule_iff,
      Complex.mem_multiBargmannFockSubmodule_iff]
    constructor
    · rintro ⟨f, hf, hae⟩
      exact ⟨fun w ↦ f (WithLp.toLp 2 w),
        hf.comp (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiable,
        (Lp.coeFn_compMeasurePreserving u
          (measurePreserving_toLp_gaussianMeasure hα n)).trans
          ((measurePreserving_toLp_gaussianMeasure hα n).quasiMeasurePreserving.ae_eq_comp hae)⟩
    · rintro ⟨g, hg, hae⟩
      refine ⟨fun z ↦ g z.ofLp, hg.comp (EuclideanSpace.equiv (Fin n) ℂ).differentiable, ?_⟩
      rw [← lpOfPi_lpToPi hα u]
      exact (Lp.coeFn_compMeasurePreserving _ _).trans
        ((measurePreserving_ofLp_gaussianMeasure hα n).quasiMeasurePreserving.ae_eq_comp hae)
  rw [hset]
  exact (Complex.isClosed_multiBargmannFockSubmodule h1α n).preimage (lpToPi α hα n).continuous

instance HolomorphicFock.instCompleteSpace (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) :
    CompleteSpace (HolomorphicFock α n) :=
  (isClosed_holomorphicFockL2Submodule hα.out n).completeSpace_coe

/-- Reproducing kernel `K_α(·, z)(w) = exp (⟪z, w⟫_ℂ / α)` in `HolomorphicFock α n`. -/
def fockKernel (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    HolomorphicFock α n :=
  (holomorphicFockEquivMultiBargmann α n).symm
    (let : Fact (0 < 1 / α) := ⟨one_div_pos.mpr hα.out⟩
     Complex.multiFockKernel (1 / α) z.ofLp)

@[simp]
theorem fockKernel_apply {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    fockKernel α n z w = Complex.exp (⟪z, w⟫_ℂ / (α : ℂ)) := by
  have : Fact (0 < 1 / α) := ⟨one_div_pos.mpr hα.out⟩
  rw [fockKernel, holomorphicFockEquivMultiBargmann_symm_apply, Complex.multiFockKernel_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  simp [dotProduct, div_eq_inv_mul, Complex.ofReal_inv, mul_comm]

@[simp]
theorem inner_fockKernel_left {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (f : HolomorphicFock α n) :
    ⟪fockKernel α n z, f⟫_ℂ = f z := by
  have : Fact (0 < 1 / α) := ⟨one_div_pos.mpr hα.out⟩
  rw [fockKernel, ← (holomorphicFockEquivMultiBargmann α n).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, Complex.inner_multiFockKernel_left,
    holomorphicFockEquivMultiBargmann_apply]

theorem inner_fockKernel {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z w : EuclideanSpace ℂ (Fin n)) :
    ⟪fockKernel α n z, fockKernel α n w⟫_ℂ = Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) := by
  rw [inner_fockKernel_left, fockKernel_apply]

theorem norm_fockKernel_sq {α : ℝ} [Fact (0 < α)] {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ‖fockKernel α n z‖ ^ 2 = Real.exp (‖z‖ ^ 2 / α) := by
  have harg : (RCLike.ofReal ‖z‖ : ℂ) ^ 2 / (α : ℂ) = ((‖z‖ ^ 2 / α : ℝ) : ℂ) := by simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_fockKernel, inner_self_eq_norm_sq_to_K, harg,
    ← Complex.ofReal_exp]
  rfl

/-- Orthonormal monomial Hilbert basis of `HolomorphicFock α n`. -/
def fockMonomialBasis (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℂ (HolomorphicFock α n) where
  repr := (holomorphicFockEquivMultiBargmann α n).trans
    (let : Fact (0 < 1 / α) := ⟨one_div_pos.mpr hα.out⟩
     Complex.multiFockMonomialBasis (1 / α) n).repr

@[simp]
theorem fockMonomialBasis_apply {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} (β : Fin n → ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    fockMonomialBasis α n β z =
      ((Real.sqrt ((1 / α) ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) *
        ∏ j, z j ^ β j := by
  have : Fact (0 < 1 / α) := ⟨one_div_pos.mpr hα.out⟩
  have h1 : fockMonomialBasis α n β =
      (holomorphicFockEquivMultiBargmann α n).symm
        (Complex.multiFockMonomialBasis (1 / α) n β) := by
    rw [← (fockMonomialBasis α n).repr_symm_single β,
      ← (Complex.multiFockMonomialBasis (1 / α) n).repr_symm_single β]
    rfl
  rw [h1, holomorphicFockEquivMultiBargmann_symm_apply, Complex.coe_multiFockMonomialBasis,
    Complex.multiFockMonomial_apply]

instance HolomorphicFock.instSeparableSpace (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    SeparableSpace (HolomorphicFock α n) :=
  let : SeparableSpace (lp (fun _ : Fin n → ℕ ↦ ℂ) 2) := lp.separableSpace ENNReal.ofNat_ne_top
  (fockMonomialBasis α n).repr.symm.surjective.denseRange.separableSpace
    (fockMonomialBasis α n).repr.symm.continuous

end HolomorphicFock

end Papers.arxiv_2605_23256
