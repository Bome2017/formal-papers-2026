module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Abreu, Chahana Nagesh, "From
   complex-step differentiation to a general reconstruction framework", arXiv:2608.17924,
   https://arxiv.org/abs/2608.17924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2608_17924.StieltjesInversion
public import Papers.arxiv_2608_17924.StripReconstruction
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MatrixElement

import PaperLib.Analysis.MagneticSchrodinger.HarmonicOscillator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spectral Theory, Operator Resolvents, Semiclassical Schrödinger Operators, and Unification

Formalization of `CS_Stieltjes_V0.tex` (`arXiv:2608.17924`),
Sections 5.2--5.4 (lines 1029--1298): operator resolvent `(P - z)⁻¹`, spectral integral and scalar
spectral measure `μ_u`, Stieltjes representation (`eq.quadratic_resolvent`), Poisson regularization
and distributional/interval recovery (`eq.spectral_measure_distribution`), semiclassical
Schrödinger operator `P_ħ = -ħ² Δ + V(x)` (`eq.semiclassical_Schroedinger`) and resolvent
(`eq.resolvendt`), planar non-vacuity witness, and Table 1 (`tab:unifying_reconstruction`).

## Main declarations
* Operator resolvent & spectral Stieltjes representation: `eigenvalue_iff_sub_smul_eq_zero`,
  `mem_spectrum_of_eigenvalue`, `operatorResolvent`, `apply_sub_smul_operatorResolvent`,
  `operatorResolvent_apply_sub_smul`, `spectrum_subset_real`,
  `operatorResolvent_eq_spectral_integral`, `scalarSpectralMeasure`,
  `inner_operatorResolvent_eq_stieltjesTransform`, `inner_operatorResolvent_eq_integral`,
  `im_inner_operatorResolvent_eq_integral`, `inv_pi_mul_im_inner_operatorResolvent`,
  `tendsto_integral_im_inner_operatorResolvent_mul`, `tendsto_im_inner_operatorResolvent_interval`,
  `tendsto_im_inner_operatorResolvent_of_no_atoms`.
* Semiclassical Schrödinger operator & witness: `semiclassicalSchrodingerForm`,
  `semiclassicalSchrodingerOp`, `ofTestFunction_mem_semiclassicalSchrodingerOp_domain`,
  `semiclassicalSchrodingerOp_ofTestFunction_ae`, `semiclassicalResolvent`,
  `isSelfAdjoint_semiclassicalSchrodingerOp`, `semiclassicalSpectralMeasure`,
  `inner_semiclassicalResolvent_eq_stieltjesTransform`,
  `inv_pi_mul_im_inner_semiclassicalResolvent`,
  `tendsto_integral_im_inner_semiclassicalResolvent_mul`,
  `exists_semiclassicalResolvent_plane_witness`.
* Unifying reconstruction framework: `unifying_cauchy_and_strip_complexStep`,
  `unifying_boundary_and_stieltjes_reconstruction`,
  `unifying_stieltjes_and_spectral_reconstruction`.

## Source correspondence
* Section 5.2, `\label{eq.quadratic_resolvent}`, `\label{eq.spectral_measure_distribution}`
  (`CS_Stieltjes_V0.tex:1029-1143`): `eigenvalue_iff_sub_smul_eq_zero`,
  `mem_spectrum_of_eigenvalue`, `operatorResolvent`, `operatorResolvent_eq_spectral_integral`,
  `scalarSpectralMeasure`, `inner_operatorResolvent_eq_stieltjesTransform`,
  `inner_operatorResolvent_eq_integral`, `inv_pi_mul_im_inner_operatorResolvent`,
  `tendsto_integral_im_inner_operatorResolvent_mul`,
  `tendsto_im_inner_operatorResolvent_of_no_atoms`.
* Section 5.3, `\label{eq.semiclassical_Schroedinger}`, `\label{eq.resolvendt}`
  (`CS_Stieltjes_V0.tex:1144-1188`): `semiclassicalSchrodingerForm`, `semiclassicalSchrodingerOp`,
  `semiclassicalSchrodingerOp_ofTestFunction_ae`, `semiclassicalResolvent`,
  `isSelfAdjoint_semiclassicalSchrodingerOp`, `semiclassicalSpectralMeasure`,
  `inner_semiclassicalResolvent_eq_stieltjesTransform`,
  `inv_pi_mul_im_inner_semiclassicalResolvent`,
  `tendsto_integral_im_inner_semiclassicalResolvent_mul`,
  `exists_semiclassicalResolvent_plane_witness`.
* Section 5.4, Table 1 `\label{tab:unifying_reconstruction}` (`CS_Stieltjes_V0.tex:1189-1298`):
  `unifying_cauchy_and_strip_complexStep`, `unifying_boundary_and_stieltjes_reconstruction`,
  `unifying_stieltjes_and_spectral_reconstruction`.

-/

public section
noncomputable section

namespace Papers.arxiv_2608_17924

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace Topology
open scoped ComplexConjugate Distributions ENNReal Gradient InnerProductSpace LinearPMap

section OperatorResolventAndSpectrum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Equivalence between the eigenvalue equation `P u = z • u` and `(P - z) u = 0`. -/
theorem eigenvalue_iff_sub_smul_eq_zero (P : H →ₗ.[ℂ] H) (u : P.domain) (z : ℂ) :
    P u = z • (u : H) ↔ P u - z • (u : H) = 0 := sub_eq_zero.symm
/-- Every eigenvalue of `P` with a nonzero eigenvector lies in `P.spectrum`. -/
theorem mem_spectrum_of_eigenvalue {P : H →ₗ.[ℂ] H} {u : P.domain} (hu : (u : H) ≠ 0) {z : ℂ}
    (hev : P u = z • (u : H)) : z ∈ P.spectrum := by
  rw [LinearPMap.mem_spectrum_iff]; intro hz
  exact hu (congrArg Subtype.val (P.eq_zero_of_apply_eq_smul hz u hev))
/-- Kernel form of eigenvalue membership: `u ≠ 0` and `P u - z • u = 0` imply `z ∈ P.spectrum`. -/
theorem mem_spectrum_of_sub_smul_eq_zero {P : H →ₗ.[ℂ] H} {u : P.domain} (hu : (u : H) ≠ 0) {z : ℂ}
    (hker : P u - z • (u : H) = 0) : z ∈ P.spectrum :=
  mem_spectrum_of_eigenvalue hu (sub_eq_zero.mp hker)

/-- Operator resolvent `R(z) = (P - z)⁻¹ = -P.resolvent z`. -/
def operatorResolvent (P : H →ₗ.[ℂ] H) (z : ℂ) : H →L[ℂ] H := -P.resolvent z
/-- Definitional bridge `operatorResolvent P z = -P.resolvent z`. -/
theorem operatorResolvent_def (P : H →ₗ.[ℂ] H) (z : ℂ) : operatorResolvent P z = -P.resolvent z :=
  by rfl
/-- Pointwise evaluation of `operatorResolvent P z`. -/
@[simp] theorem operatorResolvent_apply (P : H →ₗ.[ℂ] H) (z : ℂ) (y : H) :
    operatorResolvent P z y = -P.resolvent z y := by rfl
/-- For `z ∈ P.resolventSet`, `operatorResolvent P z` maps `H` into `P.domain`. -/
theorem operatorResolvent_mem_domain {P : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ P.resolventSet) (y : H) :
    operatorResolvent P z y ∈ P.domain := P.domain.neg_mem (P.resolvent_mem_domain hz y)
/-- Right-inverse identity `(P - z) R(z) y = y` for `z ∈ P.resolventSet`. -/
theorem apply_sub_smul_operatorResolvent {P : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ P.resolventSet)
    (y : H) : P ⟨operatorResolvent P z y, operatorResolvent_mem_domain hz y⟩ -
      z • operatorResolvent P z y = y := by
  have hdom : (⟨operatorResolvent P z y, operatorResolvent_mem_domain hz y⟩ : P.domain) =
      -⟨P.resolvent z y, P.resolvent_mem_domain hz y⟩ := Subtype.ext rfl
  rw [hdom, P.map_neg, operatorResolvent_apply, smul_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact P.smul_sub_apply_resolvent hz y
/-- Left-inverse identity `R(z) ((P - z) u) = u` on `P.domain` for `z ∈ P.resolventSet`. -/
theorem operatorResolvent_apply_sub_smul {P : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ P.resolventSet)
    (u : P.domain) : operatorResolvent P z (P u - z • (u : H)) = (u : H) := by
  rw [operatorResolvent_apply, show P u - z • (u : H) = -(z • (u : H) - P u) by abel,
    ContinuousLinearMap.map_neg, neg_neg, P.resolvent_smul_sub_apply hz u]

/-- The spectrum of a self-adjoint operator is contained in `ℝ`. -/
theorem spectrum_subset_real [CompleteSpace H] {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) :
    P.spectrum ⊆ {z : ℂ | z.im = 0} := hP.spectrum_subset_im_eq_zero
/-- Every `z ∈ ℂ \ ℝ` lies in the resolvent set of a self-adjoint operator. -/
theorem im_ne_zero_mem_resolventSet [CompleteSpace H] {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    {z : ℂ} (hz : z.im ≠ 0) : z ∈ P.resolventSet := hP.mem_resolventSet_of_im_ne_zero hz
/-- Sharp off-real norm bound `‖(P - z)⁻¹‖ ≤ |Im z|⁻¹` for self-adjoint `P`. -/
theorem norm_operatorResolvent_le [CompleteSpace H] {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    {z : ℂ} (hz : z.im ≠ 0) : ‖operatorResolvent P z‖ ≤ |z.im|⁻¹ := by
  rw [operatorResolvent_def, norm_neg]; exact hP.norm_resolvent_le hz
/-- Adjoint symmetry `((P - z)⁻¹)* = (P - conj z)⁻¹` for self-adjoint `P` (`z ∈ P.resolventSet`). -/
theorem adjoint_operatorResolvent [CompleteSpace H] {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {z : ℂ}
    (hz : z ∈ P.resolventSet) : (operatorResolvent P z).adjoint = operatorResolvent P (conj z) := by
  rw [operatorResolvent_def, operatorResolvent_def, map_neg, hP.adjoint_resolvent hz]
end OperatorResolventAndSpectrum

section SpectralStieltjesRepresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evaluation `(-resolventSymbol z hz) t = ((t : ℂ) - z)⁻¹` on `ℝ`. -/
theorem neg_resolventSymbol_apply (z : ℂ) (hz : z.im ≠ 0) (t : ℝ) :
    (-TauCeti.ProjValMeasure.resolventSymbol z hz) t = ((t : ℂ) - z)⁻¹ := by
  rw [TauCeti.BoundedBorelFunction.neg_apply, TauCeti.ProjValMeasure.resolventSymbol_apply,
    ← inv_neg, neg_sub]
/-- Spectral integral representation `(P - z)⁻¹ = ∫ (λ - z)⁻¹ dE(λ)` for `Im z ≠ 0`. -/
theorem operatorResolvent_eq_spectral_integral {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {z : ℂ}
    (hz : z.im ≠ 0) : operatorResolvent P z =
      (P.realSpectralPVM hP).integral (-TauCeti.ProjValMeasure.resolventSymbol z hz) := by
  rw [operatorResolvent_def, LinearPMap.resolvent_eq_integral_realSpectralPVM hP hz, map_neg]

/-- Scalar spectral measure `μ_u(B) = ⟨E(B) u, u⟩` associated to a self-adjoint operator `P` and
vector `u : H`. -/
def scalarSpectralMeasure (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (u : H) : Measure ℝ :=
  (P.realSpectralPVM hP).diag u
/-- Definitional bridge for `scalarSpectralMeasure`. -/
theorem scalarSpectralMeasure_def (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (u : H) :
    scalarSpectralMeasure P hP u = (P.realSpectralPVM hP).diag u := by rfl
/-- Finiteness of `scalarSpectralMeasure P hP u`. -/
instance isFiniteMeasure_scalarSpectralMeasure (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (u : H) :
    IsFiniteMeasure (scalarSpectralMeasure P hP u) :=
  (P.realSpectralPVM hP).instIsFiniteMeasureDiag u
/-- Evaluation of `scalarSpectralMeasure` on measurable `B ⊆ ℝ` as `⟪u, E(B) u⟫_ℂ`. -/
theorem scalarSpectralMeasure_apply (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (u : H) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ((scalarSpectralMeasure P hP u B).toReal : ℂ) = ⟪u, (P.realSpectralPVM hP).proj B hB u⟫_ℂ :=
  ((P.realSpectralPVM hP).inner_proj B hB u).symm
/-- Evaluation of `scalarSpectralMeasure` on measurable `B ⊆ ℝ` as `⟪E(B) u, u⟫_ℂ`. -/
theorem scalarSpectralMeasure_apply_left (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (u : H) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ((scalarSpectralMeasure P hP u B).toReal : ℂ) = ⟪(P.realSpectralPVM hP).proj B hB u, u⟫_ℂ :=
  ((P.realSpectralPVM hP).inner_proj_apply_left B hB u).symm
/-- Total mass `(scalarSpectralMeasure P hP u).real Set.univ = ‖u‖ ^ 2`. -/
@[simp] theorem scalarSpectralMeasure_univ (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (u : H) :
    (scalarSpectralMeasure P hP u).real univ = ‖u‖ ^ 2 := (P.realSpectralPVM hP).diag_real_univ u
/-- `scalarSpectralMeasure P hP u` is nonzero if and only if `u ≠ 0`. -/
theorem scalarSpectralMeasure_ne_zero_iff (P : H →ₗ.[ℂ] H) (hP : IsSelfAdjoint P) (u : H) :
    scalarSpectralMeasure P hP u ≠ 0 ↔ u ≠ 0 := by
  refine ⟨fun hμ ↦ ?_, fun hu h0 ↦ ?_⟩
  · rintro rfl; apply hμ; rw [← Measure.measure_univ_eq_zero]
    have h0 := scalarSpectralMeasure_univ P hP 0
    rw [norm_zero, sq, mul_zero, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top _ _)
  · have h1 := scalarSpectralMeasure_univ P hP u; rw [h0, measureReal_zero_apply] at h1
    exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp h1.symm))

/-- Quadratic resolvent identity `⟪u, (P - z)⁻¹ u⟫_ℂ = S_{μ_u}(z)` for `Im z ≠ 0`. -/
theorem inner_operatorResolvent_eq_stieltjesTransform {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    {z : ℂ} (hz : z.im ≠ 0) (u : H) :
    ⟪u, operatorResolvent P z u⟫_ℂ = stieltjesTransform (scalarSpectralMeasure P hP u) z := by
  rw [operatorResolvent_eq_spectral_integral hP hz,
    ← (P.realSpectralPVM hP).integral_polarizedComplexMeasure_eq_inner_integral,
    (P.realSpectralPVM hP).integral_polarizedComplexMeasure_self,
    ← scalarSpectralMeasure_def, stieltjesTransform_eq_integral]
  exact integral_congr_ae (ae_of_all _ (neg_resolventSymbol_apply z hz))
/-- Explicit integral form `⟪u, (P - z)⁻¹ u⟫_ℂ = ∫ (t - z)⁻¹ dμ_u(t)` for `Im z ≠ 0`. -/
theorem inner_operatorResolvent_eq_integral {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {z : ℂ}
    (hz : z.im ≠ 0) (u : H) : ⟪u, operatorResolvent P z u⟫_ℂ =
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(scalarSpectralMeasure P hP u) := by
  rw [inner_operatorResolvent_eq_stieltjesTransform hP hz u, stieltjesTransform_eq_integral]
/-- Imaginary part of the quadratic resolvent form at `z = x + iε` for `ε > 0`. -/
theorem im_inner_operatorResolvent_eq_integral {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) (u : H)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (⟪u, operatorResolvent P ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im =
      ∫ t : ℝ, ε / ((t - x) ^ 2 + ε ^ 2) ∂(scalarSpectralMeasure P hP u) := by
  have hz : ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simpa using hε.ne'
  rw [inner_operatorResolvent_eq_stieltjesTransform hP hz u, im_stieltjesTransform]; simp
/-- Strict positivity of `Im ⟪u, (P - (x + iε))⁻¹ u⟫_ℂ` for `u ≠ 0` and `ε > 0`. -/
theorem im_inner_operatorResolvent_pos {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) {u : H} (hu : u ≠ 0)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < (⟪u, operatorResolvent P ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im := by
  have hz : 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im := by simpa using hε
  rw [inner_operatorResolvent_eq_stieltjesTransform hP hz.ne' u]
  exact im_stieltjesTransform_pos ((scalarSpectralMeasure_ne_zero_iff P hP u).mpr hu) hz
/-- Poisson regularization `π⁻¹ Im ⟪u, (P - (x + iε))⁻¹ u⟫_ℂ = (P_ε * μ_u)(x)` for `ε > 0`. -/
theorem inv_pi_mul_im_inner_operatorResolvent {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) (u : H)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.pi⁻¹ * (⟪u, operatorResolvent P ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im =
      measurePoissonDensity (scalarSpectralMeasure P hP u) ε x := by
  have hz : ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simpa using hε.ne'
  rw [inner_operatorResolvent_eq_stieltjesTransform hP hz u,
    measurePoissonDensity_eq_inv_pi_mul_im_stieltjesTransform hε x]

private lemma integral_poissonKernel_sub_mul_eq (φ : ℝ → ℝ) (ε t : ℝ) :
    ∫ x : ℝ, uhpPoissonKernel ε (x - t) * φ x = uhpPoissonIntegral φ t ε := by
  rw [uhpPoissonIntegral_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [show x - t = -(t - x) by ring, uhpPoissonKernel_neg])
private lemma integrable_poissonKernel_mul_prod {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ ↦ uhpPoissonKernel ε (p.1 - p.2) * φ p.1) (volume.prod μ) := by
  obtain ⟨M, hM⟩ := hφ_bdd
  have hK_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ uhpPoissonKernel ε (p.1 - p.2))
      (volume.prod μ) := ((continuous_uhpPoissonKernel hε.ne').comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ uhpPoissonKernel ε (p.1 - p.2)) (volume.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨ae_of_all _ fun t ↦ (integrable_uhpPoissonKernel hε).comp_sub_right t, ?_⟩
    have h1 : (fun t : ℝ ↦ ∫ x : ℝ, ‖uhpPoissonKernel ε (x - t)‖) = fun _ ↦ (1 : ℝ) := by
      ext t; simp_rw [Real.norm_of_nonneg (uhpPoissonKernel_nonneg hε.le _)]
      rw [integral_sub_right_eq_self (uhpPoissonKernel ε) t, integral_uhpPoissonKernel hε]
    rw [h1]; exact integrable_const 1
  refine (hK_int.mul_const (max M 0)).mono'
    (hK_meas.mul (hφ_cont.comp continuous_fst).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (uhpPoissonKernel_nonneg hε.le _)]
  exact mul_le_mul_of_nonneg_left ((hM p.1).trans (le_max_left _ _))
    (uhpPoissonKernel_nonneg hε.le _)

/-- Adjoint Fubini identity `∫ (P_ε * μ)(x) φ(x) dx = ∫ (P_ε * φ)(t) dμ(t)` for `ε > 0`. -/
theorem integral_measurePoissonDensity_mul_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, measurePoissonDensity μ ε x * φ x = ∫ t : ℝ, uhpPoissonIntegral φ t ε ∂μ := by
  simp_rw [measurePoissonDensity_def, ← integral_mul_const]
  rw [integral_integral_swap (integrable_poissonKernel_mul_prod hφ_cont hφ_bdd hε)]
  exact integral_congr_ae (ae_of_all _ (integral_poissonKernel_sub_mul_eq φ ε))
/-- Distributional convergence `(P_ε * μ)(x) dx → μ` against bounded continuous `φ : ℝ → ℝ`. -/
theorem tendsto_integral_measurePoissonDensity_mul {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M) : Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ, measurePoissonDensity μ ε x * φ x) (𝓝[>] 0) (𝓝 (∫ t : ℝ, φ t ∂μ)) := by
  obtain ⟨M, hM⟩ := hφ_bdd
  refine (tendsto_integral_filter_of_dominated_convergence (bound := fun _ : ℝ ↦ max M 0)
    ?_ ?_ (integrable_const (max M 0)) ?_).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      (integral_measurePoissonDensity_mul_eq hφ_cont ⟨M, hM⟩ hε).symm)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((integrable_poissonKernel_mul_prod (μ := μ) hφ_cont ⟨M, hM⟩
      hε).integral_prod_right).aestronglyMeasurable.congr
      (ae_of_all _ (integral_poissonKernel_sub_mul_eq φ ε))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_of_all _ fun t ↦ ?_; rw [uhpPoissonIntegral_def]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_uhpPoissonKernel_mul_of_bdd hφ_cont.aestronglyMeasurable ⟨M, hM⟩ hε t).norm
      (((integrable_uhpPoissonKernel hε).comp_sub_left t).mul_const (max M 0)) fun x ↦ ?_).trans_eq
      (by rw [integral_mul_const, integral_sub_left_eq_self (uhpPoissonKernel ε) volume t,
            integral_uhpPoissonKernel hε, one_mul]))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (uhpPoissonKernel_nonneg hε.le _)]
    exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left _ _))
      (uhpPoissonKernel_nonneg hε.le _)
  · exact ae_of_all _ fun t ↦ by
      simpa only [uhpPoissonIntegral_def] using tendsto_uhpPoissonIntegral_nhdsGT_zero
        hφ_cont.aestronglyMeasurable ⟨M, hM⟩ hφ_cont.continuousAt

/-- Distributional recovery of `scalarSpectralMeasure` against bounded continuous `φ : ℝ → ℝ`. -/
theorem tendsto_integral_im_inner_operatorResolvent_mul {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    (u : H) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (Real.pi⁻¹ *
      (⟪u, operatorResolvent P ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im) * φ x)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, φ t ∂(scalarSpectralMeasure P hP u))) :=
  (tendsto_integral_measurePoissonDensity_mul (μ := scalarSpectralMeasure P hP u) hφ_cont
    hφ_bdd).congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      simp_rw [inv_pi_mul_im_inner_operatorResolvent hP u _ hε])
/-- Stone--Stieltjes interval recovery of `scalarSpectralMeasure` with endpoint half-weights. -/
theorem tendsto_im_inner_operatorResolvent_interval {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) (u : H)
    {a b : ℝ} (hab : a < b) : Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ *
      ∫ x in a..b, (⟪u, operatorResolvent P ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im) (𝓝[>] 0)
      (𝓝 ((scalarSpectralMeasure P hP u).real (Ioo a b) +
        ((scalarSpectralMeasure P hP u).real {a} + (scalarSpectralMeasure P hP u).real {b}) / 2)) :=
  (tendsto_stieltjesInversion_general (μ := scalarSpectralMeasure P hP u) hab).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      have hz : ∀ x : ℝ, ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := fun _ ↦ by simpa using hε.ne'
      simp_rw [inner_operatorResolvent_eq_stieltjesTransform hP (hz _) u])
/-- Stone--Stieltjes interval recovery of `scalarSpectralMeasure` on atom-free intervals. -/
theorem tendsto_im_inner_operatorResolvent_of_no_atoms {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P)
    (u : H) {a b : ℝ} (hab : a < b) (ha : scalarSpectralMeasure P hP u {a} = 0)
    (hb : scalarSpectralMeasure P hP u {b} = 0) : Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ *
      ∫ x in Ioo a b, (⟪u, operatorResolvent P ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im)
      (𝓝[>] 0) (𝓝 ((scalarSpectralMeasure P hP u).real (Ioc a b))) :=
  (tendsto_stieltjesInversion_of_no_atoms (μ := scalarSpectralMeasure P hP u) hab ha hb).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      have hz : ∀ x : ℝ, ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := fun _ ↦ by simpa using hε.ne'
      simp_rw [inner_operatorResolvent_eq_stieltjesTransform hP (hz _) u])
end SpectralStieltjesRepresentation

section SemiclassicalSchrodinger
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private abbrev volTop (X : Type*) [MeasureSpace X] [TopologicalSpace X] : Measure X :=
  (volume : Measure X).restrict (⊤ : Opens X)
private theorem ae_of_ae_restrict_top {p : E → Prop} (h : ∀ᵐ x ∂volTop E, p x) :
    ∀ᵐ x ∂(volume : Measure E), p x := by rwa [volTop, Opens.coe_top, Measure.restrict_univ] at h
private theorem ae_restrict_top_of_ae {p : E → Prop} (h : ∀ᵐ x ∂(volume : Measure E), p x) :
    ∀ᵐ x ∂volTop E, p x := by rwa [volTop, Opens.coe_top, Measure.restrict_univ]
private theorem setIntegral_top_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) : ∫ x, f x ∂volTop E = ∫ x, f x ∂(volume : Measure E) := by
  rw [volTop, Opens.coe_top, setIntegral_univ]
private theorem memLp_potentialMul {V : E → ℝ} (hVm : AEStronglyMeasurable V volume)
    (hVb : ∃ M, ∀ x, |V x| ≤ M) (f : Lp ℂ 2 (volTop E)) :
    MemLp (fun x : E ↦ (V x : ℂ) * f x) 2 (volTop E) := by
  refine MemLp.of_le ((Lp.memLp f).norm.const_mul (max hVb.choose 0))
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable hVm).restrict).mul
      (Lp.memLp f).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right ((hVb.choose_spec x).trans (le_max_left _ _)) (norm_nonneg _)
private def potentialMulCLM (V : E → ℝ) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∃ M, ∀ x, |V x| ≤ M) : Lp ℂ 2 (volTop E) →L[ℂ] Lp ℂ 2 (volTop E) :=
  let C := max hVb.choose 0
  LinearMap.mkContinuous
    { toFun f := (memLp_potentialMul hVm hVb f).toLp _
      map_add' f g := Lp.ext <| by
        filter_upwards [(memLp_potentialMul hVm hVb (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_potentialMul hVm hVb f).toLp _)
            ((memLp_potentialMul hVm hVb g).toLp _),
          (memLp_potentialMul hVm hVb f).coeFn_toLp, (memLp_potentialMul hVm hVb g).coeFn_toLp,
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg_in
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_in, Pi.add_apply, mul_add]
      map_smul' c f := Lp.ext <| by
        filter_upwards [(memLp_potentialMul hVm hVb (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_potentialMul hVm hVb f).toLp _),
          (memLp_potentialMul hVm hVb f).coeFn_toLp, Lp.coeFn_smul c f] with x hcf hs hf hcf_in
        rw [RingHom.id_apply, hcf, hs, Pi.smul_apply, hf, hcf_in, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_left_comm] } C fun f ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _)), mul_pow,
      ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((Lp.memLp f).norm.integrable_sq.const_mul _) ?_
    filter_upwards [(memLp_potentialMul hVm hVb f).coeFn_toLp] with x hx
    have hVx : |V x| ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((hVb.choose_spec x).trans (le_max_left _ _)) 2
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right hVx (sq_nonneg _)
private theorem potentialMulCLM_apply_ae (V : E → ℝ) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∃ M, ∀ x, |V x| ≤ M) (f : Lp ℂ 2 (volTop E)) :
    ∀ᵐ x ∂volTop E, potentialMulCLM V hVm hVb f x = (V x : ℂ) * f x :=
  (memLp_potentialMul hVm hVb f).coeFn_toLp
private theorem inner_potentialMulCLM_eq_integral (V : E → ℝ) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∃ M, ∀ x, |V x| ≤ M) (f g : Lp ℂ 2 (volTop E)) :
    ⟪f, potentialMulCLM V hVm hVb g⟫_ℂ = ∫ x : E, conj (f x) * ((V x : ℂ) * g x) ∂volTop E := by
  rw [L2.inner_def]; exact integral_congr_ae ((potentialMulCLM_apply_ae V hVm hVb g).mono
    fun x hx ↦ by dsimp only; rw [hx, RCLike.inner_apply]; ring)
private theorem inner_potentialMulCLM_left (V : E → ℝ) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∃ M, ∀ x, |V x| ≤ M) (f g : Lp ℂ 2 (volTop E)) :
    ⟪potentialMulCLM V hVm hVb f, g⟫_ℂ = ⟪f, potentialMulCLM V hVm hVb g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; exact integral_congr_ae
    (((potentialMulCLM_apply_ae V hVm hVb f).and (potentialMulCLM_apply_ae V hVm hVb g)).mono
      fun x ⟨hf, hg⟩ ↦ by
        dsimp only; rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul,
          Complex.conj_ofReal]; ring)
private lemma re_inner_potential_pt (r : ℝ) (z : ℂ) :
    Complex.reCLM ⟪z, (r : ℂ) * z⟫_ℂ = r * ‖z‖ ^ 2 := by
  rw [Complex.reCLM_apply, RCLike.inner_apply,
    show (r : ℂ) * z * conj z = (r : ℂ) * (conj z * z) by ring,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
private theorem integrable_potential_norm_sq (V : E → ℝ) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∃ M, ∀ x, |V x| ≤ M) (f : Lp ℂ 2 (volTop E)) :
    Integrable (fun x : E ↦ V x * ‖f x‖ ^ 2) (volTop E) :=
  (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) f
    (potentialMulCLM V hVm hVb f))).congr ((potentialMulCLM_apply_ae V hVm hVb f).mono
      fun x hx ↦ by dsimp only; rw [hx, re_inner_potential_pt])
private theorem re_inner_potentialMulCLM_self (V : E → ℝ) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∃ M, ∀ x, |V x| ≤ M) (f : Lp ℂ 2 (volTop E)) :
    (⟪f, potentialMulCLM V hVm hVb f⟫_ℂ).re = ∫ x : E, V x * ‖f x‖ ^ 2 ∂volTop E := by
  rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) f (potentialMulCLM V hVm hVb f))]
  exact integral_congr_ae ((potentialMulCLM_apply_ae V hVm hVb f).mono
    fun x hx ↦ by dsimp only; rw [hx, re_inner_potential_pt])
private theorem magneticEnergy_zero_eq_grad_sq
    (u : MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤) :
    MagneticSchrodinger.magneticEnergy 0 u =
      ‖TauCeti.W1p.gradient u.re‖ ^ 2 + ‖TauCeti.W1p.gradient u.im‖ ^ 2 := by
  have h1 := MagneticSchrodinger.norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero u
  rw [MagneticSchrodinger.ComplexW12.norm_sq_eq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im,
    MagneticSchrodinger.ComplexW12.norm_toLp_sq] at h1; linarith
private theorem memLp_neg_laplacian_testFunction (φ : 𝓓((⊤ : Opens E), ℝ)) :
    MemLp (fun x : E ↦ ((-Δ (φ : E → ℝ) x : ℝ) : ℂ)) 2 (volTop E) :=
  (Complex.continuous_ofReal.comp ((φ.contDiff.of_le (by simp)).continuous_laplacian.neg)
    ).memLp_of_hasCompactSupport ((φ.hasCompactSupport.laplacian.neg).comp_left Complex.ofReal_zero)
private theorem magneticForm_zero_ofTestFunction_eq_inner_neg_laplacian
    (v : MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    MagneticSchrodinger.magneticForm 0 v
        (MagneticSchrodinger.ComplexW12.ofTestFunction (volume : Measure E) ⊤ φ) =
      ⟪MagneticSchrodinger.ComplexW12.toLp v, (memLp_neg_laplacian_testFunction φ).toLp _⟫_ℂ := by
  set uφ := MagneticSchrodinger.ComplexW12.ofTestFunction (volume : Measure E) ⊤ φ
  set lv := MagneticSchrodinger.ComplexW12.toLp v
  set gφ := (memLp_neg_laplacian_testFunction φ).toLp _
  have hibp_re := (TauCeti.W1p.hasWeakFDerivOn v.re).integral_laplacian_smul_eq_neg_integral_inner φ
  have hibp_im := (TauCeti.W1p.hasWeakFDerivOn v.im).integral_laplacian_smul_eq_neg_integral_inner φ
  have hgrad_re : TauCeti.W1p.gradient uφ.re =
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2 φ) :=
    congrArg TauCeti.W1p.gradient (MagneticSchrodinger.ComplexW12.re_ofTestFunction φ)
  have hgrad_im : TauCeti.W1p.gradient uφ.im = 0 := by
    rw [MagneticSchrodinger.ComplexW12.im_ofTestFunction, ← TauCeti.W1p.gradientL_apply, map_zero]
  have hae_grad : ∀ᵐ x ∂(volume : Measure E), MagneticSchrodinger.magneticGradInner 0 v uφ x =
      ⟨⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v.re x⟫_ℝ,
        -⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v.im x⟫_ℝ⟩ := by
    filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure E))
        (p := 2) φ, ae_of_ae_restrict_top (Lp.coeFn_zero E 2 (volTop E))] with x hgr hgi
    rw [MagneticSchrodinger.magneticGradInner_def]
    simp only [MagneticSchrodinger.magGradRe_def, MagneticSchrodinger.magGradIm_def, Pi.zero_apply,
      smul_zero, add_zero, sub_zero, MagneticSchrodinger.ComplexW12.reGrad_apply,
      MagneticSchrodinger.ComplexW12.imGrad_apply]
    rw [hgrad_re, hgrad_im, hgr, hgi, Pi.zero_apply, inner_zero_right, inner_zero_right, add_zero,
      zero_sub, real_inner_comm _ (∇ (φ : E → ℝ) x), real_inner_comm _ (∇ (φ : E → ℝ) x)]
  have hint_mag : Integrable (MagneticSchrodinger.magneticGradInner 0 v uφ) (volume : Measure E) :=
    by simpa [Opens.coe_top, Measure.restrict_univ] using
      MagneticSchrodinger.integrable_magneticGradInner (A := (0 : E → E)) (M := 0)
        aestronglyMeasurable_zero (fun _ ↦ by simp) v uφ
  have hint_rhs : Integrable (fun x : E ↦ ⟪lv x, gφ x⟫_ℂ) (volume : Measure E) := by
    simpa [volTop, Opens.coe_top, Measure.restrict_univ] using L2.integrable_inner (𝕜 := ℂ) lv gφ
  have hae_rhs : ∀ᵐ x ∂(volume : Measure E), ⟪lv x, gφ x⟫_ℂ =
      ⟨-(Δ (φ : E → ℝ) x • TauCeti.W1p.value v.re x),
        Δ (φ : E → ℝ) x • TauCeti.W1p.value v.im x⟩ := by
    filter_upwards [ae_of_ae_restrict_top (MagneticSchrodinger.ComplexW12.toLp_apply_ae v),
      ae_of_ae_restrict_top (memLp_neg_laplacian_testFunction φ).coeFn_toLp] with x hv hΔ
    rw [hv, hΔ, MagneticSchrodinger.ComplexW12.rePart_apply,
      MagneticSchrodinger.ComplexW12.imPart_apply, RCLike.inner_apply]
    apply Complex.ext <;> simp [smul_eq_mul]
  have hre_l : (∫ x, MagneticSchrodinger.magneticGradInner 0 v uφ x ∂(volume : Measure E)).re =
      ∫ x, ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v.re x⟫_ℝ ∂(volume : Measure E) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_mag]
    exact integral_congr_ae (hae_grad.mono fun x hx ↦ by simp [hx])
  have hre_r : (∫ x, ⟪lv x, gφ x⟫_ℂ ∂(volume : Measure E)).re =
      -∫ x, Δ (φ : E → ℝ) x • TauCeti.W1p.value v.re x ∂(volume : Measure E) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_rhs, ← integral_neg]
    exact integral_congr_ae (hae_rhs.mono fun x hx ↦ by dsimp only; rw [Complex.reCLM_apply, hx])
  have him_l : (∫ x, MagneticSchrodinger.magneticGradInner 0 v uφ x ∂(volume : Measure E)).im =
      -∫ x, ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v.im x⟫_ℝ ∂(volume : Measure E) := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_mag, ← integral_neg]
    exact integral_congr_ae (hae_grad.mono fun x hx ↦ by simp [hx])
  have him_r : (∫ x, ⟪lv x, gφ x⟫_ℂ ∂(volume : Measure E)).im =
      ∫ x, Δ (φ : E → ℝ) x • TauCeti.W1p.value v.im x ∂(volume : Measure E) := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_rhs]
    exact integral_congr_ae (hae_rhs.mono fun x hx ↦ by dsimp only; rw [Complex.imCLM_apply, hx])
  rw [MagneticSchrodinger.magneticForm_def, L2.inner_def, setIntegral_top_eq, setIntegral_top_eq]
  exact Complex.ext (by linarith) (by linarith)

section SemiclassicalFormAndOp
variable (ħ : ℝ) (V : E → ℝ) (hVm : AEStronglyMeasurable V volume) (hVb : ∃ M, ∀ x, |V x| ≤ M)

/-- Sesquilinear form `q_{ħ,V}(v, u) = ħ² ∫ ⟪∇v, ∇u⟫_ℂ + ∫ V(x) conj(v(x)) u(x) dx` on
`ComplexW12 (volume : Measure E) ⊤`. -/
def semiclassicalSchrodingerForm :
    MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤ →L⋆[ℂ]
      MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤ →L[ℂ] ℂ :=
  let ι := MagneticSchrodinger.ComplexW12.toLp (μ := (volume : Measure E)) (Ω := ⊤)
  ((ħ ^ 2 : ℝ) : ℂ) • (innerSL ℂ - (ContinuousLinearMap.toSesqForm ι).comp ι) +
    (ContinuousLinearMap.toSesqForm ((potentialMulCLM V hVm hVb).comp ι)).comp ι
/-- Explicit integral formula for `semiclassicalSchrodingerForm ħ V hVm hVb v u`. -/
theorem semiclassicalSchrodingerForm_apply
    (v u : MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤) :
    semiclassicalSchrodingerForm ħ V hVm hVb v u =
      ((ħ ^ 2 : ℝ) : ℂ) * MagneticSchrodinger.magneticForm 0 v u +
        ∫ x : E, conj (MagneticSchrodinger.ComplexW12.toLp v x) *
          ((V x : ℂ) * MagneticSchrodinger.ComplexW12.toLp u x)
          ∂((volume : Measure E).restrict (⊤ : Opens E)) := by
  simp only [semiclassicalSchrodingerForm, add_apply, smul_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply]
  rw [MagneticSchrodinger.inner_complexW12_sub_toLp, inner_potentialMulCLM_eq_integral]
/-- Hermiticity `conj (q_{ħ,V}(v, u)) = q_{ħ,V}(u, v)` of `semiclassicalSchrodingerForm`. -/
theorem semiclassicalSchrodingerForm_herm
    (v u : MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤) :
    conj (semiclassicalSchrodingerForm ħ V hVm hVb v u) =
      semiclassicalSchrodingerForm ħ V hVm hVb u v := by
  simp only [semiclassicalSchrodingerForm, add_apply, smul_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply,
    map_add, map_mul, map_sub, Complex.conj_ofReal, inner_conj_symm, inner_potentialMulCLM_left]
/-- Quadratic energy `Re q_{ħ,V}(u, u) = ħ² (‖∇(Re u)‖² + ‖∇(Im u)‖²) + ∫ V(x) ‖u(x)‖² dx`. -/
theorem semiclassicalSchrodingerForm_self_re
    (u : MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤) :
    (semiclassicalSchrodingerForm ħ V hVm hVb u u).re =
      ħ ^ 2 * (‖TauCeti.W1p.gradient u.re‖ ^ 2 + ‖TauCeti.W1p.gradient u.im‖ ^ 2) +
        ∫ x : E, V x * ‖MagneticSchrodinger.ComplexW12.toLp u x‖ ^ 2
          ∂((volume : Measure E).restrict (⊤ : Opens E)) := by
  simp only [semiclassicalSchrodingerForm, add_apply, smul_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply]
  rw [MagneticSchrodinger.inner_complexW12_sub_toLp, MagneticSchrodinger.magneticForm_self,
    ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, re_inner_potentialMulCLM_self,
    magneticEnergy_zero_eq_grad_sq]

/-- Semiclassical Schrödinger operator `P_ħ = -ħ² Δ + V(x)` realized on `L²(E; ℂ)` via
`MagneticSchrodinger.formOperator`. -/
def semiclassicalSchrodingerOp :
    Lp ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E)) →ₗ.[ℂ]
      Lp ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
  MagneticSchrodinger.formOperator
    (MagneticSchrodinger.ComplexW12.toLp (μ := (volume : Measure E)) (Ω := ⊤))
    (semiclassicalSchrodingerForm ħ V hVm hVb)
    MagneticSchrodinger.ComplexW12.toLp_injective MagneticSchrodinger.ComplexW12.denseRange_toLp_top
/-- Definitional formula for `semiclassicalSchrodingerOp`. -/
theorem semiclassicalSchrodingerOp_def : semiclassicalSchrodingerOp ħ V hVm hVb =
    MagneticSchrodinger.formOperator
      (MagneticSchrodinger.ComplexW12.toLp (μ := (volume : Measure E)) (Ω := ⊤))
      (semiclassicalSchrodingerForm ħ V hVm hVb) MagneticSchrodinger.ComplexW12.toLp_injective
      MagneticSchrodinger.ComplexW12.denseRange_toLp_top := by rfl

private theorem form_eq_inner_testFunction_rhs (φ : 𝓓((⊤ : Opens E), ℝ))
    (v : MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤) :
    semiclassicalSchrodingerForm ħ V hVm hVb v
        (MagneticSchrodinger.ComplexW12.ofTestFunction (volume : Measure E) ⊤ φ) =
      ⟪MagneticSchrodinger.ComplexW12.toLp v,
        ((ħ ^ 2 : ℝ) : ℂ) • (memLp_neg_laplacian_testFunction φ).toLp _ +
          potentialMulCLM V hVm hVb (MagneticSchrodinger.ComplexW12.toLp
            (MagneticSchrodinger.ComplexW12.ofTestFunction (volume : Measure E) ⊤ φ))⟫_ℂ := by
  rw [inner_add_right, inner_smul_right,
    ← magneticForm_zero_ofTestFunction_eq_inner_neg_laplacian v φ,
    inner_potentialMulCLM_eq_integral, semiclassicalSchrodingerForm_apply]

/-- Smooth compactly supported test functions `φ ∈ 𝓓(⊤, ℝ)` belong to the domain of `P_ħ`. -/
theorem ofTestFunction_mem_semiclassicalSchrodingerOp_domain (φ : 𝓓((⊤ : Opens E), ℝ)) :
    MagneticSchrodinger.ComplexW12.toLp
      (MagneticSchrodinger.ComplexW12.ofTestFunction (volume : Measure E) ⊤ φ) ∈
      (semiclassicalSchrodingerOp ħ V hVm hVb).domain := by
  rw [semiclassicalSchrodingerOp_def, MagneticSchrodinger.mem_formOperator_domain_iff]
  exact ⟨_, rfl, _, form_eq_inner_testFunction_rhs ħ V hVm hVb φ⟩
/-- Differential-operator action `P_ħ φ = -ħ² Δ φ + V(x) φ(x)` almost everywhere on smooth
compactly supported test functions `φ ∈ 𝓓(⊤, ℝ)`. -/
theorem semiclassicalSchrodingerOp_ofTestFunction_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∀ᵐ x ∂(volume : Measure E).restrict (⊤ : Opens E), semiclassicalSchrodingerOp ħ V hVm hVb
      ⟨MagneticSchrodinger.ComplexW12.toLp
          (MagneticSchrodinger.ComplexW12.ofTestFunction (volume : Measure E) ⊤ φ),
        ofTestFunction_mem_semiclassicalSchrodingerOp_domain ħ V hVm hVb φ⟩ x =
      ((-ħ ^ 2 * Δ (φ : E → ℝ) x + V x * φ x : ℝ) : ℂ) := by
  let lφ := MagneticSchrodinger.ComplexW12.toLp
    (MagneticSchrodinger.ComplexW12.ofTestFunction (volume : Measure E) ⊤ φ)
  have heq : semiclassicalSchrodingerOp ħ V hVm hVb
      ⟨lφ, ofTestFunction_mem_semiclassicalSchrodingerOp_domain ħ V hVm hVb φ⟩ =
      ((ħ ^ 2 : ℝ) : ℂ) • (memLp_neg_laplacian_testFunction φ).toLp _ +
        potentialMulCLM V hVm hVb lφ :=
    MagneticSchrodinger.formOperator_apply_eq MagneticSchrodinger.ComplexW12.toLp_injective
      MagneticSchrodinger.ComplexW12.denseRange_toLp_top _ rfl
      (form_eq_inner_testFunction_rhs ħ V hVm hVb φ)
  rw [heq]
  filter_upwards [Lp.coeFn_add (((ħ ^ 2 : ℝ) : ℂ) • (memLp_neg_laplacian_testFunction φ).toLp _)
      (potentialMulCLM V hVm hVb lφ),
    Lp.coeFn_smul ((ħ ^ 2 : ℝ) : ℂ) ((memLp_neg_laplacian_testFunction φ).toLp _),
    (memLp_neg_laplacian_testFunction φ).coeFn_toLp, potentialMulCLM_apply_ae V hVm hVb lφ,
    ae_restrict_top_of_ae
      (MagneticSchrodinger.ComplexW12.toLp_ofTestFunction_top_ae (μ := (volume : Measure E)) φ)]
    with x hadd hsmul hΔ hV hφ
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hΔ, hV, hφ]; push_cast; ring

/-- Semiclassical resolvent `R_ħ(z) = (P_ħ - z)⁻¹`. -/
def semiclassicalResolvent (z : ℂ) :
    Lp ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E)) →L[ℂ]
      Lp ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
  operatorResolvent (semiclassicalSchrodingerOp ħ V hVm hVb) z
/-- Definitional bridge for `semiclassicalResolvent`. -/
theorem semiclassicalResolvent_def (z : ℂ) : semiclassicalResolvent ħ V hVm hVb z =
    operatorResolvent (semiclassicalSchrodingerOp ħ V hVm hVb) z := by rfl
end SemiclassicalFormAndOp

/-- Lower bound `-M ‖toLp u‖² ≤ Re q_{ħ,V}(u, u)` whenever `∀ x, |V x| ≤ M`. -/
theorem neg_mul_norm_sq_le_semiclassicalSchrodingerForm_re (ħ : ℝ) {V : E → ℝ} {M : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hVb : ∃ M₀, ∀ x, |V x| ≤ M₀) (hM : ∀ x, |V x| ≤ M)
    (u : MagneticSchrodinger.ComplexW12 (volume : Measure E) ⊤) :
    -M * ‖MagneticSchrodinger.ComplexW12.toLp u‖ ^ 2 ≤
      (semiclassicalSchrodingerForm ħ V hVm hVb u u).re := by
  rw [semiclassicalSchrodingerForm_self_re]
  have hpot : -M * ‖MagneticSchrodinger.ComplexW12.toLp u‖ ^ 2 ≤
      ∫ x : E, V x * ‖MagneticSchrodinger.ComplexW12.toLp u x‖ ^ 2 ∂volTop E := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    exact integral_mono ((Lp.memLp _).norm.integrable_sq.const_mul (-M))
      (integrable_potential_norm_sq V hVm hVb _) fun x ↦
      mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hM x)) (sq_nonneg _)
  have hkin : 0 ≤ ħ ^ 2 * (‖TauCeti.W1p.gradient u.re‖ ^ 2 + ‖TauCeti.W1p.gradient u.im‖ ^ 2) :=
    by positivity
  linarith
/-- Lower bound `HasLowerBound (-M)` on `semiclassicalSchrodingerOp` when `∀ x, |V x| ≤ M`. -/
theorem hasLowerBound_semiclassicalSchrodingerOp (ħ : ℝ) {V : E → ℝ} {M : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hVb : ∃ M₀, ∀ x, |V x| ≤ M₀) (hM : ∀ x, |V x| ≤ M) :
    (semiclassicalSchrodingerOp ħ V hVm hVb).HasLowerBound (-M) := by
  rw [semiclassicalSchrodingerOp_def]
  exact MagneticSchrodinger.formOperator_hasLowerBound
    MagneticSchrodinger.ComplexW12.toLp_injective MagneticSchrodinger.ComplexW12.denseRange_toLp_top
    (neg_mul_norm_sq_le_semiclassicalSchrodingerForm_re ħ hVm hVb hM)
/-- Coercivity of the shifted semiclassical Schrödinger form whenever `0 < ħ`. -/
theorem isSesqCoercive_shiftedForm_semiclassicalSchrodingerForm {ħ : ℝ} (hħ : 0 < ħ) (V : E → ℝ)
    (hVm : AEStronglyMeasurable V volume) (hVb : ∃ M, ∀ x, |V x| ≤ M) :
    (MagneticSchrodinger.shiftedForm
      (MagneticSchrodinger.ComplexW12.toLp (μ := (volume : Measure E)) (Ω := ⊤))
      (semiclassicalSchrodingerForm ħ V hVm hVb) (max hVb.choose 0 + ħ ^ 2)).IsSesqCoercive := by
  let ι := MagneticSchrodinger.ComplexW12.toLp (μ := (volume : Measure E)) (Ω := ⊤)
  refine ⟨ħ ^ 2, sq_pos_of_pos hħ, fun u ↦ ?_⟩
  rw [RCLike.re_to_complex, MagneticSchrodinger.shiftedForm_apply, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_norm : (⟪ι u, ι u⟫_ℂ).re = ‖ι u‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι u)).symm
  have hpot := neg_mul_norm_sq_le_semiclassicalSchrodingerForm_re 0 hVm hVb
    (fun x ↦ (hVb.choose_spec x).trans (le_max_left hVb.choose (0 : ℝ))) u
  rw [semiclassicalSchrodingerForm_self_re] at hpot ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add] at hpot
  rw [hre_norm, ← magneticEnergy_zero_eq_grad_sq,
    MagneticSchrodinger.norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero]; linarith
/-- Self-adjointness of `semiclassicalSchrodingerOp ħ V hVm hVb` for `ħ > 0`. -/
theorem isSelfAdjoint_semiclassicalSchrodingerOp {ħ : ℝ} (hħ : 0 < ħ) (V : E → ℝ)
    (hVm : AEStronglyMeasurable V volume) (hVb : ∃ M, ∀ x, |V x| ≤ M) :
    IsSelfAdjoint (semiclassicalSchrodingerOp ħ V hVm hVb) := by
  rw [semiclassicalSchrodingerOp_def]
  exact MagneticSchrodinger.isSelfAdjoint_formOperator_of_semibounded
    MagneticSchrodinger.ComplexW12.toLp_injective MagneticSchrodinger.ComplexW12.denseRange_toLp_top
    (semiclassicalSchrodingerForm_herm ħ V hVm hVb)
    (isSesqCoercive_shiftedForm_semiclassicalSchrodingerForm hħ V hVm hVb)

section SemiclassicalPositivePlanck
variable {ħ : ℝ} (hħ : 0 < ħ) (V : E → ℝ) (hVm : AEStronglyMeasurable V volume)
  (hVb : ∃ M, ∀ x, |V x| ≤ M) (u : Lp ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E)))

/-- Semiclassical scalar spectral measure `μ_{ħ,u}` associated to `P_ħ` and `u` for `ħ > 0`. -/
def semiclassicalSpectralMeasure : Measure ℝ :=
  scalarSpectralMeasure (semiclassicalSchrodingerOp ħ V hVm hVb)
    (isSelfAdjoint_semiclassicalSchrodingerOp hħ V hVm hVb) u
/-- Definitional bridge for `semiclassicalSpectralMeasure`. -/
theorem semiclassicalSpectralMeasure_def : semiclassicalSpectralMeasure hħ V hVm hVb u =
    scalarSpectralMeasure (semiclassicalSchrodingerOp ħ V hVm hVb)
      (isSelfAdjoint_semiclassicalSchrodingerOp hħ V hVm hVb) u := by rfl
/-- Finiteness of `semiclassicalSpectralMeasure hħ V hVm hVb u`. -/
instance isFiniteMeasure_semiclassicalSpectralMeasure :
    IsFiniteMeasure (semiclassicalSpectralMeasure hħ V hVm hVb u) :=
  isFiniteMeasure_scalarSpectralMeasure _ _ u
/-- Stieltjes-transform representation `⟪u, R_ħ(z) u⟫_ℂ = S_{μ_{ħ,u}}(z)` for `Im z ≠ 0`. -/
theorem inner_semiclassicalResolvent_eq_stieltjesTransform {z : ℂ} (hz : z.im ≠ 0) :
    ⟪u, semiclassicalResolvent ħ V hVm hVb z u⟫_ℂ =
      stieltjesTransform (semiclassicalSpectralMeasure hħ V hVm hVb u) z := by
  rw [semiclassicalResolvent_def, semiclassicalSpectralMeasure_def]
  exact inner_operatorResolvent_eq_stieltjesTransform
    (isSelfAdjoint_semiclassicalSchrodingerOp hħ V hVm hVb) hz u
/-- Explicit integral form `⟪u, R_ħ(z) u⟫_ℂ = ∫ (t - z)⁻¹ dμ_{ħ,u}(t)` for `Im z ≠ 0`. -/
theorem inner_semiclassicalResolvent_eq_integral {z : ℂ} (hz : z.im ≠ 0) :
    ⟪u, semiclassicalResolvent ħ V hVm hVb z u⟫_ℂ =
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(semiclassicalSpectralMeasure hħ V hVm hVb u) := by
  rw [inner_semiclassicalResolvent_eq_stieltjesTransform hħ V hVm hVb u hz,
    stieltjesTransform_eq_integral]
/-- Complex-step Poisson regularization `π⁻¹ Im ⟪u, R_ħ(x + iε) u⟫_ℂ = (P_ε * μ_{ħ,u})(x)` for
`ε > 0`. -/
theorem inv_pi_mul_im_inner_semiclassicalResolvent (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.pi⁻¹ * (⟪u, semiclassicalResolvent ħ V hVm hVb ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im =
      measurePoissonDensity (semiclassicalSpectralMeasure hħ V hVm hVb u) ε x := by
  rw [semiclassicalResolvent_def, semiclassicalSpectralMeasure_def]
  exact inv_pi_mul_im_inner_operatorResolvent
    (isSelfAdjoint_semiclassicalSchrodingerOp hħ V hVm hVb) u x hε
/-- Distributional recovery of `semiclassicalSpectralMeasure` against bounded continuous
`φ : ℝ → ℝ` as `ε → 0⁺`. -/
theorem tendsto_integral_im_inner_semiclassicalResolvent_mul {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M) : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (Real.pi⁻¹ *
      (⟪u, semiclassicalResolvent ħ V hVm hVb ((x : ℂ) + (ε : ℂ) * Complex.I) u⟫_ℂ).im) * φ x)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, φ t ∂(semiclassicalSpectralMeasure hħ V hVm hVb u))) := by
  simp_rw [semiclassicalResolvent_def, semiclassicalSpectralMeasure_def]
  exact tendsto_integral_im_inner_operatorResolvent_mul
    (isSelfAdjoint_semiclassicalSchrodingerOp hħ V hVm hVb) u hφ_cont hφ_bdd
end SemiclassicalPositivePlanck
end SemiclassicalSchrodinger

section SemiclassicalPlaneWitness
/-- Concrete planar non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `ħ = 1` and non-constant
potential `V(x) = (1 + ‖x‖²)⁻¹`, exhibiting `u ≠ 0` with `Im ⟪u, R_1(i) u⟫_ℂ > 0`. -/
theorem exists_semiclassicalResolvent_plane_witness :
    ∃ (V : EuclideanSpace ℝ (Fin 2) → ℝ) (hVm : AEStronglyMeasurable V volume)
      (hVb : ∃ M, ∀ x, |V x| ≤ M) (u : Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))
        ).restrict (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))),
      V 0 ≠ V (EuclideanSpace.single 0 1) ∧ u ≠ 0 ∧
      semiclassicalSpectralMeasure (E := EuclideanSpace ℝ (Fin 2)) one_pos V hVm hVb u ≠ 0 ∧
      0 < (⟪u, semiclassicalResolvent (E := EuclideanSpace ℝ (Fin 2)) 1 V hVm hVb
        Complex.I u⟫_ℂ).im := by
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2)⁻¹
  have hVm : AEStronglyMeasurable V volume := ((continuous_const.add (continuous_norm.pow 2)).inv₀
    fun x ↦ ne_of_gt (by linarith [sq_nonneg ‖x‖] : 0 < 1 + ‖x‖ ^ 2)).aestronglyMeasurable
  have hVb : ∃ M, ∀ x, |V x| ≤ M := ⟨1, fun x ↦ by
    dsimp only [V]; rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])⟩
  obtain ⟨w, -, hw_lp⟩ := MagneticSchrodinger.exists_nonzero_complexW12_plane
  have hV_ne : V 0 ≠ V (EuclideanSpace.single 0 1) := by
    have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    dsimp only [V]; rw [norm_zero, hn]; norm_num
  have hμ_ne : semiclassicalSpectralMeasure (E := EuclideanSpace ℝ (Fin 2)) one_pos V hVm hVb
      (MagneticSchrodinger.ComplexW12.toLp w) ≠ 0 :=
    (semiclassicalSpectralMeasure_def (E := EuclideanSpace ℝ (Fin 2)) one_pos V hVm hVb _).symm ▸
      (scalarSpectralMeasure_ne_zero_iff _ _ _).mpr hw_lp
  have him_pos := im_inner_operatorResolvent_pos
    (isSelfAdjoint_semiclassicalSchrodingerOp (E := EuclideanSpace ℝ (Fin 2)) one_pos V hVm hVb)
    hw_lp 0 one_pos
  rw [← semiclassicalResolvent_def (E := EuclideanSpace ℝ (Fin 2)),
    show ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = Complex.I by simp] at him_pos
  exact ⟨V, hVm, hVb, MagneticSchrodinger.ComplexW12.toLp w, hV_ne, hw_lp, hμ_ne, him_pos⟩
end SemiclassicalPlaneWitness

section GeneralReconstructionFramework
/-- Unification of harmonic Cauchy and shrinking-strip complex-step differentiation: both the
two-sided Cauchy limit and the shrinking-strip limit recover `∂_x U(x, 0) = (F'(x)).re`. -/
theorem unifying_cauchy_and_strip_complexStep {F : ℂ → ℂ} {Ω : Set ℂ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hΩ : IsOpen Ω) (hsub : horizontalClosedStrip 0 h₀ ⊆ Ω) (hF : DifferentiableOn ℂ F Ω)
    (hB : Bornology.IsBounded (F '' horizontalClosedStrip 0 h₀))
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ Ω → (F (t : ℂ)).im = 0) (x : ℝ) :
    (∀ h ∈ Ioc 0 h₀, ∀ y ∈ Ioo 0 h,
      imagPart F x y = ∫ t : ℝ, stripPoissonKernel h (x - t) y * imagPart F t h) ∧
    Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0)
      (𝓝 (deriv (fun t : ℝ ↦ realPart F t 0) x)) ∧
    Tendsto (fun h : ℝ ↦ imagPart F x h / h) (𝓝[>] 0) (𝓝 (deriv (fun t : ℝ ↦ realPart F t 0) x)) ∧
    deriv (fun t : ℝ ↦ realPart F t 0) x = (deriv F (x : ℂ)).re := by
  have hxΩ := hsub ((mem_horizontalClosedStrip 0 h₀ (x : ℂ)).mpr ⟨by simp, by simpa using hh₀.le⟩)
  have hstrip := complexStep_from_strip hh₀ hΩ hsub hF hB hreal
  exact ⟨fun h hh y hy ↦ hstrip.1 h hh x y hy,
    (complexStep_eq_of_cauchyRiemann (x := x) hΩ hF hreal hxΩ).2.2.2.2.1, (hstrip.2 x).2.2.1,
    tendsto_nhds_unique (hstrip.2 x).2.2.1 (hstrip.2 x).2.2.2⟩
/-- Unification of upper half-plane boundary reconstruction and Stieltjes Poisson regularization:
for nonnegative bounded integrable `u₀` continuous at `x`, `π⁻¹ Im S_{u₀ dt}(x + i y)` equals
`(P_y * u₀)(x)` and converges to `u₀(x)` as `y → 0⁺`. -/
theorem unifying_boundary_and_stieltjes_reconstruction {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    (hu₀_nn : 0 ≤ᵐ[volume] u₀) (hu₀_bdd : ∃ M, ∀ t, |u₀ t| ≤ M) {x : ℝ} (hx : ContinuousAt u₀ x) :
    (∀ y : ℝ, 0 < y → Real.pi⁻¹ * (stieltjesTransform
      (volume.withDensity fun t ↦ ENNReal.ofReal (u₀ t)) ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      uhpPoissonIntegral u₀ x y) ∧
    Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * (stieltjesTransform
      (volume.withDensity fun t ↦ ENNReal.ofReal (u₀ t)) ((x : ℂ) + (y : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (u₀ x)) := by
  have hid : ∀ y : ℝ, 0 < y → Real.pi⁻¹ * (stieltjesTransform
      (volume.withDensity fun t ↦ ENNReal.ofReal (u₀ t)) ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      uhpPoissonIntegral u₀ x y := fun y hy ↦ by
    rw [im_stieltjesTransform_withDensity hu₀ hu₀_nn x hy, inv_mul_cancel_left₀ Real.pi_ne_zero]
  refine ⟨hid, (?_ : Tendsto (fun y ↦ uhpPoissonIntegral u₀ x y) _ _).congr'
    (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hid y hy).symm)⟩
  simpa only [uhpPoissonIntegral_def] using
    tendsto_uhpPoissonIntegral_nhdsGT_zero hu₀.aestronglyMeasurable hu₀_bdd hx
/-- Unification of Stieltjes inversion and self-adjoint spectral resolvent reconstruction: the
complex-step resolvent density equals `π⁻¹ Im S_{μ_u}(x + i y) = (P_y * μ_u)(x)` and recovers
`μ_u` distributionally as `y → 0⁺`. -/
theorem unifying_stieltjes_and_spectral_reconstruction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →ₗ.[ℂ] H} (hP : IsSelfAdjoint P) (u : H)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M) :
    (∀ x y : ℝ, 0 < y → Real.pi⁻¹ * (⟪u, operatorResolvent P ((x : ℂ) + (y : ℂ) * Complex.I) u⟫_ℂ
      ).im = Real.pi⁻¹ * (stieltjesTransform (scalarSpectralMeasure P hP u)
      ((x : ℂ) + (y : ℂ) * Complex.I)).im) ∧
    (∀ x y : ℝ, 0 < y → Real.pi⁻¹ * (⟪u, operatorResolvent P ((x : ℂ) + (y : ℂ) * Complex.I) u⟫_ℂ
      ).im = measurePoissonDensity (scalarSpectralMeasure P hP u) y x) ∧
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, (Real.pi⁻¹ *
      (⟪u, operatorResolvent P ((x : ℂ) + (y : ℂ) * Complex.I) u⟫_ℂ).im) * φ x)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, φ t ∂(scalarSpectralMeasure P hP u))) :=
  ⟨fun x y hy ↦ by rw [inner_operatorResolvent_eq_stieltjesTransform hP (by simpa using hy.ne') u],
    fun x y hy ↦ inv_pi_mul_im_inner_operatorResolvent hP u x hy,
    tendsto_integral_im_inner_operatorResolvent_mul hP u hφ_cont hφ_bdd⟩
end GeneralReconstructionFramework

end Papers.arxiv_2608_17924
end
end
