module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckOps
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Probability.Density

/-!
# Euclidean Integration by Parts and Formal Adjoint Identities

Euclidean integration by parts, the $L^2(\mathrm{d}x\,\mathrm{d}v \otimes \text{count})$ pairing
`statePairing`, and formal $L^2$ adjoint duality identities for `opB`, `opR`, `opE`, `opS`, `opA`,
commutators, and the third-order splitting defect `opS_cal` in A. Sharma, *Switching Hamiltonian
Monte Carlo for sampling from mixture distributions* (`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.integral_inner_gradient_eq_zero_of_hasCompactSupport`,
  `integral_inner_gradient_mul_eq_neg_of_integrable`,
  `integral_inner_gradient_mul_eq_neg_of_hasCompactSupport`.
* `Papers.arxiv_2606_13234.statePairing`: $L^2$ duality pairing on `RegimeState d m`.
* `Papers.arxiv_2606_13234.opB_adjoint`, `opR_eq_integral_kernel`, `opR_adjoint`,
  `opE_adjoint`, `opS_adjoint`, `opA_adjoint`, `statePairing_commOp`,
  `statePairing_nested_commOp`, `opS_cal_adjoint`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 2 (lines 190–205) & Section 4 (lines 579–590): formal $L^2$ adjoint identities.
* Section 5 (lines 1266–1310): adjoint identities for nested commutators and `opS_cal`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace MatrixOrder ContDiff Gradient ENNReal
namespace Papers.arxiv_2606_13234

/-! ### 2. Euclidean Integration by Parts and Formal Adjoint Identities -/

section IntegrationByPartsAndAdjoints
variable {d m : ℕ}

/-- The integral over `EuclideanSpace ℝ (Fin d)` of `⟪a, ∇F(y)⟫` of a compactly supported `C¹`
function `F` vanishes. -/
theorem integral_inner_gradient_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F)
    (a : EuclideanSpace ℝ (Fin d)) : ∫ y : EuclideanSpace ℝ (Fin d), ⟪a, gradient F y⟫_ℝ = 0 := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪a, gradient F y⟫_ℝ) = fun y ↦ fderiv ℝ F y a from
    funext fun y ↦ by rw [inner_gradient_right, RCLike.conj_to_real]]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hF hsupp a

/-- Euclidean integration by parts for `C¹` functions with integrable products:
`∫ ⟪a, ∇f⟫ * g = -∫ f * ⟪a, ∇g⟫`. -/
theorem integral_inner_gradient_mul_eq_neg_of_integrable
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (a : EuclideanSpace ℝ (Fin d)) (hfg : Integrable (fun y ↦ f y * g y) volume)
    (hfg' : Integrable (fun y ↦ f y * ⟪a, gradient g y⟫_ℝ) volume)
    (hf'g : Integrable (fun y ↦ ⟪a, gradient f y⟫_ℝ * g y) volume) :
    ∫ y : EuclideanSpace ℝ (Fin d), ⟪a, gradient f y⟫_ℝ * g y =
      -∫ y : EuclideanSpace ℝ (Fin d), f y * ⟪a, gradient g y⟫_ℝ := by
  have hl : (fun y ↦ ⟪a, gradient f y⟫_ℝ * g y) = fun y ↦ fderiv ℝ f y a * g y :=
    funext fun y ↦ by rw [inner_gradient_right, RCLike.conj_to_real]
  have hr : (fun y ↦ f y * ⟪a, gradient g y⟫_ℝ) = fun y ↦ f y * fderiv ℝ g y a :=
    funext fun y ↦ by rw [inner_gradient_right, RCLike.conj_to_real]
  rw [hl, hr]; linarith [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := a)
    (hl ▸ hf'g) (hr ▸ hfg') hfg (fun y _ ↦ hf.differentiable one_ne_zero y)
    (fun y _ ↦ hg.differentiable one_ne_zero y)]

/-- Euclidean integration by parts when `f` is `C¹` with compact support and `g` is `C¹`. -/
theorem integral_inner_gradient_mul_eq_neg_of_hasCompactSupport
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (a : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), ⟪a, gradient f y⟫_ℝ * g y =
      -∫ y : EuclideanSpace ℝ (Fin d), f y * ⟪a, gradient g y⟫_ℝ :=
  integral_inner_gradient_mul_eq_neg_of_integrable hf hg a
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hsupp.mul_right)
    ((hf.continuous.mul (continuous_const.inner
      (hg.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport hsupp.mul_right)
    (((continuous_const.inner (hf.continuous_gradient one_ne_zero)).mul
      hg.continuous).integrable_of_hasCompactSupport
        ((hsupp.gradient.comp_left (inner_zero_right a)).mul_right))

/-- $L^2(\mathrm{d}x\,\mathrm{d}v \otimes \text{count})$ pairing on `RegimeState d m`. -/
def statePairing (f g : RegimeState d m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ p : PhaseSpace d, f (p, i) * g (p, i)
/-- Definitional unfolding of `statePairing`. -/
theorem statePairing_def (f g : RegimeState d m → ℝ) :
    statePairing f g = ∑ i : Fin m, ∫ p : PhaseSpace d, f (p, i) * g (p, i) := rfl
/-- Evaluation lemma for `statePairing`. -/
@[simp, grind =] theorem statePairing_apply (f g : RegimeState d m → ℝ) :
    statePairing f g = ∑ i : Fin m, ∫ p : PhaseSpace d, f (p, i) * g (p, i) := rfl
/-- `statePairing` equals the Bochner integral against `refMeasure d m`. -/
theorem statePairing_eq_integral_refMeasure {f g : RegimeState d m → ℝ}
    (hfg : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g (p, i)) volume) :
    statePairing f g = ∫ z : RegimeState d m, f z * g z ∂refMeasure d m :=
  (integral_refMeasure (f := fun z ↦ f z * g z)
    ((integrable_refMeasure_iff (f := fun z ↦ f z * g z)).mpr hfg)).symm
/-- Symmetry of `statePairing`. -/
theorem statePairing_symm (f g : RegimeState d m → ℝ) : statePairing f g = statePairing g f := by
  simp only [statePairing_def, mul_comm]
/-- Left scalar linearity of `statePairing`. -/
theorem statePairing_smul_left (c : ℝ) (f g : RegimeState d m → ℝ) :
    statePairing (c • f) g = c * statePairing f g := by
  simp only [statePairing_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    Finset.mul_sum]
/-- Right scalar linearity of `statePairing`. -/
theorem statePairing_smul_right (c : ℝ) (f g : RegimeState d m → ℝ) :
    statePairing f (c • g) = c * statePairing f g := by
  rw [statePairing_symm, statePairing_smul_left, statePairing_symm]
/-- Left negation of `statePairing`. -/
theorem statePairing_neg_left (f g : RegimeState d m → ℝ) :
    statePairing (-f) g = -statePairing f g := by simpa using statePairing_smul_left (-1) f g
/-- Right negation of `statePairing`. -/
theorem statePairing_neg_right (f g : RegimeState d m → ℝ) :
    statePairing f (-g) = -statePairing f g := by simpa using statePairing_smul_right (-1) f g
/-- Left additivity of `statePairing` under slicewise integrability. -/
theorem statePairing_add_left {f₁ f₂ g : RegimeState d m → ℝ}
    (h₁ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f₁ (p, i) * g (p, i)) volume)
    (h₂ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f₂ (p, i) * g (p, i)) volume) :
    statePairing (f₁ + f₂) g = statePairing f₁ g + statePairing f₂ g := by
  simp only [statePairing_def, Pi.add_apply, add_mul]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ integral_add (h₁ i) (h₂ i)
/-- Right additivity of `statePairing` under slicewise integrability. -/
theorem statePairing_add_right {f g₁ g₂ : RegimeState d m → ℝ}
    (h₁ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g₁ (p, i)) volume)
    (h₂ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g₂ (p, i)) volume) :
    statePairing f (g₁ + g₂) = statePairing f g₁ + statePairing f g₂ := by
  rw [statePairing_symm, statePairing_add_left (fun i ↦ by simpa [mul_comm] using h₁ i)
    (fun i ↦ by simpa [mul_comm] using h₂ i), statePairing_symm g₁, statePairing_symm g₂]
/-- Left subtractivity of `statePairing` under slicewise integrability. -/
theorem statePairing_sub_left {f₁ f₂ g : RegimeState d m → ℝ}
    (h₁ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f₁ (p, i) * g (p, i)) volume)
    (h₂ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f₂ (p, i) * g (p, i)) volume) :
    statePairing (f₁ - f₂) g = statePairing f₁ g - statePairing f₂ g := by
  rw [sub_eq_add_neg, statePairing_add_left h₁
    (fun i ↦ ((h₂ i).neg).congr (ae_of_all _ fun _ ↦ by simp [neg_mul])),
    statePairing_neg_left, sub_eq_add_neg]
/-- Right subtractivity of `statePairing` under slicewise integrability. -/
theorem statePairing_sub_right {f g₁ g₂ : RegimeState d m → ℝ}
    (h₁ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g₁ (p, i)) volume)
    (h₂ : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g₂ (p, i)) volume) :
    statePairing f (g₁ - g₂) = statePairing f g₁ - statePairing f g₂ := by
  rw [sub_eq_add_neg, statePairing_add_right h₁
    (fun i ↦ ((h₂ i).neg).congr (ae_of_all _ fun _ ↦ by simp [mul_neg])),
    statePairing_neg_right, sub_eq_add_neg]

/-- General adjoint duality for `opB` against `opBStar` under slicewise integrability. -/
theorem opB_adjoint_of_integrable (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i)))
    (hfg : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g (p, i)) volume)
    (hBf : ∀ i, Integrable (fun p : PhaseSpace d ↦ opB U f (p, i) * g (p, i)) volume)
    (hBg : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * opBStar U g (p, i)) volume) :
    statePairing (opB U f) g = statePairing f (opBStar U g) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_phaseSpace (hBf i), integral_phaseSpace (hBg i)]
  have h1 := hfg i; have h2 := hBf i; have h3 := hBg i
  rw [Measure.volume_eq_prod] at h1 h2 h3
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae, h3.prod_right_ae] with x hx1 hx2 hx3
  have hfx : ContDiff ℝ 1 (fun v ↦ f ((x, v), i)) := (hf i).comp (contDiff_const.prodMk contDiff_id)
  have hgx : ContDiff ℝ 1 (fun v ↦ g ((x, v), i)) := (hg i).comp (contDiff_const.prodMk contDiff_id)
  simp only [opB_apply, opBStar_apply, neg_mul, integral_neg]
  rw [integral_inner_gradient_mul_eq_neg_of_integrable hfx hgx (gradient (U i) x)
    hx1 hx3 (hx2.neg.congr (ae_of_all _ fun _ ↦ by simp [opB_apply, neg_mul])), neg_neg]

private lemma integrable_opB_mul_left (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ∀ i, ContDiff ℝ 1 (U i)) {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i))) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦ opB U f (p, i) * g (p, i)) volume :=
  ((contDiff_opB (n := 0) (fun j ↦ by simpa using hU j)
    (fun j ↦ by simpa using hf j) i).continuous.mul
    (hg i).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_opB U (hsupp i)).mul_right

private lemma integrable_mul_opBStar_right (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ∀ i, ContDiff ℝ 1 (U i)) {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i))) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦ f (p, i) * opBStar U g (p, i)) volume :=
  ((hf i).continuous.mul (contDiff_opBStar (n := 0) (fun j ↦ by simpa using hU j)
    (fun j ↦ by simpa using hg j) i).continuous).integrable_of_hasCompactSupport
    (hsupp i).mul_right

/-- Adjoint duality for `opB` against `opBStar` when `f` has compact support. -/
theorem opB_adjoint {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hU : ∀ i, ContDiff ℝ 1 (U i))
    {f g : RegimeState d m → ℝ} (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i))) :
    statePairing (opB U f) g = statePairing f (opBStar U g) :=
  opB_adjoint_of_integrable U hf hg (fun i ↦ ((hf i).continuous.mul
    (hg i).continuous).integrable_of_hasCompactSupport (hsupp i).mul_right)
    (integrable_opB_mul_left U hU hf hsupp hg) (integrable_mul_opBStar_right U hU hf hsupp hg)

/-- Gaussian-kernel change-of-variables representation of `opR` for `0 < φ ≤ π / 2`. -/
theorem opR_eq_integral_kernel {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (f : RegimeState d m → ℝ) (p : PhaseSpace d) (i : Fin m) :
    opR φ f (p, i) = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sin φ) ^ (-(d : ℝ)) *
      ∫ w : EuclideanSpace ℝ (Fin d),
        f ((p.1, w), i) * Real.exp (-‖w - Real.cos φ • p.2‖ ^ 2 / (2 * Real.sin φ ^ 2)) := by
  have hsp : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφpi (by linarith [Real.pi_pos]))
  have hsn : Real.sin φ ≠ 0 := hsp.ne'
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ f ((p.1, w), i) * ((2 * Real.pi) ^
    (-(d : ℝ) / 2) * Real.exp (-‖w - Real.cos φ • p.2‖ ^ 2 / (2 * Real.sin φ ^ 2)))
  have hg : opR φ f (p, i) = ∫ z, H (Real.cos φ • p.2 + Real.sin φ • z) := by
    rw [opR_apply, TauCeti.Probability.stdGaussian_eq_withDensity]; simp only [Fintype.card_fin]
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ _).aemeasurable
      (ae_of_all _ fun _ ↦ by positivity)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only [H]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsp.le, mul_pow, show -(Real.sin φ ^ 2 *
      ‖z‖ ^ 2) / (2 * Real.sin φ ^ 2) = -‖z‖ ^ 2 / 2 by field_simp [hsn], smul_eq_mul]; ring
  have hs := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun u ↦ H (Real.cos φ • p.2 + u)) (Real.sin φ)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_of_pos (pow_pos hsp d),
    ← Real.rpow_natCast, ← Real.rpow_neg hsp.le, integral_add_left_eq_self H _] at hs
  rw [hg, hs, show ∫ w, H w = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ w, f ((p.1, w), i) *
      Real.exp (-‖w - Real.cos φ • p.2‖ ^ 2 / (2 * Real.sin φ ^ 2)) by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp [H]; ring)]
  ring

private lemma opR_slice_adjoint_aux {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    {f g : RegimeState d m → ℝ} {i : Fin m}
    (hfg : Integrable (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
      f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), i) * g (q.1, i))
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun p : PhaseSpace d ↦ opR φ f (p, i) * g (p, i)) volume ∧
      Integrable (fun p : PhaseSpace d ↦ f (p, i) * opRStar φ g (p, i)) volume ∧
      ∫ p : PhaseSpace d, opR φ f (p, i) * g (p, i) =
        ∫ p : PhaseSpace d, f (p, i) * opRStar φ g (p, i) := by
  have hsp : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφpi (by linarith [Real.pi_pos]))
  have hsn : Real.sin φ ≠ 0 := hsp.ne'
  have hmeas_int : Integrable (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / 2) *
        (f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), i) * g (q.1, i)))
      (volume.prod volume) := by
    have hint := hfg
    rw [show stdGaussian (EuclideanSpace ℝ (Fin d)) = volume.withDensity fun z ↦ ENNReal.ofReal
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) from by
        simpa only [Fintype.card_fin] using (TauCeti.Probability.stdGaussian_eq_withDensity
          (ι := Fin d)),
      prod_withDensity_right (by fun_prop), TauCeti.Probability.integrable_withDensity_ofReal_iff
        (by fun_prop) (ae_of_all _ fun _ ↦ by positivity)] at hint
    simpa only [smul_eq_mul] using hint
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sin φ) ^ (-(d : ℝ))
  let kern := fun v w : EuclideanSpace ℝ (Fin d) ↦
    c * Real.exp (-‖w - Real.cos φ • v‖ ^ 2 / (2 * Real.sin φ ^ 2))
  let F : PhaseSpace d × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ f ((q.1.1, q.2), i) * g (q.1, i) * kern q.1.2 q.2
  have hF_sc : Integrable (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
      F (q.1, Real.cos φ • q.1.2 + Real.sin φ • q.2)) (volume.prod volume) := by
    refine (hmeas_int.const_mul (Real.sin φ ^ (-(d : ℝ)))).congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [F, kern, c]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsp.le,
      mul_pow, show -(Real.sin φ ^ 2 * ‖q.2‖ ^ 2) / (2 * Real.sin φ ^ 2) = -‖q.2‖ ^ 2 / 2 by
        field_simp [hsn]]; ring
  have hF_int : Integrable F (volume.prod volume) := by
    let S : (PhaseSpace d × EuclideanSpace ℝ (Fin d)) ≃ᵐ
        (PhaseSpace d × EuclideanSpace ℝ (Fin d)) :=
      ({ toFun := fun q ↦ (q.1, Real.cos φ • q.1.2 + q.2)
         invFun := fun q ↦ (q.1, q.2 - Real.cos φ • q.1.2)
         left_inv := fun q ↦ by ext <;> simp
         right_inv := fun q ↦ by ext <;> simp
         continuous_toFun := by fun_prop
         continuous_invFun := by fun_prop } :
          Homeomorph (PhaseSpace d × EuclideanSpace ℝ (Fin d))
            (PhaseSpace d × EuclideanSpace ℝ (Fin d))).toMeasurableEquiv
    let D : (PhaseSpace d × EuclideanSpace ℝ (Fin d)) ≃ᵐ
        (PhaseSpace d × EuclideanSpace ℝ (Fin d)) :=
      ({ toFun := fun q ↦ (q.1, Real.sin φ • q.2)
         invFun := fun q ↦ (q.1, (Real.sin φ)⁻¹ • q.2)
         left_inv := fun q ↦ by ext <;> simp [inv_smul_smul₀ hsn]
         right_inv := fun q ↦ by ext <;> simp [smul_inv_smul₀ hsn]
         continuous_toFun := by fun_prop
         continuous_invFun := by fun_prop } :
          Homeomorph (PhaseSpace d × EuclideanSpace ℝ (Fin d))
            (PhaseSpace d × EuclideanSpace ℝ (Fin d))).toMeasurableEquiv
    have hS_mp : MeasurePreserving S (volume.prod volume) (volume.prod volume) := by
      refine ⟨S.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply S.measurable hs, Measure.prod_apply (hs.preimage S.measurable),
        Measure.prod_apply hs]
      refine lintegral_congr fun p ↦ ?_
      change volume ((fun w ↦ Real.cos φ • p.2 + w) ⁻¹' {w | (p, w) ∈ s}) = volume {w | (p, w) ∈ s}
      rw [measure_preimage_add]
    let cD : ℝ≥0∞ := ENNReal.ofReal |((Real.sin φ) ^ d)⁻¹|
    have hD_map : Measure.map D (volume.prod volume) = cD • (volume.prod volume) := by
      ext s hs
      rw [Measure.map_apply D.measurable hs, _root_.smul_apply, smul_eq_mul,
        Measure.prod_apply (hs.preimage D.measurable), Measure.prod_apply hs,
        ← lintegral_const_mul' cD _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p ↦ ?_
      change volume ((Real.sin φ • ·) ⁻¹' {w | (p, w) ∈ s}) = cD * volume {w | (p, w) ∈ s}
      rw [Measure.addHaar_preimage_smul volume hsn, finrank_euclideanSpace_fin]
    have hFS_D : Integrable ((F ∘ S) ∘ D) (volume.prod volume) := hF_sc
    have hFS_map : Integrable (F ∘ S) (Measure.map D (volume.prod volume)) :=
      (integrable_map_equiv D (F ∘ S)).mpr hFS_D
    rw [hD_map, integrable_smul_measure ((ENNReal.ofReal_pos.mpr (abs_pos.mpr
      (inv_ne_zero (pow_ne_zero _ hsn)))).ne') ENNReal.ofReal_ne_top] at hFS_map
    exact (hS_mp.integrable_comp_emb S.measurableEmbedding).mp hFS_map
  let e1 : PhaseSpace d × EuclideanSpace ℝ (Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.prodAssoc
  let e := (e1.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans e1.symm
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    rw [Measure.volume_eq_prod]; let ν₁ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    exact ((measurePreserving_prodAssoc ν₁ ν₁ ν₁).symm.comp
      ((MeasurePreserving.id ν₁).prod Measure.measurePreserving_swap)).comp
      (measurePreserving_prodAssoc ν₁ ν₁ ν₁)
  have hG_int : Integrable (fun q ↦ F (e q)) (volume.prod volume) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
  have hL_eq : (fun p : PhaseSpace d ↦ opR φ f (p, i) * g (p, i)) = fun p ↦ ∫ w, F (p, w) :=
    funext fun p ↦ by
      rw [opR_eq_integral_kernel hφ0 hφpi, ← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [F, kern, c]; ring)
  have hR_eq : (fun p : PhaseSpace d ↦ f (p, i) * opRStar φ g (p, i)) = fun p ↦ ∫ w, F (e (p, w)) :=
    funext fun p ↦ by
      rw [opRStar_apply, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by
        have he : e (p, w) = ((p.1, w), p.2) := by rcases p with ⟨_, _⟩; rfl
        dsimp only; rw [he]; dsimp only [F, kern, c]; ring)
  refine ⟨hL_eq ▸ hF_int.integral_prod_left, hR_eq ▸ hG_int.integral_prod_left, ?_⟩
  rw [hL_eq, hR_eq, ← integral_prod _ hF_int, ← integral_prod _ hG_int]
  exact (he_mp.integral_comp' F).symm

/-- General Fubini adjoint duality for `opR` against `opRStar`. -/
theorem opR_adjoint_of_integrable {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    {f g : RegimeState d m → ℝ}
    (hfg : ∀ i, Integrable (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
      f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), i) * g (q.1, i))
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :
    statePairing (opR φ f) g = statePairing f (opRStar φ g) :=
  Finset.sum_congr rfl fun i _ ↦ (opR_slice_adjoint_aux hφ0 hφpi (hfg i)).2.2

/-- Joint `volume.prod (stdGaussian _)` integrability criterion for bounded measurable `f` and
integrable `g`. -/
theorem integrable_opR_prod_of_bdd_left {φ : ℝ} {f g : RegimeState d m → ℝ}
    (hf_meas : ∀ i, Measurable (fun p : PhaseSpace d ↦ f (p, i)))
    {C : ℝ} (hf_bdd : ∀ z, |f z| ≤ C)
    (hg_int : ∀ i, Integrable (fun p : PhaseSpace d ↦ g (p, i)) volume) (i : Fin m) :
    Integrable (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
      f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), i) * g (q.1, i))
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
  (((hg_int i).norm.const_mul C).comp_fst _).mono' (((hf_meas i).comp
    (by fun_prop)).aestronglyMeasurable.mul (hg_int i).aestronglyMeasurable.comp_fst)
    (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _))

private lemma exists_bdd_of_hasCompactSupport {f : RegimeState d m → ℝ} [Nonempty (Fin m)]
    (hf_cont : ∀ i, Continuous (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i))) :
    ∃ C : ℝ, ∀ z : RegimeState d m, |f z| ≤ C := by
  classical
  choose C hC using fun i : Fin m ↦ (hsupp i).exists_bound_of_continuous (hf_cont i)
  exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (C i) 0), fun z ↦
    (hC z.2 z.1).trans ((le_max_left _ 0).trans
      (Finset.le_sup' (fun i ↦ max (C i) 0) (Finset.mem_univ z.2)))⟩

/-- Adjoint duality for `opR` against `opRStar` when `f` has compact support and `g` is
Lebesgue-integrable on each regime slice. -/
theorem opR_adjoint {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) {f g : RegimeState d m → ℝ}
    (hf_cont : ∀ i, Continuous (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg_int : ∀ i, Integrable (fun p : PhaseSpace d ↦ g (p, i)) volume) :
    statePairing (opR φ f) g = statePairing f (opRStar φ g) := by
  rcases isEmpty_or_nonempty (Fin m) with _ | _
  · simp
  · obtain ⟨C, hC⟩ := exists_bdd_of_hasCompactSupport hf_cont hsupp
    exact opR_adjoint_of_integrable hφ0 hφpi
      (integrable_opR_prod_of_bdd_left (fun i ↦ (hf_cont i).measurable) hC hg_int)

/-- Joint `volume.prod (stdGaussian _)` integrability criterion for polynomial-growth `f` and
polynomially-weighted integrable `g`. -/
theorem integrable_opR_prod_of_poly_growth {φ : ℝ} {f g : RegimeState d m → ℝ}
    (hf_meas : ∀ i, Measurable (fun p : PhaseSpace d ↦ f (p, i)))
    (hg_meas : ∀ i, AEStronglyMeasurable (fun p : PhaseSpace d ↦ g (p, i)) volume)
    {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hf_poly : ∀ z : RegimeState d m, |f z| ≤ C * (1 + ‖z.1.1‖ + ‖z.1.2‖) ^ N)
    (hg_int : ∀ i, Integrable (fun p : PhaseSpace d ↦
      (1 + ‖p.1‖ + ‖p.2‖) ^ N * |g (p, i)|) volume) (i : Fin m) :
    Integrable (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
      f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), i) * g (q.1, i))
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hgauss_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖) ^ N) μ := by
    have hmem := (memLp_const (1 : ℝ)).add (IsGaussian.memLp_id μ N (by simp)).norm
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · simpa [Real.norm_of_nonneg (show 0 ≤ 1 + ‖(_ : EuclideanSpace ℝ (Fin d))‖ by positivity)]
        using hmem.integrable_norm_pow (mod_cast hN0)
  refine (((hg_int i).const_mul C).mul_prod hgauss_int).mono'
    (((hf_meas i).comp (by fun_prop)).aestronglyMeasurable.mul (hg_meas i).comp_fst)
    (ae_of_all _ fun q ↦ ?_)
  have hcos : ‖Real.cos φ • q.1.2‖ ≤ ‖q.1.2‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one φ)
  have hsin : ‖Real.sin φ • q.2‖ ≤ ‖q.2‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one φ)
  have hpow : (1 + ‖q.1.1‖ + ‖Real.cos φ • q.1.2 + Real.sin φ • q.2‖) ^ N ≤
      (1 + ‖q.1.1‖ + ‖q.1.2‖) ^ N * (1 + ‖q.2‖) ^ N := by
    have := (norm_add_le (Real.cos φ • q.1.2) (Real.sin φ • q.2)).trans (add_le_add hcos hsin)
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [norm_nonneg q.1.1, norm_nonneg q.1.2, norm_nonneg q.2]) N
  rw [Real.norm_eq_abs, abs_mul]
  calc |f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), i)| * |g (q.1, i)|
      ≤ (C * (1 + ‖q.1.1‖ + ‖Real.cos φ • q.1.2 + Real.sin φ • q.2‖) ^ N) * |g (q.1, i)| :=
        mul_le_mul_of_nonneg_right (hf_poly _) (abs_nonneg _)
    _ ≤ (C * ((1 + ‖q.1.1‖ + ‖q.1.2‖) ^ N * (1 + ‖q.2‖) ^ N)) * |g (q.1, i)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (abs_nonneg _)
    _ = (C * ((1 + ‖q.1.1‖ + ‖q.1.2‖) ^ N * |g (q.1, i)|)) * (1 + ‖q.2‖) ^ N := by ring

/-- General adjoint duality for `opE` against `opEStar` under slicewise and joint integrability. -/
theorem opE_adjoint_of_integrable {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (lam : ℝ) {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i)))
    (hfg : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g (p, i)) volume)
    (hEf : ∀ i, Integrable (fun p : PhaseSpace d ↦
      ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ * g (p, i)) volume)
    (hEg : ∀ i, Integrable (fun p : PhaseSpace d ↦
      f (p, i) * ⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ) volume)
    (hRfg : ∀ i, Integrable (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
      f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), i) * g (q.1, i))
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :
    statePairing (opE φ lam f) g = statePairing f (opEStar φ lam g) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hR_aux := opR_slice_adjoint_aux hφ0 hφpi (hRfg i)
  have hEg_neg : Integrable (fun p : PhaseSpace d ↦
      f (p, i) * (-⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ)) volume :=
    (hEg i).neg.congr (ae_of_all _ fun _ ↦ by simp [mul_neg])
  have hdrift : ∫ p : PhaseSpace d, ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ * g (p, i) =
      ∫ p : PhaseSpace d, f (p, i) * (-⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ) := by
    rw [integral_phaseSpace_symm (hEf i), integral_phaseSpace_symm hEg_neg]
    have h1 := hfg i; have h2 := hEf i; have h3 := hEg i
    rw [Measure.volume_eq_prod] at h1 h2 h3; refine integral_congr_ae ?_
    filter_upwards [h1.prod_left_ae, h2.prod_left_ae, h3.prod_left_ae] with v hv1 hv2 hv3
    have hfx : ContDiff ℝ 1 (fun x ↦ f ((x, v), i)) :=
      (hf i).comp (contDiff_id.prodMk contDiff_const)
    have hgx : ContDiff ℝ 1 (fun x ↦ g ((x, v), i)) :=
      (hg i).comp (contDiff_id.prodMk contDiff_const)
    simpa only [mul_neg, integral_neg] using
      integral_inner_gradient_mul_eq_neg_of_integrable hfx hgx v hv1 hv3 hv2
  rw [show (fun p : PhaseSpace d ↦ opE φ lam f (p, i) * g (p, i)) = fun p ↦
        ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ * g (p, i) +
          lam * (opR φ f (p, i) * g (p, i) - f (p, i) * g (p, i)) from
      funext fun p ↦ by simp only [opE_apply]; ring,
    show (fun p : PhaseSpace d ↦ f (p, i) * opEStar φ lam g (p, i)) = fun p ↦
        f (p, i) * (-⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ) +
          lam * (f (p, i) * opRStar φ g (p, i) - f (p, i) * g (p, i)) from
      funext fun p ↦ by simp only [opEStar_apply]; ring,
    integral_add (hEf i) (((hR_aux.1.sub (hfg i)).const_mul lam).congr (ae_of_all _ fun _ ↦ by
      simp)),
    integral_add hEg_neg (((hR_aux.2.1.sub (hfg i)).const_mul lam).congr (ae_of_all _ fun _ ↦ by
      simp)),
    integral_const_mul, integral_const_mul, integral_sub hR_aux.1 (hfg i),
    integral_sub hR_aux.2.1 (hfg i), hdrift, hR_aux.2.2]

private lemma integrable_drift_mul_left {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i))) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ * g (p, i)) volume :=
  ((contDiff_inner_gradient_fst_slice (n := 0) (fun j ↦ by simpa using hf j) i).continuous.mul
    (hg i).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_inner_gradient_fst_slice (hsupp i)).mul_right

private lemma integrable_mul_drift_right {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i))) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      f (p, i) * ⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ) volume :=
  ((hf i).continuous.mul (contDiff_inner_gradient_fst_slice (n := 0)
    (fun j ↦ by simpa using hg j) i).continuous).integrable_of_hasCompactSupport
    (hsupp i).mul_right

/-- Adjoint duality for `opE` against `opEStar` when `f` is `C¹` with compact support and `g` is
`C¹` and Lebesgue-integrable on each regime slice. -/
theorem opE_adjoint {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (lam : ℝ) {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i)))
    (hg_int : ∀ i, Integrable (fun p : PhaseSpace d ↦ g (p, i)) volume) :
    statePairing (opE φ lam f) g = statePairing f (opEStar φ lam g) := by
  rcases isEmpty_or_nonempty (Fin m) with _ | _
  · simp
  · obtain ⟨C, hC⟩ := exists_bdd_of_hasCompactSupport (fun i ↦ (hf i).continuous) hsupp
    exact opE_adjoint_of_integrable hφ0 hφpi lam hf hg
      (fun i ↦ ((hf i).continuous.mul (hg i).continuous).integrable_of_hasCompactSupport
        (hsupp i).mul_right)
      (integrable_drift_mul_left hf hsupp hg) (integrable_mul_drift_right hf hsupp hg)
      (integrable_opR_prod_of_bdd_left (fun i ↦ (hf i).continuous.measurable) hC hg_int)

/-- Adjoint duality for `opS` against `opSStar` under slicewise integrability. -/
theorem opS_adjoint_of_integrable (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    {f g : RegimeState d m → ℝ}
    (hQfg : ∀ i j, Integrable (fun p : PhaseSpace d ↦ Q p.1 i j * f (p, j) * g (p, i)) volume) :
    statePairing (opS Q f) g = statePairing f (opSStar Q g) := by
  simp only [statePairing_def, opS_apply, opSStar_apply, Finset.sum_mul, Finset.mul_sum]
  have hL (i : Fin m) : ∫ p : PhaseSpace d, ∑ j : Fin m, Q p.1 i j * f (p, j) * g (p, i) =
      ∑ j : Fin m, ∫ p : PhaseSpace d, Q p.1 i j * f (p, j) * g (p, i) :=
    integral_finsetSum _ fun j _ ↦ hQfg i j
  have hR (i : Fin m) : ∫ p : PhaseSpace d, ∑ j : Fin m, f (p, i) * (Q p.1 j i * g (p, j)) =
      ∑ j : Fin m, ∫ p : PhaseSpace d, f (p, i) * (Q p.1 j i * g (p, j)) :=
    integral_finsetSum _ fun j _ ↦ (hQfg j i).congr (ae_of_all _ fun p ↦ by ring)
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    integral_congr_ae (ae_of_all _ fun p ↦ by ring)

/-- Adjoint duality for `opS` against `opSStar` when `f` has compact support and `f, g, Q` are
continuous. -/
theorem opS_adjoint {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : ∀ i j, Continuous (fun x ↦ Q x i j)) {f g : RegimeState d m → ℝ}
    (hf : ∀ i, Continuous (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, Continuous (fun p : PhaseSpace d ↦ g (p, i))) :
    statePairing (opS Q f) g = statePairing f (opSStar Q g) :=
  opS_adjoint_of_integrable Q fun i j ↦
    ((((hQ i j).comp continuous_fst).mul (hf j)).mul (hg i)).integrable_of_hasCompactSupport
      ((hsupp j).mul_left.mul_right)

/-- Adjoint duality for the full generator `opA` against `opAStar` when `f` is `C¹` with compact
support and `g` is `C¹` and Lebesgue-integrable on each regime slice. -/
theorem opA_adjoint {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {φ : ℝ}
    (hU : ∀ i, ContDiff ℝ 1 (U i)) (hQ : ∀ i j, Continuous (fun x ↦ Q x i j))
    (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) (lam : ℝ) {f g : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hsupp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hg : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i)))
    (hg_int : ∀ i, Integrable (fun p : PhaseSpace d ↦ g (p, i)) volume) :
    statePairing (opA U Q φ lam f) g = statePairing f (opAStar U Q φ lam g) := by
  rcases isEmpty_or_nonempty (Fin m) with _ | _
  · simp
  · obtain ⟨C, hC⟩ := exists_bdd_of_hasCompactSupport (fun i ↦ (hf i).continuous) hsupp
    have hfg : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * g (p, i)) volume := fun i ↦
      ((hf i).continuous.mul (hg i).continuous).integrable_of_hasCompactSupport (hsupp i).mul_right
    have hR : ∀ i, Integrable (fun p ↦ opR φ f (p, i) * g (p, i)) volume ∧
        Integrable (fun p ↦ f (p, i) * opRStar φ g (p, i)) volume := fun i ↦
      let h := opR_slice_adjoint_aux hφ0 hφpi
        (integrable_opR_prod_of_bdd_left (fun j ↦ (hf j).continuous.measurable) hC hg_int i)
      ⟨h.1, h.2.1⟩
    have hBf := integrable_opB_mul_left U hU hf hsupp hg
    have hBg := integrable_mul_opBStar_right U hU hf hsupp hg
    have hEf : ∀ i, Integrable (fun p ↦ opE φ lam f (p, i) * g (p, i)) volume := fun i ↦
      ((integrable_drift_mul_left hf hsupp hg i).add (((hR i).1.sub (hfg i)).const_mul lam)).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; rw [opE_apply]; ring)
    have hEg : ∀ i, Integrable (fun p ↦ f (p, i) * opEStar φ lam g (p, i)) volume := fun i ↦
      (((integrable_mul_drift_right hf hsupp hg i).neg).add
        (((hR i).2.sub (hfg i)).const_mul lam)).congr (ae_of_all _ fun _ ↦ by
          simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, opEStar_apply]; ring)
    have hSf : ∀ i, Integrable (fun p ↦ opS Q f (p, i) * g (p, i)) volume := fun i ↦
      ((contDiff_opS (n := 0) (fun a b ↦ contDiff_zero.mpr (hQ a b)) (fun j ↦
        contDiff_zero.mpr (hf j).continuous) i).continuous.mul
          (hg i).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_opS Q hsupp i).mul_right)
    have hSg : ∀ i, Integrable (fun p ↦ f (p, i) * opSStar Q g (p, i)) volume := fun i ↦
      ((hf i).continuous.mul (contDiff_opSStar (n := 0) (fun a b ↦ contDiff_zero.mpr (hQ a b))
        (fun j ↦ contDiff_zero.mpr (hg j).continuous) i).continuous).integrable_of_hasCompactSupport
        (hsupp i).mul_right
    rw [show opA U Q φ lam f = opB U f + opE φ lam f + opS Q f from rfl,
      show opAStar U Q φ lam g = opBStar U g + opEStar φ lam g + opSStar Q g from rfl,
      statePairing_add_left (fun i ↦ ((hBf i).add (hEf i)).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)) hSf,
      statePairing_add_left hBf hEf,
      statePairing_add_right (fun i ↦ ((hBg i).add (hEg i)).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)) hSg,
      statePairing_add_right hBg hEg, opB_adjoint hU hf hsupp hg,
      opE_adjoint hφ0 hφpi lam hf hsupp hg hg_int,
      opS_adjoint hQ (fun i ↦ (hf i).continuous) hsupp (fun i ↦ (hg i).continuous)]

/-- Adjoint duality for commutators:
`statePairing (commOp T₁ T₂ f) g = -statePairing f (commOp T₁s T₂s g)`. -/
theorem statePairing_commOp {T₁ T₂ T₁s T₂s : (RegimeState d m → ℝ) → (RegimeState d m → ℝ)}
    {f g : RegimeState d m → ℝ}
    (h12 : statePairing (T₁ (T₂ f)) g = statePairing f (T₂s (T₁s g)))
    (h21 : statePairing (T₂ (T₁ f)) g = statePairing f (T₁s (T₂s g)))
    (hi1 : ∀ i, Integrable (fun p : PhaseSpace d ↦ T₁ (T₂ f) (p, i) * g (p, i)) volume)
    (hi2 : ∀ i, Integrable (fun p : PhaseSpace d ↦ T₂ (T₁ f) (p, i) * g (p, i)) volume)
    (hi3 : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * T₁s (T₂s g) (p, i)) volume)
    (hi4 : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * T₂s (T₁s g) (p, i)) volume) :
    statePairing (commOp T₁ T₂ f) g = -statePairing f (commOp T₁s T₂s g) := by
  rw [commOp_def, statePairing_sub_left hi1 hi2, h12, h21, commOp_def,
    statePairing_sub_right hi3 hi4]; ring

/-- Adjoint duality for nested commutators `[T₁, [T₁, T₂]]` and `[T₁*, [T₁*, T₂*]]`. -/
theorem statePairing_nested_commOp
    {T₁ T₂ T₁s T₂s : (RegimeState d m → ℝ) → (RegimeState d m → ℝ)} {f g : RegimeState d m → ℝ}
    (hT₁_sub : ∀ z, T₁ (T₁ (T₂ f) - T₂ (T₁ f)) z = T₁ (T₁ (T₂ f)) z - T₁ (T₂ (T₁ f)) z)
    (hT₁s_sub : ∀ z, T₁s (T₁s (T₂s g) - T₂s (T₁s g)) z =
      T₁s (T₁s (T₂s g)) z - T₁s (T₂s (T₁s g)) z)
    (h112 : statePairing (T₁ (T₁ (T₂ f))) g = statePairing f (T₂s (T₁s (T₁s g))))
    (h121 : statePairing (T₁ (T₂ (T₁ f))) g = statePairing f (T₁s (T₂s (T₁s g))))
    (h211 : statePairing (T₂ (T₁ (T₁ f))) g = statePairing f (T₁s (T₁s (T₂s g))))
    (hf1 : ∀ i, Integrable (fun p : PhaseSpace d ↦ T₁ (T₁ (T₂ f)) (p, i) * g (p, i)) volume)
    (hf2 : ∀ i, Integrable (fun p : PhaseSpace d ↦ T₁ (T₂ (T₁ f)) (p, i) * g (p, i)) volume)
    (hf3 : ∀ i, Integrable (fun p : PhaseSpace d ↦ T₂ (T₁ (T₁ f)) (p, i) * g (p, i)) volume)
    (hg1 : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * T₁s (T₁s (T₂s g)) (p, i)) volume)
    (hg2 : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * T₁s (T₂s (T₁s g)) (p, i)) volume)
    (hg3 : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * T₂s (T₁s (T₁s g)) (p, i)) volume) :
    statePairing (commOp T₁ (commOp T₁ T₂) f) g =
      statePairing f (commOp T₁s (commOp T₁s T₂s) g) := by
  rw [show commOp T₁ (commOp T₁ T₂) f = (T₁ (T₁ (T₂ f)) - T₁ (T₂ (T₁ f))) -
        (T₁ (T₂ (T₁ f)) - T₂ (T₁ (T₁ f))) from funext fun z ↦ by
      simp only [commOp_apply, Pi.sub_apply]; exact congrArg (· - _) (hT₁_sub z),
    show commOp T₁s (commOp T₁s T₂s) g = (T₁s (T₁s (T₂s g)) - T₁s (T₂s (T₁s g))) -
        (T₁s (T₂s (T₁s g)) - T₂s (T₁s (T₁s g))) from funext fun z ↦ by
      simp only [commOp_apply, Pi.sub_apply]; exact congrArg (· - _) (hT₁s_sub z),
    statePairing_sub_left
      (fun i ↦ ((hf1 i).sub (hf2 i)).congr (ae_of_all _ fun _ ↦ by simp [Pi.sub_apply, sub_mul]))
      (fun i ↦ ((hf2 i).sub (hf3 i)).congr (ae_of_all _ fun _ ↦ by simp [Pi.sub_apply, sub_mul])),
    statePairing_sub_left hf1 hf2, statePairing_sub_left hf2 hf3,
    statePairing_sub_right
      (fun i ↦ ((hg1 i).sub (hg2 i)).congr (ae_of_all _ fun _ ↦ by simp [Pi.sub_apply, mul_sub]))
      (fun i ↦ ((hg2 i).sub (hg3 i)).congr (ae_of_all _ fun _ ↦ by simp [Pi.sub_apply, mul_sub])),
    statePairing_sub_right hg1 hg2, statePairing_sub_right hg2 hg3, h112, h121, h211]; ring

private lemma statePairing_lincomb4_adjoint {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ f g : RegimeState d m → ℝ}
    (c₁ c₂ c₃ c₄ : ℝ) (h1 : statePairing a₁ g = statePairing f b₁)
    (h2 : statePairing a₂ g = statePairing f b₂) (h3 : statePairing a₃ g = statePairing f b₃)
    (h4 : statePairing a₄ g = statePairing f b₄)
    (ha1 : ∀ i, Integrable (fun p ↦ a₁ (p, i) * g (p, i)) volume)
    (ha2 : ∀ i, Integrable (fun p ↦ a₂ (p, i) * g (p, i)) volume)
    (ha3 : ∀ i, Integrable (fun p ↦ a₃ (p, i) * g (p, i)) volume)
    (ha4 : ∀ i, Integrable (fun p ↦ a₄ (p, i) * g (p, i)) volume)
    (hb1 : ∀ i, Integrable (fun p ↦ f (p, i) * b₁ (p, i)) volume)
    (hb2 : ∀ i, Integrable (fun p ↦ f (p, i) * b₂ (p, i)) volume)
    (hb3 : ∀ i, Integrable (fun p ↦ f (p, i) * b₃ (p, i)) volume)
    (hb4 : ∀ i, Integrable (fun p ↦ f (p, i) * b₄ (p, i)) volume) :
    statePairing (c₁ • a₁ - c₂ • a₂ + c₃ • a₃ - c₄ • a₄) g =
      statePairing f (c₁ • b₁ - c₂ • b₂ + c₃ • b₃ - c₄ • b₄) := by
  have hsl (c : ℝ) {h : RegimeState d m → ℝ}
      (hh : ∀ i, Integrable (fun p ↦ h (p, i) * g (p, i)) volume) :
      ∀ i, Integrable (fun p ↦ (c • h) (p, i) * g (p, i)) volume :=
    fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hh i).const_mul c
  have hsr (c : ℝ) {h : RegimeState d m → ℝ}
      (hh : ∀ i, Integrable (fun p ↦ f (p, i) * h (p, i)) volume) :
      ∀ i, Integrable (fun p ↦ f (p, i) * (c • h) (p, i)) volume :=
    fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using (hh i).const_mul c
  have hL12 : ∀ i, Integrable (fun p ↦ (c₁ • a₁ - c₂ • a₂) (p, i) * g (p, i)) volume :=
    fun i ↦ ((hsl c₁ ha1 i).sub (hsl c₂ ha2 i)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, sub_mul])
  have hR12 : ∀ i, Integrable (fun p ↦ f (p, i) * (c₁ • b₁ - c₂ • b₂) (p, i)) volume :=
    fun i ↦ ((hsr c₁ hb1 i).sub (hsr c₂ hb2 i)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, mul_sub])
  rw [statePairing_sub_left (fun i ↦ ((hL12 i).add (hsl c₃ ha3 i)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, add_mul])) (hsl c₄ ha4),
    statePairing_add_left hL12 (hsl c₃ ha3), statePairing_sub_left (hsl c₁ ha1) (hsl c₂ ha2),
    statePairing_sub_right (fun i ↦ ((hR12 i).add (hsr c₃ hb3 i)).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, mul_add])) (hsr c₄ hb4),
    statePairing_add_right hR12 (hsr c₃ hb3), statePairing_sub_right (hsr c₁ hb1) (hsr c₂ hb2)]
  simp only [statePairing_smul_left, statePairing_smul_right, h1, h2, h3, h4]

/-- Compositional adjoint duality for the third-order splitting defect operator `opS_cal` against
`opSStar_cal`. -/
theorem opS_cal_adjoint {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {φ lam : ℝ}
    {f g : RegimeState d m → ℝ}
    (hBBE : statePairing (commOp (opB U) (commOp (opB U) (opE φ lam)) f) g =
      statePairing f (commOp (opBStar U) (commOp (opBStar U) (opEStar φ lam)) g))
    (hEEB : statePairing (commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f) g =
      statePairing f (commOp (opEStar φ lam) (commOp (opEStar φ lam) (opBStar U)) g))
    (hBES : statePairing (commOp (fun h ↦ opB U h + opE φ lam h)
      (commOp (fun h ↦ opB U h + opE φ lam h) (opS Q)) f) g =
      statePairing f (commOp (fun h ↦ opBStar U h + opEStar φ lam h)
        (commOp (fun h ↦ opBStar U h + opEStar φ lam h) (opSStar Q)) g))
    (hSBE : statePairing (commOp (opS Q) (commOp (opS Q) (fun h ↦ opB U h + opE φ lam h)) f) g =
      statePairing f (commOp (opSStar Q)
        (commOp (opSStar Q) (fun h ↦ opBStar U h + opEStar φ lam h)) g))
    (hf1 : ∀ i, Integrable (fun p : PhaseSpace d ↦
      commOp (opB U) (commOp (opB U) (opE φ lam)) f (p, i) * g (p, i)) volume)
    (hf2 : ∀ i, Integrable (fun p : PhaseSpace d ↦
      commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f (p, i) * g (p, i)) volume)
    (hf3 : ∀ i, Integrable (fun p : PhaseSpace d ↦ commOp (fun h ↦ opB U h + opE φ lam h)
      (commOp (fun h ↦ opB U h + opE φ lam h) (opS Q)) f (p, i) * g (p, i)) volume)
    (hf4 : ∀ i, Integrable (fun p : PhaseSpace d ↦ commOp (opS Q)
      (commOp (opS Q) (fun h ↦ opB U h + opE φ lam h)) f (p, i) * g (p, i)) volume)
    (hg1 : ∀ i, Integrable (fun p : PhaseSpace d ↦
      f (p, i) * commOp (opBStar U) (commOp (opBStar U) (opEStar φ lam)) g (p, i)) volume)
    (hg2 : ∀ i, Integrable (fun p : PhaseSpace d ↦
      f (p, i) * commOp (opEStar φ lam) (commOp (opEStar φ lam) (opBStar U)) g (p, i)) volume)
    (hg3 : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * commOp (fun h ↦ opBStar U h +
      opEStar φ lam h) (commOp (fun h ↦ opBStar U h + opEStar φ lam h) (opSStar Q)) g (p, i))
      volume)
    (hg4 : ∀ i, Integrable (fun p : PhaseSpace d ↦ f (p, i) * commOp (opSStar Q)
      (commOp (opSStar Q) (fun h ↦ opBStar U h + opEStar φ lam h)) g (p, i)) volume) :
    statePairing (opS_cal U Q φ lam f) g = statePairing f (opSStar_cal U Q φ lam g) := by
  rw [opS_cal_def, opSStar_cal_def]
  exact statePairing_lincomb4_adjoint (1 / 12) (1 / 24) (1 / 12) (1 / 24)
    hBBE hEEB hBES hSBE hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4

end IntegrationByPartsAndAdjoints
end Papers.arxiv_2606_13234
