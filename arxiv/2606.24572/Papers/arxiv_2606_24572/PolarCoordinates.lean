module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Shikakhwa, "The Vector and Canonical
   Components of the Momentum Operator in 3D Euclidean Space Spanned by General Curvilinear
   Coordinates", arXiv:2606.24572 (v1), https://arxiv.org/abs/2606.24572, DOI:
   https://doi.org/10.1088/1361-6404/ae68c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24572.Operators
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polar Coordinates: Hermitian Vector and Canonical Momentum Components

Formalization of Section 2 and Appendix A.1 of `arXiv:2606.24572v1` (M. S. Shikakhwa): polar
frame and metric, integration-by-parts non-Hermiticity and Hermiticity proofs, polar Laplacian,
Heisenberg commutator derivation, Hermitian vector and canonical scalar momenta, and polar CCRs.

## Source correspondence

* `pedagogical_momentum_GCC_arxiv.tex` (`arXiv:2606.24572v1`): Section 2 and Appendix A.1,
  including Eqs. (`6`), (`cv polar base vectors`), (`non-Hermitian vector phi`),
  (`non-Hermitian vector r`), (`vanishing sum polar`), (`polar laplacian`), (`mv polar`),
  (`polar vector p's`), (`canonical polar p`), (`symmetric polar`), (`symmetric p_r`),
  (`symmetric p_phi`), (`canonical polar p's`), (`projected canonical polar p's`), and CCRs.

## Formalization Notes

* Appendix A.1 writes `+\frac{1}{r}\vec{u}^\phi\partial_\phi` instead of
  `+\vec{u}^\phi\partial_\phi`; `heisenberg_comm_polar_eq_mv` proves the corrected identity.
-/

public section

open scoped Matrix InnerProductSpace Topology ContDiff
open MeasureTheory

namespace Papers.arxiv_2606_24572

open TauCeti (coordinateDeriv coordinateDeriv_cons coordinateDeriv_nil)
open PaperLib
open PaperLib.Curvilinear (partialDeriv covariantBasis metricMatrix metricDet volumeFactor
  invMetricMatrix contravariantBasis jacobianMatrix jacobianDet)

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "C2" => EuclideanSpace ℂ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
local notation "cD" => coordinateDeriv
local notation "∂₀" => coordinateDeriv [(0 : Fin 2)]
local notation "∂₁" => coordinateDeriv [(1 : Fin 2)]
local notation "tCV" => toComplexVec
local notation "nMV" => naiveMomVecComp
local notation "hMV" => hermitianMomVecComp
local notation "cM" => canonMom
private noncomputable abbrev pProj (m : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) m
private theorem cdCoord (a : Fin 2) {n : WithTop ℕ∞} : ContDiff ℝ n fun q : R2 ↦ q a :=
  (pProj a).contDiff
private theorem dfCoord (a : Fin 2) (q : R2) : DifferentiableAt ℝ (fun y : R2 ↦ y a) q :=
  (pProj a).differentiableAt
private theorem cNe {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx

/-! ### Polar coordinate map, unit vectors, metric, and frame -/

/-- Point in coordinate space `EuclideanSpace ℝ (Fin 2)` with coordinates `(r, φ)`. -/
noncomputable def polarCoord (r φ : ℝ) : R2 := r • e₀ + φ • e₁
theorem polarCoord_def (r φ : ℝ) :
    polarCoord r φ = r • EuclideanSpace.single 0 1 + φ • EuclideanSpace.single 1 1 := (rfl)
@[simp] theorem polarCoord_apply_zero (r φ : ℝ) : polarCoord r φ 0 = r := by simp [polarCoord_def]
@[simp] theorem polarCoord_apply_one (r φ : ℝ) : polarCoord r φ 1 = φ := by simp [polarCoord_def]
@[simp] theorem polarCoord_self (q : R2) : polarCoord (q 0) (q 1) = q := by
  ext m; fin_cases m <;> simp
local notation "pC" => polarCoord
/-- Plane polar coordinate transformation `Φ(r, φ) = (r cos φ, r sin φ)`. -/
noncomputable def polarMap (q : R2) : R2 :=
  (q 0 * Real.cos (q 1)) • e₀ + (q 0 * Real.sin (q 1)) • e₁
theorem polarMap_def (q : R2) : polarMap q = (q 0 * Real.cos (q 1)) •
    EuclideanSpace.single 0 1 + (q 0 * Real.sin (q 1)) • EuclideanSpace.single 1 1 := (rfl)
@[simp] theorem polarMap_apply_zero (q : R2) :
    polarMap q 0 = q 0 * Real.cos (q 1) := by simp [polarMap_def]
@[simp] theorem polarMap_apply_one (q : R2) :
    polarMap q 1 = q 0 * Real.sin (q 1) := by simp [polarMap_def]
local notation "pM" => polarMap
local notation "vF" => volumeFactor polarMap
local notation "cB" => contravariantBasis polarMap
local notation "cvB" => covariantBasis polarMap
local notation "iMM" => invMetricMatrix polarMap
/-- Radial polar unit vector `e_r(q) = (cos φ, sin φ)`. -/
noncomputable def polarEr (q : R2) : R2 := Real.cos (q 1) • e₀ + Real.sin (q 1) • e₁
theorem polarEr_def (q : R2) : polarEr q = Real.cos (q 1) • EuclideanSpace.single 0 1 +
    Real.sin (q 1) • EuclideanSpace.single 1 1 := (rfl)
@[simp] theorem polarEr_apply_zero (q : R2) :
    polarEr q 0 = Real.cos (q 1) := by simp [polarEr_def]
@[simp] theorem polarEr_apply_one (q : R2) :
    polarEr q 1 = Real.sin (q 1) := by simp [polarEr_def]
local notation "pEr" => polarEr
/-- Azimuthal polar unit vector `e_φ(q) = (-sin φ, cos φ)`. -/
noncomputable def polarEphi (q : R2) : R2 := (-Real.sin (q 1)) • e₀ + Real.cos (q 1) • e₁
theorem polarEphi_def (q : R2) : polarEphi q = (-Real.sin (q 1)) •
    EuclideanSpace.single 0 1 + Real.cos (q 1) • EuclideanSpace.single 1 1 := (rfl)
@[simp] theorem polarEphi_apply_zero (q : R2) :
    polarEphi q 0 = -Real.sin (q 1) := by simp [polarEphi_def]
@[simp] theorem polarEphi_apply_one (q : R2) :
    polarEphi q 1 = Real.cos (q 1) := by simp [polarEphi_def]
local notation "pEp" => polarEphi
theorem contDiff_polarMap {n : WithTop ℕ∞} : ContDiff ℝ n polarMap :=
  (((cdCoord 0).mul (Real.contDiff_cos.comp (cdCoord 1))).smul contDiff_const).add
    (((cdCoord 0).mul (Real.contDiff_sin.comp (cdCoord 1))).smul contDiff_const)
theorem contDiff_polarEr {n : WithTop ℕ∞} : ContDiff ℝ n polarEr :=
  ((Real.contDiff_cos.comp (cdCoord 1)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (cdCoord 1)).smul contDiff_const)
theorem contDiff_polarEphi {n : WithTop ℕ∞} : ContDiff ℝ n polarEphi :=
  (((Real.contDiff_sin.comp (cdCoord 1)).neg).smul contDiff_const).add
    ((Real.contDiff_cos.comp (cdCoord 1)).smul contDiff_const)
private theorem dEr (q : R2) : DifferentiableAt ℝ pEr q :=
  (contDiff_polarEr (n := 1)).differentiable (by norm_num) q
private theorem dEphi (q : R2) : DifferentiableAt ℝ pEp q :=
  (contDiff_polarEphi (n := 1)).differentiable (by norm_num) q
private theorem cEr : Continuous pEr := (contDiff_polarEr (n := 0)).continuous
private theorem cEp : Continuous pEp := (contDiff_polarEphi (n := 0)).continuous
theorem polarMap_eq_smul_polarEr (q : R2) :
    polarMap q = q 0 • polarEr q := by ext m; fin_cases m <;> simp
theorem polarEr_periodic (r : ℝ) :
    polarEr (polarCoord r (2 * Real.pi)) = polarEr (polarCoord r 0) := by
  ext m; fin_cases m <;> simp [Real.cos_two_pi, Real.sin_two_pi]
theorem polarEphi_periodic (r : ℝ) :
    polarEphi (polarCoord r (2 * Real.pi)) = polarEphi (polarCoord r 0) := by
  ext m; fin_cases m <;> simp [Real.cos_two_pi, Real.sin_two_pi]
theorem inner_polarEr_self (q : R2) : ⟪polarEr q, polarEr q⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
theorem inner_polarEphi_self (q : R2) : ⟪polarEphi q, polarEphi q⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
@[simp] theorem inner_polarEr_polarEphi (q : R2) : ⟪polarEr q, polarEphi q⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring
@[simp] theorem inner_polarEphi_polarEr (q : R2) :
    ⟪polarEphi q, polarEr q⟫_ℝ = 0 := by rw [real_inner_comm, inner_polarEr_polarEphi]
private theorem cdComp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : ℝ → A} {g' : A} {q : R2} {j : Fin 2} (hg : HasDerivAt g g' (q j)) (i : Fin 2) :
    cD [i] (fun y ↦ g (y j)) q = if i = j then g' else 0 := by
  have hf := (hg.hasFDerivAt.comp q (pProj j).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ g (y j)) q = _ at hf
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hf]; fin_cases i <;> fin_cases j <;> simp [pProj]
private theorem cdSmul {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : R2 → ℝ}
    {v : R2 → A} {q : R2} (hf : DifferentiableAt ℝ f q) (hv : DifferentiableAt ℝ v q)
    (i : Fin 2) : cD [i] (fun y ↦ f y • v y) q = partialDeriv i f q • v q + f q • cD [i] v q := by
  simp only [coordinateDeriv_cons, coordinateDeriv_nil, Curvilinear.partialDeriv_eq_fderiv]
  have h : fderiv ℝ (fun y ↦ f y • v y) q = _ := (hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  simpa [add_comm] using congrArg (fun L : R2 →L[ℝ] A ↦ L (EuclideanSpace.single i 1)) h
private theorem cdEr (i : Fin 2) (q : R2) : cD [i] pEr q = if i = 1 then pEp q else 0 :=
  cdComp (j := 1) (((Real.hasDerivAt_cos (q 1)).smul_const e₀).add
    ((Real.hasDerivAt_sin (q 1)).smul_const e₁)) i
private theorem cdEphi (i : Fin 2) (q : R2) : cD [i] pEp q = if i = 1 then -pEr q else 0 :=
  cdComp (j := 1) ((((Real.hasDerivAt_sin (q 1)).neg.smul_const e₀).add
    ((Real.hasDerivAt_cos (q 1)).smul_const e₁)).congr_deriv (by
      ext m; fin_cases m <;> simp [polarEr_def])) i
@[simp] theorem coordinateDeriv_polarEr_r (q : R2) :
    coordinateDeriv [0] polarEr q = 0 := by simp [cdEr]
@[simp] theorem coordinateDeriv_polarEr_phi (q : R2) :
    coordinateDeriv [1] polarEr q = polarEphi q := by simp [cdEr]
@[simp] theorem coordinateDeriv_polarEphi_r (q : R2) :
    coordinateDeriv [0] polarEphi q = 0 := by simp [cdEphi]
@[simp] theorem coordinateDeriv_polarEphi_phi (q : R2) :
    coordinateDeriv [1] polarEphi q = -polarEr q := by simp [cdEphi]
@[simp] theorem covariantBasis_polarMap_r (q : R2) : covariantBasis polarMap 0 q = polarEr q := by
  rw [Curvilinear.covariantBasis_def, show pM = fun y ↦ y 0 • pEr y from
    funext polarMap_eq_smul_polarEr, cdSmul (dfCoord 0 q) (dEr q) 0,
    Curvilinear.partialDeriv_coord, coordinateDeriv_polarEr_r]; simp
@[simp] theorem covariantBasis_polarMap_phi (q : R2) :
    covariantBasis polarMap 1 q = q 0 • polarEphi q := by
  rw [Curvilinear.covariantBasis_def, show pM = fun y ↦ y 0 • pEr y from
    funext polarMap_eq_smul_polarEr, cdSmul (dfCoord 0 q) (dEr q) 1,
    Curvilinear.partialDeriv_coord, coordinateDeriv_polarEr_phi]; simp
theorem metricMatrix_polarMap (q : R2) : metricMatrix polarMap q = !![1, 0; 0, (q 0) ^ 2] := by
  ext a b; revert a b
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    <;> simp only [Curvilinear.metricMatrix_apply, covariantBasis_polarMap_r,
      covariantBasis_polarMap_phi, real_inner_smul_left, real_inner_smul_right,
      inner_polarEr_self, inner_polarEphi_self, inner_polarEr_polarEphi, inner_polarEphi_polarEr,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
@[simp] theorem jacobianDet_polarMap (q : R2) : jacobianDet polarMap q = q 0 := by
  have hJ (a m : Fin 2) : jacobianMatrix pM q m a = cvB a q m := (Curvilinear.covariantBasis_apply
    ((contDiff_polarMap (n := 1)).differentiable (by norm_num) q) a m).symm
  rw [Curvilinear.jacobianDet_eq_det, Matrix.det_fin_two, hJ 0 0, hJ 1 0, hJ 0 1, hJ 1 1]
  simp only [covariantBasis_polarMap_r, covariantBasis_polarMap_phi, polarEr_apply_zero,
    polarEr_apply_one, PiLp.smul_apply, smul_eq_mul, polarEphi_apply_zero, polarEphi_apply_one]
  linear_combination (q 0) * Real.cos_sq_add_sin_sq (q 1)
@[simp] theorem metricDet_polarMap (q : R2) : metricDet polarMap q = (q 0) ^ 2 := by
  rw [Curvilinear.metricDet_def, metricMatrix_polarMap, Matrix.det_fin_two]; simp
theorem volumeFactor_polarMap_eq_abs (q : R2) : volumeFactor polarMap q = |q 0| := by
  rw [Curvilinear.volumeFactor_def, metricDet_polarMap, Real.sqrt_sq_eq_abs]
theorem volumeFactor_polarMap {q : R2} (hr : 0 ≤ q 0) :
    volumeFactor polarMap q = q 0 := by rw [volumeFactor_polarMap_eq_abs, abs_of_nonneg hr]
theorem invMetricMatrix_polarMap {q : R2} (hq : q 0 ≠ 0) :
    invMetricMatrix polarMap q = !![1, 0; 0, (q 0)⁻¹ ^ 2] := by
  rw [Curvilinear.invMetricMatrix_def, metricMatrix_polarMap]; refine Matrix.inv_eq_right_inv ?_
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, sq]; field_simp [hq]
@[simp] theorem contravariantBasis_polarMap_r {q : R2} (hq : q 0 ≠ 0) :
    contravariantBasis polarMap 0 q = polarEr q := by
  rw [Curvilinear.contravariantBasis_def, Fin.sum_univ_two, invMetricMatrix_polarMap hq]; simp
@[simp] theorem contravariantBasis_polarMap_phi {q : R2} (hq : q 0 ≠ 0) :
    contravariantBasis polarMap 1 q = (q 0)⁻¹ • polarEphi q := by
  rw [Curvilinear.contravariantBasis_def, Fin.sum_univ_two, invMetricMatrix_polarMap hq]
  simp [covariantBasis_polarMap_phi, smul_smul, sq]; congr 1; field_simp [hq]
/-- Polar coordinate expansion `vec_p ψ = -i ħ (∂_r ψ e_r + r⁻¹ ∂_φ ψ e_φ)`. -/
theorem momVec_polarMap (hbar : ℝ) (ψ : R2 → ℂ) {q : R2} (hq : q 0 ≠ 0) :
    momVec hbar polarMap ψ q = (-Complex.I * (hbar : ℂ)) •
      (coordinateDeriv [0] ψ q • toComplexVec (polarEr q) +
        ((q 0 : ℂ)⁻¹ * coordinateDeriv [1] ψ q) • toComplexVec (polarEphi q)) := by
  ext m; simp [momVec_apply, Fin.sum_univ_two, hq]; ring
private theorem evPos {q : R2} (hq : 0 < q 0) :
    ∀ᶠ y in nhds q, 0 < y 0 := (isOpen_Ioi.preimage (pProj 0).continuous).mem_nhds hq
private theorem cdR_smul_Er (q : R2) : ∂₀ (fun y ↦ y 0 • pEr y) q = pEr q := by
  rw [cdSmul (dfCoord 0 q) (dEr q) 0, Curvilinear.partialDeriv_coord, coordinateDeriv_polarEr_r]
  simp
theorem coordinateDeriv_volumeFactor_smul_contravariantBasis_r {q : R2} (hq : 0 < q 0) :
    coordinateDeriv [0] (fun y ↦ volumeFactor polarMap y •
      contravariantBasis polarMap 0 y) q = polarEr q := by
  have hc : (fun y ↦ vF y • cB 0 y) =ᶠ[nhds q] fun y ↦ y 0 • pEr y := (evPos hq).mono fun y hy ↦
    by dsimp only; rw [volumeFactor_polarMap hy.le, contravariantBasis_polarMap_r hy.ne']
  rw [coordinateDeriv_congr_eventuallyEq hc, cdR_smul_Er]
theorem coordinateDeriv_volumeFactor_smul_contravariantBasis_phi {q : R2} (hq : 0 < q 0) :
    coordinateDeriv [1] (fun y ↦ volumeFactor polarMap y •
      contravariantBasis polarMap 1 y) q = -polarEr q := by
  have hc : (fun y ↦ vF y • cB 1 y) =ᶠ[nhds q] pEp := (evPos hq).mono fun y hy ↦ by
    simp [volumeFactor_polarMap hy.le, hy.ne']
  rw [coordinateDeriv_congr_eventuallyEq hc, coordinateDeriv_polarEphi_phi]
/-- Vanishing divergence sum of polar frame vectors `∂_r (r e_r) + ∂_φ e_φ = 0` everywhere on
`ℝ²`. -/
theorem div_free_polar_unit_vectors (q : R2) :
    coordinateDeriv [0] (fun y ↦ y 0 • polarEr y) q + coordinateDeriv [1] polarEphi q = 0 := by
  rw [cdR_smul_Er, coordinateDeriv_polarEphi_phi, add_neg_cancel]
/-- Vanishing frame-divergence identity in polar coordinates for `q 0 ≠ 0`. -/
theorem sum_partialDeriv_volumeFactor_smul_contravariantBasis_polarMap {q : R2} (hq : q 0 ≠ 0) :
    ∑ i : Fin 2, coordinateDeriv [i] (fun y ↦ volumeFactor polarMap y •
      contravariantBasis polarMap i y) q = 0 :=
  Curvilinear.sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero
    (contDiff_polarMap (n := 2)).contDiffAt (by simpa [jacobianDet_polarMap] using hq)

/-! ### Polar integration by parts and Hermiticity -/

/-- Open polar coordinate domain `(0, ∞) × (0, 2π)`. -/
def polarDomain : Set R2 := {q | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < 2 * Real.pi}
theorem polarDomain_def :
    polarDomain = {q : R2 | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < 2 * Real.pi} := (rfl)
@[simp] theorem mem_polarDomain_iff (q : R2) :
    q ∈ polarDomain ↔ 0 < q 0 ∧ 0 < q 1 ∧ q 1 < 2 * Real.pi := Iff.rfl
theorem isOpen_polarDomain : IsOpen polarDomain :=
  (isOpen_Ioi.preimage (pProj 0).continuous).inter
    ((isOpen_Ioi.preimage (pProj 1).continuous).inter (isOpen_Iio.preimage (pProj 1).continuous))
local notation "pDom" => polarDomain
local notation "cvL" => curvilinearVecInnerLeft polarMap polarDomain
local notation "cvR" => curvilinearVecInnerRight polarMap polarDomain
local notation "cI" => curvilinearInner polarMap polarDomain
local notation "pIoo" => Set.Ioo (0 : ℝ) (2 * Real.pi)
/-- Physical admissibility: `C¹`, `2π`-periodic in `φ`,
compactly radially supported in `(0, ∞)`. -/
def IsPolarAdmissible (ψ : R2 → ℂ) : Prop :=
  ContDiff ℝ 1 ψ ∧ (∀ r : ℝ, ψ (polarCoord r (2 * Real.pi)) = ψ (polarCoord r 0)) ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ q : R2, q 0 ∉ Set.Ioo a b → ψ q = 0
theorem IsPolarAdmissible_def (ψ : R2 → ℂ) : IsPolarAdmissible ψ ↔
    ContDiff ℝ 1 ψ ∧ (∀ r : ℝ, ψ (polarCoord r (2 * Real.pi)) = ψ (polarCoord r 0)) ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ q : R2, q 0 ∉ Set.Ioo a b → ψ q = 0 := Iff.rfl
local notation "Adm" => IsPolarAdmissible
private theorem q0C_ne {q : R2} (hq : q ∈ pDom) : (q 0 : ℂ) ≠ 0 := cNe hq.1.ne'
private theorem pIntCongr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : R2 → E}
    (h : ∀ q ∈ pDom, f q = g q) : ∫ q in pDom, f q = ∫ q in pDom, g q :=
  setIntegral_congr_fun isOpen_polarDomain.measurableSet h
private noncomputable def pEquiv : R2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
private theorem pEquiv_symm (p : ℝ × ℝ) : pEquiv.symm p = pC p.1 p.2 := by
  ext m; fin_cases m <;> simp [pEquiv, MeasurableEquiv.finTwoArrow_symm_apply]
private theorem mpEquiv : MeasurePreserving pEquiv.symm volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)).symm
private theorem pEquiv_dom : pEquiv.symm ⁻¹' pDom = Set.Ioi (0 : ℝ) ×ˢ pIoo := by
  ext ⟨r, φ⟩; simp [pEquiv_symm]
private theorem cProjC {u : R2 → R2} (hu : Continuous u) (m : Fin 2) :
    Continuous fun q ↦ (u q m : ℂ) :=
  Complex.continuous_ofReal.comp ((pProj m).continuous.comp hu)
private theorem cCoord2 : Continuous fun p : ℝ × ℝ ↦ pC p.1 p.2 :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
private theorem cont_cd1 {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {ψ : R2 → A}
    (hψ : ContDiff ℝ 1 ψ) (i : Fin 2) : Continuous (cD [i] ψ) := by
  rw [show cD [i] ψ = fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1) from
    funext fun y ↦ by rw [coordinateDeriv_cons, coordinateDeriv_nil]]
  exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
private theorem pAdm_d0 {ψ : R2 → ℂ} {a b : ℝ} (hs : ∀ q : R2, q 0 ∉ Set.Ioo a b → ψ q = 0)
    {q : R2} (hq : q 0 ∉ Set.Icc a b) (i : Fin 2) : cD [i] ψ q = 0 := by
  have ho : IsOpen {y : R2 | y 0 < a ∨ b < y 0} :=
    (isOpen_Iio.preimage (pProj 0).continuous).union (isOpen_Ioi.preimage (pProj 0).continuous)
  rw [coordinateDeriv_congr_eventuallyEq (Filter.Eventually.mono (ho.mem_nhds
    ((not_and_or.mp hq).imp not_le.mp not_le.mp)) fun y hy ↦ hs y fun ho' ↦ by
      rcases hy with hy | hy <;> linarith [ho'.1, ho'.2]) i, coordinateDeriv_const]
private theorem dOfReal (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp
private theorem dStar {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ star (f t)) (star f') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf
private theorem conj_neg_I : (starRingEnd ℂ) (-Complex.I) = Complex.I := by simp
private theorem dCoord2 {ψ : R2 → ℂ} (hψ : ContDiff ℝ 1 ψ) (r φ : ℝ) :
    HasDerivAt (fun t ↦ ψ (pC t φ)) (∂₀ ψ (pC r φ)) r ∧
      HasDerivAt (fun t ↦ ψ (pC r t)) (∂₁ ψ (pC r φ)) φ := by
  have hf := (hψ.differentiable (by norm_num) (pC r φ)).hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil]
  have h1 : HasDerivAt (fun t ↦ pC t φ) e₀ r := by
    simpa [polarCoord_def] using ((hasDerivAt_id r).smul_const e₀).add_const (φ • e₁)
  have h2 : HasDerivAt (fun t ↦ pC r t) e₁ φ := by
    rw [show pC r = fun t ↦ r • e₀ + t • e₁ from funext (polarCoord_def r)]
    simpa using ((hasDerivAt_id φ).smul_const e₁).const_add (r • e₀)
  exact ⟨hf.comp_hasDerivAt r h1, hf.comp_hasDerivAt φ h2⟩
private theorem pIndEq {E : Type*} [Zero E] (f : R2 → E) (a b : ℝ) (ha : 0 < a)
    (hs : ∀ q, q 0 ∉ Set.Icc a b → f q = 0) :
    (Set.Ioi (0 : ℝ) ×ˢ pIoo).indicator (fun p : ℝ × ℝ ↦ f (pC p.1 p.2)) =
      (Set.Icc a b ×ˢ pIoo).indicator (fun p : ℝ × ℝ ↦ f (pC p.1 p.2)) := by
  ext ⟨r, φ⟩; simp only [Set.indicator, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Icc]
  split_ifs with h1 h2 h2
  · rfl
  · exact hs _ fun hc ↦ h2 ⟨by simpa using hc, h1.2⟩
  · exact False.elim (h1 ⟨lt_of_lt_of_le ha h2.1.1, h2.2⟩)
  · rfl
private theorem pIntOn {E : Type*} [NormedAddCommGroup E] {f : R2 → E}
    (hf : Continuous f) (a b : ℝ) (ha : 0 < a) (hs : ∀ q : R2, q 0 ∉ Set.Icc a b → f q = 0) :
    IntegrableOn f pDom volume := by
  have hS : IntegrableOn (fun p : ℝ × ℝ ↦ f (pC p.1 p.2)) (Set.Ioi (0 : ℝ) ×ˢ pIoo) volume := by
    rw [← integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioo), pIndEq f a b ha hs,
      integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Ioo)]
    exact ((hf.comp cCoord2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Subset.rfl
      Set.Ioo_subset_Icc_self)
  exact (mpEquiv.integrableOn_comp_preimage pEquiv.symm.measurableEmbedding).mp <| by
    rw [pEquiv_dom]; simpa [Function.comp_def, pEquiv_symm] using hS
private theorem pIntMul {E : Type*} [NormedAddCommGroup E] {ψ : R2 → ℂ}
    (hψ : Adm ψ) (w : R2 → E) (hw : Continuous w) (f : R2 → E) (hf : ∀ q ∈ pDom, f q = w q)
    (hw0 : ∀ q, ψ q = 0 → w q = 0) : IntegrableOn f pDom volume := by
  obtain ⟨-, -, a, b, ha, -, hψs⟩ := hψ
  exact (pIntOn hw a b ha fun q hq ↦ hw0 q (hψs q fun h ↦ hq ⟨h.1.le, h.2.le⟩)).congr_fun
    (fun q hq ↦ (hf q hq).symm) isOpen_polarDomain.measurableSet
private theorem pIM {ψ : R2 → ℂ} (hψ : Adm ψ) (w : R2 → ℂ) (hw : Continuous w)
    (hw0 : ∀ q, ψ q = 0 → w q = 0) : IntegrableOn w pDom volume :=
  pIntMul hψ w hw w (fun _ _ ↦ rfl) hw0
private theorem pIntSmul {ψ : R2 → ℂ} (hψ : Adm ψ) (w : R2 → ℂ) (hw : Continuous w) {v : R2 → R2}
    (hv : Continuous v) (f : R2 → C2) (hf : ∀ q ∈ pDom, f q = w q • tCV (v q))
    (hw0 : ∀ q, ψ q = 0 → w q = 0) : IntegrableOn f pDom volume :=
  pIntMul hψ (fun q ↦ w q • tCV (v q)) (hw.fun_smul <| by simpa only [Function.comp_def,
    toComplexVecCLM_apply] using (toComplexVecCLM 2).continuous.comp hv) f hf (fun q hq ↦ by
      simp [hw0 q hq])
private theorem pRectInt {f : R2 → ℂ} (hf : Continuous f) (a b : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (pC p.1 p.2))
      (Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]; exact ((hf.comp cCoord2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
    Set.Ioc_subset_Icc_self)
private theorem pIbpProd {u u' χ dχ : R2 → ℂ} (a b : ℝ) (ha : 0 < a) (hu : Continuous u)
    (hu' : Continuous u') (hχ : Continuous χ) (hdχ : Continuous dχ)
    (hs : ∀ q, q 0 ∉ Set.Icc a b → u q = 0 ∧ u' q = 0)
    (h0 : ∫ p in Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi), u (pC p.1 p.2) * dχ (pC p.1 p.2) +
      u' (pC p.1 p.2) * χ (pC p.1 p.2) ∂(volume.prod volume) = 0) :
    ∫ q in pDom, u q * dχ q = -∫ q in pDom, u' q * χ q := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add (pIntOn (hu.fun_mul hdχ) a b ha fun q hq ↦ by simp [(hs q hq).1])
      (pIntOn (hu'.fun_mul hχ) a b ha fun q hq ↦ by simp [(hs q hq).2]),
    ← mpEquiv.setIntegral_preimage_emb pEquiv.symm.measurableEmbedding _ pDom, pEquiv_dom]
  simp only [pEquiv_symm]; rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    pIndEq (fun q ↦ u q * dχ q + u' q * χ q) a b ha fun q hq ↦ by simp [(hs q hq).1, (hs q hq).2],
    integral_indicator (measurableSet_Icc.prod measurableSet_Ioo), Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.prod_restrict]; exact h0
private theorem pIbpPhi {ψ χ : R2 → ℂ} (hψ : Adm ψ) (hχ : Adm χ) (w w' : R2 → ℂ)
    (hwc : Continuous w) (hw'c : Continuous w') (hw_p : ∀ r, w (pC r (2 * Real.pi)) = w (pC r 0))
    (hw_d : ∀ r φ, HasDerivAt (fun t ↦ w (pC r t)) (w' (pC r φ)) φ) :
    ∫ q in pDom, (w q * star (ψ q)) * ∂₁ χ q =
      -∫ q in pDom, (w q * star (∂₁ ψ q) + w' q * star (ψ q)) * χ q := by
  obtain ⟨hψ1, hψp, a, b, ha, -, hψs⟩ := hψ; obtain ⟨hχ1, hχp, -⟩ := hχ
  have := hψ1.continuous; have hχc := hχ1.continuous
  have := cont_cd1 hψ1 1; have hdχ := cont_cd1 hχ1 1
  let u : R2 → ℂ := fun q ↦ w q * star (ψ q)
  let u' : R2 → ℂ := fun q ↦ w q * star (∂₁ ψ q) + w' q * star (ψ q)
  have huc : Continuous u := by dsimp [u]; fun_prop
  have hu'c : Continuous u' := by dsimp [u']; fun_prop
  refine pIbpProd a b ha huc hu'c hχc hdχ (fun q hq ↦ by
    have h0 := hψs q fun h ↦ hq ⟨h.1.le, h.2.le⟩
    exact ⟨by simp [h0], by simp [h0, pAdm_d0 hψs hq 1]⟩) ?_
  rw [setIntegral_prod _ (pRectInt ((huc.fun_mul hdχ).fun_add (hu'c.fun_mul hχc)) a b)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
  have hp : Continuous fun φ : ℝ ↦ pC r φ := cCoord2.comp (continuous_const.prodMk continuous_id)
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := 2 * Real.pi)
    (u := fun φ ↦ u (pC r φ)) (u' := fun φ ↦ u' (pC r φ))
    (v := fun φ ↦ χ (pC r φ)) (v' := fun φ ↦ ∂₁ χ (pC r φ)) (fun φ _ ↦
      ((hw_d r φ).mul (dStar (dCoord2 hψ1 r φ).2)).congr_deriv (by dsimp only [u']; ring))
    (fun φ _ ↦ (dCoord2 hχ1 r φ).2)
    (hu'c.comp hp |>.intervalIntegrable _ _) (hdχ.comp hp |>.intervalIntegrable _ _)
  rw [show u (pC r (2 * Real.pi)) * χ (pC r (2 * Real.pi)) = u (pC r 0) * χ (pC r 0) by
    simp [u, hw_p r, hψp r, hχp r], sub_self] at hibp
  dsimp only; rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simpa only [add_comm] using hibp
private theorem pIbpR {ψ χ : R2 → ℂ} (hψ : Adm ψ) (hχ : Adm χ) (w : R2 → ℂ) (hwc : Continuous w)
    (hw_d : ∀ r φ, HasDerivAt (fun t ↦ w (pC t φ)) 0 r) :
    ∫ q in pDom, ((q 0 : ℂ) * w q * star (ψ q)) * ∂₀ χ q =
      -∫ q in pDom, ((star (ψ q) + (q 0 : ℂ) * star (∂₀ ψ q)) * w q) * χ q := by
  obtain ⟨hψ1, -, a, b, ha, hab, hψs⟩ := hψ; obtain ⟨hχ1, -⟩ := hχ
  have := hψ1.continuous; have hχc := hχ1.continuous
  have := cont_cd1 hψ1 0; have hdχ := cont_cd1 hχ1 0
  let u : R2 → ℂ := fun q ↦ (q 0 : ℂ) * w q * star (ψ q)
  let u' : R2 → ℂ := fun q ↦ (star (ψ q) + (q 0 : ℂ) * star (∂₀ ψ q)) * w q
  have huc : Continuous u := by dsimp [u]; fun_prop
  have hu'c : Continuous u' := by dsimp [u']; fun_prop
  refine pIbpProd a b ha huc hu'c hχc hdχ (fun q hq ↦ by
    have h0 := hψs q fun h ↦ hq ⟨h.1.le, h.2.le⟩
    exact ⟨by simp [h0], by simp [h0, pAdm_d0 hψs hq 0]⟩) ?_
  rw [← Measure.prod_restrict, integral_prod_symm _ (by
    rw [Measure.prod_restrict]; exact pRectInt ((huc.fun_mul hdχ).fun_add (hu'c.fun_mul hχc)) a b)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun φ _ ↦ ?_
  have hp : Continuous fun r : ℝ ↦ pC r φ := cCoord2.comp (continuous_id.prodMk continuous_const)
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := a) (b := b)
    (u := fun r ↦ u (pC r φ)) (u' := fun r ↦ u' (pC r φ))
    (v := fun r ↦ χ (pC r φ)) (v' := fun r ↦ ∂₀ χ (pC r φ)) (fun r _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w (pC t φ) * star (ψ (pC t φ))) (u' (pC r φ))
          r := (((dOfReal r).mul (hw_d r φ)).mul (dStar (dCoord2 hψ1 r φ).1)).congr_deriv
            (by dsimp only [u']; simp; ring)
      simpa [u] using hd) (fun r _ ↦ (dCoord2 hχ1 r φ).1)
    (hu'c.comp hp |>.intervalIntegrable a b) (hdχ.comp hp |>.intervalIntegrable a b)
  rw [show u (pC b φ) * χ (pC b φ) - u (pC a φ) * χ (pC a φ) = 0 by
    simp [u, hψs (pC b φ) (by simp), hψs (pC a φ) (by simp)]] at hibp
  dsimp only; rw [← intervalIntegral.integral_of_le hab.le]; simpa only [add_comm] using hibp
private noncomputable def pBreak (hbar s : ℝ) (f : R2 → ℂ) (q : R2) : C2 :=
  (-Complex.I * (hbar : ℂ) * (q 0 : ℂ)⁻¹ * (s : ℂ)) • (f q • tCV (pEr q))
private theorem pBreak_1 (hbar : ℝ) (f : R2 → ℂ) : pBreak hbar 1 f = fun q ↦
    (-Complex.I * (hbar : ℂ) * (q 0 : ℂ)⁻¹) • (f q • tCV (pEr q)) := by funext q; simp [pBreak]
private theorem pBreak_n1 (hbar : ℝ) (f : R2 → ℂ) : pBreak hbar (-1) f = fun q ↦
    (-Complex.I * (hbar : ℂ) * (q 0 : ℂ)⁻¹) • (f q • (-tCV (pEr q))) := by
  funext q; ext m; simp [pBreak]
private theorem pEr_r0 (r φ : ℝ) : pEr (pC r φ) = pEr (pC 0 φ) := by
  ext m; fin_cases m <;> simp
private theorem pMomL (hbar : ℝ) {ψ χ : R2 → ℂ} (hψ : Adm ψ) (hχ1 : ContDiff ℝ 1 χ) (i : Fin 2) :
    IntegrableOn (fun q ↦ ((vF q : ℂ) * star (ψ q)) • nMV hbar pM i χ q) pDom volume := by
  have := hψ.1.continuous; have := cont_cd1 hχ1 0; have := cont_cd1 hχ1 1; fin_cases i
  · exact pIntSmul hψ (fun q ↦ -Complex.I * (hbar : ℂ) * (q 0 : ℂ) * star (ψ q) * ∂₀ χ q)
      (by fun_prop) cEr _ (fun q hq ↦ by
        ext m; simp [volumeFactor_polarMap hq.1.le, hq.1.ne']; ring) (fun _ h ↦ by simp [h])
  · exact pIntSmul hψ (fun q ↦ -Complex.I * (hbar : ℂ) * star (ψ q) * ∂₁ χ q) (by fun_prop) cEp _
      (fun q hq ↦ by
        ext m; simp [volumeFactor_polarMap hq.1.le, hq.1.ne']; field_simp [q0C_ne hq])
      (fun _ h ↦ by simp [h])
private theorem pMomR (hbar : ℝ) {ψ χ : R2 → ℂ} (hψ1 : ContDiff ℝ 1 ψ) (hχ : Adm χ) (i : Fin 2) :
    IntegrableOn (fun q ↦ ((vF q : ℂ) * χ q) • conjVec (nMV hbar pM i ψ q)) pDom volume := by
  have := hχ.1.continuous; have := cont_cd1 hψ1 0; have := cont_cd1 hψ1 1; fin_cases i
  · exact pIntSmul hχ (fun q ↦ Complex.I * (hbar : ℂ) * (q 0 : ℂ) * star (∂₀ ψ q) * χ q)
      (by fun_prop) cEr _ (fun q hq ↦ by
        ext m; simp [volumeFactor_polarMap hq.1.le, hq.1.ne']; ring) (fun _ h ↦ by simp [h])
  · exact pIntSmul hχ (fun q ↦ Complex.I * (hbar : ℂ) * star (∂₁ ψ q) * χ q) (by fun_prop) cEp _
      (fun q hq ↦ by
        ext m; simp [volumeFactor_polarMap hq.1.le, hq.1.ne']; field_simp [q0C_ne hq])
      (fun _ h ↦ by simp [h])
private theorem pBrkR (hbar : ℝ) {ψ χ : R2 → ℂ} (hψ : Adm ψ) (hχc : Continuous χ) (s : ℝ) :
    IntegrableOn (fun q ↦ ((vF q : ℂ) * χ q) • conjVec (pBreak hbar s ψ q)) pDom volume := by
  have := hψ.1.continuous
  refine pIntSmul hψ (fun q ↦ Complex.I * (hbar : ℂ) * (s : ℂ) * star (ψ q) * χ q) (by fun_prop)
    cEr _ (fun q hq ↦ by
      ext m; simp [pBreak, volumeFactor_polarMap hq.1.le]; field_simp [q0C_ne hq])
    (fun _ h ↦ by simp [h])
private theorem pVecComb (hbar : ℝ) {ψ χ : R2 → ℂ} (hψ : Adm ψ) (hχ : Adm χ) (i : Fin 2) (s : ℝ)
    (hm : ∀ m : Fin 2, (∫ q in pDom, (vF q : ℂ) * star (ψ q) * nMV hbar pM i χ q m) =
      ∫ q in pDom, (vF q : ℂ) * star ((nMV hbar pM i ψ q + pBreak hbar s ψ q) m) * χ q) :
    cvL ψ (nMV hbar pM i χ) = cvR (nMV hbar pM i ψ) χ + cvR (pBreak hbar s ψ) χ := by
  have hf := pMomR hbar hψ.1 hχ i; have hg := pBrkR hbar hψ hχ.1.continuous s
  have heq : cvR (nMV hbar pM i ψ) χ + cvR (pBreak hbar s ψ) χ =
      cvR (fun q ↦ nMV hbar pM i ψ q + pBreak hbar s ψ q) χ := by
    simp only [curvilinearVecInnerRight_def, ← integral_add hf hg]
    exact pIntCongr fun q _ ↦ by simp [conjVec_add, smul_add]
  ext m; rw [curvilinearVecInnerLeft_apply (pMomL hbar hψ hχ.1 i) m, heq,
    curvilinearVecInnerRight_apply ((hf.add hg).congr_fun (fun q _ ↦ by
      simp [conjVec_add, smul_add]) isOpen_polarDomain.measurableSet) m, hm m]
/-- Integration-by-parts identity for the naive azimuthal momentum component in polar
coordinates, expressed in unit vectors. -/
theorem naiveMomVecComp_polar_phi_ibp_unit (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (naiveMomVecComp hbar polarMap 1 χ) =
      curvilinearVecInnerRight polarMap polarDomain (naiveMomVecComp hbar polarMap 1 ψ) χ +
        curvilinearVecInnerRight polarMap polarDomain (fun q ↦
          (-Complex.I * (hbar : ℂ) * (q 0 : ℂ)⁻¹) • (ψ q • (-toComplexVec (polarEr q)))) χ := by
  rw [← pBreak_n1]; refine pVecComb hbar hψ hχ 1 (-1) fun m ↦ ?_
  let c0 : ℂ := -Complex.I * (hbar : ℂ)
  have hdE (r φ : ℝ) : HasDerivAt (fun t ↦ (pEp (pC r t) m : ℂ)) (-(pEr (pC r φ) m : ℂ)) φ := by
    fin_cases m
    · simpa [polarEphi_apply_zero, polarEr_apply_zero] using
        (Real.hasDerivAt_sin φ).neg.ofReal_comp
    · simpa [polarEphi_apply_one, polarEr_apply_one] using (Real.hasDerivAt_cos φ).ofReal_comp
  have hibp := pIbpPhi hψ hχ (fun q ↦ c0 * (pEp q m : ℂ)) (fun q ↦ c0 * -(pEr q m : ℂ))
    (continuous_const.fun_mul (cProjC cEp m)) (continuous_const.fun_mul (cProjC cEr m).neg)
    (fun r ↦ by simp [polarEphi_periodic r]) (fun r φ ↦ by simpa using (hdE r φ).const_mul c0)
  rw [pIntCongr (g := fun q ↦ (c0 * (pEp q m : ℂ) * star (ψ q)) * ∂₁ χ q) fun q hq ↦ by
      simp [c0, volumeFactor_polarMap hq.1.le, hq.1.ne']; field_simp [q0C_ne hq],
    hibp, ← integral_neg]
  refine pIntCongr fun q hq ↦ ?_
  simp [pBreak, hq.1.ne', volumeFactor_polarMap hq.1.le, c0]; field_simp [q0C_ne hq]; ring
/-- Integration-by-parts identity for `naiveMomVecComp hbar polarMap 1`, isolating the
frame-divergence obstruction to Hermiticity. -/
theorem naiveMomVecComp_polar_phi_ibp (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (naiveMomVecComp hbar polarMap 1 χ) =
      curvilinearVecInnerRight polarMap polarDomain (naiveMomVecComp hbar polarMap 1 ψ) χ +
        curvilinearVecInnerRight polarMap polarDomain (fun q ↦ (-Complex.I * (hbar : ℂ)) •
          (ψ q • toComplexVec ((volumeFactor polarMap q)⁻¹ • coordinateDeriv [1] (fun y ↦
            volumeFactor polarMap y • contravariantBasis polarMap 1 y) q))) χ := by
  rw [naiveMomVecComp_polar_phi_ibp_unit hbar hψ hχ]; simp only [curvilinearVecInnerRight_def]
  refine congrArg (_ + ·) (pIntCongr fun q hq ↦ ?_)
  rw [coordinateDeriv_volumeFactor_smul_contravariantBasis_phi hq.1,
    volumeFactor_polarMap hq.1.le]; congr 1; ext m; simp; ring
/-- Diagonal (`ψ = χ`) integration-by-parts specialization for `naiveMomVecComp hbar polarMap
1`. -/
theorem naiveMomVecComp_polar_phi_diag (hbar : ℝ) {ψ : R2 → ℂ} (hψ : IsPolarAdmissible ψ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (naiveMomVecComp hbar polarMap 1 ψ) =
      curvilinearVecInnerRight polarMap polarDomain (naiveMomVecComp hbar polarMap 1 ψ) ψ +
        curvilinearVecInnerRight polarMap polarDomain (fun q ↦
          (-Complex.I * (hbar : ℂ) * (q 0 : ℂ)⁻¹) • (ψ q • (-toComplexVec (polarEr q)))) ψ :=
  naiveMomVecComp_polar_phi_ibp_unit hbar hψ hψ
/-- Integration-by-parts identity for the naive radial momentum component in polar coordinates,
expressed in unit vectors. -/
theorem naiveMomVecComp_polar_r_ibp_unit (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (naiveMomVecComp hbar polarMap 0 χ) =
      curvilinearVecInnerRight polarMap polarDomain (naiveMomVecComp hbar polarMap 0 ψ) χ +
        curvilinearVecInnerRight polarMap polarDomain (fun q ↦
          (-Complex.I * (hbar : ℂ) * (q 0 : ℂ)⁻¹) • (ψ q • toComplexVec (polarEr q))) χ := by
  rw [← pBreak_1]; refine pVecComb hbar hψ hχ 0 1 fun m ↦ ?_
  let c0 : ℂ := -Complex.I * (hbar : ℂ)
  have hibp := pIbpR hψ hχ (fun q ↦ c0 * (pEr q m : ℂ)) (continuous_const.fun_mul (cProjC cEr m))
    fun r φ ↦ by simpa [pEr_r0] using hasDerivAt_const r (c0 * (pEr (pC 0 φ) m : ℂ))
  rw [pIntCongr (g := fun q ↦ ((q 0 : ℂ) * (c0 * (pEr q m : ℂ)) * star (ψ q)) * ∂₀ χ q)
      (fun q hq ↦ by simp only [c0, volumeFactor_polarMap hq.1.le, naiveMomVecComp_apply,
        contravariantBasis_polarMap_r hq.1.ne']; ring), hibp, ← integral_neg]
  refine pIntCongr fun q hq ↦ ?_
  simp only [pBreak, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, star_add, star_mul', star_inv₀,
    naiveMomVecComp_apply, contravariantBasis_polarMap_r hq.1.ne', volumeFactor_polarMap hq.1.le,
    toComplexVec_apply, Complex.star_def, conj_neg_I, Complex.conj_ofReal, Complex.ofReal_one,
    map_one, c0]; field_simp [q0C_ne hq]; ring
/-- Integration-by-parts identity for `naiveMomVecComp hbar polarMap 0`, isolating the
frame-divergence obstruction to Hermiticity. -/
theorem naiveMomVecComp_polar_r_ibp (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (naiveMomVecComp hbar polarMap 0 χ) =
      curvilinearVecInnerRight polarMap polarDomain (naiveMomVecComp hbar polarMap 0 ψ) χ +
        curvilinearVecInnerRight polarMap polarDomain (fun q ↦ (-Complex.I * (hbar : ℂ)) •
          (ψ q • toComplexVec ((volumeFactor polarMap q)⁻¹ • coordinateDeriv [0] (fun y ↦
            volumeFactor polarMap y • contravariantBasis polarMap 0 y) q))) χ := by
  rw [naiveMomVecComp_polar_r_ibp_unit hbar hψ hχ]; simp only [curvilinearVecInnerRight_def]
  refine congrArg (_ + ·) (pIntCongr fun q hq ↦ ?_)
  rw [coordinateDeriv_volumeFactor_smul_contravariantBasis_r hq.1, volumeFactor_polarMap hq.1.le]
  congr 1; ext m; simp; ring
/-- Radial naive scalar momentum `-i ħ ∂_r` fails Hermiticity with breaking term `-i ħ / r`. -/
theorem naiveScalarMom_polar_r_ibp (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearInner polarMap polarDomain ψ (naiveScalarMom hbar 0 χ) =
      curvilinearInner polarMap polarDomain (naiveScalarMom hbar 0 ψ) χ +
        curvilinearInner polarMap polarDomain
          (fun q ↦ (-Complex.I * (hbar : ℂ) * (q 0 : ℂ)⁻¹) * ψ q) χ := by
  let c0 : ℂ := -Complex.I * (hbar : ℂ); let c1 : ℂ := Complex.I * (hbar : ℂ)
  have := hψ.1.continuous; have := hχ.1.continuous; have := cont_cd1 hψ.1 0
  have hibp := pIbpR hψ hχ (fun _ ↦ c0) continuous_const fun r _ ↦ hasDerivAt_const r c0
  have hi1 := pIM hχ (fun q ↦ c1 * (q 0 : ℂ) * star (∂₀ ψ q) * χ q) (by fun_prop)
    (fun _ h ↦ by simp [h])
  have hi2 := pIM hχ (fun q ↦ c1 * star (ψ q) * χ q) (by fun_prop) (fun _ h ↦ by simp [h])
  simp only [curvilinearInner_def, naiveScalarMom_def]
  rw [pIntCongr (g := fun q ↦ ((q 0 : ℂ) * c0 * star (ψ q)) * ∂₀ χ q) fun q hq ↦ by
      rw [volumeFactor_polarMap hq.1.le]; ring, hibp, ← integral_neg,
    pIntCongr (g := fun q ↦ c1 * (q 0 : ℂ) * star (∂₀ ψ q) * χ q + c1 * star (ψ q) * χ q)
      fun _ _ ↦ by simp only [c0, c1]; ring, integral_add hi1 hi2]
  congr 1 <;> refine pIntCongr fun q hq ↦ ?_ <;> rw [volumeFactor_polarMap hq.1.le]
  · simp [c1]; ring
  · simp [c1]; field_simp [q0C_ne hq]
/-- Azimuthal naive scalar momentum `-i ħ ∂_φ` IS Hermitian on `polarDomain`. -/
theorem naiveScalarMom_polar_phi_hermitian (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearInner polarMap polarDomain ψ (naiveScalarMom hbar 1 χ) =
      curvilinearInner polarMap polarDomain (naiveScalarMom hbar 1 ψ) χ := by
  let c0 : ℂ := -Complex.I * (hbar : ℂ)
  have hibp := pIbpPhi hψ hχ (fun q ↦ c0 * (q 0 : ℂ)) (fun _ ↦ 0) (by fun_prop) continuous_const
    (fun _ ↦ by simp) (fun r _ ↦ by simpa using hasDerivAt_const _ (c0 * (r : ℂ)))
  simp only [curvilinearInner_def, naiveScalarMom_def]
  rw [pIntCongr (g := fun q ↦ (c0 * (q 0 : ℂ) * star (ψ q)) * ∂₁ χ q) fun q hq ↦ by
      rw [volumeFactor_polarMap hq.1.le]; ring, hibp, ← integral_neg]
  refine pIntCongr fun q hq ↦ ?_; rw [volumeFactor_polarMap hq.1.le]; simp [c0]; ring
/-- Hermiticity of the full polar momentum operator `momVec hbar polarMap`. -/
theorem momVec_polar_hermitian (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (momVec hbar polarMap χ) =
      curvilinearVecInnerRight polarMap polarDomain (momVec hbar polarMap ψ) χ := by
  have hB := pBrkR hbar hψ hχ.1.continuous 1
  have hL : cvL ψ (momVec hbar pM χ) = cvL ψ (nMV hbar pM 0 χ) + cvL ψ (nMV hbar pM 1 χ) := by
    simp only [curvilinearVecInnerLeft_def, momVec_def, Fin.sum_univ_two, smul_add]
    exact integral_add (pMomL hbar hψ hχ.1 0) (pMomL hbar hψ hχ.1 1)
  have hR : cvR (momVec hbar pM ψ) χ = cvR (nMV hbar pM 0 ψ) χ + cvR (nMV hbar pM 1 ψ) χ := by
    simp only [curvilinearVecInnerRight_def, momVec_def, Fin.sum_univ_two, conjVec_add, smul_add]
    exact integral_add (pMomR hbar hψ.1 hχ 0) (pMomR hbar hψ.1 hχ 1)
  have hc : cvR (pBreak hbar 1 ψ) χ + cvR (pBreak hbar (-1) ψ) χ = 0 := by
    simp only [curvilinearVecInnerRight_def]
    rw [show (fun q ↦ ((vF q : ℂ) * χ q) • conjVec (pBreak hbar (-1) ψ q)) =
      -(fun q ↦ ((vF q : ℂ) * χ q) • conjVec (pBreak hbar 1 ψ q)) from
      funext fun q ↦ by ext m; simp [pBreak], ← integral_add hB hB.neg]; simp
  have h1 := naiveMomVecComp_polar_r_ibp_unit hbar hψ hχ
  have h2 := naiveMomVecComp_polar_phi_ibp_unit hbar hψ hχ
  rw [← pBreak_1] at h1; rw [← pBreak_n1] at h2
  rw [hL, h1, h2, hR, add_add_add_comm, hc, add_zero]
private noncomputable def bR : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
private noncomputable def bPhi : ContDiffBump (Real.pi / 2) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
private noncomputable def ψ₀ (q : R2) : ℂ := ((bR (q 0) * bPhi (q 1) : ℝ) : ℂ)
private theorem bR_z {x : ℝ} (hx : x ∉ Set.Ioo 1 2) : bR x = 0 := bR.zero_of_le_dist <| by
  dsimp only [bR]; rw [Real.dist_eq]; rcases not_and_or.mp hx with h | h
  · exact le_trans (by linarith [not_lt.mp h]) (neg_le_abs _)
  · exact le_trans (by linarith [not_lt.mp h]) (le_abs_self _)
private theorem ψ₀Adm : Adm ψ₀ := by
  refine ⟨Complex.ofRealCLM.contDiff.comp ((bR.contDiff.comp (cdCoord 0)).mul
      (bPhi.contDiff.comp (cdCoord 1))), fun r ↦ ?_, 1, 2, by norm_num, by norm_num,
    fun q hq ↦ by simp [ψ₀, bR_z hq]⟩
  have hb (x : ℝ) (h : 1 / 2 ≤ |x - Real.pi / 2|) : bPhi x = 0 :=
    bPhi.zero_of_le_dist (by simpa [bPhi, Real.dist_eq] using h)
  simp [ψ₀, hb 0 (le_trans (by linarith [Real.two_le_pi]) (neg_le_abs _)),
    hb (2 * Real.pi) (le_trans (by linarith [Real.two_le_pi]) (le_abs_self _))]
private theorem ptNZ {c : ℂ} (hc : c ≠ 0) (w : R2 → ℝ) (hwc : Continuous w)
    (hwnn : ∀ q, bPhi (q 1) ≠ 0 → 0 ≤ w q) (hwpos : 0 < w (pC (3 / 2) (Real.pi / 2)))
    (f : R2 → ℂ) (hf : ∀ q ∈ pDom, f q = c * ((w q * (bR (q 0) * bPhi (q 1)) ^ 2 : ℝ) : ℂ)) :
    ∫ q in pDom, f q ≠ 0 := by
  let g : R2 → ℝ := fun q ↦ w q * (bR (q 0) * bPhi (q 1)) ^ 2
  have hgc : Continuous g := hwc.fun_mul (((bR.continuous.comp (pProj 0).continuous).fun_mul
    (bPhi.continuous.comp (pProj 1).continuous)).pow 2)
  have hi := pIntOn hgc 1 2 (by norm_num) fun q hq ↦ by simp [g, bR_z fun h ↦ hq ⟨h.1.le, h.2.le⟩]
  have hpos : 0 < ∫ q in pDom, g q := (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun q ↦ by
      by_cases h0 : bPhi (q 1) = 0
      · simp [g, h0]
      · exact mul_nonneg (hwnn q h0) (sq_nonneg _)) hi).mpr <|
    (hgc.isOpen_support.inter isOpen_polarDomain).measure_pos volume ⟨pC (3 / 2) (Real.pi / 2),
      ⟨by have h1 : bR (3 / 2) = 1 := bR.one_of_mem_closedBall (by simp [bR])
          have h2 : bPhi (Real.pi / 2) = 1 := bPhi.one_of_mem_closedBall (by simp [bPhi])
          simp [g, h1, h2, hwpos.ne'],
        by simp only [mem_polarDomain_iff, polarCoord_apply_zero, polarCoord_apply_one]
           exact ⟨by norm_num, by positivity, by linarith [Real.two_le_pi]⟩⟩⟩
  rw [pIntCongr hf, integral_const_mul, show (∫ q in pDom, ((g q : ℝ) : ℂ)) =
    Complex.ofRealCLM (∫ q in pDom, g q) from Complex.ofRealCLM.integral_comp_comm hi]
  exact mul_ne_zero hc (cNe hpos.ne')
/-- Witness of non-Hermiticity of the naive scalar radial momentum `-i ħ ∂_r` for `hbar ≠ 0`. -/
theorem naiveScalarMom_polar_r_not_hermitian {hbar : ℝ} (hh : hbar ≠ 0) :
    ∃ ψ : R2 → ℂ, IsPolarAdmissible ψ ∧
      curvilinearInner polarMap polarDomain ψ (naiveScalarMom hbar 0 ψ) ≠
        curvilinearInner polarMap polarDomain (naiveScalarMom hbar 0 ψ) ψ := by
  refine ⟨ψ₀, ψ₀Adm, fun heq ↦ ?_⟩
  have hibp := naiveScalarMom_polar_r_ibp hbar ψ₀Adm ψ₀Adm
  rw [heq, left_eq_add, curvilinearInner_def] at hibp
  refine ptNZ (mul_ne_zero Complex.I_ne_zero (cNe hh)) (fun _ ↦ 1) continuous_const
    (fun _ _ ↦ zero_le_one) one_pos _ (fun q hq ↦ ?_) hibp
  rw [volumeFactor_polarMap hq.1.le]; simp [ψ₀]; field_simp [q0C_ne hq]
private theorem pBrkNe {hbar : ℝ} (hh : hbar ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    cvR (pBreak hbar s ψ₀) ψ₀ ≠ 0 := by
  intro hzero; have h1 := congrArg (fun v : C2 ↦ v 1) hzero
  rw [curvilinearVecInnerRight_apply (pBrkR hbar ψ₀Adm ψ₀Adm.1.continuous s) 1,
    PiLp.zero_apply] at h1
  refine ptNZ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (cNe hh)) (cNe hs))
    (fun q ↦ Real.sin (q 1)) (by fun_prop) (fun q hq ↦ by
      have hm : q 1 ∈ Metric.ball (Real.pi / 2) bPhi.rOut := by rw [← bPhi.support_eq]; exact hq
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm; change -(1 / 2 : ℝ) < _ ∧ _ < 1 / 2 at hm
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.two_le_pi])
        (by linarith [Real.two_le_pi])).le) (by simp [Real.sin_pi_div_two]) _ (fun q hq ↦ ?_) h1
  rw [volumeFactor_polarMap hq.1.le]; simp only [pBreak, PiLp.smul_apply, smul_eq_mul,
    toComplexVec_apply, polarEr_apply_one, ψ₀, star_mul', star_inv₀, Complex.star_def, conj_neg_I,
    Complex.conj_ofReal]; push_cast; field_simp [q0C_ne hq]
/-- Witness of non-Hermiticity of the naive radial vector momentum `vec_p_r` for `hbar ≠ 0`. -/
theorem naiveMomVecComp_polar_r_not_hermitian {hbar : ℝ} (hh : hbar ≠ 0) :
    ∃ ψ : R2 → ℂ, IsPolarAdmissible ψ ∧
      curvilinearVecInnerLeft polarMap polarDomain ψ (naiveMomVecComp hbar polarMap 0 ψ) ≠
        curvilinearVecInnerRight polarMap polarDomain (naiveMomVecComp hbar polarMap 0 ψ) ψ := by
  refine ⟨ψ₀, ψ₀Adm, fun heq ↦ ?_⟩
  have hibp := naiveMomVecComp_polar_r_ibp_unit hbar ψ₀Adm ψ₀Adm
  rw [heq, left_eq_add, ← pBreak_1] at hibp; exact pBrkNe hh one_ne_zero hibp
/-- Witness of non-Hermiticity of the naive azimuthal vector momentum `vec_p_φ` for `hbar ≠ 0`. -/
theorem naiveMomVecComp_polar_phi_not_hermitian {hbar : ℝ} (hh : hbar ≠ 0) :
    ∃ ψ : R2 → ℂ, IsPolarAdmissible ψ ∧
      curvilinearVecInnerLeft polarMap polarDomain ψ (naiveMomVecComp hbar polarMap 1 ψ) ≠
        curvilinearVecInnerRight polarMap polarDomain (naiveMomVecComp hbar polarMap 1 ψ) ψ := by
  refine ⟨ψ₀, ψ₀Adm, fun heq ↦ ?_⟩
  have hibp := naiveMomVecComp_polar_phi_diag hbar ψ₀Adm
  rw [heq, left_eq_add, ← pBreak_n1] at hibp; exact pBrkNe hh (neg_ne_zero.mpr one_ne_zero) hibp

/-! ### Polar Laplacian, Heisenberg equation (App. A.1), and canonical components -/

private theorem d2Mul {f g : R2 → ℂ} {q : R2} (hf : ContDiffAt ℝ 2 f q)
    (hg : ContDiffAt ℝ 2 g q) (i : Fin 2) : cD [i] (cD [i] (fun y ↦ f y * g y)) q =
      cD [i] (cD [i] f) q * g q + 2 * cD [i] f q * cD [i] g q + f q * cD [i] (cD [i] g) q := by
  have hev : cD [i] (fun y ↦ f y * g y) =ᶠ[nhds q] fun y ↦ cD [i] f y * g y + f y * cD [i] g y := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact coordinateDeriv_mul_complex (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num)) i
  have hf0 := hf.differentiableAt (by norm_num); have hg0 := hg.differentiableAt (by norm_num)
  have hf1 := differentiableAt_coordinateDeriv hf i
  have hg1 := differentiableAt_coordinateDeriv hg i
  rw [coordinateDeriv_congr_eventuallyEq hev i, coordinateDeriv_add (hf1.fun_mul hg0)
    (hf0.fun_mul hg1) i, coordinateDeriv_mul_complex hf1 hg0 i,
    coordinateDeriv_mul_complex hf0 hg1 i]; ring
private theorem dCoordC (a : Fin 2) (q : R2) : DifferentiableAt ℝ (fun y : R2 ↦ (y a : ℂ)) q :=
  Complex.ofRealCLM.differentiableAt.comp q (dfCoord a q)
private theorem dInv0 {q : R2} (hq : q 0 ≠ 0) : DifferentiableAt ℝ (fun y : R2 ↦ (y 0 : ℂ)⁻¹) q :=
  (dCoordC 0 q).inv (cNe hq)
private theorem dVecC {v : R2 → R2} {q : R2} (hv : DifferentiableAt ℝ v q) (m : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ (v y m : ℂ)) q :=
  Complex.ofRealCLM.differentiableAt.comp q ((pProj m).differentiableAt.comp q hv)
private theorem cdCoordC (a b : Fin 2) (q : R2) :
    cD [b] (fun y ↦ (y a : ℂ)) q = if b = a then 1 else 0 := cdComp (dOfReal (q a)) b
private theorem cdInv0Phi {q : R2} (hq : q 0 ≠ 0) : ∂₁ (fun y ↦ (y 0 : ℂ)⁻¹) q = 0 := by
  simpa using cdComp ((dOfReal (q 0)).inv (cNe hq)) 1
private theorem cdVecC {v : R2 → R2} {q : R2} (hv : DifferentiableAt ℝ v q) (m i : Fin 2) :
    cD [i] (fun y ↦ (v y m : ℂ)) q = (cD [i] v q m : ℂ) := by
  rw [show (fun y ↦ (v y m : ℂ)) = fun y ↦ tCV (v y) m from
      funext fun y ↦ (toComplexVec_apply (v y) m).symm,
    ← coordinateDeriv_vecC_apply (differentiableAt_toComplexVec hv) i m,
    coordinateDeriv_toComplexVec hv i, toComplexVec_apply]
private theorem cdAtMapC {n : WithTop ℕ∞} (m : Fin 2) (q : R2) :
    ContDiffAt ℝ n (fun y ↦ (pM y m : ℂ)) q := Complex.ofRealCLM.contDiff.contDiffAt.comp q
  ((pProj m).contDiff.contDiffAt.comp q contDiff_polarMap.contDiffAt)
private theorem cdMapC (m i : Fin 2) (q : R2) : cD [i] (fun y ↦ (pM y m : ℂ)) q =
    if i = 0 then (pEr q m : ℂ) else (q 0 : ℂ) * (pEp q m : ℂ) := by
  rw [cdVecC ((contDiff_polarMap (n := 1)).differentiable (by norm_num) q),
    ← Curvilinear.covariantBasis_def]; fin_cases i <;> simp
private theorem cd2MapC (m i : Fin 2) (q : R2) :
    cD [i] (cD [i] (fun y ↦ (pM y m : ℂ))) q = if i = 0 then 0 else -(q 0 : ℂ) * (pEr q m : ℂ) := by
  rw [show cD [i] (fun y ↦ (pM y m : ℂ)) = fun y ↦ if i = 0 then (pEr y m : ℂ) else
    (y 0 : ℂ) * (pEp y m : ℂ) from funext fun y ↦ cdMapC m i y]; fin_cases i
  · simp [cdVecC (dEr q)]
  · change ∂₁ (fun y ↦ (y 0 : ℂ) * (pEp y m : ℂ)) q = -(q 0 : ℂ) * (pEr q m : ℂ)
    rw [coordinateDeriv_mul_complex (dCoordC 0 q) (dVecC (dEphi q) m) 1,
      cdCoordC, cdVecC (dEphi q)]; simp
private theorem cs1 (x : ℝ) : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq x
/-- Polar Laplace--Beltrami operator `Δ ψ = r⁻¹ ∂_r (r ∂_r ψ) + r⁻² ∂_φ² ψ`. -/
theorem laplaceBeltramiCoord_polarMap {ψ : R2 → ℂ} {q : R2}
    (hq : 0 < q 0) (hψ : ContDiffAt ℝ 2 ψ q) : laplaceBeltramiCoord polarMap ψ q =
      ((q 0)⁻¹ : ℂ) * coordinateDeriv [0] (fun y ↦ (y 0 : ℂ) * coordinateDeriv [0] ψ y) q +
        ((q 0 ^ 2)⁻¹ : ℂ) * coordinateDeriv [1] (coordinateDeriv [1] ψ) q := by
  have h0 : (fun y ↦ (vF y : ℂ) * ∑ j : Fin 2, (iMM y 0 j : ℂ) * cD [j] ψ y) =ᶠ[nhds q]
      fun y ↦ (y 0 : ℂ) * ∂₀ ψ y := (evPos hq).mono fun y hy ↦ by
    simp [volumeFactor_polarMap hy.le, invMetricMatrix_polarMap hy.ne']
  have h1 : (fun y ↦ (vF y : ℂ) * ∑ j : Fin 2, (iMM y 1 j : ℂ) * cD [j] ψ y) =ᶠ[nhds q]
      fun y ↦ (y 0 : ℂ)⁻¹ * ∂₁ ψ y := (evPos hq).mono fun y hy ↦ by
    simp [volumeFactor_polarMap hy.le, invMetricMatrix_polarMap hy.ne', Fin.sum_univ_two, sq]
    field_simp [cNe hy.ne']
  rw [laplaceBeltramiCoord_def, volumeFactor_polarMap hq.le, Fin.sum_univ_two,
    coordinateDeriv_congr_eventuallyEq h0 0, coordinateDeriv_congr_eventuallyEq h1 1,
    coordinateDeriv_mul_complex (dInv0 hq.ne') (differentiableAt_coordinateDeriv hψ 1) 1,
    cdInv0Phi hq.ne']; push_cast; ring
/-- Expanded polar Laplacian `Δ ψ = ∂_r² ψ + r⁻¹ ∂_r ψ + r⁻² ∂_φ² ψ`. -/
theorem laplaceBeltramiCoord_polarMap_expanded {ψ : R2 → ℂ} {q : R2}
    (hq : 0 < q 0) (hψ : ContDiffAt ℝ 2 ψ q) : laplaceBeltramiCoord polarMap ψ q =
      coordinateDeriv [0] (coordinateDeriv [0] ψ) q + ((q 0)⁻¹ : ℂ) * coordinateDeriv [0] ψ q +
        ((q 0 ^ 2)⁻¹ : ℂ) * coordinateDeriv [1] (coordinateDeriv [1] ψ) q := by
  rw [laplaceBeltramiCoord_polarMap hq hψ, coordinateDeriv_mul_complex (dCoordC 0 q)
    (differentiableAt_coordinateDeriv hψ 0) 0, cdCoordC]; simp; field_simp [cNe hq.ne']; ring
/-- First commutator piece `A = (i ħ / 2) [r e_r, ∂_r²] ψ` in the polar Heisenberg velocity
decomposition. -/
noncomputable def heisenbergPolarA (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) : C2 :=
  (Complex.I * (hbar : ℂ) / 2) • vecScalarComm (posVecMul polarMap) (fun f ↦ ∂₀ (∂₀ f)) ψ q
theorem heisenbergPolarA_def (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) :
    heisenbergPolarA hbar ψ q = (Complex.I * (hbar : ℂ) / 2) • vecScalarComm (posVecMul polarMap)
      (fun f ↦ coordinateDeriv [0] (coordinateDeriv [0] f)) ψ q := (rfl)
@[simp] theorem heisenbergPolarA_apply (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) (m : Fin 2) :
    heisenbergPolarA hbar ψ q m = (Complex.I * (hbar : ℂ) / 2) *
      (coordinateDeriv [0] (coordinateDeriv [0] ψ) q * (polarMap q m : ℂ) -
        coordinateDeriv [0] (coordinateDeriv [0] (fun y ↦ ψ y * (polarMap y m : ℂ))) q) := by
  simp [heisenbergPolarA_def]
/-- Second commutator piece `B = (i ħ / (2 r)) [r e_r, ∂_r] ψ` in the polar Heisenberg
velocity decomposition. -/
noncomputable def heisenbergPolarB (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) : C2 :=
  (Complex.I * (hbar : ℂ) / (2 * (q 0 : ℂ))) •
    vecScalarComm (posVecMul polarMap) (fun f ↦ ∂₀ f) ψ q
theorem heisenbergPolarB_def (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) : heisenbergPolarB hbar ψ q =
    (Complex.I * (hbar : ℂ) / (2 * (q 0 : ℂ))) •
      vecScalarComm (posVecMul polarMap) (fun f ↦ coordinateDeriv [0] f) ψ q := (rfl)
@[simp] theorem heisenbergPolarB_apply (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) (m : Fin 2) :
    heisenbergPolarB hbar ψ q m = (Complex.I * (hbar : ℂ) / (2 * (q 0 : ℂ))) *
      (coordinateDeriv [0] ψ q * (polarMap q m : ℂ) -
        coordinateDeriv [0] (fun y ↦ ψ y * (polarMap y m : ℂ)) q) := by
  simp [heisenbergPolarB_def]
/-- Third commutator piece `C = (i ħ / (2 r²)) [r e_r, ∂_φ²] ψ` in the polar Heisenberg
velocity decomposition. -/
noncomputable def heisenbergPolarC (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) : C2 :=
  (Complex.I * (hbar : ℂ) / (2 * (q 0 : ℂ) ^ 2)) •
    vecScalarComm (posVecMul polarMap) (fun f ↦ ∂₁ (∂₁ f)) ψ q
theorem heisenbergPolarC_def (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) :
    heisenbergPolarC hbar ψ q = (Complex.I * (hbar : ℂ) / (2 * (q 0 : ℂ) ^ 2)) • vecScalarComm
      (posVecMul polarMap) (fun f ↦ coordinateDeriv [1] (coordinateDeriv [1] f)) ψ q := (rfl)
@[simp] theorem heisenbergPolarC_apply (hbar : ℝ) (ψ : R2 → ℂ) (q : R2) (m : Fin 2) :
    heisenbergPolarC hbar ψ q m = (Complex.I * (hbar : ℂ) / (2 * (q 0 : ℂ) ^ 2)) *
      (coordinateDeriv [1] (coordinateDeriv [1] ψ) q * (polarMap q m : ℂ) -
        coordinateDeriv [1] (coordinateDeriv [1] (fun y ↦ ψ y * (polarMap y m : ℂ))) q) := by
  simp [heisenbergPolarC_def]
/-- Evaluation of the first commutator piece: `A = -i ħ ∂_r ψ e_r`. -/
theorem heisenbergPolarA_eq (hbar : ℝ) {ψ : R2 → ℂ} {q : R2} (hψ : ContDiffAt ℝ 2 ψ q) :
    heisenbergPolarA hbar ψ q =
      (-Complex.I * (hbar : ℂ)) • (coordinateDeriv [0] ψ q • toComplexVec (polarEr q)) := by
  ext m; rw [heisenbergPolarA_apply, d2Mul hψ (cdAtMapC m q) 0, cdMapC, cd2MapC]; simp; ring
/-- Evaluation of the second commutator piece: `B = -(i ħ / (2 r)) ψ e_r`. -/
theorem heisenbergPolarB_eq (hbar : ℝ) {ψ : R2 → ℂ} {q : R2}
    (hq : q 0 ≠ 0) (hψ : DifferentiableAt ℝ ψ q) : heisenbergPolarB hbar ψ q =
      (-Complex.I * (hbar : ℂ) * ((2 * q 0)⁻¹ : ℂ)) • (ψ q • toComplexVec (polarEr q)) := by
  ext m; rw [heisenbergPolarB_apply, coordinateDeriv_mul_complex hψ
    (dVecC ((contDiff_polarMap (n := 1)).differentiable (by norm_num) q) m) 0, cdMapC]
  simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, toComplexVec_apply]
  field_simp [cNe hq]; ring
/-- Evaluation of the third commutator piece: `C = -(i ħ / r) ∂_φ ψ e_φ + (i ħ / (2 r)) ψ e_r`.
-/
theorem heisenbergPolarC_eq (hbar : ℝ) {ψ : R2 → ℂ} {q : R2} (hq : q 0 ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) : heisenbergPolarC hbar ψ q = (-Complex.I * (hbar : ℂ)) •
        ((((q 0)⁻¹ : ℂ) * coordinateDeriv [1] ψ q) • toComplexVec (polarEphi q)) +
      (Complex.I * (hbar : ℂ) * ((2 * q 0)⁻¹ : ℂ)) • (ψ q • toComplexVec (polarEr q)) := by
  ext m; rw [heisenbergPolarC_apply, d2Mul hψ (cdAtMapC m q) 1, cdMapC, cd2MapC]
  simp only [Fin.reduceEq, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toComplexVec_apply]; field_simp [cNe hq]; ring
/-- Decomposition `(m / (i ħ)) [vec_r, H] ψ = A + B + C` in polar coordinates. -/
theorem heisenberg_comm_polar_eq_ABC {hbar mass : ℝ} (hh : hbar ≠ 0) (hm : mass ≠ 0)
    (V : R2 → ℂ) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0) (hψ : ContDiffAt ℝ 2 ψ q) :
    ((mass : ℂ) / (Complex.I * (hbar : ℂ))) •
        vecScalarComm (posVecMul polarMap) (hamiltonian hbar mass V polarMap) ψ q =
      heisenbergPolarA hbar ψ q + heisenbergPolarB hbar ψ q + heisenbergPolarC hbar ψ q := by
  ext m; simp only [PiLp.smul_apply, smul_eq_mul, vecScalarComm_apply, posVecMul_apply,
    hamiltonian_def]
  rw [laplaceBeltramiCoord_polarMap_expanded hq hψ,
    laplaceBeltramiCoord_polarMap_expanded hq (hψ.mul (cdAtMapC m q))]
  simp only [PiLp.add_apply, heisenbergPolarA_apply, heisenbergPolarB_apply,
    heisenbergPolarC_apply]; push_cast; field_simp [cNe hm, cNe hh]; rw [Complex.I_sq]; ring
/-- Polar Heisenberg velocity identity expressing `(m / (i ħ)) [vec_r, H] ψ` via coordinate
derivatives and the vanishing frame-divergence sum. -/
theorem heisenberg_comm_polar_eq_mv {hbar mass : ℝ} (hh : hbar ≠ 0) (hm : mass ≠ 0)
    (V : R2 → ℂ) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0) (hψ : ContDiffAt ℝ 2 ψ q) :
    ((mass : ℂ) / (Complex.I * (hbar : ℂ))) • vecScalarComm (posVecMul polarMap)
        (hamiltonian hbar mass V polarMap) ψ q = (-Complex.I * (hbar : ℂ)) •
        (coordinateDeriv [0] ψ q • toComplexVec (contravariantBasis polarMap 0 q) +
          coordinateDeriv [1] ψ q • toComplexVec (contravariantBasis polarMap 1 q) +
          ((2 * volumeFactor polarMap q)⁻¹ : ℂ) • (ψ q • toComplexVec
            (coordinateDeriv [0] (fun y ↦ volumeFactor polarMap y •
                contravariantBasis polarMap 0 y) q + coordinateDeriv [1] (fun y ↦
                  volumeFactor polarMap y • contravariantBasis polarMap 1 y) q))) := by
  rw [heisenberg_comm_polar_eq_ABC hh hm V hq hψ, heisenbergPolarA_eq hbar hψ,
    heisenbergPolarB_eq hbar hq.ne' (hψ.differentiableAt (by norm_num)),
    heisenbergPolarC_eq hbar hq.ne' hψ, coordinateDeriv_volumeFactor_smul_contravariantBasis_r hq,
    coordinateDeriv_volumeFactor_smul_contravariantBasis_phi hq, volumeFactor_polarMap hq.le]
  ext m; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toComplexVec_apply,
    PiLp.neg_apply, toComplexVec_add, toComplexVec_neg, contravariantBasis_polarMap_r hq.ne',
    contravariantBasis_polarMap_phi hq.ne']; push_cast; ring
/-- Heisenberg position velocity equals full polar momentum:
`(m / (i ħ)) [vec_r, H] ψ = vec_p ψ`. -/
theorem heisenberg_comm_polar_eq_momVec {hbar mass : ℝ} (hh : hbar ≠ 0) (hm : mass ≠ 0)
    (V : R2 → ℂ) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0) (hψ : ContDiffAt ℝ 2 ψ q) :
    ((mass : ℂ) / (Complex.I * (hbar : ℂ))) •
        vecScalarComm (posVecMul polarMap) (hamiltonian hbar mass V polarMap) ψ q =
      momVec hbar polarMap ψ q := by
  rw [heisenberg_comm_polar_eq_mv hh hm V hq hψ,
    coordinateDeriv_volumeFactor_smul_contravariantBasis_r hq,
    coordinateDeriv_volumeFactor_smul_contravariantBasis_phi hq, momVec_polarMap hbar ψ hq.ne']
  ext m; simp only [add_neg_cancel, toComplexVec_zero, smul_zero, add_zero, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, toComplexVec_apply, contravariantBasis_polarMap_r hq.ne',
    contravariantBasis_polarMap_phi hq.ne']; push_cast; ring
/-- Radial Hermitian vector momentum component in polar coordinates:
`vec_p_r^H ψ = -i ħ (∂_r ψ e_r + (2r)⁻¹ ψ e_r)`. -/
theorem hermitianMomVecComp_polar_r (hbar : ℝ) (ψ : R2 → ℂ) {q : R2} (hq : 0 < q 0) :
    hermitianMomVecComp hbar polarMap 0 ψ q = (-Complex.I * (hbar : ℂ)) •
      (coordinateDeriv [0] ψ q • toComplexVec (polarEr q) +
        ((2 * q 0)⁻¹ : ℂ) • (ψ q • toComplexVec (polarEr q))) := by
  ext m; rw [hermitianMomVecComp_apply, contravariantBasis_polarMap_r hq.ne',
    coordinateDeriv_volumeFactor_smul_contravariantBasis_r hq, volumeFactor_polarMap hq.le]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toComplexVec_apply]; ring
/-- Azimuthal Hermitian vector momentum component in polar coordinates:
`vec_p_φ^H ψ = -i ħ ((r⁻¹ ∂_φ ψ) e_φ - (2r)⁻¹ ψ e_r)`. -/
theorem hermitianMomVecComp_polar_phi (hbar : ℝ) (ψ : R2 → ℂ) {q : R2} (hq : 0 < q 0) :
    hermitianMomVecComp hbar polarMap 1 ψ q = (-Complex.I * (hbar : ℂ)) •
      (((q 0 : ℂ)⁻¹ * coordinateDeriv [1] ψ q) • toComplexVec (polarEphi q) -
        ((2 * q 0)⁻¹ : ℂ) • (ψ q • toComplexVec (polarEr q))) := by
  ext m; rw [hermitianMomVecComp_apply, contravariantBasis_polarMap_phi hq.ne',
    coordinateDeriv_volumeFactor_smul_contravariantBasis_phi hq, volumeFactor_polarMap hq.le]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, toComplexVec_apply, PiLp.neg_apply]
  push_cast; ring
/-- Sum of Hermitian vector components recovers `vec_p_r^H + vec_p_φ^H = vec_p`. -/
theorem hermitianMomVecComp_polar_sum (hbar : ℝ) (ψ : R2 → ℂ) {q : R2} (hq : 0 < q 0) :
    hermitianMomVecComp hbar polarMap 0 ψ q + hermitianMomVecComp hbar polarMap 1 ψ q =
      momVec hbar polarMap ψ q := by
  rw [hermitianMomVecComp_polar_r hbar ψ hq, hermitianMomVecComp_polar_phi hbar ψ hq,
    momVec_polarMap hbar ψ hq.ne']; ext m; simp; ring
private theorem hVecAux (hbar : ℝ) {ψ χ : R2 → ℂ} (hψ : Adm ψ) (hχ : Adm χ) (i : Fin 2) (s : ℝ)
    (hibp : cvL ψ (nMV hbar pM i χ) = cvR (nMV hbar pM i ψ) χ + cvR (pBreak hbar s ψ) χ)
    (hdiff : ∀ (f : R2 → ℂ) {q : R2}, q ∈ pDom →
      hMV hbar pM i f q = nMV hbar pM i f q + (2⁻¹ : ℂ) • pBreak hbar s f q) :
    cvL ψ (hMV hbar pM i χ) = cvR (hMV hbar pM i ψ) χ := by
  have := hψ.1.continuous; have := hχ.1.continuous
  have hBL := pIntSmul hψ (fun q ↦ (2⁻¹ : ℂ) * (-Complex.I * (hbar : ℂ) * (s : ℂ)) *
    star (ψ q) * χ q) (by fun_prop) cEr
    (fun q ↦ ((vF q : ℂ) * star (ψ q)) • ((2⁻¹ : ℂ) • pBreak hbar s χ q)) (fun q hq ↦ by
      ext m; simp [pBreak, volumeFactor_polarMap hq.1.le]; field_simp [q0C_ne hq])
    (fun _ h ↦ by simp [h])
  have hBR : IntegrableOn (fun q ↦ (2⁻¹ : ℂ) • (((vF q : ℂ) * χ q) •
      conjVec (pBreak hbar s ψ q))) pDom volume :=
    Integrable.smul (2⁻¹ : ℂ) (pBrkR hbar hψ hχ.1.continuous s)
  have hL : cvL ψ (hMV hbar pM i χ) = cvL ψ (nMV hbar pM i χ) +
      ∫ q in pDom, ((vF q : ℂ) * star (ψ q)) • ((2⁻¹ : ℂ) • pBreak hbar s χ q) := by
    rw [curvilinearVecInnerLeft_def, curvilinearVecInnerLeft_def, ← integral_add
      (pMomL hbar hψ hχ.1 i) hBL]; exact pIntCongr fun q hq ↦ by rw [hdiff χ hq, smul_add]
  have hR : cvR (hMV hbar pM i ψ) χ =
      cvR (nMV hbar pM i ψ) χ + (2⁻¹ : ℂ) • cvR (pBreak hbar s ψ) χ := by
    rw [curvilinearVecInnerRight_def, curvilinearVecInnerRight_def, curvilinearVecInnerRight_def,
      ← integral_smul, ← integral_add (pMomR hbar hψ.1 hχ i) hBR]
    exact pIntCongr fun q hq ↦ by
      rw [hdiff ψ hq, conjVec_add, conjVec_smul, smul_add,
        smul_comm ((vF q : ℂ) * χ q) (star (2⁻¹ : ℂ))]; simp only [star_inv₀, star_ofNat]
  have hflip : ∫ q in pDom, ((vF q : ℂ) * star (ψ q)) • ((2⁻¹ : ℂ) • pBreak hbar s χ q) =
      -((2⁻¹ : ℂ) • cvR (pBreak hbar s ψ) χ) := by
    rw [curvilinearVecInnerRight_def, ← integral_smul, ← integral_neg]
    refine pIntCongr fun q hq ↦ ?_; ext m; simp only [pBreak, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, conjVec_apply, toComplexVec_apply, volumeFactor_polarMap hq.1.le, star_mul',
      star_inv₀, Complex.star_def, conj_neg_I, Complex.conj_ofReal]; field_simp [q0C_ne hq]
  rw [hL, hR, hibp, hflip]; ext m; simp; ring
/-- Hermiticity of the radial Hermitian vector momentum component `vec_p_r^H`. -/
theorem hermitianMomVecComp_polar_r_hermitian (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (hermitianMomVecComp hbar polarMap 0 χ) =
      curvilinearVecInnerRight polarMap polarDomain (hermitianMomVecComp hbar polarMap 0 ψ) χ :=
  hVecAux hbar hψ hχ 0 1 (by
      have h := naiveMomVecComp_polar_r_ibp_unit hbar hψ hχ; rw [← pBreak_1] at h; exact h)
    fun f _ hq ↦ by
      rw [hermitianMomVecComp_polar_r hbar f hq.1, pBreak_1]; ext m; simp [hq.1.ne']; ring
/-- Hermiticity of the azimuthal Hermitian vector momentum component `vec_p_φ^H`. -/
theorem hermitianMomVecComp_polar_phi_hermitian (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearVecInnerLeft polarMap polarDomain ψ (hermitianMomVecComp hbar polarMap 1 χ) =
      curvilinearVecInnerRight polarMap polarDomain (hermitianMomVecComp hbar polarMap 1 ψ) χ :=
  hVecAux hbar hψ hχ 1 (-1) (by
      have h := naiveMomVecComp_polar_phi_ibp_unit hbar hψ hχ; rw [← pBreak_n1] at h; exact h)
    fun f _ hq ↦ by
      rw [hermitianMomVecComp_polar_phi hbar f hq.1, pBreak_n1]; ext m; simp [hq.1.ne']; ring
/-- Symmetrized radial derivative in polar coordinates: `D_r ψ = ∂_r ψ + (2 r)⁻¹ ψ`. -/
theorem symDeriv_polar_r (ψ : R2 → ℂ) {q : R2} (hq : 0 < q 0) :
    symDeriv polarMap 0 ψ q = coordinateDeriv [0] ψ q + ((2 * q 0)⁻¹ : ℂ) * ψ q := by
  have hc : vF =ᶠ[nhds q] fun y ↦ y 0 := (evPos hq).mono fun y hy ↦ volumeFactor_polarMap hy.le
  rw [symDeriv_def, Curvilinear.partialDeriv_congr_eventuallyEq hc 0,
    Curvilinear.partialDeriv_coord, volumeFactor_polarMap hq.le]; simp
/-- Symmetrized azimuthal derivative in polar coordinates: `D_φ ψ = ∂_φ ψ`. -/
theorem symDeriv_polar_phi (ψ : R2 → ℂ) {q : R2} (hq : 0 < q 0) :
    symDeriv polarMap 1 ψ q = coordinateDeriv [1] ψ q := by
  have hc : vF =ᶠ[nhds q] fun y ↦ y 0 := (evPos hq).mono fun y hy ↦ volumeFactor_polarMap hy.le
  rw [symDeriv_def, Curvilinear.partialDeriv_congr_eventuallyEq hc 1,
    Curvilinear.partialDeriv_coord]; simp
/-- Symmetrized unit-vector representation `vec_p_r^H = (1/2) (e_r p_r + p_r e_r)`. -/
theorem hermitianMomVecComp_polar_r_eq_symVecScalarOp (hbar : ℝ) {ψ : R2 → ℂ} {q : R2}
    (hq : 0 < q 0) (hψ : DifferentiableAt ℝ ψ q) : hermitianMomVecComp hbar polarMap 0 ψ q =
      symVecScalarOp (fun y ↦ toComplexVec (polarEr y)) (canonMom hbar polarMap 0) ψ q := by
  ext m; rw [hermitianMomVecComp_polar_r hbar ψ hq, symVecScalarOp_apply, canonMom_def,
    canonMom_def, symDeriv_polar_r _ hq, symDeriv_polar_r _ hq]; simp only [toComplexVec_apply]
  rw [coordinateDeriv_mul_complex hψ (dVecC (dEr q) m) 0, cdVecC (dEr q)]; simp; ring
/-- Symmetrized contravariant-vector representation
`vec_p_φ^H = (1/2) ((r⁻¹ e_φ) p_φ + p_φ (r⁻¹ e_φ))`. -/
theorem hermitianMomVecComp_polar_phi_eq_symVecScalarOp (hbar : ℝ) {ψ : R2 → ℂ} {q : R2}
    (hq : 0 < q 0) (hψ : DifferentiableAt ℝ ψ q) : hermitianMomVecComp hbar polarMap 1 ψ q =
      symVecScalarOp (fun y ↦ toComplexVec (contravariantBasis polarMap 1 y))
        (canonMom hbar polarMap 1) ψ q := by
  ext m
  have hev : (fun y ↦ ψ y * tCV (cB 1 y) m) =ᶠ[nhds q]
      fun y ↦ ψ y * ((y 0 : ℂ)⁻¹ * (pEp y m : ℂ)) :=
    (evPos hq).mono fun y hy ↦ by simp [contravariantBasis_polarMap_phi hy.ne']
  have hdE := dVecC (dEphi q) m
  rw [hermitianMomVecComp_polar_phi hbar ψ hq, symVecScalarOp_apply, canonMom_def, canonMom_def,
    symDeriv_polar_phi _ hq, symDeriv_polar_phi _ hq, coordinateDeriv_congr_eventuallyEq hev 1,
    coordinateDeriv_mul_complex hψ ((dInv0 hq.ne').fun_mul hdE) 1,
    coordinateDeriv_mul_complex (dInv0 hq.ne') hdE 1, cdInv0Phi hq.ne', cdVecC (dEphi q),
    contravariantBasis_polarMap_phi hq.ne']; simp; ring
/-- Radial canonical scalar momentum in polar coordinates: `p_r^H ψ = -i ħ (∂_r ψ + (2 r)⁻¹ ψ)`.
-/
theorem canonMom_polar_r (hbar : ℝ) (ψ : R2 → ℂ) {q : R2} (hq : 0 < q 0) :
    canonMom hbar polarMap 0 ψ q =
      (-Complex.I * (hbar : ℂ)) * (coordinateDeriv [0] ψ q + ((2 * q 0)⁻¹ : ℂ) * ψ q) := by
  rw [canonMom_def, symDeriv_polar_r ψ hq]
/-- Azimuthal canonical scalar momentum in polar coordinates: `p_φ^H ψ = -i ħ ∂_φ ψ`. -/
theorem canonMom_polar_phi (hbar : ℝ) (ψ : R2 → ℂ) {q : R2} (hq : 0 < q 0) :
    canonMom hbar polarMap 1 ψ q = (-Complex.I * (hbar : ℂ)) * coordinateDeriv [1] ψ q :=
  by rw [canonMom_def, symDeriv_polar_phi ψ hq]
/-- Hermiticity of the radial canonical momentum `p_r^H` on `polarDomain`. -/
theorem canonMom_polar_r_hermitian (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearInner polarMap polarDomain ψ (canonMom hbar polarMap 0 χ) =
      curvilinearInner polarMap polarDomain (canonMom hbar polarMap 0 ψ) χ := by
  let c0 : ℂ := -Complex.I * (hbar : ℂ)
  have := hψ.1.continuous; have := hχ.1.continuous; have := cont_cd1 hψ.1 0; have := cont_cd1 hχ.1 0
  have hiA := pIM hψ (fun q ↦ ((q 0 : ℂ) * c0 * star (ψ q)) * ∂₀ χ q) (by fun_prop)
    (fun _ h ↦ by simp [h])
  have hiB := pIM hχ (fun q ↦ ((star (ψ q) + (q 0 : ℂ) * star (∂₀ ψ q)) * c0) * χ q)
    (by fun_prop) (fun _ h ↦ by simp [h])
  have hiC := pIM hψ (fun q ↦ (2⁻¹ : ℂ) * c0 * star (ψ q) * χ q) (by fun_prop)
    (fun _ h ↦ by simp [h])
  have hibp := pIbpR hψ hχ (fun _ ↦ c0) continuous_const fun r _ ↦ hasDerivAt_const r c0
  simp only [curvilinearInner_def]
  rw [pIntCongr (g := fun q ↦ ((q 0 : ℂ) * c0 * star (ψ q)) * ∂₀ χ q +
        (2⁻¹ : ℂ) * c0 * star (ψ q) * χ q) fun q hq ↦ by
        rw [canonMom_polar_r hbar χ hq.1, volumeFactor_polarMap hq.1.le]; push_cast
        field_simp [q0C_ne hq]; ring, integral_add hiA hiC, hibp, ← integral_neg,
    show (∫ q in pDom, -(((star (ψ q) + (q 0 : ℂ) * star (∂₀ ψ q)) * c0) * χ q)) +
        ∫ q in pDom, (2⁻¹ : ℂ) * c0 * star (ψ q) * χ q = ∫ q in pDom, -(((star (ψ q) +
        (q 0 : ℂ) * star (∂₀ ψ q)) * c0) * χ q) + (2⁻¹ : ℂ) * c0 * star (ψ q) * χ q from
      (integral_add hiB.neg hiC).symm]
  refine pIntCongr fun q hq ↦ ?_; rw [canonMom_polar_r hbar ψ hq.1, volumeFactor_polarMap hq.1.le]
  simp only [c0, star_add, star_mul', star_inv₀, Complex.star_def, conj_neg_I,
    Complex.conj_ofReal, star_ofNat]; field_simp [q0C_ne hq]; ring
/-- Hermiticity of the azimuthal canonical momentum `p_φ^H` on `polarDomain`. -/
theorem canonMom_polar_phi_hermitian (hbar : ℝ) {ψ χ : R2 → ℂ}
    (hψ : IsPolarAdmissible ψ) (hχ : IsPolarAdmissible χ) :
    curvilinearInner polarMap polarDomain ψ (canonMom hbar polarMap 1 χ) =
      curvilinearInner polarMap polarDomain (canonMom hbar polarMap 1 ψ) χ := by
  have h1 := naiveScalarMom_polar_phi_hermitian hbar hψ hχ
  simp only [curvilinearInner_def] at h1 ⊢
  rw [pIntCongr fun q hq ↦ by rw [canonMom_polar_phi hbar χ hq.1, ← naiveScalarMom_def], h1]
  exact pIntCongr fun q hq ↦ by rw [canonMom_polar_phi hbar ψ hq.1, ← naiveScalarMom_def]
/-- Symmetrized covariant projection for the radial canonical momentum:
`p_r^H = (1/2) (u_r · vec_p_r^H + vec_p_r^H · u_r)`. -/
theorem canonMom_polar_r_eq_symDotProj (hbar : ℝ) {ψ : R2 → ℂ} {q : R2}
    (hq : 0 < q 0) (hψ : DifferentiableAt ℝ ψ q) : canonMom hbar polarMap 0 ψ q =
      symDotProj (fun y ↦ toComplexVec (covariantBasis polarMap 0 y))
        (hermitianMomVecComp hbar polarMap 0) ψ q := by
  have h0 (m : Fin 2) : ∂₀ (fun y ↦ tCV (cvB 0 y) m * ψ y) q = (pEr q m : ℂ) * ∂₀ ψ q := by
    simp_rw [covariantBasis_polarMap_r, toComplexVec_apply]
    rw [coordinateDeriv_mul_complex (dVecC (dEr q) m) hψ 0, cdVecC (dEr q)]; simp
  rw [canonMom_polar_r hbar ψ hq, symDotProj_def, Fin.sum_univ_two, complexDot_def,
    Fin.sum_univ_two]
  simp_rw [hermitianMomVecComp_polar_r hbar _ hq, h0, covariantBasis_polarMap_r]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toComplexVec_apply,
    polarEr_apply_zero, polarEr_apply_one]; field_simp [cNe hq.ne']
  linear_combination (2 * (hbar : ℂ) * (2 * ∂₀ ψ q * (q 0 : ℂ) + ψ q)) * cs1 (q 1)
/-- Symmetrized covariant projection for the azimuthal canonical momentum:
`p_φ^H = (1/2) (u_φ · vec_p_φ^H + vec_p_φ^H · u_φ)`. -/
theorem canonMom_polar_phi_eq_symDotProj (hbar : ℝ) {ψ : R2 → ℂ} {q : R2}
    (hq : 0 < q 0) (hψ : DifferentiableAt ℝ ψ q) : canonMom hbar polarMap 1 ψ q =
      symDotProj (fun y ↦ toComplexVec (covariantBasis polarMap 1 y))
        (hermitianMomVecComp hbar polarMap 1) ψ q := by
  have h1 (m : Fin 2) : ∂₁ (fun y ↦ tCV (cvB 1 y) m * ψ y) q =
      (q 0 : ℂ) * (-(pEr q m : ℂ) * ψ q + (pEp q m : ℂ) * ∂₁ ψ q) := by
    simp_rw [covariantBasis_polarMap_phi, toComplexVec_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]; have hdE := dVecC (dEphi q) m
    rw [coordinateDeriv_mul_complex ((dCoordC 0 q).fun_mul hdE) hψ 1,
      coordinateDeriv_mul_complex (dCoordC 0 q) hdE 1, cdCoordC, cdVecC (dEphi q)]; simp; ring
  rw [canonMom_polar_phi hbar ψ hq, symDotProj_def, Fin.sum_univ_two, complexDot_def,
    Fin.sum_univ_two]
  simp_rw [hermitianMomVecComp_polar_phi hbar _ hq, h1, covariantBasis_polarMap_phi]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, toComplexVec_apply, polarEr_apply_zero,
    polarEr_apply_one, polarEphi_apply_zero, polarEphi_apply_one, Complex.ofReal_mul,
    Complex.ofReal_neg]; field_simp [cNe hq.ne']
  linear_combination (4 * (hbar : ℂ) * ∂₁ ψ q) * cs1 (q 1)
private theorem pCcrGen (hbar : ℝ) (a b : Fin 2) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0)
    (hψ : DifferentiableAt ℝ ψ q) : scalarComm (coordMul a) (cM hbar pM b) ψ q =
      if a = b then Complex.I * (hbar : ℂ) * ψ q else 0 := by
  rw [scalarComm_def, coordMul_def,
    show coordMul a ψ = fun y ↦ (y a : ℂ) * ψ y from funext (coordMul_def a ψ)]
  have hd : cD [b] (fun y ↦ (y a : ℂ) * ψ y) q = (if b = a then 1 else 0) * ψ q +
      (q a : ℂ) * cD [b] ψ q := by rw [coordinateDeriv_mul_complex (dCoordC a q) hψ b, cdCoordC]
  rcases (show b = 0 ∨ b = 1 from by fin_cases b <;> simp) with rfl | rfl
  · rw [canonMom_polar_r hbar ψ hq, canonMom_polar_r hbar _ hq, hd]; fin_cases a <;> simp <;> ring
  · rw [canonMom_polar_phi hbar ψ hq, canonMom_polar_phi hbar _ hq, hd]
    fin_cases a <;> simp <;> ring
/-- Canonical commutation relation `[r, p_r^H] ψ = i ħ ψ`. -/
theorem polar_ccr_r_r (hbar : ℝ) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0)
    (hψ : DifferentiableAt ℝ ψ q) : scalarComm (coordMul 0) (canonMom hbar polarMap 0) ψ q =
      Complex.I * (hbar : ℂ) * ψ q := by simpa using pCcrGen hbar 0 0 hq hψ
/-- Canonical commutation relation `[φ, p_φ^H] ψ = i ħ ψ`. -/
theorem polar_ccr_phi_phi (hbar : ℝ) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0)
    (hψ : DifferentiableAt ℝ ψ q) : scalarComm (coordMul 1) (canonMom hbar polarMap 1) ψ q =
      Complex.I * (hbar : ℂ) * ψ q := by simpa using pCcrGen hbar 1 1 hq hψ
/-- Canonical commutation relation `[r, p_φ^H] ψ = 0`. -/
theorem polar_ccr_r_phi (hbar : ℝ) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0)
    (hψ : DifferentiableAt ℝ ψ q) :
    scalarComm (coordMul 0) (canonMom hbar polarMap 1) ψ q = 0 := by
  simpa using pCcrGen hbar 0 1 hq hψ
/-- Canonical commutation relation `[φ, p_r^H] ψ = 0`. -/
theorem polar_ccr_phi_r (hbar : ℝ) {ψ : R2 → ℂ} {q : R2} (hq : 0 < q 0)
    (hψ : DifferentiableAt ℝ ψ q) :
    scalarComm (coordMul 1) (canonMom hbar polarMap 0) ψ q = 0 := by
  simpa using pCcrGen hbar 1 0 hq hψ

end Papers.arxiv_2606_24572

end
