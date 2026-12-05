module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph-Uwe Börner, Stefan Güttel, Thomas
   Günther, "Scalable parallel 3-D TEM inversion via rational approximation of the matrix
   exponential", arXiv:2605.19951, https://arxiv.org/abs/2605.19951v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quasi-Static Maxwell Equations for 3-D Transient Electromagnetics

Formalization of Section 2.1 (*Governing equations*, `main.tex`
lines 130–161) of Ralph-Uwe Börner, Stefan Güttel, and Thomas Günther, *Scalable parallel 3-D TEM
inversion via rational approximation of the matrix exponential* (`arXiv:2605.19951v1`), on genuine
3-D Euclidean calculus over `Fin 3 → ℝ`.

## Main declarations

- **3-D differential operators**: `grad3D`, `div3D`, `curl3D` (with `_def` and `_apply` APIs),
  linearity (`curl3D_add`, `curl3D_smul`, `curl3D_const`, `curl3D_neg`, `curl3D_sub`), affine and
  derivative helpers (`curl3D_of_hasFDerivAt`, `curl3D_affine`), second-derivative symmetry
  identities (`curl3D_grad3D_eq_zero`, `div3D_curl3D_eq_zero`), and the cross-product divergence
  rule (`div3D_cross_eq`).
- **Step-off source current and weak impulse jump**: `stepOffSourceCurrent`,
  `stepOffSourceCurrent_eq_zero_of_pos`, `hasDerivAt_stepOffSourceCurrent_of_pos`,
  `intervalIntegral_deriv_smul_stepOffSourceCurrent`, and
  `intervalIntegral_deriv_smul_stepOn_eq`.
- **Boundary trace, Maxwell IVP, and local Poynting dissipation**: `HasZeroTangentialTrace`,
  `IsQuasiStaticMaxwellIVP`, `hasDerivAt_half_mul_dotProduct_self`,
  `local_poynting_dissipation_of_isQuasiStaticMaxwellIVP`, and
  `local_poynting_energy_rate_le_of_pos`.
- **Non-vacuity and analytic Maxwell solution**: `curl3D_rotational_witness`,
  `curl3D_grad3D_poly_witness`, `analyticMaxwellField`, `analyticMaxwellSource`, and
  `isQuasiStaticMaxwellIVP_analyticMaxwellField`.

## Source correspondence

- `main.tex`, Section 2.1 (`lines 130–161`):
  - Eq. `\label{eq:pde}` (`lines 137–140`): second-order quasi-static curl-curl PDE with step-off
    source `-∂_t j^e`, formalized via `curl3D`, `stepOffSourceCurrent`, and
    `IsQuasiStaticMaxwellIVP.pde`.
  - Tangential electric boundary condition (`lines 142–145`) and Eq. `\label{eq:bc}` (`line 156`):
    `HasZeroTangentialTrace` and `IsQuasiStaticMaxwellIVP.bc`.
  - Step-off current `j^e(r, t) = q(r) H(-t)` (`lines 146–150`): `stepOffSourceCurrent`,
    `stepOffSourceCurrent_eq_zero_of_pos`, `hasDerivAt_stepOffSourceCurrent_of_pos`, and
    `intervalIntegral_deriv_smul_stepOffSourceCurrent`.
  - Initial-value problem Eqs. `\label{eq:ivp}`–`\label{eq:source}` (`lines 152–159`):
    `IsQuasiStaticMaxwellIVP` and the analytic witness
    `isQuasiStaticMaxwellIVP_analyticMaxwellField`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Matrix

namespace TEMInversion

/-! ### 1. Three-dimensional vector calculus operators -/

/-- Coordinate gradient of a scalar field `φ : (Fin 3 → ℝ) → ℝ` at `r : Fin 3 → ℝ`. -/
noncomputable def grad3D (φ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ fderiv ℝ φ r (Pi.single i 1)

/-- Definitional unfolding of `grad3D`. -/
theorem grad3D_def (φ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    grad3D φ r = fun i ↦ fderiv ℝ φ r (Pi.single i 1) :=
  rfl

@[simp, grind =]
theorem grad3D_apply (φ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    grad3D φ r i = fderiv ℝ φ r (Pi.single i 1) :=
  rfl

/-- Gradient of a constant scalar field vanishes. -/
@[simp]
theorem grad3D_const (c : ℝ) (r : Fin 3 → ℝ) : grad3D (fun _ ↦ c) r = 0 := by
  ext i
  simp

/-- Coordinate divergence of a vector field `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `r`. -/
noncomputable def div3D (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ f r (Pi.single i 1) i

/-- Definitional unfolding of `div3D`. -/
theorem div3D_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    div3D f r = ∑ i : Fin 3, fderiv ℝ f r (Pi.single i 1) i :=
  rfl

/-- Explicit three-term coordinate expansion of `div3D`. -/
theorem div3D_apply (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    div3D f r = fderiv ℝ f r (Pi.single 0 1) 0 + fderiv ℝ f r (Pi.single 1 1) 1 +
      fderiv ℝ f r (Pi.single 2 1) 2 := by
  simp [div3D, Fin.sum_univ_three, add_assoc]

/-- Divergence of a constant vector field vanishes. -/
@[simp]
theorem div3D_const (c : Fin 3 → ℝ) (r : Fin 3 → ℝ) : div3D (fun _ ↦ c) r = 0 := by
  simp [div3D]

/-- Divergence of a negated vector field. -/
theorem div3D_neg (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    div3D (-f) r = -div3D f r := by
  simp [div3D, fderiv_neg, Finset.sum_neg_distrib]

/-- Divergence is additive on differentiable vector fields. -/
theorem div3D_add {f g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    div3D (f + g) r = div3D f r + div3D g r := by
  simp [div3D, fderiv_add hf hg, Finset.sum_add_distrib]

/-- Divergence is subtractive on differentiable vector fields. -/
theorem div3D_sub {f g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    div3D (f - g) r = div3D f r - div3D g r := by
  simp [div3D, fderiv_sub hf hg, Finset.sum_sub_distrib]

/-- Divergence commutes with constant scalar multiplication. -/
theorem div3D_smul (c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    div3D (c • f) r = c * div3D f r := by
  simp [div3D, fderiv_const_smul_field, Finset.mul_sum]

/-- Three-dimensional curl of a vector field `e : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `r`,
defined via partial derivatives extracted from `fderiv ℝ e r`. -/
noncomputable def curl3D (e : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![fderiv ℝ e r (Pi.single 1 1) 2 - fderiv ℝ e r (Pi.single 2 1) 1,
    fderiv ℝ e r (Pi.single 2 1) 0 - fderiv ℝ e r (Pi.single 0 1) 2,
    fderiv ℝ e r (Pi.single 0 1) 1 - fderiv ℝ e r (Pi.single 1 1) 0]

/-- Definitional unfolding of `curl3D`. -/
theorem curl3D_def (e : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    curl3D e r =
      ![fderiv ℝ e r (Pi.single 1 1) 2 - fderiv ℝ e r (Pi.single 2 1) 1,
        fderiv ℝ e r (Pi.single 2 1) 0 - fderiv ℝ e r (Pi.single 0 1) 2,
        fderiv ℝ e r (Pi.single 0 1) 1 - fderiv ℝ e r (Pi.single 1 1) 0] :=
  rfl

@[simp, grind =]
theorem curl3D_apply (e : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) (i : Fin 3) :
    curl3D e r i =
      ![fderiv ℝ e r (Pi.single 1 1) 2 - fderiv ℝ e r (Pi.single 2 1) 1,
        fderiv ℝ e r (Pi.single 2 1) 0 - fderiv ℝ e r (Pi.single 0 1) 2,
        fderiv ℝ e r (Pi.single 0 1) 1 - fderiv ℝ e r (Pi.single 1 1) 0] i :=
  rfl

/-- Curl of a constant vector field vanishes. -/
@[simp]
theorem curl3D_const (c : Fin 3 → ℝ) (r : Fin 3 → ℝ) : curl3D (fun _ ↦ c) r = 0 := by
  ext i
  fin_cases i <;> simp

/-- Curl of a negated vector field. -/
theorem curl3D_neg (e : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    curl3D (-e) r = -curl3D e r := by
  ext i
  fin_cases i <;> simp [fderiv_neg] <;> ring

/-- Curl is additive on differentiable vector fields. -/
theorem curl3D_add {e₁ e₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (he₁ : DifferentiableAt ℝ e₁ r) (he₂ : DifferentiableAt ℝ e₂ r) :
    curl3D (e₁ + e₂) r = curl3D e₁ r + curl3D e₂ r := by
  ext i
  fin_cases i <;> simp [fderiv_add he₁ he₂] <;> ring

/-- Curl is subtractive on differentiable vector fields. -/
theorem curl3D_sub {e₁ e₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (he₁ : DifferentiableAt ℝ e₁ r) (he₂ : DifferentiableAt ℝ e₂ r) :
    curl3D (e₁ - e₂) r = curl3D e₁ r - curl3D e₂ r := by
  ext i
  fin_cases i <;> simp [fderiv_sub he₁ he₂] <;> ring

/-- Curl commutes with constant scalar multiplication. -/
theorem curl3D_smul (c : ℝ) (e : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) :
    curl3D (c • e) r = c • curl3D e r := by
  ext i
  fin_cases i <;> simp [fderiv_const_smul_field] <;> ring

/-- Product rule for curl: `∇ × (a • e) = a • (∇ × e) + (∇ a) × e`. -/
theorem curl3D_fun_smul {a : (Fin 3 → ℝ) → ℝ} {e : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (ha : DifferentiableAt ℝ a r) (he : DifferentiableAt ℝ e r) :
    curl3D (fun x ↦ a x • e x) r = a r • curl3D e r + grad3D a r ⨯₃ e r := by
  ext i
  fin_cases i <;>
    simp [fderiv_fun_smul ha he, cross_apply] <;>
    ring

/-- Curl computed directly from an explicit Fréchet derivative `HasFDerivAt e L r`. -/
theorem curl3D_of_hasFDerivAt {e : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {r : Fin 3 → ℝ} (he : HasFDerivAt e L r) :
    curl3D e r =
      ![L (Pi.single 1 1) 2 - L (Pi.single 2 1) 1,
        L (Pi.single 2 1) 0 - L (Pi.single 0 1) 2,
        L (Pi.single 0 1) 1 - L (Pi.single 1 1) 0] := by
  simp [curl3D, he.fderiv]

/-- Curl of an affine map `x ↦ L x + c` depends only on the linear part `L`. -/
theorem curl3D_affine (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (c r : Fin 3 → ℝ) :
    curl3D (fun x ↦ L x + c) r =
      ![L (Pi.single 1 1) 2 - L (Pi.single 2 1) 1,
        L (Pi.single 2 1) 0 - L (Pi.single 0 1) 2,
        L (Pi.single 0 1) 1 - L (Pi.single 1 1) 0] :=
  curl3D_of_hasFDerivAt (L.hasFDerivAt.add_const c)

private lemma hasFDerivAt_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 3 → ℝ) → F} {r v : Fin 3 → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) r) :
    HasFDerivAt (fun x ↦ fderiv ℝ f x v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) r)) r :=
  (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp r hf.hasFDerivAt

private lemma hasFDerivAt_fderiv_apply_coord {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {r v : Fin 3 → ℝ} (k : Fin 3) (hf : DifferentiableAt ℝ (fderiv ℝ f) r) :
    HasFDerivAt (fun x ↦ fderiv ℝ f x v k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
        ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) v).comp (fderiv ℝ (fderiv ℝ f) r))) r :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp r
    (hasFDerivAt_fderiv_apply hf)

/-- Curl of a `C²` gradient field vanishes: `∇ × (∇ φ) = 0`. -/
theorem curl3D_grad3D_eq_zero {φ : (Fin 3 → ℝ) → ℝ} {r : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ r) :
    curl3D (grad3D φ) r = 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) r :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ φ) r)
  have hGrad : HasFDerivAt (grad3D φ) L r :=
    hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_fderiv_apply (v := Pi.single j 1) hD
  have hsymm : IsSymmSndFDerivAt ℝ φ r := hφ.isSymmSndFDerivAt (by simp)
  rw [curl3D_of_hasFDerivAt hGrad]
  ext i
  fin_cases i <;> simp [L, hsymm.eq]

/-- Divergence of the curl of a `C²` vector field vanishes: `∇ · (∇ × e) = 0`. -/
theorem div3D_curl3D_eq_zero {e : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (he : ContDiffAt ℝ 2 e r) :
    div3D (curl3D e) r = 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ e) r :=
    (he.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let T (j k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (Pi.single j 1)).comp
        (fderiv ℝ (fderiv ℝ e) r))
  have hc0 : HasFDerivAt (fun x ↦ curl3D e x 0) (T 1 2 - T 2 1) r :=
    (hasFDerivAt_fderiv_apply_coord (v := Pi.single 1 1) 2 hD).sub
      (hasFDerivAt_fderiv_apply_coord (v := Pi.single 2 1) 1 hD)
  have hc1 : HasFDerivAt (fun x ↦ curl3D e x 1) (T 2 0 - T 0 2) r :=
    (hasFDerivAt_fderiv_apply_coord (v := Pi.single 2 1) 0 hD).sub
      (hasFDerivAt_fderiv_apply_coord (v := Pi.single 0 1) 2 hD)
  have hc2 : HasFDerivAt (fun x ↦ curl3D e x 2) (T 0 1 - T 1 0) r :=
    (hasFDerivAt_fderiv_apply_coord (v := Pi.single 0 1) 1 hD).sub
      (hasFDerivAt_fderiv_apply_coord (v := Pi.single 1 1) 0 hD)
  have hCurl : HasFDerivAt (curl3D e)
      (ContinuousLinearMap.pi fun k ↦ match k with
        | 0 => T 1 2 - T 2 1
        | 1 => T 2 0 - T 0 2
        | 2 => T 0 1 - T 1 0) r := by
    refine hasFDerivAt_pi'.2 fun k ↦ ?_
    fin_cases k
    · exact hc0
    · exact hc1
    · exact hc2
  have hsymm : IsSymmSndFDerivAt ℝ e r := he.isSymmSndFDerivAt (by simp)
  rw [div3D_apply, hCurl.fderiv]
  simp only [ContinuousLinearMap.pi_apply, T, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply]
  rw [hsymm.eq (Pi.single 1 1) (Pi.single 0 1), hsymm.eq (Pi.single 2 1) (Pi.single 0 1),
    hsymm.eq (Pi.single 2 1) (Pi.single 1 1)]
  ring

private lemma hasFDerivAt_coord_mul_sub {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) (a b : Fin 3) :
    HasFDerivAt (fun s ↦ u s a * v s b - u s b * v s a)
      ((u r a • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp
          (fderiv ℝ v r)) +
          v r b • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
            (fderiv ℝ u r))) -
        (u r b • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
          (fderiv ℝ v r)) +
          v r a • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp
            (fderiv ℝ u r)))) r := by
  have hua : HasFDerivAt (fun s ↦ u s a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp (fderiv ℝ u r)) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).hasFDerivAt.comp r
      hu.hasFDerivAt
  have hub : HasFDerivAt (fun s ↦ u s b)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp (fderiv ℝ u r)) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).hasFDerivAt.comp r
      hu.hasFDerivAt
  have hva : HasFDerivAt (fun s ↦ v s a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp (fderiv ℝ v r)) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).hasFDerivAt.comp r
      hv.hasFDerivAt
  have hvb : HasFDerivAt (fun s ↦ v s b)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp (fderiv ℝ v r)) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).hasFDerivAt.comp r
      hv.hasFDerivAt
  exact (hua.mul hvb).sub (hub.mul hva)

/-- Divergence of a cross product of differentiable fields:
`∇ · (u × v) = v · (∇ × u) - u · (∇ × v)`. -/
theorem div3D_cross_eq {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {r : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    div3D (fun s ↦ u s ⨯₃ v s) r = v r ⬝ᵥ curl3D u r - u r ⬝ᵥ curl3D v r := by
  let D (a b : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (u r a • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp
        (fderiv ℝ v r)) +
      v r b • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
        (fderiv ℝ u r))) -
    (u r b • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
        (fderiv ℝ v r)) +
      v r a • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp
        (fderiv ℝ u r)))
  have h0 : HasFDerivAt (fun s ↦ (u s ⨯₃ v s) 0) (D 1 2) r := by
    simpa [cross_apply] using hasFDerivAt_coord_mul_sub hu hv 1 2
  have h1 : HasFDerivAt (fun s ↦ (u s ⨯₃ v s) 1) (D 2 0) r := by
    simpa [cross_apply] using hasFDerivAt_coord_mul_sub hu hv 2 0
  have h2 : HasFDerivAt (fun s ↦ (u s ⨯₃ v s) 2) (D 0 1) r := by
    simpa [cross_apply] using hasFDerivAt_coord_mul_sub hu hv 0 1
  have hCross : HasFDerivAt (fun s ↦ u s ⨯₃ v s)
      (ContinuousLinearMap.pi fun k ↦ match k with
        | 0 => D 1 2
        | 1 => D 2 0
        | 2 => D 0 1) r := by
    refine hasFDerivAt_pi'.2 fun k ↦ ?_
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  rw [div3D_apply, hCross.fderiv]
  simp only [ContinuousLinearMap.pi_apply, D, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Matrix.vec3_dotProduct, curl3D_apply, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-! ### 2. Step-off source current and weak impulse jump -/

/-- Step-off transmitter source current density `j^e(r, t) = q(r) H(-t)` turned off at `t = 0`. -/
noncomputable def stepOffSourceCurrent (q : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (r : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (if t < 0 then (1 : ℝ) else 0) • q r

/-- Definitional unfolding of `stepOffSourceCurrent`. -/
theorem stepOffSourceCurrent_def (q : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (r : Fin 3 → ℝ) (t : ℝ) :
    stepOffSourceCurrent q r t = (if t < 0 then (1 : ℝ) else 0) • q r :=
  rfl

@[simp, grind =]
theorem stepOffSourceCurrent_apply (q : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (r : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    stepOffSourceCurrent q r t i = (if t < 0 then (1 : ℝ) else 0) * q r i :=
  rfl

/-- For `t < 0`, the step-off source current equals the stationary trace `q r`. -/
theorem stepOffSourceCurrent_eq_of_neg {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {r : Fin 3 → ℝ} {t : ℝ} (ht : t < 0) :
    stepOffSourceCurrent q r t = q r := by
  simp [stepOffSourceCurrent, ht]

/-- For `0 ≤ t`, the step-off source current vanishes. -/
theorem stepOffSourceCurrent_eq_zero_of_nonneg {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {r : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    stepOffSourceCurrent q r t = 0 := by
  simp [stepOffSourceCurrent, not_lt.mpr ht]

/-- For `t > 0`, the step-off source current vanishes (`\label{eq:pde}` for `t > 0`). -/
theorem stepOffSourceCurrent_eq_zero_of_pos {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {r : Fin 3 → ℝ} {t : ℝ} (ht : 0 < t) :
    stepOffSourceCurrent q r t = 0 :=
  stepOffSourceCurrent_eq_zero_of_nonneg ht.le

/-- For `t > 0`, the time derivative of the step-off source current is zero. -/
theorem hasDerivAt_stepOffSourceCurrent_of_pos {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {r : Fin 3 → ℝ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stepOffSourceCurrent q r) 0 t := by
  refine (hasDerivAt_const t (0 : Fin 3 → ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact stepOffSourceCurrent_eq_zero_of_pos hs

/-- Exact weak distributional pairing for the step-off source `-∂_t j^e = q δ(t)`:
since the distributional derivative satisfies `⟨∂_t j^e, φ⟩ = -∫_{-ε}^{ε} φ'(t) • j^e(r, t) dt`,
pairing `-∂_t j^e` with any `C¹` test function `φ` satisfying `φ(-ε) = 0` yields `φ(0) • q(r)`. -/
theorem intervalIntegral_deriv_smul_stepOffSourceCurrent
    (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : Fin 3 → ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 < ε) (hφ_neg : φ (-ε) = 0) :
    (∫ t in (-ε)..ε, deriv φ t • stepOffSourceCurrent q r t) = φ 0 • q r := by
  have hcont_deriv : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hint_neg :
      IntervalIntegrable (fun t ↦ deriv φ t • stepOffSourceCurrent q r t) volume (-ε) 0 := by
    refine ((hcont_deriv.smul (continuous_const (y := q r))).intervalIntegrable
      (-ε) 0).congr_uIoo ?_
    rw [uIoo_of_le (neg_nonpos.mpr hε.le)]
    intro t ht
    simp [stepOffSourceCurrent_eq_of_neg ht.2]
  have hint_pos :
      IntervalIntegrable (fun t ↦ deriv φ t • stepOffSourceCurrent q r t) volume 0 ε := by
    refine (IntervalIntegrable.zero).congr_uIoo ?_
    rw [uIoo_of_le hε.le]
    intro t ht
    simp [stepOffSourceCurrent_eq_zero_of_pos ht.1]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  have hleft :
      (∫ t in (-ε)..0, deriv φ t • stepOffSourceCurrent q r t) = φ 0 • q r := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun t ↦ deriv φ t • q r)
        (neg_nonpos.mpr hε.le) (fun t ht ↦ by simp [stepOffSourceCurrent_eq_of_neg ht.2]),
      intervalIntegral.integral_smul_const,
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ (hφ.differentiable one_ne_zero).differentiableAt)
        (hcont_deriv.intervalIntegrable (-ε) 0),
      hφ_neg, sub_zero]
  have hright :
      (∫ t in (0 : ℝ)..ε, deriv φ t • stepOffSourceCurrent q r t) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (0 : Fin 3 → ℝ)) hε.le
        (fun t ht ↦ by simp [stepOffSourceCurrent_eq_zero_of_pos ht.1]),
      intervalIntegral.integral_zero]
  rw [hsplit, hleft, hright, add_zero]

/-- Weak time-derivative pairing for a causal field `t ↦ if 0 ≤ t then σ r • e r t else 0`
against a `C¹` test function `φ` vanishing at `ε`: integration by parts extracts the initial
jump `φ(0) • (σ r • e(r, 0))` matching `intervalIntegral_deriv_smul_stepOffSourceCurrent` to
enforce `\label{eq:source}`. -/
theorem intervalIntegral_deriv_smul_stepOn_eq
    (σ : (Fin 3 → ℝ) → ℝ) (e : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (e' : ℝ → Fin 3 → ℝ) (r : Fin 3 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (he_cont : ContinuousOn (e r) (Icc 0 ε))
    (he_deriv : ∀ t ∈ Ioo 0 ε, HasDerivAt (e r) (e' t) t)
    (he'_int : IntervalIntegrable e' volume 0 ε)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_pos : φ ε = 0) :
    -(∫ t in (-ε)..ε, deriv φ t • (if 0 ≤ t then σ r • e r t else 0)) =
      φ 0 • (σ r • e r 0) + ∫ t in (0 : ℝ)..ε, φ t • (σ r • e' t) := by
  have hcont_deriv : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hint_neg :
      IntervalIntegrable (fun t ↦ deriv φ t • (if 0 ≤ t then σ r • e r t else 0))
        volume (-ε) 0 := by
    refine (IntervalIntegrable.zero).congr_uIoo ?_
    rw [uIoo_of_le (neg_nonpos.mpr hε.le)]
    intro t ht
    simp [not_le.mpr ht.2]
  have hcont_prod : ContinuousOn (fun t ↦ deriv φ t • (σ r • e r t)) (Icc 0 ε) :=
    hcont_deriv.continuousOn.smul (he_cont.const_smul (σ r))
  have hint_pos :
      IntervalIntegrable (fun t ↦ deriv φ t • (if 0 ≤ t then σ r • e r t else 0))
        volume 0 ε := by
    refine (hcont_prod.intervalIntegrable_of_Icc hε.le).congr_uIoo ?_
    rw [uIoo_of_le hε.le]
    intro t ht
    simp [ht.1.le]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  have hleft :
      (∫ t in (-ε)..0, deriv φ t • (if 0 ≤ t then σ r • e r t else 0)) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (0 : Fin 3 → ℝ))
        (neg_nonpos.mpr hε.le) (fun t ht ↦ by simp [not_le.mpr ht.2]),
      intervalIntegral.integral_zero]
  have hright_congr :
      (∫ t in (0 : ℝ)..ε, deriv φ t • (if 0 ≤ t then σ r • e r t else 0)) =
        ∫ t in (0 : ℝ)..ε, deriv φ t • (σ r • e r t) :=
    intervalIntegral.integral_congr_Ioo_of_le (g := fun t ↦ deriv φ t • (σ r • e r t))
      hε.le (fun t ht ↦ by simp [ht.1.le])
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := φ) (u' := deriv φ) (v := fun t ↦ σ r • e r t) (v' := fun t ↦ σ r • e' t)
    (a := 0) (b := ε)
    hφ.continuous.continuousOn
    (by rw [uIcc_of_le hε.le]; exact he_cont.const_smul (σ r))
    (fun t _ ↦ (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    (fun t ht ↦ by
      rw [min_eq_left hε.le, max_eq_right hε.le] at ht
      exact (he_deriv t ht).const_smul (σ r))
    (hcont_deriv.intervalIntegrable 0 ε)
    (he'_int.smul (σ r))
  rw [hφ_pos, zero_smul, zero_sub] at hibp
  rw [hsplit, hleft, zero_add, hright_congr, hibp]
  abel

/-! ### 3. Tangential boundary condition, Maxwell IVP, and local Poynting dissipation -/

/-- Vanishing tangential electric trace `n × e = 0` along `bdry`. -/
def HasZeroTangentialTrace (e normal : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (bdry : Set (Fin 3 → ℝ)) : Prop :=
  ∀ r ∈ bdry, normal r ⨯₃ e r = 0

/-- Definitional unfolding of `HasZeroTangentialTrace`. -/
theorem hasZeroTangentialTrace_def (e normal : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (bdry : Set (Fin 3 → ℝ)) :
    HasZeroTangentialTrace e normal bdry = ∀ r ∈ bdry, normal r ⨯₃ e r = 0 :=
  rfl

@[simp, grind =]
theorem hasZeroTangentialTrace_iff (e normal : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (bdry : Set (Fin 3 → ℝ)) :
    HasZeroTangentialTrace e normal bdry ↔ ∀ r ∈ bdry, normal r ⨯₃ e r = 0 :=
  Iff.rfl

/-- Quasi-static Maxwell initial-value problem (`\label{eq:ivp}`–`\label{eq:source}`):
for `t > 0` on `Ω`, `∇ × (μ⁻¹ ∇ × e(·, t)) + σ ∂_t e = 0`; along `bdry` for `t > 0`,
`n × e(·, t) = 0`; and at `t = 0` on `Ω`, `σ e|_{t=0} = q`. -/
structure IsQuasiStaticMaxwellIVP (Ω bdry : Set (Fin 3 → ℝ))
    (normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (μ σ : (Fin 3 → ℝ) → ℝ)
    (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (e : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) : Prop where
  /-- Spatial differentiability of `e(·, t)` on `Ω` for `t > 0`. -/
  space_diff : ∀ t, 0 < t → ∀ r ∈ Ω, DifferentiableAt ℝ (fun s ↦ e s t) r
  /-- Temporal differentiability of `e(r, ·)` on `Ω` for `t > 0`. -/
  time_diff : ∀ r ∈ Ω, ∀ t, 0 < t → DifferentiableAt ℝ (fun τ ↦ e r τ) t
  /-- Quasi-static curl-curl diffusion equation. -/
  pde : ∀ r ∈ Ω, ∀ t, 0 < t →
    curl3D (fun s ↦ (μ s)⁻¹ • curl3D (fun x ↦ e x t) s) r + σ r • deriv (e r) t = 0
  /-- Vanishing tangential electric field on the boundary. -/
  bc : ∀ t, 0 < t → HasZeroTangentialTrace (fun r ↦ e r t) normal bdry
  /-- Initial impulse condition at `t = 0`. -/
  initial : ∀ r ∈ Ω, σ r • e r 0 = q r

/-- Time derivative of the quadratic energy density `(1 / 2) * c * (u t ⬝ᵥ u t)`. -/
theorem hasDerivAt_half_mul_dotProduct_self {u : ℝ → Fin 3 → ℝ} {t : ℝ} (c : ℝ)
    (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * c * (u τ ⬝ᵥ u τ)) (c * (u t ⬝ᵥ deriv u t)) t := by
  have hcoord (i : Fin 3) : HasDerivAt (fun τ ↦ u τ i) (deriv u t i) t :=
    hasDerivAt_pi.1 hu.hasDerivAt i
  have hsq (i : Fin 3) : HasDerivAt (fun τ ↦ u τ i * u τ i)
      (deriv u t i * u t i + u t i * deriv u t i) t :=
    (hcoord i).fun_mul (hcoord i)
  have hdot : HasDerivAt (fun τ ↦ u τ ⬝ᵥ u τ) (2 * (u t ⬝ᵥ deriv u t)) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsq i
    convert hsum using 1
    · ext τ
      simp [dotProduct]
    · simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  convert hdot.const_mul ((1 / 2 : ℝ) * c) using 1
  ring

/-- Local Poynting / energy dissipation identity for a solution of `IsQuasiStaticMaxwellIVP`
at `(r, t)` with `r ∈ Ω`, `0 < t`, and differentiable `μ⁻¹ • curl3D (e · t)`. -/
theorem local_poynting_dissipation_of_isQuasiStaticMaxwellIVP
    {Ω bdry : Set (Fin 3 → ℝ)} {normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {μ σ : (Fin 3 → ℝ) → ℝ} {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {e : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    (he : IsQuasiStaticMaxwellIVP Ω bdry normal μ σ q e)
    {r : Fin 3 → ℝ} {t : ℝ} (hr : r ∈ Ω) (ht : 0 < t)
    (hH : DifferentiableAt ℝ (fun s ↦ (μ s)⁻¹ • curl3D (fun x ↦ e x t) s) r) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * σ r * (e r τ ⬝ᵥ e r τ))
        (σ r * (e r t ⬝ᵥ deriv (e r) t)) t ∧
      (μ r)⁻¹ * (curl3D (fun x ↦ e x t) r ⬝ᵥ curl3D (fun x ↦ e x t) r) +
        (1 / 2 : ℝ) * σ r * deriv (fun τ ↦ e r τ ⬝ᵥ e r τ) t =
      div3D (fun s ↦ e s t ⨯₃ ((μ s)⁻¹ • curl3D (fun x ↦ e x t) s)) r := by
  have hderiv := hasDerivAt_half_mul_dotProduct_self (σ r) (he.time_diff r hr t ht)
  refine ⟨hderiv, ?_⟩
  have hdot : HasDerivAt (fun τ ↦ e r τ ⬝ᵥ e r τ) (2 * (e r t ⬝ᵥ deriv (e r) t)) t := by
    have h1 := hasDerivAt_half_mul_dotProduct_self (1 : ℝ) (he.time_diff r hr t ht)
    convert h1.const_mul (2 : ℝ) using 1
    · ext τ
      ring
    · ring
  have hdiv := div3D_cross_eq (he.space_diff t ht r hr) hH
  have hpde := congrArg (fun v ↦ e r t ⬝ᵥ v) (he.pde r hr t ht)
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at hpde
  have hpde' :
      -(e r t ⬝ᵥ curl3D (fun s ↦ (μ s)⁻¹ • curl3D (fun x ↦ e x t) s) r) =
        σ r * (e r t ⬝ᵥ deriv (e r) t) :=
    neg_eq_of_add_eq_zero_right hpde
  rw [hdot.deriv, hdiv, smul_dotProduct, smul_eq_mul, sub_eq_add_neg, hpde']
  ring

/-- Swapped cross-product form of `local_poynting_dissipation_of_isQuasiStaticMaxwellIVP`,
matching the outgoing Poynting sign `-∇ · ((μ⁻¹ ∇ × e) × e)`. -/
theorem local_poynting_dissipation_neg_cross
    {Ω bdry : Set (Fin 3 → ℝ)} {normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {μ σ : (Fin 3 → ℝ) → ℝ} {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {e : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    (he : IsQuasiStaticMaxwellIVP Ω bdry normal μ σ q e)
    {r : Fin 3 → ℝ} {t : ℝ} (hr : r ∈ Ω) (ht : 0 < t)
    (hH : DifferentiableAt ℝ (fun s ↦ (μ s)⁻¹ • curl3D (fun x ↦ e x t) s) r) :
    (μ r)⁻¹ * (curl3D (fun x ↦ e x t) r ⬝ᵥ curl3D (fun x ↦ e x t) r) +
      (1 / 2 : ℝ) * σ r * deriv (fun τ ↦ e r τ ⬝ᵥ e r τ) t =
      -div3D (fun s ↦ ((μ s)⁻¹ • curl3D (fun x ↦ e x t) s) ⨯₃ e s t) r := by
  have hid := (local_poynting_dissipation_of_isQuasiStaticMaxwellIVP he hr ht hH).2
  have hneg :
      (fun s ↦ ((μ s)⁻¹ • curl3D (fun x ↦ e x t) s) ⨯₃ e s t) =
        -(fun s ↦ e s t ⨯₃ ((μ s)⁻¹ • curl3D (fun x ↦ e x t) s)) := by
    funext s
    exact (cross_anticomm (e s t) _).symm
  rw [hneg, div3D_neg, neg_neg]
  exact hid

/-- Local energy dissipation inequality when `0 < μ r`: the nonnegative curl-curl dissipation
`(μ r)⁻¹ |∇ × e|² ≥ 0` bounds the local rate of change of `σ |e|² / 2` by the divergence of the
flux `e × (μ⁻¹ ∇ × e)`. -/
theorem local_poynting_energy_rate_le_of_pos
    {Ω bdry : Set (Fin 3 → ℝ)} {normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {μ σ : (Fin 3 → ℝ) → ℝ} {q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {e : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    (he : IsQuasiStaticMaxwellIVP Ω bdry normal μ σ q e)
    {r : Fin 3 → ℝ} {t : ℝ} (hr : r ∈ Ω) (ht : 0 < t)
    (hμ : 0 < μ r)
    (hH : DifferentiableAt ℝ (fun s ↦ (μ s)⁻¹ • curl3D (fun x ↦ e x t) s) r) :
    (1 / 2 : ℝ) * σ r * deriv (fun τ ↦ e r τ ⬝ᵥ e r τ) t ≤
      div3D (fun s ↦ e s t ⨯₃ ((μ s)⁻¹ • curl3D (fun x ↦ e x t) s)) r := by
  have hid := (local_poynting_dissipation_of_isQuasiStaticMaxwellIVP he hr ht hH).2
  have hdiss :
      0 ≤ (μ r)⁻¹ * (curl3D (fun x ↦ e x t) r ⬝ᵥ curl3D (fun x ↦ e x t) r) := by
    refine mul_nonneg (inv_nonneg.mpr hμ.le) ?_
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  linarith

/-! ### 4. Non-vacuity and genuine analytic witness -/

/-- Curl of the rigid rotation field `r ↦ ![-r 1, r 0, 0]` is the constant vector `![0, 0, 2]`. -/
theorem curl3D_rotational_witness (r : Fin 3 → ℝ) :
    curl3D (fun x ↦ ![-x 1, x 0, 0]) r = ![0, 0, 2] := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi
      ![-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1),
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0, 0]
  have hL : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ![-x 1, x 0, 0]) L r := by
    refine hasFDerivAt_pi'.2 fun k ↦ ?_
    fin_cases k
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.neg
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
    · exact hasFDerivAt_const (0 : ℝ) r
  rw [curl3D_of_hasFDerivAt hL]
  ext i
  fin_cases i <;> simp [L]
  norm_num

/-- Explicit polynomial witness confirming `∇ × (∇ φ) = 0` for `φ(x) = x₀² x₁ + x₂`. -/
theorem curl3D_grad3D_poly_witness (r : Fin 3 → ℝ) :
    curl3D (grad3D (fun x ↦ x 0 ^ 2 * x 1 + x 2)) r = 0 := by
  refine curl3D_grad3D_eq_zero ?_
  have hp0 : ContDiffAt ℝ 2 (fun x : Fin 3 → ℝ ↦ x 0) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 2 (fun x : Fin 3 → ℝ ↦ x 1) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ 2 (fun x : Fin 3 → ℝ ↦ x 2) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
  exact ((hp0.pow 2).mul hp1).add hp2

/-- Decaying analytic electric field `e(r, t) = exp(-t) • ![0, sin(r₀), 0]`. -/
noncomputable def analyticMaxwellField (r : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  Real.exp (-t) • ![0, Real.sin (r 0), 0]

/-- Initial spatial source trace `q(r) = ![0, sin(r₀), 0]` for `analyticMaxwellField`. -/
noncomputable def analyticMaxwellSource (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, Real.sin (r 0), 0]

/-- The analytic Maxwell source is nontrivial. -/
theorem analyticMaxwellSource_ne_zero : analyticMaxwellSource ≠ 0 := by
  intro h
  have hv := congrFun (congrFun h ![Real.pi / 2, 0, 0]) 1
  simp [analyticMaxwellSource, Real.sin_pi_div_two] at hv

/-- The analytic Maxwell field is nontrivial. -/
theorem analyticMaxwellField_ne_zero : analyticMaxwellField ≠ 0 := by
  intro h
  have hv := congrFun (congrFun (congrFun h ![Real.pi / 2, 0, 0]) 0) 1
  simp [analyticMaxwellField, Real.sin_pi_div_two] at hv

private lemma hasFDerivAt_analyticMaxwellField (r : Fin 3 → ℝ) (t : ℝ) :
    HasFDerivAt (fun s ↦ analyticMaxwellField s t)
      (ContinuousLinearMap.pi
        ![0,
          (Real.exp (-t) * Real.cos (r 0)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0,
          0]) r := by
  refine hasFDerivAt_pi'.2 fun k ↦ ?_
  fin_cases k
  · simpa [analyticMaxwellField] using hasFDerivAt_const (0 : ℝ) r
  · have hsin :
        HasFDerivAt (fun s : Fin 3 → ℝ ↦ Real.sin (s 0))
          (Real.cos (r 0) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) r :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.sin
    have hmul := hsin.const_mul (Real.exp (-t))
    simpa [analyticMaxwellField, smul_smul] using hmul
  · simpa [analyticMaxwellField] using hasFDerivAt_const (0 : ℝ) r

/-- Spatial curl of `analyticMaxwellField`: `∇ × e(r, t) = ![0, 0, exp(-t) cos(r₀)]`. -/
theorem curl3D_analyticMaxwellField (r : Fin 3 → ℝ) (t : ℝ) :
    curl3D (fun s ↦ analyticMaxwellField s t) r = ![0, 0, Real.exp (-t) * Real.cos (r 0)] := by
  rw [curl3D_of_hasFDerivAt (hasFDerivAt_analyticMaxwellField r t)]
  ext i
  fin_cases i <;> simp

/-- Double curl of `analyticMaxwellField`: `∇ × (∇ × e(r, t)) = e(r, t)`. -/
theorem curl3D_curl3D_analyticMaxwellField (r : Fin 3 → ℝ) (t : ℝ) :
    curl3D (fun s ↦ curl3D (fun x ↦ analyticMaxwellField x t) s) r =
      analyticMaxwellField r t := by
  have hfn :
      (fun s ↦ curl3D (fun x ↦ analyticMaxwellField x t) s) =
        fun s ↦ ![0, 0, Real.exp (-t) * Real.cos (s 0)] := by
    ext s i
    rw [curl3D_analyticMaxwellField s t]
  rw [hfn]
  have hF :
      HasFDerivAt (fun s : Fin 3 → ℝ ↦ ![0, 0, Real.exp (-t) * Real.cos (s 0)])
        (ContinuousLinearMap.pi
          ![0, 0,
            (-(Real.exp (-t) * Real.sin (r 0))) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0]) r := by
    refine hasFDerivAt_pi'.2 fun k ↦ ?_
    fin_cases k
    · exact hasFDerivAt_const (0 : ℝ) r
    · exact hasFDerivAt_const (0 : ℝ) r
    · have hcos :
          HasFDerivAt (fun s : Fin 3 → ℝ ↦ Real.cos (s 0))
            ((-Real.sin (r 0)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) r :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.cos
      have hmul :
          HasFDerivAt (fun s : Fin 3 → ℝ ↦ Real.exp (-t) * Real.cos (s 0))
            ((-(Real.exp (-t) * Real.sin (r 0))) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) r := by
        convert hcos.const_mul (Real.exp (-t)) using 1
        ext v
        simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
      simpa using hmul
  rw [curl3D_of_hasFDerivAt hF]
  ext i
  fin_cases i <;> simp [analyticMaxwellField]

/-- Time derivative of `analyticMaxwellField`: `∂_t e(r, t) = -e(r, t)`. -/
theorem hasDerivAt_analyticMaxwellField (r : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (analyticMaxwellField r) (-analyticMaxwellField r t) t := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h :
      HasDerivAt (fun τ ↦ Real.exp (-τ) • (![0, Real.sin (r 0), 0] : Fin 3 → ℝ))
        ((-Real.exp (-t)) • (![0, Real.sin (r 0), 0] : Fin 3 → ℝ)) t :=
    hexp.smul_const (![0, Real.sin (r 0), 0] : Fin 3 → ℝ)
  rw [show -analyticMaxwellField r t = (-Real.exp (-t)) • (![0, Real.sin (r 0), 0] : Fin 3 → ℝ)
    from (neg_smul _ _).symm]
  exact h

/-- `analyticMaxwellField` solves `IsQuasiStaticMaxwellIVP` on `ℝ³` with boundary
`{r | r₀ = 0}`, unit material parameters `μ = 1`, `σ = 1`, and nontrivial initial source
`q(r) = ![0, sin(r₀), 0]`. -/
theorem isQuasiStaticMaxwellIVP_analyticMaxwellField
    (normal : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsQuasiStaticMaxwellIVP Set.univ {r : Fin 3 → ℝ | r 0 = 0} normal
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) analyticMaxwellSource analyticMaxwellField where
  space_diff t _ r _ := (hasFDerivAt_analyticMaxwellField r t).differentiableAt
  time_diff r _ t _ := (hasDerivAt_analyticMaxwellField r t).differentiableAt
  pde r _ t _ := by
    have hcurl :
        (fun s ↦ (1 : ℝ)⁻¹ • curl3D (fun x ↦ analyticMaxwellField x t) s) =
          fun s ↦ curl3D (fun x ↦ analyticMaxwellField x t) s := by
      ext s i
      simp
    rw [hcurl, curl3D_curl3D_analyticMaxwellField r t, (hasDerivAt_analyticMaxwellField r t).deriv]
    simp
  bc t _ r hr := by
    have hr0 : r 0 = 0 := hr
    have he0 : analyticMaxwellField r t = 0 := by
      ext i
      fin_cases i <;> simp [analyticMaxwellField, hr0]
    simp [he0]
  initial r _ := by
    simp [analyticMaxwellField, analyticMaxwellSource]

end TEMInversion
