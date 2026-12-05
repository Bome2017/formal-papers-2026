module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges
   to mathlib4, and Chain-Level d^2=0", arXiv:2605.01028 (v1), https://arxiv.org/abs/2605.01028v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Papers.arxiv_2605_01028.BoxForms

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bridge from `mathlib4` Exterior Derivative to Box Stokes and $d^2 = 0$

Formalizes coefficient extraction `toCoordNForm` from a `ContinuousAlternatingMap`-valued
differential $n$-form on $\mathbb{R}^{n+1}$ to a coordinate $n$-form `CoordNForm n`, proves the
bridge theorem identifying the top-form evaluation of `extDeriv` on standard basis vectors with
`extDerivCoord`, deduces the unified box Stokes theorem `stokes_extDeriv_smooth`, and establishes
abstract nilpotency `dd_zero_abstract` ($d^2 = 0$) and vanishing of double exterior derivative
integrals `stokes_dd_zero`.

Verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` or custom axioms.

## Main declarations

- **Coefficient extraction**: `Papers.arxiv_2605_01028.toCoordNForm`,
  `Papers.arxiv_2605_01028.toCoordNForm_def`,
  `Papers.arxiv_2605_01028.toCoordNForm_apply`,
  `Papers.arxiv_2605_01028.toCoordNForm_add`,
  `Papers.arxiv_2605_01028.toCoordNForm_smul`,
  `Papers.arxiv_2605_01028.toCoordNForm_neg`,
  `Papers.arxiv_2605_01028.toCoordNForm_zero`,
  `Papers.arxiv_2605_01028.toCoordNForm_isSmooth`.
- **Bridge theorem and unified box Stokes**:
  `Papers.arxiv_2605_01028.extDeriv_topCoeff_eq_extDerivCoord`,
  `Papers.arxiv_2605_01028.stokes_extDeriv_smooth`.
- **Nilpotency ($d^2 = 0$)**: `Papers.arxiv_2605_01028.dd_zero_abstract`,
  `Papers.arxiv_2605_01028.stokes_dd_zero`.

## Source correspondence

Covers Section 5 and the abstract $d^2 = 0$ part of Section 10 of `main.tex` (`arXiv:2605.01028v1`):
- Section 5: `toCoordNForm`, `extDeriv_topCoeff_eq_extDerivCoord`, `stokes_extDeriv_smooth`.
- Section 10: `dd_zero_abstract`, `stokes_dd_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01028

open scoped ContDiff

/-! ### 1. Coefficient Extraction from Abstract Differential Forms (Section 5) -/

/-- Extract the coordinate $n$-form coefficients of an abstract differential $n$-form
$\omega : \mathbb{R}^{n+1} \to \Lambda^n(\mathbb{R}^{n+1}, \mathbb{R})$ by evaluating $\omega(x)$
on the standard basis vectors omitting coordinate $i$. -/
def toCoordNForm {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    CoordNForm n :=
  fun i x ↦ omega x (fun k ↦ Pi.single (i.succAbove k) 1)

/-- Definitional unfolding of `toCoordNForm`. -/
theorem toCoordNForm_def {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    toCoordNForm omega = fun i x ↦ omega x (fun k ↦ Pi.single (i.succAbove k) 1) :=
  rfl

/-- Evaluation of `toCoordNForm`. -/
@[simp]
theorem toCoordNForm_apply {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    toCoordNForm omega i x = omega x (fun k ↦ Pi.single (i.succAbove k) 1) :=
  rfl

/-- Additivity of `toCoordNForm`. -/
theorem toCoordNForm_add {n : ℕ}
    (omega eta : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    toCoordNForm (omega + eta) = CoordNForm.add (toCoordNForm omega) (toCoordNForm eta) := by
  ext i x
  simp

/-- Scalar homogeneity of `toCoordNForm`. -/
theorem toCoordNForm_smul {n : ℕ} (c : ℝ)
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    toCoordNForm (c • omega) = CoordNForm.smul c (toCoordNForm omega) := by
  ext i x
  simp

/-- Negation compatibility of `toCoordNForm`. -/
theorem toCoordNForm_neg {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    toCoordNForm (-omega) = CoordNForm.neg (toCoordNForm omega) := by
  ext i x
  simp

/-- Vanishing of `toCoordNForm` on the zero differential $n$-form. -/
theorem toCoordNForm_zero (n : ℕ) :
    toCoordNForm (0 : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) =
      CoordNForm.zero n := by
  ext i x
  simp

/-- Coefficient extraction preserves global $C^\infty$ smoothness. -/
theorem toCoordNForm_isSmooth {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (homega : ContDiff ℝ ∞ omega) :
    IsSmooth (toCoordNForm omega) := by
  rw [isSmooth_iff]
  intro i
  let evalCLM : ((Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Fin (n + 1) → ℝ) ℝ
      (fun k ↦ Pi.single (i.succAbove k) 1)).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
  have hfn : toCoordNForm omega i = fun x ↦ evalCLM (omega x) := by
    ext x
    rfl
  rw [hfn]
  exact evalCLM.contDiff.comp homega

/-! ### 2. Bridge Theorem and Unified Box Stokes (Section 5) -/

/-- Bridge theorem: evaluating `mathlib4`'s abstract exterior derivative `extDeriv omega x` on the
standard basis tuple $(e_0, \ldots, e_n)$ equals `extDerivCoord (toCoordNForm omega) x`. -/
theorem extDeriv_topCoeff_eq_extDerivCoord {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin (n + 1) → ℝ)
    (homega : DifferentiableAt ℝ omega x) :
    extDeriv omega x (fun j ↦ Pi.single j 1) = extDerivCoord (toCoordNForm omega) x := by
  rw [extDeriv_apply homega (fun j ↦ Pi.single j 1), extDerivCoord_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn :
      (fun y ↦ omega y (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ))) =
        toCoordNForm omega i := by
    ext y
    rw [toCoordNForm_apply]
    rfl
  rw [hfn, zsmul_eq_mul]
  simp

/-- Unified Stokes theorem on boxes via `extDeriv`: for any globally $C^\infty$ differential
$n$-form $\omega$ on $\mathbb{R}^{n+1}$ and $a \le b$, the integral of
$(\mathrm{d}\omega)(x)(e_0, \ldots, e_n)$ over $[a, b]$ equals
`bdryIntegral (toCoordNForm omega) a b`. -/
theorem stokes_extDeriv_smooth {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (homega : ContDiff ℝ ∞ omega) :
    ∫ x in Set.Icc a b, extDeriv omega x (fun j ↦ Pi.single j 1) =
      bdryIntegral (toCoordNForm omega) a b := by
  have hdiff : ∀ x, DifferentiableAt ℝ omega x := fun x ↦ (homega.differentiable (by simp)) x
  have hcongr :
      (∫ x in Set.Icc a b, extDeriv omega x (fun j ↦ Pi.single j 1)) =
        boxIntegral (extDerivCoord (toCoordNForm omega)) a b := by
    rw [boxIntegral_def]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ extDeriv_topCoeff_eq_extDerivCoord omega x (hdiff x))
  rw [hcongr]
  exact stokes_smooth a b hle (toCoordNForm omega) (toCoordNForm_isSmooth omega homega)

/-! ### 3. Nilpotency of the Exterior Derivative ($d^2 = 0$, Section 10) -/

/-- For any globally $C^\infty$ differential $n$-form $\omega$ on $\mathbb{R}^{n+1}$, the iterated
exterior derivative $\mathrm{d}(\mathrm{d}\omega)$ vanishes identically. -/
theorem dd_zero_abstract {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (homega : ContDiff ℝ ∞ omega) :
    extDeriv (extDeriv omega) = 0 :=
  extDeriv_extDeriv homega (by simp)

/-- For any globally $C^\infty$ differential $n$-form $\omega$ on $\mathbb{R}^{n+1}$, box $[a, b]$,
and $(n+2)$-tuple of vectors $v$, the integral of $\mathrm{d}(\mathrm{d}\omega)(x)(v)$ over
$[a, b]$ vanishes. -/
theorem stokes_dd_zero {n : ℕ}
    (omega : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (homega : ContDiff ℝ ∞ omega)
    (a b : Fin (n + 1) → ℝ)
    (v : Fin (n + 2) → (Fin (n + 1) → ℝ)) :
    ∫ x in Set.Icc a b, extDeriv (extDeriv omega) x v = 0 := by
  simp [dd_zero_abstract omega homega]

end Papers.arxiv_2605_01028
