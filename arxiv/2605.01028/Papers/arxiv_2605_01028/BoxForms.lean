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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Coordinate $n$-Forms, Box Stokes, and Algebraic Properties

Formalizes coordinate $n$-forms on $\mathbb{R}^{n+1}$, their exterior derivative via signed
coefficients, box and boundary integrals, the general and $C^\infty$ box Stokes theorems,
linearity and Leibniz rules for the coordinate exterior derivative, concrete examples, and
functoriality of coefficient precomposition by continuous linear maps.

Verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` or custom axioms.

## Main declarations

- **Coordinate $n$-forms and operations**: `Papers.arxiv_2605_01028.CoordNForm`,
  `Papers.arxiv_2605_01028.CoordNForm.ext`, `Papers.arxiv_2605_01028.CoordNForm.zero`,
  `Papers.arxiv_2605_01028.CoordNForm.zero_def`,
  `Papers.arxiv_2605_01028.CoordNForm.zero_apply`, `Papers.arxiv_2605_01028.CoordNForm.add`,
  `Papers.arxiv_2605_01028.CoordNForm.add_def`,
  `Papers.arxiv_2605_01028.CoordNForm.add_apply`, `Papers.arxiv_2605_01028.CoordNForm.neg`,
  `Papers.arxiv_2605_01028.CoordNForm.neg_def`,
  `Papers.arxiv_2605_01028.CoordNForm.neg_apply`, `Papers.arxiv_2605_01028.CoordNForm.smul`,
  `Papers.arxiv_2605_01028.CoordNForm.smul_def`,
  `Papers.arxiv_2605_01028.CoordNForm.smul_apply`,
  `Papers.arxiv_2605_01028.CoordNForm.smulFun`,
  `Papers.arxiv_2605_01028.CoordNForm.smulFun_def`,
  `Papers.arxiv_2605_01028.CoordNForm.smulFun_apply`.
- **Signed coefficients, exterior derivative, and box integrals**:
  `Papers.arxiv_2605_01028.signedCoeff`, `Papers.arxiv_2605_01028.signedCoeff_def`,
  `Papers.arxiv_2605_01028.signedCoeff_apply`, `Papers.arxiv_2605_01028.extDerivCoord`,
  `Papers.arxiv_2605_01028.extDerivCoord_def`, `Papers.arxiv_2605_01028.extDerivCoord_eq_sum`,
  `Papers.arxiv_2605_01028.boxIntegral`, `Papers.arxiv_2605_01028.boxIntegral_def`,
  `Papers.arxiv_2605_01028.bdryIntegral`, `Papers.arxiv_2605_01028.bdryIntegral_def`.
- **Box Stokes theorems and smoothness**: `Papers.arxiv_2605_01028.stokes_on_box`,
  `Papers.arxiv_2605_01028.IsSmooth`, `Papers.arxiv_2605_01028.isSmooth_def`,
  `Papers.arxiv_2605_01028.isSmooth_iff`, `Papers.arxiv_2605_01028.IsSmooth.continuous`,
  `Papers.arxiv_2605_01028.IsSmooth.differentiable`,
  `Papers.arxiv_2605_01028.IsSmooth.differentiableAt`, `Papers.arxiv_2605_01028.IsSmooth.add`,
  `Papers.arxiv_2605_01028.IsSmooth.smul`, `Papers.arxiv_2605_01028.IsSmooth.neg`,
  `Papers.arxiv_2605_01028.IsSmooth.zero`, `Papers.arxiv_2605_01028.IsSmooth.smulFun`,
  `Papers.arxiv_2605_01028.stokes_smooth`.
- **Algebraic properties and concrete examples**: `Papers.arxiv_2605_01028.extDerivCoord_add`,
  `Papers.arxiv_2605_01028.extDerivCoord_smul`, `Papers.arxiv_2605_01028.extDerivCoord_neg`,
  `Papers.arxiv_2605_01028.extDerivCoord_zero`, `Papers.arxiv_2605_01028.stokes_smooth_add`,
  `Papers.arxiv_2605_01028.extDerivCoord_smulFun`,
  `Papers.arxiv_2605_01028.extDerivCoord_const`,
  `Papers.arxiv_2605_01028.extDerivCoord_coord0_1d`.
- **Linear coefficient precomposition**: `Papers.arxiv_2605_01028.coeffPrecomp`,
  `Papers.arxiv_2605_01028.coeffPrecomp_def`, `Papers.arxiv_2605_01028.coeffPrecomp_apply`,
  `Papers.arxiv_2605_01028.coeffPrecomp_smooth`, `Papers.arxiv_2605_01028.coeffPrecomp_comp`,
  `Papers.arxiv_2605_01028.coeffPrecomp_id`, `Papers.arxiv_2605_01028.coeffPrecomp_add`,
  `Papers.arxiv_2605_01028.coeffPrecomp_smul`, `Papers.arxiv_2605_01028.stokes_coeffPrecomp`.

## Source correspondence

Covers Sections 3, 4, 8, and 9 of `main.tex` (`arXiv:2605.01028v1`):
- Section 3: `CoordNForm`, `signedCoeff`, `extDerivCoord`, `boxIntegral`,
  `bdryIntegral`.
- Section 4: `stokes_on_box`, `IsSmooth`,
  `stokes_smooth`.
- Section 8: `extDerivCoord_add`, `extDerivCoord_smul`,
  `extDerivCoord_neg`, `extDerivCoord_zero`, `stokes_smooth_add`,
  `extDerivCoord_smulFun`, `extDerivCoord_const`,
  `extDerivCoord_coord0_1d`.
- Section 9: `coeffPrecomp`, `coeffPrecomp_smooth`,
  `coeffPrecomp_comp`, `coeffPrecomp_id`, `coeffPrecomp_add`, `coeffPrecomp_smul`,
  `stokes_coeffPrecomp` (named `coeffPrecomp*` rather than `pullback*` to distinguish
  coefficient-wise precomposition from the Fréchet-derivative pullback on singular cubes).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01028

/-! ### 1. Coordinate $n$-Forms and Pointwise Operations (Section 3) -/

/-- A coordinate $n$-form on $\mathbb{R}^{n+1}$, represented by its $n + 1$ coefficient functions
$\omega_i : \mathbb{R}^{n+1} \to \mathbb{R}$. -/
abbrev CoordNForm (n : ℕ) : Type := Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ

/-- Two coordinate $n$-forms are equal when all of their coefficient functions agree pointwise. -/
theorem CoordNForm.ext {n : ℕ} {ω η : CoordNForm n} (h : ∀ i x, ω i x = η i x) : ω = η :=
  funext fun i ↦ funext fun x ↦ h i x

/-- The zero coordinate $n$-form on $\mathbb{R}^{n+1}$. -/
def CoordNForm.zero (n : ℕ) : CoordNForm n :=
  fun _ _ ↦ 0

/-- Definitional unfolding of `CoordNForm.zero`. -/
theorem CoordNForm.zero_def (n : ℕ) : CoordNForm.zero n = fun _ _ ↦ 0 :=
  rfl

/-- Evaluation of `CoordNForm.zero`. -/
@[simp]
theorem CoordNForm.zero_apply {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    CoordNForm.zero n i x = 0 :=
  rfl

/-- Pointwise sum of two coordinate $n$-forms on $\mathbb{R}^{n+1}$. -/
def CoordNForm.add {n : ℕ} (ω η : CoordNForm n) : CoordNForm n :=
  fun i x ↦ ω i x + η i x

/-- Definitional unfolding of `CoordNForm.add`. -/
theorem CoordNForm.add_def {n : ℕ} (ω η : CoordNForm n) :
    CoordNForm.add ω η = fun i x ↦ ω i x + η i x :=
  rfl

/-- Evaluation of `CoordNForm.add`. -/
@[simp]
theorem CoordNForm.add_apply {n : ℕ} (ω η : CoordNForm n) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    CoordNForm.add ω η i x = ω i x + η i x :=
  rfl

/-- Pointwise negation of a coordinate $n$-form on $\mathbb{R}^{n+1}$. -/
def CoordNForm.neg {n : ℕ} (ω : CoordNForm n) : CoordNForm n :=
  fun i x ↦ -ω i x

/-- Definitional unfolding of `CoordNForm.neg`. -/
theorem CoordNForm.neg_def {n : ℕ} (ω : CoordNForm n) :
    CoordNForm.neg ω = fun i x ↦ -ω i x :=
  rfl

/-- Evaluation of `CoordNForm.neg`. -/
@[simp]
theorem CoordNForm.neg_apply {n : ℕ} (ω : CoordNForm n) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    CoordNForm.neg ω i x = -ω i x :=
  rfl

/-- Constant scalar multiple of a coordinate $n$-form on $\mathbb{R}^{n+1}$. -/
def CoordNForm.smul {n : ℕ} (c : ℝ) (ω : CoordNForm n) : CoordNForm n :=
  fun i x ↦ c * ω i x

/-- Definitional unfolding of `CoordNForm.smul`. -/
theorem CoordNForm.smul_def {n : ℕ} (c : ℝ) (ω : CoordNForm n) :
    CoordNForm.smul c ω = fun i x ↦ c * ω i x :=
  rfl

/-- Evaluation of `CoordNForm.smul`. -/
@[simp]
theorem CoordNForm.smul_apply {n : ℕ} (c : ℝ) (ω : CoordNForm n) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    CoordNForm.smul c ω i x = c * ω i x :=
  rfl

/-- Pointwise multiplication of a coordinate $n$-form by a scalar function
$f : \mathbb{R}^{n+1} \to \mathbb{R}$. -/
def CoordNForm.smulFun {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (ω : CoordNForm n) :
    CoordNForm n :=
  fun i x ↦ f x * ω i x

/-- Definitional unfolding of `CoordNForm.smulFun`. -/
theorem CoordNForm.smulFun_def {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (ω : CoordNForm n) :
    CoordNForm.smulFun f ω = fun i x ↦ f x * ω i x :=
  rfl

/-- Evaluation of `CoordNForm.smulFun`. -/
@[simp]
theorem CoordNForm.smulFun_apply {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (ω : CoordNForm n)
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    CoordNForm.smulFun f ω i x = f x * ω i x :=
  rfl

/-! ### 2. Signed Coefficients, Exterior Derivative, and Box Integrals (Section 3) -/

/-- The $i$-th signed coefficient $(-1)^i \omega_i(x)$ of a coordinate $n$-form $\omega$, turning
the coordinate exterior derivative into the divergence of $(f_0, \ldots, f_n)$. -/
def signedCoeff {n : ℕ} (ω : CoordNForm n) (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  (-1 : ℝ) ^ (i : ℕ) * ω i x

/-- Definitional unfolding of `signedCoeff`. -/
theorem signedCoeff_def {n : ℕ} (ω : CoordNForm n) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    signedCoeff ω i x = (-1 : ℝ) ^ (i : ℕ) * ω i x :=
  rfl

/-- Evaluation of `signedCoeff`. -/
@[simp]
theorem signedCoeff_apply {n : ℕ} (ω : CoordNForm n) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    signedCoeff ω i x = (-1 : ℝ) ^ (i : ℕ) * ω i x :=
  rfl

/-- Top-form coefficient $\sum_{i=0}^{n} (-1)^i \frac{\partial \omega_i}{\partial x_i}(x)$ of
the exterior derivative $\mathrm{d}\omega$ at $x \in \mathbb{R}^{n+1}$. -/
noncomputable def extDerivCoord {n : ℕ} (ω : CoordNForm n) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (ω i) x) (Pi.single i 1)

/-- Definitional unfolding of `extDerivCoord`. -/
theorem extDerivCoord_def {n : ℕ} (ω : CoordNForm n) (x : Fin (n + 1) → ℝ) :
    extDerivCoord ω x =
      ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (ω i) x) (Pi.single i 1) :=
  rfl

/-- Expanded sum formula for `extDerivCoord`. -/
theorem extDerivCoord_eq_sum {n : ℕ} (ω : CoordNForm n) (x : Fin (n + 1) → ℝ) :
    extDerivCoord ω x =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (ω i) x (Pi.single i 1) := by
  rw [extDerivCoord_def]
  simp only [smul_apply, smul_eq_mul]

/-- Bochner set integral of $g : \mathbb{R}^{n+1} \to \mathbb{R}$ over the closed axis-aligned
box $[a, b] \subseteq \mathbb{R}^{n+1}$. -/
noncomputable def boxIntegral {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ)
    (a b : Fin (n + 1) → ℝ) : ℝ :=
  ∫ x in Set.Icc a b, g x

/-- Definitional unfolding of `boxIntegral`. -/
theorem boxIntegral_def {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (a b : Fin (n + 1) → ℝ) :
    boxIntegral g a b = ∫ x in Set.Icc a b, g x :=
  rfl

/-- Oriented boundary integral of a coordinate $n$-form $\omega$ over $\partial [a, b]$, summing
the front-face minus back-face integrals of `signedCoeff ω i` across all $i$. -/
noncomputable def bdryIntegral {n : ℕ} (ω : CoordNForm n) (a b : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1),
    ((∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        signedCoeff ω i (Fin.insertNth i (b i) x)) -
      ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        signedCoeff ω i (Fin.insertNth i (a i) x))

/-- Definitional unfolding of `bdryIntegral`. -/
theorem bdryIntegral_def {n : ℕ} (ω : CoordNForm n) (a b : Fin (n + 1) → ℝ) :
    bdryIntegral ω a b =
      ∑ i : Fin (n + 1),
        ((∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            signedCoeff ω i (Fin.insertNth i (b i) x)) -
          ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
            signedCoeff ω i (Fin.insertNth i (a i) x)) :=
  rfl

/-! ### 3. Main Box Stokes Theorems and Smoothness (Section 4) -/

open MeasureTheory in
/-- Stokes' theorem on an axis-aligned box $[a, b] \subseteq \mathbb{R}^{n+1}$ (`a ≤ b`) for a
coordinate $n$-form `omega` whose signed coefficients are continuous on $[a, b]$, differentiable
with derivative `(-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (omega i) x` off a countable set `s` in the
interior, and have integrable divergence on $[a, b]$. -/
theorem stokes_on_box {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (omega : CoordNForm n)
    (s : Set (Fin (n + 1) → ℝ)) (hs : s.Countable)
    (hc : ∀ i, ContinuousOn (signedCoeff omega i) (Set.Icc a b))
    (hd : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      ∀ i, HasFDerivAt (signedCoeff omega i)
        ((-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (omega i) x) x)
    (hi : IntegrableOn (fun x ↦ ∑ i : Fin (n + 1),
      ((-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (omega i) x) (Pi.single i 1))
      (Set.Icc a b)) :
    boxIntegral (extDerivCoord omega) a b = bdryIntegral omega a b := by
  rw [boxIntegral_def, bdryIntegral_def]
  simp_rw [extDerivCoord_def]
  exact integral_divergence_of_hasFDerivAt_off_countable'
    a b hle (signedCoeff omega)
    (fun i x ↦ (-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (omega i) x)
    s hs hc hd hi

open scoped ContDiff in
/-- A coordinate $n$-form $\omega$ on $\mathbb{R}^{n+1}$ is smooth ($C^\infty$) when every
coefficient function $\omega_i : \mathbb{R}^{n+1} \to \mathbb{R}$ satisfies
`ContDiff ℝ ∞ (omega i)`. -/
def IsSmooth {n : ℕ} (omega : CoordNForm n) : Prop :=
  ∀ i : Fin (n + 1), ContDiff ℝ ∞ (omega i)

open scoped ContDiff in
/-- Definitional unfolding of `IsSmooth`. -/
theorem isSmooth_def {n : ℕ} (omega : CoordNForm n) :
    IsSmooth omega = (∀ i : Fin (n + 1), ContDiff ℝ ∞ (omega i)) :=
  rfl

open scoped ContDiff in
/-- Characterization of `IsSmooth`. -/
@[simp]
theorem isSmooth_iff {n : ℕ} (omega : CoordNForm n) :
    IsSmooth omega ↔ ∀ i : Fin (n + 1), ContDiff ℝ ∞ (omega i) :=
  Iff.rfl

/-- Every coefficient function of a smooth coordinate $n$-form is continuous. -/
theorem IsSmooth.continuous {n : ℕ} {omega : CoordNForm n} (homega : IsSmooth omega)
    (i : Fin (n + 1)) :
    Continuous (omega i) :=
  (homega i).continuous

/-- Every coefficient function of a smooth coordinate $n$-form is differentiable everywhere. -/
theorem IsSmooth.differentiable {n : ℕ} {omega : CoordNForm n} (homega : IsSmooth omega)
    (i : Fin (n + 1)) :
    Differentiable ℝ (omega i) :=
  (homega i).differentiable (by simp)

/-- Every coefficient function of a smooth coordinate $n$-form is differentiable at every point. -/
theorem IsSmooth.differentiableAt {n : ℕ} {omega : CoordNForm n} (homega : IsSmooth omega)
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    DifferentiableAt ℝ (omega i) x :=
  homega.differentiable i x

/-- The sum of two smooth coordinate $n$-forms is smooth. -/
theorem IsSmooth.add {n : ℕ} {omega eta : CoordNForm n} (homega : IsSmooth omega)
    (heta : IsSmooth eta) :
    IsSmooth (CoordNForm.add omega eta) :=
  fun i ↦ (homega i).add (heta i)

/-- A constant scalar multiple of a smooth coordinate $n$-form is smooth. -/
theorem IsSmooth.smul {n : ℕ} (c : ℝ) {omega : CoordNForm n} (homega : IsSmooth omega) :
    IsSmooth (CoordNForm.smul c omega) :=
  fun i ↦ contDiff_const.mul (homega i)

/-- The negation of a smooth coordinate $n$-form is smooth. -/
theorem IsSmooth.neg {n : ℕ} {omega : CoordNForm n} (homega : IsSmooth omega) :
    IsSmooth (CoordNForm.neg omega) :=
  fun i ↦ (homega i).neg

/-- The zero coordinate $n$-form is smooth. -/
theorem IsSmooth.zero (n : ℕ) : IsSmooth (CoordNForm.zero n) :=
  fun _ ↦ contDiff_const

open scoped ContDiff in
/-- Multiplying a smooth coordinate $n$-form by a smooth scalar function yields a smooth
coordinate $n$-form. -/
theorem IsSmooth.smulFun {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {omega : CoordNForm n} (homega : IsSmooth omega) :
    IsSmooth (CoordNForm.smulFun f omega) :=
  fun i ↦ hf.mul (homega i)

/-- Smooth box Stokes theorem: for any $a \le b$ in $\mathbb{R}^{n+1}$ and any smooth
coordinate $n$-form `omega`, the integral of `extDerivCoord omega` over $[a, b]$ equals
`bdryIntegral omega a b`. -/
theorem stokes_smooth {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (omega : CoordNForm n) (homega : IsSmooth omega) :
    boxIntegral (extDerivCoord omega) a b = bdryIntegral omega a b := by
  refine stokes_on_box a b hle omega ∅ Set.countable_empty ?_ ?_ ?_
  · intro i
    have hfn : signedCoeff omega i = fun y ↦ (-1 : ℝ) ^ (i : ℕ) * omega i y :=
      funext (signedCoeff_apply omega i)
    rw [hfn]
    exact (continuous_const.mul (homega.continuous i)).continuousOn
  · intro x _ i
    have hfn : signedCoeff omega i = fun y ↦ (-1 : ℝ) ^ (i : ℕ) * omega i y :=
      funext (signedCoeff_apply omega i)
    rw [hfn]
    exact (homega.differentiableAt i x).hasFDerivAt.const_mul ((-1 : ℝ) ^ (i : ℕ))
  · have hcont : Continuous (fun x ↦ ∑ i : Fin (n + 1),
        ((-1 : ℝ) ^ (i : ℕ) • fderiv ℝ (omega i) x) (Pi.single i 1)) := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      have hfderiv : Continuous (fderiv ℝ (omega i)) :=
        (homega i).continuous_fderiv (by simp)
      have heval : Continuous (fun x ↦ fderiv ℝ (omega i) x (Pi.single i 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp hfderiv
      simp_rw [smul_apply, smul_eq_mul]
      exact continuous_const.mul heval
    exact hcont.continuousOn.integrableOn_Icc

/-! ### 4. Algebraic Properties and Concrete Examples (Section 8) -/

/-- Additivity of `extDerivCoord` for pointwise differentiable coordinate
$n$-forms. -/
theorem extDerivCoord_add {n : ℕ} (omega eta : CoordNForm n) (x : Fin (n + 1) → ℝ)
    (homega : ∀ i, DifferentiableAt ℝ (omega i) x)
    (heta : ∀ i, DifferentiableAt ℝ (eta i) x) :
    extDerivCoord (CoordNForm.add omega eta) x = extDerivCoord omega x + extDerivCoord eta x := by
  rw [extDerivCoord_eq_sum, extDerivCoord_eq_sum, extDerivCoord_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd :
      fderiv ℝ (fun y ↦ omega i y + eta i y) x =
        fderiv ℝ (omega i) x + fderiv ℝ (eta i) x :=
    fderiv_add (homega i) (heta i)
  have hfn : CoordNForm.add omega eta i = fun y ↦ omega i y + eta i y := by
    ext y
    exact CoordNForm.add_apply omega eta i y
  rw [hfn, hadd, add_apply]
  ring

/-- Scalar homogeneity of `extDerivCoord`. -/
theorem extDerivCoord_smul {n : ℕ} (c : ℝ) (omega : CoordNForm n) (x : Fin (n + 1) → ℝ) :
    extDerivCoord (CoordNForm.smul c omega) x = c * extDerivCoord omega x := by
  rw [extDerivCoord_eq_sum, extDerivCoord_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : fderiv ℝ (c • omega i) x = c • fderiv ℝ (omega i) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := omega i) c) x
  have hfn : CoordNForm.smul c omega i = c • omega i := by
    ext y
    exact CoordNForm.smul_apply c omega i y
  rw [hfn, hsmul, smul_apply, smul_eq_mul]
  ring

/-- Negation compatibility of `extDerivCoord`. -/
theorem extDerivCoord_neg {n : ℕ} (omega : CoordNForm n) (x : Fin (n + 1) → ℝ) :
    extDerivCoord (CoordNForm.neg omega) x = -extDerivCoord omega x := by
  rw [extDerivCoord_eq_sum, extDerivCoord_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : CoordNForm.neg omega i = fun y ↦ -omega i y := by
    ext y
    exact CoordNForm.neg_apply omega i y
  rw [hfn, fderiv_fun_neg, neg_apply]
  ring

/-- Vanishing of `extDerivCoord` on the zero coordinate $n$-form. -/
theorem extDerivCoord_zero (n : ℕ) (x : Fin (n + 1) → ℝ) :
    extDerivCoord (CoordNForm.zero n) x = 0 := by
  rw [extDerivCoord_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfn : CoordNForm.zero n i = fun _ ↦ (0 : ℝ) :=
    funext (CoordNForm.zero_apply i)
  rw [hfn]
  simp

/-- Smooth box Stokes theorem applied to the sum of two smooth coordinate $n$-forms. -/
theorem stokes_smooth_add {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (omega eta : CoordNForm n) (ho : IsSmooth omega) (he : IsSmooth eta) :
    boxIntegral (extDerivCoord (CoordNForm.add omega eta)) a b =
      bdryIntegral (CoordNForm.add omega eta) a b :=
  stokes_smooth a b hle (CoordNForm.add omega eta) (ho.add he)

/-- Graded Leibniz rule for multiplying a coordinate $n$-form by a scalar function. -/
theorem extDerivCoord_smulFun {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (omega : CoordNForm n)
    (x : Fin (n + 1) → ℝ) (hf : DifferentiableAt ℝ f x)
    (homega : ∀ i, DifferentiableAt ℝ (omega i) x) :
    extDerivCoord (CoordNForm.smulFun f omega) x =
      f x * extDerivCoord omega x +
        ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ f x (Pi.single i 1) * omega i x := by
  rw [extDerivCoord_eq_sum, extDerivCoord_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : CoordNForm.smulFun f omega i = fun y ↦ f y * omega i y := by
    ext y
    exact CoordNForm.smulFun_apply f omega i y
  have hmul :
      fderiv ℝ (fun y ↦ f y * omega i y) x =
        f x • fderiv ℝ (omega i) x + omega i x • fderiv ℝ f x :=
    fderiv_fun_mul hf (homega i)
  rw [hfn, hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The exterior derivative of a constant coordinate $n$-form vanishes. -/
theorem extDerivCoord_const {n : ℕ} (c : ℝ) (x : Fin (n + 1) → ℝ) :
    extDerivCoord (fun _ _ ↦ c) x = 0 := by
  rw [extDerivCoord_eq_sum]
  simp

/-- In dimension $1$ ($n = 0$), the exterior derivative of the coordinate $0$-form $y \mapsto y_0$
equals $1$. -/
theorem extDerivCoord_coord0_1d (x : Fin 1 → ℝ) :
    extDerivCoord (fun (_ : Fin 1) (y : Fin 1 → ℝ) ↦ y 0) x = 1 := by
  rw [extDerivCoord_eq_sum, Fin.sum_univ_one]
  have hproj :
      (fun y : Fin 1 → ℝ ↦ y 0) =
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0 :
          (Fin 1 → ℝ) →L[ℝ] ℝ) :=
    rfl
  rw [hproj, ContinuousLinearMap.fderiv]
  simp

/-! ### 5. Coefficient Precomposition by Continuous Linear Maps (Section 9) -/

/-- Coefficient-wise precomposition $(A \cdot \omega)_i(x) := \omega_i(Ax)$ of a coordinate
$n$-form $\omega$ by a continuous linear endomorphism $A$ of $\mathbb{R}^{n+1}$. -/
def coeffPrecomp {n : ℕ} (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (omega : CoordNForm n) : CoordNForm n :=
  fun i x ↦ omega i (A x)

/-- Definitional unfolding of `coeffPrecomp`. -/
theorem coeffPrecomp_def {n : ℕ} (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (omega : CoordNForm n) :
    coeffPrecomp A omega = fun i x ↦ omega i (A x) :=
  rfl

/-- Evaluation of `coeffPrecomp`. -/
@[simp]
theorem coeffPrecomp_apply {n : ℕ} (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (omega : CoordNForm n) (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    coeffPrecomp A omega i x = omega i (A x) :=
  rfl

/-- Coefficient-wise precomposition by a continuous linear map preserves smoothness. -/
theorem coeffPrecomp_smooth {n : ℕ} (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    {omega : CoordNForm n} (homega : IsSmooth omega) :
    IsSmooth (coeffPrecomp A omega) := by
  rw [isSmooth_iff] at homega ⊢
  intro i
  exact (homega i).comp A.contDiff

/-- Contravariant functoriality of `coeffPrecomp` under composition of
continuous linear maps. -/
theorem coeffPrecomp_comp {n : ℕ} (A B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (omega : CoordNForm n) :
    coeffPrecomp A (coeffPrecomp B omega) = coeffPrecomp (B.comp A) omega := by
  ext i x
  simp

/-- Precomposition by the identity continuous linear map leaves a coordinate $n$-form unchanged. -/
theorem coeffPrecomp_id {n : ℕ} (omega : CoordNForm n) :
    coeffPrecomp (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) omega = omega := by
  ext i x
  simp

/-- Additivity of `coeffPrecomp` in the coordinate $n$-form argument. -/
theorem coeffPrecomp_add {n : ℕ} (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (omega eta : CoordNForm n) :
    coeffPrecomp A (CoordNForm.add omega eta) =
      CoordNForm.add (coeffPrecomp A omega) (coeffPrecomp A eta) := by
  ext i x
  simp

/-- Scalar homogeneity of `coeffPrecomp` in the coordinate $n$-form argument. -/
theorem coeffPrecomp_smul {n : ℕ} (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (c : ℝ) (omega : CoordNForm n) :
    coeffPrecomp A (CoordNForm.smul c omega) =
      CoordNForm.smul c (coeffPrecomp A omega) := by
  ext i x
  simp

/-- Smooth box Stokes theorem applied to the coefficient-wise precomposition of a smooth
coordinate $n$-form by a continuous linear map. -/
theorem stokes_coeffPrecomp {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (omega : CoordNForm n) (homega : IsSmooth omega) :
    boxIntegral (extDerivCoord (coeffPrecomp A omega)) a b =
      bdryIntegral (coeffPrecomp A omega) a b :=
  stokes_smooth a b hle (coeffPrecomp A omega) (coeffPrecomp_smooth A homega)

end Papers.arxiv_2605_01028
