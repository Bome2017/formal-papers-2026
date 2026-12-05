module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Hankel,
   Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of
   Biholomorphic Mappings on Complex Banach Spaces", arXiv:2607.12511,
   https://arxiv.org/abs/2607.12511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.HahnBanach

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions for Ozaki Close-to-Convex Mappings on Complex Banach Spaces

This module formalizes Section 1 of Sarkar and Das (`arXiv:2607.12511`): supporting linear
functionals $T(x)$ on complex Banach spaces, normalized locally biholomorphic mappings on the
open unit ball $\mathbb{B}$, normalized directional Taylor coefficients $A_n$, the one-variable
Ozaki close-to-convex class $\mathcal{F}_O(\lambda)$, the Banach-space class
$\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ of Ozaki convex-to-convex mappings of type B, the
one-dimensional reduction ($X = \mathbb{C}$), and the Hankel, Toeplitz, Hermitian--Toeplitz, and
generalized Zalcman functionals.

## Main declarations

* `supportFunctionals`, `nonempty_supportFunctionals`, `supportFunctionalsEquiv`: the set $T(x)$
  of unit-norm supporting functionals in `StrongDual ℂ X`, Hahn--Banach nonemptiness, and unimodular
  scaling equivalence $T(x) \simeq T(\xi x)$ for $\xi \neq 0$.
* `IsLocallyBiholomorphicOnBall`, `fderivInv`, `IsNormalizedOnBall`, `dirCoeff`: local
  biholomorphicity on `Metric.ball (0 : X) 1`, the inverse Fréchet derivative `X ≃L[ℂ] X`,
  normalization $F(0) = 0, DF(0) = I$, and directional coefficients $A_n$.
* `IsOzakiCloseToConvex`, `isOzakiCloseToConvex_iff_exists_caratheodory`, `IsOzakiTypeB`: the
  1D Ozaki close-to-convex class $\mathcal{F}_O(\lambda)$ and Banach-space class
  $\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ for $1/2 \le \lambda \le 1$.
* `hankelDet`, `toeplitzDet`, `hermitianToeplitzDet`, `zalcmanFunctional`: Hankel, Toeplitz,
  Hermitian--Toeplitz determinants and generalized Zalcman functional on sequences, 1D analytic
  functions, and Banach-space mappings.

## Source correspondence

In `Ozaki_convex_like.tex` (Section 1):
* Equations `\eqref{eq:A}`, `\eqref{eq:P}`, `\eqref{eq:An}`: `taylorCoeff`, `dirCoeff`.
* Supporting functionals $T(x)$ and scaling correspondence: `supportFunctionals`,
  `nonempty_supportFunctionals`, `supportFunctionalsEquiv`.
* Definition 1.1 (`\eqref{eq:Flambda}`): `IsOzakiCloseToConvex`,
  `isOzakiCloseToConvex_iff_exists_caratheodory`.
* Definition 1.2 and Remark 1.1: `ozakiAuxMap`, `IsOzakiTypeB`,
  `complex_supportFunctional_unique`, `complex_supportFunctional_ozakiAuxMap_div_norm`.
* Definitions 1.3--1.6: `hankelMatrix`, `hankelDet`, `toeplitzMatrix`, `toeplitzDet`,
  `hermitianToeplitzMatrix`, `hermitianToeplitzDet`, `zalcmanFunctional`.

## Formalization Notes

* Remark 1.1 (`Ozaki_convex_like.tex:185`) states the supporting functional on $X = \mathbb{C}$ as
  $T_z(w) = w / \lvert z \rvert$, omitting the phase factor $\lvert z \rvert / z$; see
  `complex_supportFunctional_unique` and `not_naive_complex_supportFunctional_mem`.
* Section 5 (`Ozaki_convex_like.tex:1012`) writes $2\mathrm{Re}(A_2^2 \overline{A_2})$ in
  place of $2\mathrm{Re}(A_2^2 \overline{A_3})$ in the expanded formula for $T_{3,1}(F)$;
  see `hermitianToeplitzDet_three_one_eq`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2607_12511

/-! ### Supporting functionals on complex Banach spaces -/

section SupportFunctionals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The set $T(x)$ of unit-norm continuous $\mathbb{C}$-linear functionals on $X$ attaining the
norm of $x$: $\{T_x \in X^* : T_x(x) = \|x\| \text{ and } \|T_x\| = 1\}$. -/
def supportFunctionals (x : X) : Set (StrongDual ℂ X) :=
  {T | T x = (‖x‖ : ℂ) ∧ ‖T‖ = 1}

/-- Membership characterization for `supportFunctionals`. -/
@[simp, grind =]
theorem mem_supportFunctionals_iff {x : X} {T : StrongDual ℂ X} :
    T ∈ supportFunctionals x ↔ T x = (‖x‖ : ℂ) ∧ ‖T‖ = 1 :=
  Iff.rfl

/-- By the Hahn--Banach theorem (`exists_dual_vector`), $T(x)$ is nonempty for every nonzero
$x \in X$. -/
theorem nonempty_supportFunctionals {x : X} (hx : x ≠ 0) :
    (supportFunctionals x).Nonempty := by
  obtain ⟨T, hT1, hTx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  exact ⟨T, hTx, hT1⟩

/-- Unimodular scaling of a supporting functional: for $\xi \in \mathbb{C} \setminus \{0\}$ and
$T_x \in T(x)$, the functional $(\|\xi\| / \xi) \cdot T_x$ belongs to $T(\xi x)$. -/
noncomputable def scaleSupportFunctional (ξ : ℂ) (T : StrongDual ℂ X) : StrongDual ℂ X :=
  ((‖ξ‖ : ℂ) / ξ) • T

/-- Scaling $T_x \in T(x)$ by $\|\xi\| / \xi$ produces an element of $T(\xi x)$ when
$\xi \neq 0$. -/
theorem scaleSupportFunctional_mem {x : X} {ξ : ℂ} (hξ : ξ ≠ 0)
    {T : StrongDual ℂ X} (hT : T ∈ supportFunctionals x) :
    scaleSupportFunctional ξ T ∈ supportFunctionals (ξ • x) := by
  have hnorm_ξ : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  refine ⟨?_, ?_⟩
  · simp only [scaleSupportFunctional, smul_apply, map_smul, smul_eq_mul, hT.1, norm_smul,
      Complex.ofReal_mul]
    field_simp [hξ]
  · rw [scaleSupportFunctional, norm_smul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, hT.2, mul_one, div_self hnorm_ξ]

/-- One-to-one correspondence between $T(x)$ and $T(\xi x)$ for $\xi \in \mathbb{C} \setminus \{0\}$
via $T_x \mapsto (\|\xi\| / \xi) T_x$. -/
noncomputable def supportFunctionalsEquiv (x : X) {ξ : ℂ} (hξ : ξ ≠ 0) :
    supportFunctionals x ≃ supportFunctionals (ξ • x) where
  toFun T := ⟨scaleSupportFunctional ξ T.1, scaleSupportFunctional_mem hξ T.2⟩
  invFun S := ⟨(ξ / (‖ξ‖ : ℂ)) • S.1, by
    have hnorm_ξ : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    have hS := scaleSupportFunctional_mem (inv_ne_zero hξ) S.2
    have hvec : ξ⁻¹ • ξ • x = x := inv_smul_smul₀ hξ x
    rw [hvec] at hS
    have heq : (ξ / (‖ξ‖ : ℂ)) • S.1 = scaleSupportFunctional ξ⁻¹ S.1 := by
      simp only [scaleSupportFunctional, norm_inv, Complex.ofReal_inv]
      congr 1
      field_simp [hξ, hnorm_ξ]
    rwa [heq]⟩
  left_inv T := by
    ext v
    have hnorm_ξ : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    simp only [scaleSupportFunctional, smul_apply, smul_eq_mul]
    field_simp [hξ, hnorm_ξ]
  right_inv S := by
    ext v
    have hnorm_ξ : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    simp only [scaleSupportFunctional, smul_apply, smul_eq_mul]
    field_simp [hξ, hnorm_ξ]

/-- On $X = \mathbb{C}$, for $z \neq 0$, the unique supporting functional in $T(z)$ is
$w \mapsto (\|z\| / z) w$. -/
theorem complex_supportFunctional_unique {z : ℂ} (hz : z ≠ 0) {T : StrongDual ℂ ℂ}
    (hT : T ∈ supportFunctionals z) (w : ℂ) :
    T w = ((‖z‖ : ℂ) / z) * w := by
  have hlin : T w = w * T 1 := by
    simpa [smul_eq_mul] using map_smul T w (1 : ℂ)
  have hz1 : T 1 * z = (‖z‖ : ℂ) := by
    have h := map_smul T z (1 : ℂ)
    simp only [smul_eq_mul, mul_one, hT.1] at h
    rw [mul_comm] at h
    exact h.symm
  have hT1 : T 1 = (‖z‖ : ℂ) / z := eq_div_of_mul_eq hz hz1
  rw [hlin, hT1]
  ring

/-- Counterexample to the literal display $T_z(w) = w / \|z\|$ in Remark 1.1
(`Ozaki_convex_like.tex:185`): at $z = i$, $w \mapsto w / \|i\|$ evaluates to $i \neq 1 = \|i\|$
on $z = i$. -/
theorem not_naive_complex_supportFunctional_mem :
    ((1 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∉ supportFunctionals Complex.I := by
  intro h
  have h1 := congrArg Complex.re h.1
  simp at h1

end SupportFunctionals

/-! ### Normalized locally biholomorphic mappings and directional coefficients -/

section BanachHolomorphic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A mapping $F : X \to X$ is locally biholomorphic on the open unit ball $\mathbb{B}$ if it is
complex differentiable on $\mathbb{B}$ and its Fréchet derivative $DF(x)$ is a continuous linear
automorphism $X \simeqL[\mathbb{C}] X$ at every $x \in \mathbb{B}$. -/
def IsLocallyBiholomorphicOnBall (F : X → X) : Prop :=
  DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
    ∀ x ∈ Metric.ball (0 : X) 1, ∃ L : X ≃L[ℂ] X, HasFDerivAt F (L : X →L[ℂ] X) x

/-- Definitional characterization of `IsLocallyBiholomorphicOnBall`. -/
@[simp, grind =]
theorem isLocallyBiholomorphicOnBall_iff {F : X → X} :
    IsLocallyBiholomorphicOnBall F ↔
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
        ∀ x ∈ Metric.ball (0 : X) 1, ∃ L : X ≃L[ℂ] X, HasFDerivAt F (L : X →L[ℂ] X) x :=
  Iff.rfl

/-- Chosen continuous linear automorphism representing $DF(x)$ when $F$ is locally
biholomorphic on $\mathbb{B}$ and $x \in \mathbb{B}$ (and `ContinuousLinearEquiv.refl ℂ X`
otherwise). -/
noncomputable def fderivEquiv (F : X → X) (x : X) : X ≃L[ℂ] X := by
  classical
  exact if h : IsLocallyBiholomorphicOnBall F ∧ x ∈ Metric.ball (0 : X) 1 then
    Classical.choose (h.1.2 x h.2)
  else
    ContinuousLinearEquiv.refl ℂ X

/-- The inverse Fréchet derivative $(DF(x))^{-1} \in \mathcal{L}(X, X)$ for a locally
biholomorphic mapping $F$ at $x \in \mathbb{B}$. -/
noncomputable def fderivInv (F : X → X) (x : X) : X →L[ℂ] X :=
  (fderivEquiv F x).symm.toContinuousLinearMap

/-- At $x \in \mathbb{B}$, `fderivEquiv F x` coincides with `fderiv ℂ F x`. -/
theorem fderivEquiv_coe_eq_fderiv {F : X → X} (hF : IsLocallyBiholomorphicOnBall F)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    (fderivEquiv F x : X →L[ℂ] X) = fderiv ℂ F x := by
  classical
  simp only [fderivEquiv, hF, hx, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (hF.2 x hx)).fderiv.symm

/-- Left inverse identity $(DF(x))^{-1}(DF(x) v) = v$ for $x \in \mathbb{B}$. -/
theorem fderivInv_apply_fderiv {F : X → X} (hF : IsLocallyBiholomorphicOnBall F)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) (v : X) :
    fderivInv F x (fderiv ℂ F x v) = v := by
  rw [fderivInv, ← fderivEquiv_coe_eq_fderiv hF hx]
  exact (fderivEquiv F x).symm_apply_apply v

/-- Right inverse identity $DF(x)((DF(x))^{-1} v) = v$ for $x \in \mathbb{B}$. -/
theorem fderiv_apply_fderivInv {F : X → X} (hF : IsLocallyBiholomorphicOnBall F)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) (v : X) :
    fderiv ℂ F x (fderivInv F x v) = v := by
  rw [fderivInv, ← fderivEquiv_coe_eq_fderiv hF hx]
  exact (fderivEquiv F x).apply_symm_apply v

/-- A mapping $F : X \to X$ is normalized on $\mathbb{B}$ if $F(0) = 0$ and $DF(0) = I$. -/
def IsNormalizedOnBall (F : X → X) : Prop :=
  F 0 = 0 ∧ fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X

/-- Definitional characterization of `IsNormalizedOnBall`. -/
@[simp, grind =]
theorem isNormalizedOnBall_iff {F : X → X} :
    IsNormalizedOnBall F ↔ F 0 = 0 ∧ fderiv ℂ F 0 = ContinuousLinearMap.id ℂ X :=
  Iff.rfl

/-- Normalized $n$th Taylor coefficient $f^{(n)}(0) / n!$ of a one-variable complex function. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Definitional formula for `taylorCoeff`. -/
theorem taylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff f n = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  rfl

/-- Normalized directional coefficient $A_n$ (`\eqref{eq:An}`) for $F : X \to X$, a unit vector
$x_0 \in X$, and a supporting functional $T_{x_0} \in T(x_0)$: $A_1 = 1$ and
$A_n = \frac{1}{n!} T_{x_0}\bigl(D^n F(0)(x_0, \ldots, x_0)\bigr)$ for $n \neq 1$. -/
noncomputable def dirCoeff (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (n : ℕ) : ℂ :=
  if n = 1 then 1
  else T (iteratedFDeriv ℂ n F 0 (fun _ : Fin n ↦ x₀)) / (n.factorial : ℂ)

/-- At $n = 1$, `dirCoeff F T x₀ 1 = 1`. -/
@[simp]
theorem dirCoeff_one (F : X → X) (T : StrongDual ℂ X) (x₀ : X) :
    dirCoeff F T x₀ 1 = 1 := by
  simp [dirCoeff]

/-- For $n \neq 1$, `dirCoeff F T x₀ n` evaluates to
$T(D^n F(0)(x_0, \ldots, x_0)) / n!$. -/
theorem dirCoeff_of_ne_one (F : X → X) (T : StrongDual ℂ X) (x₀ : X) {n : ℕ} (hn : n ≠ 1) :
    dirCoeff F T x₀ n = T (iteratedFDeriv ℂ n F 0 (fun _ : Fin n ↦ x₀)) / (n.factorial : ℂ) := by
  simp [dirCoeff, hn]

end BanachHolomorphic

/-! ### Ozaki close-to-convex classes in 1D and on complex Banach spaces -/

section OzakiClasses

/-- The one-variable Ozaki close-to-convex class $\mathcal{F}_O(\lambda)$
(Definition 1.1, `\eqref{eq:Flambda}`) for $1/2 \le \lambda \le 1$: normalized locally univalent
analytic functions $f$ on $\mathbb{U} = B(0, 1)$ satisfying
$\mathrm{Re}(1 + z f''(z)/f'(z)) > 1/2 - \lambda$ for all $z \in \mathbb{U}$. -/
def IsOzakiCloseToConvex (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
    f 0 = 0 ∧ deriv f 0 = 1 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 / 2 - lam < (1 + z * iteratedDeriv 2 f z / deriv f z).re

/-- Definitional characterization of `IsOzakiCloseToConvex`. -/
@[simp, grind =]
theorem isOzakiCloseToConvex_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsOzakiCloseToConvex lam f ↔
      1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          1 / 2 - lam < (1 + z * iteratedDeriv 2 f z / deriv f z).re :=
  Iff.rfl

/-- Carathéodory representation of $\mathcal{F}_O(\lambda)$ (`\eqref{kp1}`): a normalized locally
univalent analytic function $f$ on $\mathbb{U}$ belongs to $\mathcal{F}_O(\lambda)$
($1/2 \le \lambda \le 1$) if and only if there exists $p$ in the normalized Carathéodory class
$\mathcal{P}$ (`Complex.IsNormalizedCaratheodory p`) such that
$1 + z f''(z) / f'(z) = (1/2 + \lambda) p(z) + (1/2 - \lambda)$ on $\mathbb{U}$. -/
theorem isOzakiCloseToConvex_iff_exists_caratheodory {lam : ℝ} {f : ℂ → ℂ} :
    IsOzakiCloseToConvex lam f ↔
      1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            1 + z * iteratedDeriv 2 f z / deriv f z =
              ((1 / 2 + lam : ℝ) : ℂ) * p z + ((1 / 2 - lam : ℝ) : ℂ) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨hlam1, hlam2, hdiff, hf0, hdf0, hne, hre⟩ := hf
    refine ⟨hlam1, hlam2, hdiff, hf0, hdf0, hne, ?_⟩
    have hc_pos : (0 : ℝ) < 1 / 2 + lam := by linarith
    have hc_ne : ((1 / 2 + lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let p : ℂ → ℂ := fun z ↦
      (1 + z * iteratedDeriv 2 f z / deriv f z - ((1 / 2 - lam : ℝ) : ℂ)) /
        ((1 / 2 + lam : ℝ) : ℂ)
    have hdiff_d1 : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) 1) :=
      (hdiff.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hdiff_d2 : DifferentiableOn ℂ (iteratedDeriv 2 f) (Metric.ball (0 : ℂ) 1) := by
      have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
        ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      exact (hdiff_d1.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hp_diff : DifferentiableOn ℂ p (Metric.ball (0 : ℂ) 1) := by
      refine ((((differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_id.mul hdiff_d2).div hdiff_d1 hne)).sub
          (differentiableOn_const ((1 / 2 - lam : ℝ) : ℂ))).div_const
            ((1 / 2 + lam : ℝ) : ℂ)).congr fun z _ ↦ ?_
      simp [p]
    have hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (p z).re := fun z hz ↦ by
      simp only [p, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hre z hz).le) hc_pos.le
    have hp0 : p 0 = 1 := by
      simp only [p, zero_mul, zero_div, add_zero]
      have hnum : (1 : ℂ) - ((1 / 2 - lam : ℝ) : ℂ) = ((1 / 2 + lam : ℝ) : ℂ) := by
        push_cast; ring
      rw [hnum, div_self hc_ne]
    refine ⟨p, Complex.isNormalizedCaratheodory_iff.mpr
      ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, hp_re⟩, hp0⟩, fun z _ ↦ ?_⟩
    simp only [p]
    rw [mul_div_cancel₀ _ hc_ne]
    ring
  · obtain ⟨hlam1, hlam2, hdiff, hf0, hdf0, hne, p, hp, heq⟩ := hf
    refine ⟨hlam1, hlam2, hdiff, hf0, hdf0, hne, fun z hz ↦ ?_⟩
    rw [heq z hz]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hpos : 0 < (p z).re := hp.re_pos hz
    have hc : 0 < 1 / 2 + lam := by linarith
    nlinarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Auxiliary mapping $\varphi(x) = (DF(x))^{-1}\bigl(D^2 F(x)(x, x) + DF(x) x\bigr)$
appearing in Definition 1.2 and Lemma 2.5 (`\eqref{aaa1}`). -/
noncomputable def ozakiAuxMap (F : X → X) (x : X) : X :=
  fderivInv F x (iteratedFDeriv ℂ 2 F x ![x, x] + fderiv ℂ F x x)

/-- Definitional formula for `ozakiAuxMap`. -/
theorem ozakiAuxMap_def (F : X → X) (x : X) :
    ozakiAuxMap F x = fderivInv F x (iteratedFDeriv ℂ 2 F x ![x, x] + fderiv ℂ F x x) :=
  rfl

/-- Simplified identity `ozakiAuxMap F x = fderivInv F x (iteratedFDeriv ℂ 2 F x ![x, x]) + x`
for $F$ locally biholomorphic on $\mathbb{B}$ and $x \in \mathbb{B}$. -/
theorem ozakiAuxMap_eq_add_self {F : X → X} (hF : IsLocallyBiholomorphicOnBall F)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    ozakiAuxMap F x = fderivInv F x (iteratedFDeriv ℂ 2 F x ![x, x]) + x := by
  rw [ozakiAuxMap_def, map_add, fderivInv_apply_fderiv hF hx]

/-- The class $\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ of Ozaki convex-to-convex mappings of
type B on the open unit ball $\mathbb{B} \subset X$ (Definition 1.2, $1/2 \le \lambda \le 1$):
normalized locally biholomorphic mappings $F : \mathbb{B} \to X$ satisfying
$\mathrm{Re}\{T_x(\varphi(x) / \|x\|)\} \ge 1/2 - \lambda$ for every
$x \in \mathbb{B} \setminus \{0\}$ and every supporting functional $T_x \in T(x)$. -/
def IsOzakiTypeB (lam : ℝ) (F : X → X) : Prop :=
  1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    IsNormalizedOnBall F ∧
    IsLocallyBiholomorphicOnBall F ∧
    ∀ x ∈ Metric.ball (0 : X) 1, x ≠ 0 →
      ∀ T ∈ supportFunctionals x,
        1 / 2 - lam ≤ (T (ozakiAuxMap F x) / (‖x‖ : ℂ)).re

/-- Definitional characterization of `IsOzakiTypeB`. -/
@[simp, grind =]
theorem isOzakiTypeB_iff {lam : ℝ} {F : X → X} :
    IsOzakiTypeB lam F ↔
      1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        IsNormalizedOnBall F ∧
        IsLocallyBiholomorphicOnBall F ∧
        ∀ x ∈ Metric.ball (0 : X) 1, x ≠ 0 →
          ∀ T ∈ supportFunctionals x,
            1 / 2 - lam ≤ (T (ozakiAuxMap F x) / (‖x‖ : ℂ)).re :=
  Iff.rfl

/-- Remark 1.1: On $X = \mathbb{C}$, for a normalized locally univalent analytic function $f$ on
$\mathbb{U}$ and $z \in \mathbb{U} \setminus \{0\}$ with supporting functional
$T_z(w) = (\|z\| / z) w$, the normalized operator expression $T_z(\varphi(z)) / \|z\|$ equals
$1 + z f''(z) / f'(z)$. -/
theorem complex_supportFunctional_ozakiAuxMap_div_norm {f : ℂ → ℂ}
    (hf_loc : IsLocallyBiholomorphicOnBall f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) {T : StrongDual ℂ ℂ} (hT : T ∈ supportFunctionals z) :
    T (ozakiAuxMap f z) / (‖z‖ : ℂ) = 1 + z * iteratedDeriv 2 f z / deriv f z := by
  have hnorm_z : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  have hfz_deriv : fderiv ℂ f z 1 = deriv f z := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
  have hdf_ne : deriv f z ≠ 0 := by
    intro h0
    have h1 : fderivInv f z (fderiv ℂ f z 1) = (1 : ℂ) := fderivInv_apply_fderiv hf_loc hz 1
    rw [hfz_deriv, h0, map_zero] at h1
    exact zero_ne_one h1
  have h2_eq : iteratedFDeriv ℂ 2 f z ![z, z] = z ^ 2 * iteratedDeriv 2 f z := by
    rw [iteratedFDeriv_eq_equiv_comp]
    simp [ContinuousMultilinearMap.piFieldEquiv, Fin.prod_univ_two, sq]
  have hinv_eq : fderivInv f z (iteratedFDeriv ℂ 2 f z ![z, z]) =
      z ^ 2 * iteratedDeriv 2 f z / deriv f z := by
    have hmul : fderiv ℂ f z (z ^ 2 * iteratedDeriv 2 f z / deriv f z) =
        iteratedFDeriv ℂ 2 f z ![z, z] := by
      have hlin : fderiv ℂ f z (z ^ 2 * iteratedDeriv 2 f z / deriv f z) =
          (z ^ 2 * iteratedDeriv 2 f z / deriv f z) * fderiv ℂ f z 1 := by
        simp [smul_eq_mul]
      rw [hlin, hfz_deriv, h2_eq, div_mul_cancel₀ _ hdf_ne]
    calc fderivInv f z (iteratedFDeriv ℂ 2 f z ![z, z])
        = fderivInv f z (fderiv ℂ f z (z ^ 2 * iteratedDeriv 2 f z / deriv f z)) := by
            rw [hmul]
      _ = z ^ 2 * iteratedDeriv 2 f z / deriv f z := fderivInv_apply_fderiv hf_loc hz _
  rw [ozakiAuxMap_eq_add_self hf_loc hz, hinv_eq, complex_supportFunctional_unique hz0 hT]
  field_simp [hz0, hnorm_z, hdf_ne]
  ring

end OzakiClasses

/-! ### Hankel, Toeplitz, Hermitian--Toeplitz, and Zalcman functionals -/

section DeterminantsAndZalcman

/-- The $q \times q$ Hankel matrix $(a_{n + i + j})_{0 \le i, j < q}$ (Definition 1.3). -/
def hankelMatrix (a : ℕ → ℂ) (q n : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j : Fin q ↦ a (n + i.1 + j.1)

/-- The $q$th Hankel determinant $H_q(n)(a) = \det(a_{n + i + j})_{0 \le i, j < q}$
(Definition 1.3). -/
noncomputable def hankelDet (a : ℕ → ℂ) (q n : ℕ) : ℂ :=
  (hankelMatrix a q n).det

/-- Explicit formula $H_2(2)(a) = a_2 a_4 - a_3^2$ (Definition 1.3). -/
theorem hankelDet_two_two_eq (a : ℕ → ℂ) :
    hankelDet a 2 2 = a 2 * a 4 - a 3 ^ 2 := by
  rw [hankelDet, hankelMatrix, Matrix.det_fin_two]
  simp [sq]

/-- The $q \times q$ symmetric Toeplitz matrix $(a_{n + |i - j|})_{0 \le i, j < q}$
(Definition 1.4). -/
def toeplitzMatrix (a : ℕ → ℂ) (q n : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j : Fin q ↦ a (n + Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)))

/-- The $q$th Toeplitz determinant $T_q(n)(a)$ (Definition 1.4). -/
noncomputable def toeplitzDet (a : ℕ → ℂ) (q n : ℕ) : ℂ :=
  (toeplitzMatrix a q n).det

/-- Explicit formula $T_3(1)(a) = 1 - 2 a_2^2 + 2 a_2^2 a_3 - a_3^2$ when $a_1 = 1$
(Definition 1.4). -/
theorem toeplitzDet_three_one_eq {a : ℕ → ℂ} (ha1 : a 1 = 1) :
    toeplitzDet a 3 1 = 1 - 2 * a 2 ^ 2 + 2 * a 2 ^ 2 * a 3 - a 3 ^ 2 := by
  rw [toeplitzDet, toeplitzMatrix, Matrix.det_fin_three]
  simp [ha1]
  ring

/-- Explicit formula $T_3(2)(a) = (a_2 - a_4)(a_2^2 - 2 a_3^2 + a_2 a_4)$ (Definition 1.4). -/
theorem toeplitzDet_three_two_eq (a : ℕ → ℂ) :
    toeplitzDet a 3 2 = (a 2 - a 4) * (a 2 ^ 2 - 2 * a 3 ^ 2 + a 2 * a 4) := by
  rw [toeplitzDet, toeplitzMatrix, Matrix.det_fin_three]
  simp
  ring

/-- The $q \times q$ Hermitian--Toeplitz matrix with entries $a_{n + j - i}$ for $i \le j$ and
$\overline{a_{n + i - j}}$ for $j < i$ (Definition 1.5). -/
def hermitianToeplitzMatrix (a : ℕ → ℂ) (q n : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j : Fin q ↦
    if i.1 ≤ j.1 then a (n + (j.1 - i.1)) else starRingEnd ℂ (a (n + (i.1 - j.1)))

/-- The $q$th Hermitian--Toeplitz determinant $T_{q, n}(a)$ (Definition 1.5). -/
noncomputable def hermitianToeplitzDet (a : ℕ → ℂ) (q n : ℕ) : ℂ :=
  (hermitianToeplitzMatrix a q n).det

/-- Explicit formula
$T_{3,1}(a) = 1 - 2 |a_2|^2 + 2 \mathrm{Re}(a_2^2 \overline{a_3}) - |a_3|^2$
when $a_1 = 1$ (Definition 1.5). -/
theorem hermitianToeplitzDet_three_one_eq {a : ℕ → ℂ} (ha1 : a 1 = 1) :
    hermitianToeplitzDet a 3 1 =
      ((1 - 2 * ‖a 2‖ ^ 2 + 2 * (a 2 ^ 2 * starRingEnd ℂ (a 3)).re - ‖a 3‖ ^ 2 : ℝ) : ℂ) := by
  rw [hermitianToeplitzDet, hermitianToeplitzMatrix, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, le_refl, ↓reduceIte,
    Nat.sub_self, add_zero, ha1, Nat.zero_le, tsub_zero, Nat.reduceAdd,
    show ¬ (1 : ℕ) ≤ 0 by decide, Nat.reduceSub, show (1 : ℕ) ≤ 2 by decide,
    show ¬ (2 : ℕ) ≤ 0 by decide, show ¬ (2 : ℕ) ≤ 1 by decide]
  have h2 : a 2 * starRingEnd ℂ (a 2) = (‖a 2‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.conj_mul']
  have h3 : a 3 * starRingEnd ℂ (a 3) = (‖a 3‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.conj_mul']
  have hre : ((a 2 ^ 2 * starRingEnd ℂ (a 3)).re : ℂ) * 2 =
      a 2 ^ 2 * starRingEnd ℂ (a 3) + starRingEnd ℂ (a 2) ^ 2 * a 3 := by
    have hconj : starRingEnd ℂ (a 2 ^ 2 * starRingEnd ℂ (a 3)) =
        starRingEnd ℂ (a 2) ^ 2 * a 3 := by
      simp [map_mul, map_pow]
    have hsum := Complex.add_conj (a 2 ^ 2 * starRingEnd ℂ (a 3))
    rw [hconj] at hsum
    push_cast at hsum
    linear_combination -hsum
  push_cast
  linear_combination -2 * h2 - h3 - hre

/-- The generalized Zalcman functional $J_{m,n}(a) = a_m a_n - a_{m + n - 1}$
(Definition 1.6). -/
def zalcmanFunctional (a : ℕ → ℂ) (m n : ℕ) : ℂ :=
  a m * a n - a (m + n - 1)

/-- Explicit formula $J_{2,3}(a) = a_2 a_3 - a_4$ (Definition 1.6). -/
@[simp]
theorem zalcmanFunctional_two_three_eq (a : ℕ → ℂ) :
    zalcmanFunctional a 2 3 = a 2 * a 3 - a 4 :=
  rfl

/-- Hankel determinant $H_q(n)(f)$ of a 1D function $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def funcHankelDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  hankelDet (taylorCoeff f) q n

/-- Definitional unfolding of `funcHankelDet`. -/
theorem funcHankelDet_def (f : ℂ → ℂ) (q n : ℕ) :
    funcHankelDet f q n = hankelDet (taylorCoeff f) q n :=
  rfl

/-- Toeplitz determinant $T_q(n)(f)$ of a 1D function $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def funcToeplitzDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  toeplitzDet (taylorCoeff f) q n

/-- Definitional unfolding of `funcToeplitzDet`. -/
theorem funcToeplitzDet_def (f : ℂ → ℂ) (q n : ℕ) :
    funcToeplitzDet f q n = toeplitzDet (taylorCoeff f) q n :=
  rfl

/-- Hermitian--Toeplitz determinant $T_{q,n}(f)$ of a 1D function
$f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def funcHermitianToeplitzDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  hermitianToeplitzDet (taylorCoeff f) q n

/-- Definitional unfolding of `funcHermitianToeplitzDet`. -/
theorem funcHermitianToeplitzDet_def (f : ℂ → ℂ) (q n : ℕ) :
    funcHermitianToeplitzDet f q n = hermitianToeplitzDet (taylorCoeff f) q n :=
  rfl

/-- Generalized Zalcman functional $J_{m,n}(f)$ of a 1D function
$f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def funcZalcman (f : ℂ → ℂ) (m n : ℕ) : ℂ :=
  zalcmanFunctional (taylorCoeff f) m n

/-- Definitional unfolding of `funcZalcman`. -/
theorem funcZalcman_def (f : ℂ → ℂ) (m n : ℕ) :
    funcZalcman f m n = zalcmanFunctional (taylorCoeff f) m n :=
  rfl

section BanachFunctionals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Hankel determinant $H_q(n)(F)$ along $(T, x_0)$. -/
noncomputable def mapHankelDet (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (q n : ℕ) : ℂ :=
  hankelDet (dirCoeff F T x₀) q n

/-- Definitional unfolding of `mapHankelDet`. -/
theorem mapHankelDet_def (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (q n : ℕ) :
    mapHankelDet F T x₀ q n = hankelDet (dirCoeff F T x₀) q n :=
  rfl

/-- Toeplitz determinant $T_q(n)(F)$ along $(T, x_0)$. -/
noncomputable def mapToeplitzDet (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (q n : ℕ) : ℂ :=
  toeplitzDet (dirCoeff F T x₀) q n

/-- Definitional unfolding of `mapToeplitzDet`. -/
theorem mapToeplitzDet_def (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (q n : ℕ) :
    mapToeplitzDet F T x₀ q n = toeplitzDet (dirCoeff F T x₀) q n :=
  rfl

/-- Hermitian--Toeplitz determinant $T_{q,n}(F)$ along $(T, x_0)$. -/
noncomputable def mapHermitianToeplitzDet (F : X → X) (T : StrongDual ℂ X) (x₀ : X)
    (q n : ℕ) : ℂ :=
  hermitianToeplitzDet (dirCoeff F T x₀) q n

/-- Definitional unfolding of `mapHermitianToeplitzDet`. -/
theorem mapHermitianToeplitzDet_def (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (q n : ℕ) :
    mapHermitianToeplitzDet F T x₀ q n = hermitianToeplitzDet (dirCoeff F T x₀) q n :=
  rfl

/-- Generalized Zalcman functional $J_{m,n}(F)$ along $(T, x_0)$. -/
noncomputable def mapZalcman (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (m n : ℕ) : ℂ :=
  zalcmanFunctional (dirCoeff F T x₀) m n

/-- Definitional unfolding of `mapZalcman`. -/
theorem mapZalcman_def (F : X → X) (T : StrongDual ℂ X) (x₀ : X) (m n : ℕ) :
    mapZalcman F T x₀ m n = zalcmanFunctional (dirCoeff F T x₀) m n :=
  rfl

end BanachFunctionals

end DeterminantsAndZalcman

end Papers.arxiv_2607_12511
