/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.Defs

import PaperLib.Analysis.Viscosity.SupConvolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# PDE–ODE Equivalence for Radial Viscosity Solutions (`arXiv:2608.02198`)

Formalizes the equivalence between the multidimensional PDE and one-dimensional radial ODE
formulations of viscosity subsolutions, supersolutions, and solutions on a punctured ball
$B_R \setminus \{0\} \subseteq \mathbb{R}^N$, following Birindelli–Galise–Ishii
(`arXiv:2608.02198`), Section 3 (Proposition 3.8) and the Appendix (including the Appendix
Remark for general rotation-invariant spectral operators).

## Main declarations

* `IsRadSubsolutionOn`, `IsRadSupersolutionOn`, `IsRadSolutionOn`: one-dimensional viscosity
  subsolution, supersolution, and solution predicates on $I \subseteq \mathbb{R}$, with local
  extremum, negation-duality, `Viscosity.IsSubsolutionOn`/`IsSupersolutionOn` (on $\mathbb{R}$),
  and second-order semijet characterizations.
* `radialSpectralPdeOp`, `radialSpectralOdeOp`, `radEigOdeOp`: rotation-invariant spectral PDE
  operators $G(|x|, u, |Du|, \lambda_1(D^2 u), \dots, \lambda_N(D^2 u))$ and their radial ODE
  counterparts.
* `isSubsolutionOn_radial_iff_general`, `isSupersolutionOn_radial_iff_general`,
  `isSolutionOn_radial_iff_general`: Appendix Remark equivalence for arbitrary continuous
  degenerate elliptic radial spectral operators.
* `isSubsolutionOn_radial_iff`, `isSupersolutionOn_radial_iff`, `isSolutionOn_radial_iff`:
  Proposition 3.8 and its parallel supersolution and solution statements
  for $-\lambda_i(D^2 u) + |Du|^p = f(|x|)$.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 3: `radEigOdeOp`,
  `isSubsolutionOn_radial_iff`, `isSupersolutionOn_radial_iff`, `isSolutionOn_radial_iff`.
* Appendix (proof of Proposition 3.8 and final Remark): `radialSpectralPdeOp`,
  `radialSpectralOdeOp`, `isSubsolutionOn_radial_iff_general`,
  `isSupersolutionOn_radial_iff_general`, `isSolutionOn_radial_iff_general`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace

/-! ### Section 1: One-Dimensional Radial Viscosity Solutions -/

section OneDimViscosity

/-- One-dimensional viscosity subsolution of $G(r, U(r), U'(r), U''(r)) \le 0$ on `I ⊆ ℝ`. -/
def IsRadSubsolutionOn (I : Set ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ → TauCeti.PDE.TouchesFromAboveOn I U φ r₀ →
    G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀) ≤ 0

/-- One-dimensional viscosity supersolution of $G(r, U(r), U'(r), U''(r)) \ge 0$ on `I ⊆ ℝ`. -/
def IsRadSupersolutionOn (I : Set ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ → TauCeti.PDE.TouchesFromBelowOn I U φ r₀ →
    0 ≤ G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀)

/-- One-dimensional viscosity solution of $G(r, U(r), U'(r), U''(r)) = 0$ on `I ⊆ ℝ`. -/
def IsRadSolutionOn (I : Set ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  IsRadSubsolutionOn I G U ∧ IsRadSupersolutionOn I G U

/-- Definitional unfolding of `IsRadSubsolutionOn`. -/
theorem isRadSubsolutionOn_def (I : Set ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) :
    IsRadSubsolutionOn I G U =
      (∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ → TauCeti.PDE.TouchesFromAboveOn I U φ r₀ →
        G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀) ≤ 0) := by rw [IsRadSubsolutionOn]

/-- Definitional unfolding of `IsRadSupersolutionOn`. -/
theorem isRadSupersolutionOn_def (I : Set ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) :
    IsRadSupersolutionOn I G U =
      (∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ → TauCeti.PDE.TouchesFromBelowOn I U φ r₀ →
        0 ≤ G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀)) := by rw [IsRadSupersolutionOn]

/-- Definitional unfolding of `IsRadSolutionOn`. -/
theorem isRadSolutionOn_def (I : Set ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) :
    IsRadSolutionOn I G U = (IsRadSubsolutionOn I G U ∧ IsRadSupersolutionOn I G U) := by
  rw [IsRadSolutionOn]

/-- Equivalence characterization of `IsRadSubsolutionOn`. -/
@[simp, grind =]
theorem isRadSubsolutionOn_iff {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    IsRadSubsolutionOn I G U ↔
      ∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ → TauCeti.PDE.TouchesFromAboveOn I U φ r₀ →
        G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀) ≤ 0 := by rw [isRadSubsolutionOn_def]

/-- Equivalence characterization of `IsRadSupersolutionOn`. -/
@[simp, grind =]
theorem isRadSupersolutionOn_iff {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    IsRadSupersolutionOn I G U ↔
      ∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ → TauCeti.PDE.TouchesFromBelowOn I U φ r₀ →
        0 ≤ G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀) := by rw [isRadSupersolutionOn_def]

/-- Equivalence characterization of `IsRadSolutionOn`. -/
@[simp, grind =]
theorem isRadSolutionOn_iff {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    IsRadSolutionOn I G U ↔ IsRadSubsolutionOn I G U ∧ IsRadSupersolutionOn I G U := by
  rw [isRadSolutionOn_def]

private lemma gradient_real_eq_deriv (φ : ℝ → ℝ) (r : ℝ) : ∇ φ r = deriv φ r := by
  have h : ⟪∇ φ r, (1 : ℝ)⟫_ℝ = deriv φ r := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_apply_one_eq_deriv]
  simpa using h

private lemma hessianOperator_real_apply_one (φ : ℝ → ℝ) (r : ℝ) :
    TauCeti.hessianOperator φ r 1 = deriv (deriv φ) r := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ φ = deriv φ from funext (gradient_real_eq_deriv φ), fderiv_apply_one_eq_deriv]

private lemma clm_real_eq_smul_id (X : ℝ →L[ℝ] ℝ) : X = (X 1) • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp

private lemma continuousOn_lift_realCLM {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) (I ×ˢ Set.univ)) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (ℝ →L[ℝ] ℝ) ↦ G q.1 q.2.1 q.2.2.1 (q.2.2.2 1)) (I ×ˢ Set.univ) :=
  hG.comp
    ((continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).continuousOn)
    (fun (_ : ℝ × ℝ × ℝ × (ℝ →L[ℝ] ℝ)) hq ↦ ⟨hq.1, trivial⟩)

/-- Exact equivalence between `IsRadSubsolutionOn` and `Viscosity.IsSubsolutionOn` on `ℝ`. -/
theorem isRadSubsolutionOn_iff_isSubsolutionOn {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    IsRadSubsolutionOn I G U ↔ Viscosity.IsSubsolutionOn I (fun r u p X ↦ G r u p (X 1)) U := by
  simp only [isRadSubsolutionOn_iff, Viscosity.isSubsolutionOn_iff, gradient_real_eq_deriv,
    hessianOperator_real_apply_one]

/-- Exact equivalence between `IsRadSupersolutionOn` and `Viscosity.IsSupersolutionOn` on `ℝ`. -/
theorem isRadSupersolutionOn_iff_isSupersolutionOn {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {U : ℝ → ℝ} :
    IsRadSupersolutionOn I G U ↔
      Viscosity.IsSupersolutionOn I (fun r u p X ↦ G r u p (X 1)) U := by
  simp only [isRadSupersolutionOn_iff, Viscosity.isSupersolutionOn_iff, gradient_real_eq_deriv,
    hessianOperator_real_apply_one]

/-- Local-maximum characterization of `IsRadSubsolutionOn` without normalizing `φ r₀ = U r₀`. -/
theorem isRadSubsolutionOn_iff_localMax {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    IsRadSubsolutionOn I G U ↔
      ∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ →
        (∀ᶠ r in 𝓝[I] r₀, U r - φ r ≤ U r₀ - φ r₀) →
        G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀) ≤ 0 := by
  refine ⟨fun h r₀ hr₀ φ hφ hmax ↦ ?_, fun h r₀ hr₀ φ hφ ht ↦ ?_⟩
  · set c : ℝ := U r₀ - φ r₀
    have hres := h r₀ hr₀ (fun r ↦ φ r + c) (hφ.add contDiffAt_const)
      (TauCeti.PDE.touchesFromAboveOn_iff.mpr
        ⟨hr₀, by simp [c], hmax.mono fun r hr ↦ by dsimp only [c]; linarith⟩)
    rwa [show deriv (fun r ↦ φ r + c) = deriv φ from funext fun _ ↦ deriv_add_const c] at hres
  · rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
    exact h r₀ hr₀ φ hφ (ht.2.2.mono fun r hr ↦ by linarith [ht.2.1])

/-- Local-minimum characterization of `IsRadSupersolutionOn` without normalizing `φ r₀ = U r₀`. -/
theorem isRadSupersolutionOn_iff_localMin {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    IsRadSupersolutionOn I G U ↔
      ∀ r₀ ∈ I, ∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ r₀ →
        (∀ᶠ r in 𝓝[I] r₀, U r₀ - φ r₀ ≤ U r - φ r) →
        0 ≤ G r₀ (U r₀) (deriv φ r₀) (deriv (deriv φ) r₀) := by
  refine ⟨fun h r₀ hr₀ φ hφ hmin ↦ ?_, fun h r₀ hr₀ φ hφ ht ↦ ?_⟩
  · set c : ℝ := U r₀ - φ r₀
    have hres := h r₀ hr₀ (fun r ↦ φ r + c) (hφ.add contDiffAt_const)
      (TauCeti.PDE.touchesFromBelowOn_iff.mpr
        ⟨hr₀, by simp [c], hmin.mono fun r hr ↦ by dsimp only [c]; linarith⟩)
    rwa [show deriv (fun r ↦ φ r + c) = deriv φ from funext fun _ ↦ deriv_add_const c] at hres
  · rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht
    exact h r₀ hr₀ φ hφ (ht.2.2.mono fun r hr ↦ by linarith [ht.2.1])

/-- Negation duality between `IsRadSupersolutionOn` and `IsRadSubsolutionOn`. -/
theorem isRadSupersolutionOn_iff_isRadSubsolutionOn_neg {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {U : ℝ → ℝ} :
    IsRadSupersolutionOn I G U ↔
      IsRadSubsolutionOn I (fun r u p X ↦ -G r (-u) (-p) (-X)) (-U) := by
  rw [isRadSupersolutionOn_iff_isSupersolutionOn, isRadSubsolutionOn_iff_isSubsolutionOn,
    Viscosity.isSupersolutionOn_iff_isSubsolutionOn_neg]
  simp only [neg_apply]

/-- Negation duality between `IsRadSubsolutionOn` and `IsRadSupersolutionOn`. -/
theorem isRadSubsolutionOn_iff_isRadSupersolutionOn_neg {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {U : ℝ → ℝ} :
    IsRadSubsolutionOn I G U ↔
      IsRadSupersolutionOn I (fun r u p X ↦ -G r (-u) (-p) (-X)) (-U) := by
  rw [isRadSupersolutionOn_iff_isRadSubsolutionOn_neg]; simp

/-- Second-order upper semijet characterization of `IsRadSubsolutionOn` for continuous `G`. -/
theorem isRadSubsolutionOn_iff_upperSemijet {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hG : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) (I ×ˢ Set.univ)) :
    IsRadSubsolutionOn I G U ↔
      ∀ r₀ ∈ I, ∀ p X : ℝ,
        (p, X • ContinuousLinearMap.id ℝ ℝ) ∈ TauCeti.PDE.upperSemijet I U r₀ →
        G r₀ (U r₀) p X ≤ 0 := by
  rw [isRadSubsolutionOn_iff_isSubsolutionOn,
    Viscosity.isSubsolutionOn_iff_upperSemijet (continuousOn_lift_realCLM hG)]
  exact ⟨fun h r₀ hr₀ p X hj ↦ by simpa using h r₀ hr₀ p (X • .id ℝ ℝ) hj,
    fun h r₀ hr₀ p X hj ↦ h r₀ hr₀ p (X 1) (clm_real_eq_smul_id X ▸ hj)⟩

/-- Second-order lower semijet characterization of `IsRadSupersolutionOn` for continuous `G`. -/
theorem isRadSupersolutionOn_iff_lowerSemijet {I : Set ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hG : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) (I ×ˢ Set.univ)) :
    IsRadSupersolutionOn I G U ↔
      ∀ r₀ ∈ I, ∀ p X : ℝ,
        (p, X • ContinuousLinearMap.id ℝ ℝ) ∈ TauCeti.PDE.lowerSemijet I U r₀ →
        0 ≤ G r₀ (U r₀) p X := by
  rw [isRadSupersolutionOn_iff_isSupersolutionOn,
    Viscosity.isSupersolutionOn_iff_lowerSemijet (continuousOn_lift_realCLM hG)]
  exact ⟨fun h r₀ hr₀ p X hj ↦ by simpa using h r₀ hr₀ p (X • .id ℝ ℝ) hj,
    fun h r₀ hr₀ p X hj ↦ h r₀ hr₀ p (X 1) (clm_real_eq_smul_id X ▸ hj)⟩

end OneDimViscosity

/-! ### Section 2: Rotation-Invariant Spectral Operators and Radial Reductions -/

section SpectralOperators

/-- Rotation-invariant spectral PDE operator
$F(x, u, q, X) = G(\|x\|, u, \|q\|, (\lambda_1(X), \dots, \lambda_N(X)))$. -/
def radialSpectralPdeOp {N : ℕ} (G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  G ‖x‖ u ‖q‖ (fun j : Fin N ↦ eigVal j X)

/-- Definitional unfolding of `radialSpectralPdeOp`. -/
theorem radialSpectralPdeOp_def {N : ℕ} (G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ) :
    radialSpectralPdeOp G = fun x u q X ↦ G ‖x‖ u ‖q‖ (fun j : Fin N ↦ eigVal j X) := by
  funext x u q X; rw [radialSpectralPdeOp]

/-- Pointwise evaluation of `radialSpectralPdeOp`. -/
@[simp, grind =]
theorem radialSpectralPdeOp_apply {N : ℕ} (G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    radialSpectralPdeOp G x u q X = G ‖x‖ u ‖q‖ (fun j : Fin N ↦ eigVal j X) := by
  rw [radialSpectralPdeOp]

/-- One-dimensional radial ODE operator associated to `G`:
$G(r, u, |q|, (\bar\lambda_1(r, X, q), \dots, \bar\lambda_N(r, X, q)))$. -/
def radialSpectralOdeOp {N : ℕ} (G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ) (r u q X : ℝ) : ℝ :=
  G r u |q| (fun j : Fin N ↦ radEigOp j r X q)

/-- Definitional unfolding of `radialSpectralOdeOp`. -/
theorem radialSpectralOdeOp_def {N : ℕ} (G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ) :
    radialSpectralOdeOp G = fun r u q X ↦ G r u |q| (fun j : Fin N ↦ radEigOp j r X q) := by
  funext r u q X; rw [radialSpectralOdeOp]

/-- Pointwise evaluation of `radialSpectralOdeOp`. -/
@[simp, grind =]
theorem radialSpectralOdeOp_apply {N : ℕ} (G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ) (r u q X : ℝ) :
    radialSpectralOdeOp G r u q X = G r u |q| (fun j : Fin N ↦ radEigOp j r X q) := by
  rw [radialSpectralOdeOp]

/-- One-dimensional radial ODE operator $-\bar\lambda_i(r, X, q) + |q|^p - f(r)$ corresponding to
`eigOp i p 0 (fun x ↦ f ‖x‖)` in Proposition 3.8. -/
def radEigOdeOp {N : ℕ} (i : Fin N) (p : ℝ) (f : ℝ → ℝ) (r _u q X : ℝ) : ℝ :=
  -radEigOp i r X q + |q| ^ p - f r

/-- Definitional unfolding of `radEigOdeOp`. -/
theorem radEigOdeOp_def {N : ℕ} (i : Fin N) (p : ℝ) (f : ℝ → ℝ) :
    radEigOdeOp i p f = fun r _u q X ↦ -radEigOp i r X q + |q| ^ p - f r := by
  funext r u q X; rw [radEigOdeOp]

/-- Pointwise evaluation of `radEigOdeOp`. -/
@[simp, grind =]
theorem radEigOdeOp_apply {N : ℕ} (i : Fin N) (p : ℝ) (f : ℝ → ℝ) (r u q X : ℝ) :
    radEigOdeOp i p f r u q X = -radEigOp i r X q + |q| ^ p - f r := by rw [radEigOdeOp]

/-- Every ordered eigenvalue of the radial rank-one Hessian
$(q / r) I_N + (X - q / r) (e \otimes e)$ (with $\|e\| = 1$) equals `radEigOp j r X q`. -/
theorem eigVal_rankOne_eq_radEigOp {N : ℕ} {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1)
    (r X q : ℝ) (j : Fin N) :
    eigVal j ((q / r) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
      (X - q / r) • TauCeti.PDE.symmRankOne e) = radEigOp j r X q := by
  rw [eigVal_def, Viscosity.orderedEig_rankOne finrank_euclideanSpace_fin he (q / r) X j,
    radEigOp_def]
  have hj := j.isLt
  by_cases h1 : 1 < N
  · by_cases h0 : j.1 = 0
    · simp only [h1, h0, ↓reduceIte, zero_add, ne_of_lt h1, min_def]
    · by_cases hlast : j.1 + 1 = N
      · simp only [h1, h0, hlast, ↓reduceIte, max_def]
      · simp only [h1, h0, hlast, ↓reduceIte]; split_ifs <;> rfl
  · have hN1 : N = 1 := by omega
    subst hN1; simp

private lemma neg_radEigOp_rev {N : ℕ} (j : Fin N) (r X q : ℝ) :
    -radEigOp j.rev r X q = radEigOp j r (-X) (-q) := by
  rw [radEigOp_def, radEigOp_def]
  have hj := j.isLt; have hrev : j.rev.1 = N - (j.1 + 1) := Fin.val_rev j
  by_cases h1 : 1 < N
  · by_cases h0 : j.1 = 0
    · have hr0 : j.rev.1 ≠ 0 := by omega
      have hrl : j.rev.1 + 1 = N := by omega
      simp only [h1, h0, hr0, hrl, ↓reduceIte, neg_div]; exact (min_neg_neg X (q / r)).symm
    · by_cases hlast : j.1 + 1 = N
      · have hr0 : j.rev.1 = 0 := by omega
        simp only [h1, h0, hlast, hr0, ↓reduceIte, neg_div]; exact (max_neg_neg X (q / r)).symm
      · have hr0 : j.rev.1 ≠ 0 := by omega
        have hrl : j.rev.1 + 1 ≠ N := by omega
        simp only [h1, h0, hlast, hr0, hrl, ↓reduceIte, neg_div]
  · simp [h1]

private lemma radEigOp_mono_div {N : ℕ} (j : Fin N) {r₁ r₂ X q : ℝ}
    (hdiv : q / r₁ ≤ q / r₂) : radEigOp j r₁ X q ≤ radEigOp j r₂ X q := by
  rw [radEigOp_def, radEigOp_def]
  split_ifs
  · exact min_le_min_left X hdiv
  · exact max_le_max_left X hdiv
  · exact hdiv
  · exact le_rfl

private lemma continuousOn_radEigOp {N : ℕ} {R : ℝ} (j : Fin N) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ radEigOp j q.1 q.2.2.2 q.2.2.1)
      (Ioo 0 R ×ˢ Set.univ) := by
  have hdiv : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1 / q.1) (Ioo 0 R ×ˢ Set.univ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn.div
      continuous_fst.continuousOn (fun q hq ↦ ne_of_gt hq.1.1)
  have hX : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) (Ioo 0 R ×ˢ Set.univ) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
  simp only [radEigOp_def]
  split_ifs
  · exact fun x hx ↦ (hX x hx).min (hdiv x hx)
  · exact fun x hx ↦ (hX x hx).max (hdiv x hx)
  · exact hdiv
  · exact hX

private lemma continuousOn_radialSpectralOdeOp {N : ℕ} {R : ℝ}
    {G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ}
    (hG : ContinuousOn (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ioo 0 R ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ radialSpectralOdeOp G q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ioo 0 R ×ˢ Set.univ) :=
  hG.comp
    (continuous_fst.continuousOn.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_snd)).abs).continuousOn.prodMk
        (continuousOn_pi.mpr fun j ↦ continuousOn_radEigOp j))))
    (fun (_ : ℝ × ℝ × ℝ × ℝ) hq ↦ ⟨hq.1, trivial⟩)

end SpectralOperators

/-! ### Section 3: Appendix Proof — Radial Semiconvexity, Jet Symmetry, and Limit Passage -/

section AppendixProof

/-- "Only if" direction of Proposition 3.8 and the Appendix Remark: restricting a radial PDE
viscosity subsolution along the ray $r \mapsto r e_0$ yields a 1D radial viscosity subsolution. -/
private lemma isRadSubsolutionOn_of_isSubsolutionOn_radial {N : ℕ} (hN : 0 < N) {R : ℝ}
    {G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ} {U : ℝ → ℝ}
    (hsub : Viscosity.IsSubsolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
      (radialSpectralPdeOp G) (fun x ↦ U ‖x‖)) :
    IsRadSubsolutionOn (Ioo 0 R) (radialSpectralOdeOp G) U := by
  intro r₀ hr₀ φ hφ ht
  set e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set x₀ : EuclideanSpace ℝ (Fin N) := r₀ • e₀
  have hx₀_norm : ‖x₀‖ = r₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀.1, he₀, mul_one]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₀_norm; linarith [hr₀.1]
  have hx₀_mem : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0} :=
    ⟨by simpa [mem_ball, dist_zero_right, hx₀_norm] using hr₀.2, hx₀_ne⟩
  set ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ ‖x‖
  have hψ_cd : ContDiffAt ℝ 2 ψ x₀ := by
    simpa [ψ, sub_zero] using Viscosity.contDiffAt_radial (y₀ := (0 : EuclideanSpace ℝ (Fin N)))
      hx₀_ne (by simpa [sub_zero, hx₀_norm] using hφ)
  have hψ_touch : TauCeti.PDE.TouchesFromAboveOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
      (fun x ↦ U ‖x‖) ψ x₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht ⊢
    refine ⟨hx₀_mem, by simp [ψ, hx₀_norm, ht.2.1], ?_⟩
    have hnhds : ∀ᶠ r in 𝓝 r₀, U r ≤ φ r := by
      have h := ht.2.2; rwa [isOpen_Ioo.nhdsWithin_eq hr₀] at h
    have hnorm_lim : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) (𝓝 x₀) (𝓝 r₀) := by
      simpa [hx₀_norm] using (continuous_norm.continuousAt (x := x₀)).tendsto
    exact (hnorm_lim.eventually hnhds).filter_mono nhdsWithin_le_nhds
  have hineq := hsub x₀ hx₀_mem ψ hψ_cd hψ_touch
  dsimp only at hineq
  rw [radialSpectralPdeOp_apply, hx₀_norm] at hineq
  have hgrad : ‖∇ ψ x₀‖ = |deriv φ r₀| := by
    simpa [ψ, sub_zero, hx₀_norm] using Viscosity.norm_gradient_radial
      (y₀ := (0 : EuclideanSpace ℝ (Fin N))) hx₀_ne
      (by simpa [sub_zero, hx₀_norm] using hφ.differentiableAt (by norm_num))
  have hhess : TauCeti.hessianOperator ψ x₀ =
      (deriv φ r₀ / r₀) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
        (deriv (deriv φ) r₀ - deriv φ r₀ / r₀) • TauCeti.PDE.symmRankOne (r₀⁻¹ • x₀) := by
    simpa [ψ, sub_zero, hx₀_norm] using Viscosity.hessianOperator_radial
      (y₀ := (0 : EuclideanSpace ℝ (Fin N))) hx₀_ne (by simpa [sub_zero, hx₀_norm] using hφ)
  have hunit : ‖r₀⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀.1, hx₀_norm, inv_mul_cancel₀ hr₀.1.ne']
  have heigs : (fun j : Fin N ↦ eigVal j (TauCeti.hessianOperator ψ x₀)) =
      fun j : Fin N ↦ radEigOp j r₀ (deriv (deriv φ) r₀) (deriv φ r₀) :=
    funext fun j ↦ by rw [hhess, eigVal_rankOne_eq_radEigOp hunit]
  rw [hgrad, heigs] at hineq
  rwa [radialSpectralOdeOp_apply]

/-- Attainment of `TauCeti.PDE.supConvOn` for an upper semicontinuous function on a compact set. -/
private lemma exists_mem_eq_supConvOn_of_usc {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    {U : ℝ → ℝ} (hU : UpperSemicontinuousOn U s) (ε r : ℝ) :
    ∃ t ∈ s, TauCeti.PDE.supConvOn s U ε r = U t - ‖r - t‖ ^ 2 / (2 * ε) := by
  have hpen : ContinuousOn (fun t : ℝ ↦ -(‖r - t‖ ^ 2 / (2 * ε))) s :=
    (((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * ε)).neg.continuousOn
  have husc : UpperSemicontinuousOn (fun t : ℝ ↦ U t - ‖r - t‖ ^ 2 / (2 * ε)) s := by
    simpa only [sub_eq_add_neg] using hU.add hpen.upperSemicontinuousOn
  obtain ⟨t, ht, hmax⟩ := husc.exists_isMaxOn hne hs
  refine ⟨t, ht, ?_⟩
  rw [TauCeti.PDE.supConvOn_def]
  exact le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))
    (le_csSup ⟨U t - ‖r - t‖ ^ 2 / (2 * ε), by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩ ⟨t, ht, rfl⟩)

/-- Monotonicity of `TauCeti.PDE.supConvOn` in the parameter `ε > 0`. -/
private lemma supConvOn_mono_eps {s : Set ℝ} (hs : s.Nonempty) {U : ℝ → ℝ} {M ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hM : ∀ t ∈ s, U t ≤ M) (r : ℝ) :
    TauCeti.PDE.supConvOn s U ε₁ r ≤ TauCeti.PDE.supConvOn s U ε₂ r := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hε₁₂
  rw [TauCeti.PDE.supConvOn_def]
  refine csSup_le (hs.image _) fun _ h ↦ ?_
  rcases h with ⟨t, ht, rfl⟩
  have hdiv : ‖r - t‖ ^ 2 / (2 * ε₂) ≤ ‖r - t‖ ^ 2 / (2 * ε₁) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith [TauCeti.PDE.sub_sq_le_supConvOn hε₂ hM (x := r) ht]

/-- Global `(1 / ε)`-semiconvexity of the radial lift `x ↦ supConvOn (Icc a b) U ε ‖x‖` on all of
`E` whenever `0 < a ≤ b`. -/
private lemma convexOn_radial_supConvOn_add_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b ε M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε)
    {U : ℝ → ℝ} (hM : ∀ t ∈ Icc a b, U t ≤ M) :
    ConvexOn ℝ univ (fun x : E ↦
      TauCeti.PDE.supConvOn (Icc a b) U ε ‖x‖ + (1 / (2 * ε)) * ‖x‖ ^ 2) := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  refine ⟨convex_univ, fun x₁ _ x₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  have hexp : ∀ (t : ℝ) (z : E),
      (U t - ‖‖z‖ - t‖ ^ 2 / (2 * ε)) + (1 / (2 * ε)) * ‖z‖ ^ 2 =
        U t - t ^ 2 / (2 * ε) + (t / ε) * ‖z‖ := fun t z ↦ by
    rw [Real.norm_eq_abs, sq_abs]; field_simp [hε.ne']; ring
  have hsup : TauCeti.PDE.supConvOn (Icc a b) U ε ‖c₁ • x₁ + c₂ • x₂‖ ≤
      c₁ * (TauCeti.PDE.supConvOn (Icc a b) U ε ‖x₁‖ + (1 / (2 * ε)) * ‖x₁‖ ^ 2) +
        c₂ * (TauCeti.PDE.supConvOn (Icc a b) U ε ‖x₂‖ + (1 / (2 * ε)) * ‖x₂‖ ^ 2) -
        (1 / (2 * ε)) * ‖c₁ • x₁ + c₂ • x₂‖ ^ 2 := by
    rw [TauCeti.PDE.supConvOn_def]
    refine csSup_le (hne.image _) fun _ h ↦ ?_
    rcases h with ⟨t, ht, rfl⟩
    have h1 := TauCeti.PDE.sub_sq_le_supConvOn hε hM (x := ‖x₁‖) ht
    have h2 := TauCeti.PDE.sub_sq_le_supConvOn hε hM (x := ‖x₂‖) ht
    have htri : ‖c₁ • x₁ + c₂ • x₂‖ ≤ c₁ * ‖x₁‖ + c₂ * ‖x₂‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc₁,
        abs_of_nonneg hc₂])
    have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg (ha.trans_le ht.1).le hε.le)
    have h1' : U t - t ^ 2 / (2 * ε) + (t / ε) * ‖x₁‖ ≤
        TauCeti.PDE.supConvOn (Icc a b) U ε ‖x₁‖ + (1 / (2 * ε)) * ‖x₁‖ ^ 2 := by
      linarith [hexp t x₁]
    have h2' : U t - t ^ 2 / (2 * ε) + (t / ε) * ‖x₂‖ ≤
        TauCeti.PDE.supConvOn (Icc a b) U ε ‖x₂‖ + (1 / (2 * ε)) * ‖x₂‖ ^ 2 := by
      linarith [hexp t x₂]
    have hconst : c₁ * (U t - t ^ 2 / (2 * ε)) + c₂ * (U t - t ^ 2 / (2 * ε)) =
        U t - t ^ 2 / (2 * ε) := by rw [← add_mul, hsum, one_mul]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1' hc₁)
      (mul_le_mul_of_nonneg_left h2' hc₂)
    linarith [hexp t (c₁ • x₁ + c₂ • x₂)]
  simpa only [smul_eq_mul] using le_sub_iff_add_le.mp hsup

/-- Exact second-order Taylor expansion of a quadratic form around any basepoint `x`. -/
private lemma quadratic_taylor_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (x₀ p₀ : E) {A : E →L[ℝ] E} (hA : A.IsSymmetric) (x y : E) :
    (c + ⟪p₀, y - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪A (y - x₀), y - x₀⟫_ℝ) =
      (c + ⟪p₀, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪A (x - x₀), x - x₀⟫_ℝ) +
        ⟪p₀ + A (x - x₀), y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫_ℝ := by
  have hsym : ⟪A (y - x), x - x₀⟫_ℝ = ⟪A (x - x₀), y - x⟫_ℝ :=
    (hA (y - x) (x - x₀)).trans (real_inner_comm _ _)
  rw [show y - x₀ = (x - x₀) + (y - x) by abel, map_add, inner_add_right, inner_add_left,
    inner_add_right, inner_add_right, inner_add_left, hsym]
  ring

/-- Global convexity of a quadratic polynomial whose symmetric Hessian `B` is positive
semidefinite. -/
private lemma convexOn_quadratic_of_psd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (w : E) {B : E →L[ℝ] E} (hB : B.IsSymmetric) (hpsd : ∀ v : E, 0 ≤ ⟪B v, v⟫_ℝ) :
    ConvexOn ℝ univ (fun x : E ↦ c + ⟪w, x⟫_ℝ + (1 / 2 : ℝ) * ⟪B x, x⟫_ℝ) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  have hlin : c + ⟪w, c₁ • x₁ + c₂ • x₂⟫_ℝ = c₁ * (c + ⟪w, x₁⟫_ℝ) + c₂ * (c + ⟪w, x₂⟫_ℝ) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hc : c₁ * c + c₂ * c = c := by rw [← add_mul, hsum, one_mul]
    linarith
  have hsym : ⟪B x₂, x₁⟫_ℝ = ⟪B x₁, x₂⟫_ℝ := (hB x₂ x₁).trans (real_inner_comm _ _)
  have hquad_id :
      c₁ * ⟪B x₁, x₁⟫_ℝ + c₂ * ⟪B x₂, x₂⟫_ℝ - ⟪B (c₁ • x₁ + c₂ • x₂), c₁ • x₁ + c₂ • x₂⟫_ℝ =
        c₁ * c₂ * ⟪B (x₁ - x₂), x₁ - x₂⟫_ℝ := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]
    rw [show c₁ = 1 - c₂ by linarith]; ring
  have hnn : 0 ≤ c₁ * c₂ * ⟪B (x₁ - x₂), x₁ - x₂⟫_ℝ :=
    mul_nonneg (mul_nonneg hc₁ hc₂) (hpsd (x₁ - x₂))
  simp only [smul_eq_mul]; linarith

/-- Symmetric operators with identical quadratic forms are equal (by polarization). -/
private lemma eq_of_isSymmetric_inner_self_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C D : E →L[ℝ] E} (hC : C.IsSymmetric) (hD : D.IsSymmetric)
    (heq : ∀ v : E, ⟪C v, v⟫_ℝ = ⟪D v, v⟫_ℝ) : C = D := by
  ext v; refine ext_inner_right ℝ fun w ↦ ?_
  have h1 := heq (v + w); have h2 := heq (v - w)
  have hCvw : ⟪C w, v⟫_ℝ = ⟪C v, w⟫_ℝ := (hC w v).trans (real_inner_comm _ _)
  have hDvw : ⟪D w, v⟫_ℝ = ⟪D v, w⟫_ℝ := (hD w v).trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    hCvw, hDvw] at h1 h2
  linarith

/-- Circle-curve identities for a radial two-sided second-order jet at `r • e`: for every unit
vector `w ⊥ e`, `⟪b, w⟫_ℝ = 0` and `⟪C w, w⟫_ℝ = ⟪b, e⟫_ℝ / r`. -/
private lemma radial_circle_jet_identities {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : ℝ → ℝ} {r : ℝ} (hr : 0 < r) {e w b : E}
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hwe : ⟪w, e⟫_ℝ = 0) {C : E →L[ℝ] E} (hC : C.IsSymmetric)
    (htaylor : ∀ σ > 0, ∀ᶠ y in 𝓝 (r • e),
      |U ‖y‖ - (U r + ⟪b, y - r • e⟫_ℝ + (1 / 2 : ℝ) * ⟪C (y - r • e), y - r • e⟫_ℝ)| ≤
        σ * ‖y - r • e‖ ^ 2) :
    ⟪b, w⟫_ℝ = 0 ∧ ⟪C w, w⟫_ℝ = ⟪b, e⟫_ℝ / r := by
  have hew : ⟪e, w⟫_ℝ = 0 := (real_inner_comm w e).trans hwe
  have hCew : ⟪C w, e⟫_ℝ = ⟪C e, w⟫_ℝ := (hC w e).trans (real_inner_comm _ _)
  let γ : ℝ → E := fun t ↦ (r * ((1 - t ^ 2) / (1 + t ^ 2))) • e +
    (r * ((2 * t) / (1 + t ^ 2))) • w
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = r := fun t ↦ by
    have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hsq : ‖γ t‖ ^ 2 = r ^ 2 := by
      simp only [γ, norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, hw, mul_one,
        real_inner_smul_left, real_inner_smul_right, hew, mul_zero, sq_abs]
      field_simp [hden.ne']; ring
    nlinarith [norm_nonneg (γ t), hr]
  have hγ_sub : ∀ t : ℝ, γ t - r • e =
      (-(2 * r * t ^ 2 / (1 + t ^ 2))) • e + (2 * r * t / (1 + t ^ 2)) • w := fun t ↦ by
    have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
    calc γ t - r • e
        = (r * ((1 - t ^ 2) / (1 + t ^ 2)) - r) • e + (r * (2 * t / (1 + t ^ 2))) • w := by
          simp only [γ, sub_smul]; abel
      _ = (-(2 * r * t ^ 2 / (1 + t ^ 2))) • e + (2 * r * t / (1 + t ^ 2)) • w := by
          congr 2
          · field_simp [hden.ne']; ring
          · ring
  have hγ_dist : ∀ t : ℝ, ‖γ t - r • e‖ ^ 2 = 4 * r ^ 2 * t ^ 2 / (1 + t ^ 2) := fun t ↦ by
    have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [hγ_sub t, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he, hw, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, hew, mul_zero,
      sq_abs, sq_abs]
    field_simp [hden.ne']; ring
  have hγ_lim : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (r • e)) := by
    have hcont : Continuous γ := by
      have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
      dsimp only [γ]; fun_prop (disch := assumption)
    simpa [γ] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  let P : ℝ → ℝ := fun t ↦
    2 * r * ⟪b, w⟫_ℝ + t * (-2 * r * ⟪b, e⟫_ℝ + 2 * r ^ 2 * ⟪C w, w⟫_ℝ) +
      t ^ 2 * (2 * r * ⟪b, w⟫_ℝ - 4 * r ^ 2 * ⟪C e, w⟫_ℝ) +
      t ^ 3 * (-2 * r * ⟪b, e⟫_ℝ + 2 * r ^ 2 * ⟪C e, e⟫_ℝ)
  have hbound : ∀ σ > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      |t * P t| ≤ σ * (4 * r ^ 2 * t ^ 2 * (1 + t ^ 2)) := fun σ hσ ↦ by
    filter_upwards [hγ_lim.eventually (htaylor σ hσ)] with t ht
    have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [hγ_norm t, hγ_dist t, hγ_sub t] at ht
    have hlin : ⟪b, (-(2 * r * t ^ 2 / (1 + t ^ 2))) • e + (2 * r * t / (1 + t ^ 2)) • w⟫_ℝ =
        (-(2 * r * t ^ 2 / (1 + t ^ 2))) * ⟪b, e⟫_ℝ + (2 * r * t / (1 + t ^ 2)) * ⟪b, w⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hquad :
        ⟪C ((-(2 * r * t ^ 2 / (1 + t ^ 2))) • e + (2 * r * t / (1 + t ^ 2)) • w),
          (-(2 * r * t ^ 2 / (1 + t ^ 2))) • e + (2 * r * t / (1 + t ^ 2)) • w⟫_ℝ =
        (2 * r * t ^ 2 / (1 + t ^ 2)) ^ 2 * ⟪C e, e⟫_ℝ -
          2 * (2 * r * t ^ 2 / (1 + t ^ 2)) * (2 * r * t / (1 + t ^ 2)) * ⟪C e, w⟫_ℝ +
          (2 * r * t / (1 + t ^ 2)) ^ 2 * ⟪C w, w⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hCew]; ring
    rw [hlin, hquad] at ht
    have hnum : U r - (U r + ((-(2 * r * t ^ 2 / (1 + t ^ 2))) * ⟪b, e⟫_ℝ +
          (2 * r * t / (1 + t ^ 2)) * ⟪b, w⟫_ℝ) +
        (1 / 2 : ℝ) * ((2 * r * t ^ 2 / (1 + t ^ 2)) ^ 2 * ⟪C e, e⟫_ℝ -
          2 * (2 * r * t ^ 2 / (1 + t ^ 2)) * (2 * r * t / (1 + t ^ 2)) * ⟪C e, w⟫_ℝ +
          (2 * r * t / (1 + t ^ 2)) ^ 2 * ⟪C w, w⟫_ℝ)) = -(t * P t) / (1 + t ^ 2) ^ 2 := by
      dsimp only [P]; field_simp [hden.ne']; ring
    rw [hnum, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hden),
      div_le_iff₀ (sq_pos_of_pos hden)] at ht
    have hrhs : σ * (4 * r ^ 2 * t ^ 2 / (1 + t ^ 2)) * (1 + t ^ 2) ^ 2 =
        σ * (4 * r ^ 2 * t ^ 2 * (1 + t ^ 2)) := by field_simp [hden.ne']
    linarith
  have hbw : ⟪b, w⟫_ℝ = 0 := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |P t| ≤ 4 * r ^ 2 * t * (1 + t ^ 2) := by
      filter_upwards [self_mem_nhdsWithin, hbound 1 one_pos] with t ht hbt
      have ht0 : 0 < t := ht
      rw [abs_mul, abs_of_pos ht0] at hbt
      exact le_of_mul_le_mul_left (by linarith) ht0
    have hP_lim : Tendsto (fun t ↦ |P t|) (𝓝[>] (0 : ℝ)) (𝓝 |2 * r * ⟪b, w⟫_ℝ|) := by
      have hc : Continuous (fun t ↦ |P t|) := by dsimp only [P]; fun_prop
      simpa [P] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hR_lim : Tendsto (fun t : ℝ ↦ 4 * r ^ 2 * t * (1 + t ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ 4 * r ^ 2 * t * (1 + t ^ 2)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h0 := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hP_lim hR_lim hev)
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hCww : ⟪C w, w⟫_ℝ = ⟪b, e⟫_ℝ / r := by
    let Qp : ℝ → ℝ := fun t ↦ (-2 * r * ⟪b, e⟫_ℝ + 2 * r ^ 2 * ⟪C w, w⟫_ℝ) +
      t * (-4 * r ^ 2 * ⟪C e, w⟫_ℝ) + t ^ 2 * (-2 * r * ⟪b, e⟫_ℝ + 2 * r ^ 2 * ⟪C e, e⟫_ℝ)
    have hPQ : ∀ t : ℝ, t * P t = t ^ 2 * Qp t := fun t ↦ by dsimp only [P, Qp]; rw [hbw]; ring
    have hfor_σ : ∀ σ > 0, |-2 * r * ⟪b, e⟫_ℝ + 2 * r ^ 2 * ⟪C w, w⟫_ℝ| ≤ 4 * σ * r ^ 2 := by
      intro σ hσ
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |Qp t| ≤ σ * (4 * r ^ 2 * (1 + t ^ 2)) := by
        filter_upwards [self_mem_nhdsWithin, hbound σ hσ] with t ht hbt
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
        rw [hPQ t, abs_mul, abs_of_pos ht2] at hbt
        exact le_of_mul_le_mul_left (by linarith) ht2
      have hQ_lim : Tendsto (fun t ↦ |Qp t|) (𝓝[>] (0 : ℝ))
          (𝓝 |-2 * r * ⟪b, e⟫_ℝ + 2 * r ^ 2 * ⟪C w, w⟫_ℝ|) := by
        have hc : Continuous (fun t ↦ |Qp t|) := by dsimp only [Qp]; fun_prop
        simpa [Qp] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hR_lim : Tendsto (fun t : ℝ ↦ σ * (4 * r ^ 2 * (1 + t ^ 2)))
          (𝓝[>] (0 : ℝ)) (𝓝 (4 * σ * r ^ 2)) := by
        have hc : Continuous (fun t : ℝ ↦ σ * (4 * r ^ 2 * (1 + t ^ 2))) := by fun_prop
        have h0 : σ * (4 * r ^ 2 * (1 + (0 : ℝ) ^ 2)) = 4 * σ * r ^ 2 := by ring
        exact h0 ▸ (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact le_of_tendsto_of_tendsto hQ_lim hR_lim hev
    have heq0 : -2 * r * ⟪b, e⟫_ℝ + 2 * r ^ 2 * ⟪C w, w⟫_ℝ = 0 :=
      abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by
        have h1 := hfor_σ (δ / (4 * r ^ 2)) (by positivity)
        have h2 : 4 * (δ / (4 * r ^ 2)) * r ^ 2 = δ := by field_simp [hr.ne']
        linarith) (abs_nonneg _))
    field_simp [hr.ne']; nlinarith
  exact ⟨hbw, hCww⟩

/-- **Radial second-order jet structure** (`BirGalIsh2026v14.tex`, Appendix L3570–3691): if a radial
function `u(x) = U ‖x‖` admits a two-sided second-order Taylor expansion `(b, C)` at `x ≠ 0`
(with `r = ‖x‖`, `e = r⁻¹ • x`, `b₁ = ⟪b, e⟫`, `c₁₁ = ⟪C e, e⟫`), then `b = b₁ • e`,
`C = (b₁ / r) • id + (c₁₁ - b₁ / r) • (e ⊗ e)`, and `(b₁, c₁₁ • id) ∈ J^{2,+}_{(a,b)} U(r)`. -/
private lemma radial_secondOrder_jet_structure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : ℝ → ℝ} {a b_end : ℝ} (ha : 0 < a) {x b : E}
    {C : E →L[ℝ] E} (hC : C.IsSymmetric) (hr_mem : ‖x‖ ∈ Ioo a b_end)
    (htaylor : ∀ σ > 0, ∀ᶠ y in 𝓝 x,
      |U ‖y‖ - (U ‖x‖ + ⟪b, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪C (y - x), y - x⟫_ℝ)| ≤
        σ * ‖y - x‖ ^ 2) :
    let r := ‖x‖; let e := r⁻¹ • x; let b₁ := ⟪b, e⟫_ℝ; let c₁₁ := ⟪C e, e⟫_ℝ
    b = b₁ • e ∧
      C = (b₁ / r) • ContinuousLinearMap.id ℝ E + (c₁₁ - b₁ / r) • TauCeti.PDE.symmRankOne e ∧
      (b₁, c₁₁ • ContinuousLinearMap.id ℝ ℝ) ∈ TauCeti.PDE.upperSemijet (Ioo a b_end) U r := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := ha.trans hr_mem.1
  set e : E := r⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hx_eq : x = r • e := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have htaylor_re : ∀ σ > 0, ∀ᶠ y in 𝓝 (r • e),
      |U ‖y‖ - (U r + ⟪b, y - r • e⟫_ℝ + (1 / 2 : ℝ) * ⟪C (y - r • e), y - r • e⟫_ℝ)| ≤
        σ * ‖y - r • e‖ ^ 2 := by simpa only [← hx_eq] using htaylor
  set b₁ : ℝ := ⟪b, e⟫_ℝ; set c₁₁ : ℝ := ⟪C e, e⟫_ℝ
  have horth : ∀ w : E, ⟪w, e⟫_ℝ = 0 → ⟪b, w⟫_ℝ = 0 ∧ ⟪C w, w⟫_ℝ = (b₁ / r) * ‖w‖ ^ 2 :=
    fun w hwe ↦ by
      by_cases hw : w = 0
      · simp [hw]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        obtain ⟨h1, h2⟩ := radial_circle_jet_identities hr he (w := ‖w‖⁻¹ • w)
          (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne'])
          (by rw [real_inner_smul_left, hwe, mul_zero]) hC htaylor_re
        rw [real_inner_smul_right] at h1
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h2
        refine ⟨(mul_eq_zero.mp h1).resolve_left (inv_ne_zero hw_pos.ne'), ?_⟩
        field_simp [hw_pos.ne'] at h2 ⊢; linarith
  have hb_eq : b = b₁ • e := by
    set w : E := b - b₁ • e
    have hwe : ⟪w, e⟫_ℝ = 0 := by simp [w, b₁, inner_sub_left, real_inner_smul_left, he]
    have hww : ⟪w, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_left, real_inner_smul_left, (horth w hwe).1,
        (real_inner_comm w e).trans hwe, mul_zero, sub_self]
    rw [real_inner_self_eq_norm_sq] at hww
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hww))
  have horth_Cew : ∀ w : E, ⟪w, e⟫_ℝ = 0 → ⟪C e, w⟫_ℝ = 0 := fun w hwe ↦ by
    have hew : ⟪e, w⟫_ℝ = 0 := (real_inner_comm w e).trans hwe
    have hbw : ⟪b, w⟫_ℝ = 0 := (horth w hwe).1
    have hCwe : ⟪C w, e⟫_ℝ = ⟪C e, w⟫_ℝ := (hC w e).trans (real_inner_comm _ _)
    have hfor_σ : ∀ σ > 0, |⟪C e, w⟫_ℝ| ≤ σ * (1 + ‖w‖ ^ 2) := fun σ hσ ↦ by
      have hlim_p : Tendsto (fun t : ℝ ↦ x + t • (e + w)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ ↦ x + t • (e + w)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hlim_m : Tendsto (fun t : ℝ ↦ x + t • (e - w)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ ↦ x + t • (e - w)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧
          |U ‖x + t • (e + w)‖ - (U r + ⟪b, x + t • (e + w) - x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪C (x + t • (e + w) - x), x + t • (e + w) - x⟫_ℝ)| ≤
            σ * ‖x + t • (e + w) - x‖ ^ 2 ∧
          |U ‖x + t • (e - w)‖ - (U r + ⟪b, x + t • (e - w) - x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪C (x + t • (e - w) - x), x + t • (e - w) - x⟫_ℝ)| ≤
            σ * ‖x + t • (e - w) - x‖ ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, hlim_p.eventually (htaylor σ hσ),
          hlim_m.eventually (htaylor σ hσ)] with t ht hp hm
        exact ⟨ht, hp, hm⟩
      obtain ⟨t, ht0, hp, hm⟩ := hev.exists
      have hnorm_eq : ‖x + t • (e + w)‖ = ‖x + t • (e - w)‖ := by
        have hsq : ‖x + t • (e + w)‖ ^ 2 = ‖x + t • (e - w)‖ ^ 2 := by
          have h1 : x + t • (e + w) = (r + t) • e + t • w := by rw [hx_eq, add_smul, smul_add]; abel
          have h2 : x + t • (e - w) = (r + t) • e + (-t) • w := by
            rw [hx_eq, add_smul, smul_sub, neg_smul]; abel
          have hi1 : ⟪(r + t) • e, t • w⟫_ℝ = 0 := by
            rw [real_inner_smul_left, real_inner_smul_right, hew, mul_zero, mul_zero]
          have hi2 : ⟪(r + t) • e, (-t) • w⟫_ℝ = 0 := by
            rw [real_inner_smul_left, real_inner_smul_right, hew, mul_zero, mul_zero]
          rw [h1, h2, norm_add_sq_real, norm_add_sq_real, hi1, hi2, neg_smul, norm_neg]
        nlinarith [norm_nonneg (x + t • (e + w)), norm_nonneg (x + t • (e - w))]
      have hnp : ‖t • (e + w)‖ ^ 2 = t ^ 2 * (1 + ‖w‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, he, hew]; ring
      have hnm : ‖t • (e - w)‖ ^ 2 = t ^ 2 * (1 + ‖w‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, he, hew]; ring
      simp only [add_sub_cancel_left] at hp hm
      rw [hnp] at hp; rw [hnm, ← hnorm_eq] at hm
      have hlin_eq : ⟪b, t • (e + w)⟫_ℝ = ⟪b, t • (e - w)⟫_ℝ := by
        simp only [real_inner_smul_right, inner_add_right, inner_sub_right, hbw, add_zero, sub_zero]
      have hquad_diff : (1 / 2 : ℝ) * ⟪C (t • (e + w)), t • (e + w)⟫_ℝ -
            (1 / 2 : ℝ) * ⟪C (t • (e - w)), t • (e - w)⟫_ℝ = 2 * t ^ 2 * ⟪C e, w⟫_ℝ := by
        simp only [map_smul, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, hCwe]; ring
      have htri := abs_sub
        (U ‖x + t • (e + w)‖ - (U r + ⟪b, t • (e - w)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪C (t • (e - w)), t • (e - w)⟫_ℝ))
        (U ‖x + t • (e + w)‖ - (U r + ⟪b, t • (e + w)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪C (t • (e + w)), t • (e + w)⟫_ℝ))
      rw [show (U ‖x + t • (e + w)‖ - (U r + ⟪b, t • (e - w)⟫_ℝ +
            (1 / 2 : ℝ) * ⟪C (t • (e - w)), t • (e - w)⟫_ℝ)) -
          (U ‖x + t • (e + w)‖ - (U r + ⟪b, t • (e + w)⟫_ℝ +
            (1 / 2 : ℝ) * ⟪C (t • (e + w)), t • (e + w)⟫_ℝ)) =
          2 * t ^ 2 * ⟪C e, w⟫_ℝ by linarith [hlin_eq, hquad_diff]] at htri
      have h2t2 : 0 < 2 * t ^ 2 := by positivity
      rw [abs_mul, abs_of_pos h2t2] at htri
      exact le_of_mul_le_mul_left (by linarith) h2t2
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _))
    have h1 := hfor_σ (δ / (1 + ‖w‖ ^ 2)) (div_pos hδ (by positivity))
    rwa [div_mul_cancel₀ _ (by positivity : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0), ← zero_add δ] at h1
  have hC_eq : C = (b₁ / r) • ContinuousLinearMap.id ℝ E +
      (c₁₁ - b₁ / r) • TauCeti.PDE.symmRankOne e := by
    set D : E →L[ℝ] E := (b₁ / r) • ContinuousLinearMap.id ℝ E +
      (c₁₁ - b₁ / r) • TauCeti.PDE.symmRankOne e
    have hD : D.IsSymmetric := fun v w ↦ by
      simpa [D, ContinuousLinearMap.coe_coe, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right] using
        congrArg ((b₁ / r) * ⟪v, w⟫_ℝ + (c₁₁ - b₁ / r) * ·)
          (TauCeti.PDE.isSymmetric_symmRankOne e v w)
    refine eq_of_isSymmetric_inner_self_eq hC hD fun v ↦ ?_
    set s : ℝ := ⟪v, e⟫_ℝ; set w : E := v - s • e
    have hwe : ⟪w, e⟫_ℝ = 0 := by simp [w, s, inner_sub_left, real_inner_smul_left, he]
    have hew : ⟪e, w⟫_ℝ = 0 := (real_inner_comm w e).trans hwe
    have hv_eq : v = s • e + w := by simp [w]
    have hnorm_v : ‖v‖ ^ 2 = s ^ 2 + ‖w‖ ^ 2 := by
      conv_lhs => rw [hv_eq]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
        real_inner_smul_left, hew, mul_zero]; ring
    have hCwe : ⟪C w, e⟫_ℝ = 0 := (hC w e).trans ((real_inner_comm _ _).trans (horth_Cew w hwe))
    have hCvv : ⟪C v, v⟫_ℝ = s ^ 2 * c₁₁ + (b₁ / r) * ‖w‖ ^ 2 := by
      conv_lhs => rw [hv_eq]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hCwe, horth_Cew w hwe, (horth w hwe).2, c₁₁]; ring
    have hDvv : ⟪D v, v⟫_ℝ = (b₁ / r) * ‖v‖ ^ 2 + (c₁₁ - b₁ / r) * s ^ 2 := by
      simp only [D, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, TauCeti.PDE.inner_symmRankOne_self,
        real_inner_comm e v, s]
    rw [hCvv, hDvv, hnorm_v]; ring
  have hjet : (b₁, c₁₁ • ContinuousLinearMap.id ℝ ℝ) ∈
      TauCeti.PDE.upperSemijet (Ioo a b_end) U r := by
    rw [TauCeti.PDE.mem_upperSemijet_iff]
    refine ⟨hr_mem, fun v w ↦ by simp; ring, fun σ hσ ↦ ?_⟩
    rw [isOpen_Ioo.nhdsWithin_eq hr_mem]
    have hline : Tendsto (fun s : ℝ ↦ s • e) (𝓝 r) (𝓝 (r • e)) :=
      (continuous_id.smul continuous_const).tendsto r
    filter_upwards [Ioi_mem_nhds hr, hline.eventually (htaylor_re σ hσ)] with s hs hts
    have hsnorm : ‖s • e‖ = s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, he, mul_one]
    have hsub : s • e - r • e = (s - r) • e := (sub_smul s r e).symm
    have h1 : ⟪b, (s - r) • e⟫_ℝ = (s - r) * b₁ := real_inner_smul_right b e (s - r)
    have h2 : ⟪C ((s - r) • e), (s - r) • e⟫_ℝ = (s - r) ^ 2 * c₁₁ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hsnorm, hsub, norm_smul, Real.norm_eq_abs, he, mul_one, h1, h2] at hts
    have hup := (abs_le.mp hts).2
    simp only [RCLike.inner_apply, conj_trivial, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, Real.norm_eq_abs]
    linarith
  exact ⟨hb_eq, hC_eq, hjet⟩

private lemma sqrt_four_mul_lt {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hle : ε ≤ δ ^ 2 / (4 * (M + 1))) : Real.sqrt (4 * ε * M) < δ := by
  rw [Real.sqrt_lt' hδ]
  have hM1 : 0 < M + 1 := by linarith
  have h1 : 4 * ε * M < 4 * ε * (M + 1) := by nlinarith
  have h2 : 4 * (δ ^ 2 / (4 * (M + 1))) * (M + 1) = δ ^ 2 := by field_simp [hM1.ne']
  nlinarith

/-- Dini-type convergence of maximizers `x_ε` of `u_ε - Q` on `closedBall x₀ ρ` to `x₀` and
convergence of values `u_ε(x_ε) → u(x₀)` as `ε → 0⁺` (`BirGalIsh2026v14.tex`, L3546–3554). -/
private lemma tendsto_maximizers_radial_supConv {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {R a b ρ M : ℝ} (hab : a ≤ b)
    (hIcc_sub : Icc a b ⊆ Ioo 0 R) (hρ : 0 < ρ) {U : ℝ → ℝ}
    (hU_usc : UpperSemicontinuousOn U (Ioo 0 R)) (hM : ∀ t ∈ Icc a b, |U t| ≤ M)
    {x₀ : E} {Q : E → ℝ} (hQ_cont : Continuous Q)
    (hball_sub : ∀ x ∈ closedBall x₀ ρ, ‖x‖ ∈ Icc a b)
    (hQ_eq : U ‖x₀‖ = Q x₀) (hQ_strict : ∀ x ∈ closedBall x₀ ρ, x ≠ x₀ → U ‖x‖ < Q x)
    {xs : ℝ → E} (hxs_mem : ∀ ε > 0, xs ε ∈ closedBall x₀ ρ)
    (hxs_max : ∀ ε > 0, ∀ x ∈ closedBall x₀ ρ,
      TauCeti.PDE.supConvOn (Icc a b) U ε ‖x‖ - Q x ≤
        TauCeti.PDE.supConvOn (Icc a b) U ε ‖xs ε‖ - Q (xs ε)) :
    Tendsto xs (𝓝[>] (0 : ℝ)) (𝓝 x₀) ∧
      Tendsto (fun ε ↦ TauCeti.PDE.supConvOn (Icc a b) U ε ‖xs ε‖) (𝓝[>] (0 : ℝ)) (𝓝 (U ‖x₀‖)) := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  have hM0 : 0 ≤ M := (abs_nonneg (U a)).trans (hM a ⟨le_rfl, hab⟩)
  have hM_up : ∀ t ∈ Icc a b, U t ≤ M := fun t ht ↦ (abs_le.mp (hM t ht)).2
  have hU_usc_Icc : UpperSemicontinuousOn U (Icc a b) := hU_usc.mono hIcc_sub
  have hxs_tendsto : Tendsto xs (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    set K : Set E := closedBall x₀ ρ \ ball x₀ δ
    by_cases hK_ne : K.Nonempty
    · have hK_comp : IsCompact K := (isCompact_closedBall x₀ ρ).diff isOpen_ball
      have hu_usc_K : UpperSemicontinuousOn (fun x : E ↦ U ‖x‖) K :=
        hU_usc.comp continuous_norm.continuousOn fun x hx ↦ hIcc_sub (hball_sub x hx.1)
      have hnegQ : ContinuousOn (fun x : E ↦ -Q x) K := hQ_cont.neg.continuousOn
      have hdiff_usc : UpperSemicontinuousOn (fun x : E ↦ U ‖x‖ - Q x) K := by
        simpa only [sub_eq_add_neg] using hu_usc_K.add hnegQ.upperSemicontinuousOn
      obtain ⟨y_max, hy_maxK, hmax_K⟩ := hdiff_usc.exists_isMaxOn hK_ne hK_comp
      have hy_ne : y_max ≠ x₀ := fun heq ↦ hy_maxK.2 (by simpa [heq, mem_ball, dist_self] using hδ)
      have hm_neg : U ‖y_max‖ - Q y_max < 0 := sub_neg.mpr (hQ_strict y_max hy_maxK.1 hy_ne)
      set γ : ℝ := -(U ‖y_max‖ - Q y_max) / 2
      have hγ : 0 < γ := by dsimp only [γ]; linarith
      have hK_le : ∀ y ∈ K, U ‖y‖ - Q y ≤ -(2 * γ) := fun y hy ↦ by
        have hle : U ‖y‖ - Q y ≤ U ‖y_max‖ - Q y_max := hmax_K hy; dsimp only [γ]; linarith
      have hex_eps : ∀ y ∈ K, ∃ ε_y > 0,
          TauCeti.PDE.supConvOn (Icc a b) U ε_y ‖y‖ - Q y < -γ := fun y hy ↦ by
        have hy_Ioo : ‖y‖ ∈ Ioo 0 R := hIcc_sub (hball_sub y hy.1)
        have husc_y := hU_usc ‖y‖ hy_Ioo (U ‖y‖ + γ / 2) (by linarith)
        rw [isOpen_Ioo.nhdsWithin_eq hy_Ioo] at husc_y
        obtain ⟨σ, hσ, hσ_ball⟩ := Metric.eventually_nhds_iff.mp husc_y
        set ε_y : ℝ := σ ^ 2 / (4 * (M + 1))
        have hε_y : 0 < ε_y := by positivity
        refine ⟨ε_y, hε_y, ?_⟩
        obtain ⟨t, ht_Icc, heq⟩ :=
          exists_mem_eq_supConvOn_of_usc isCompact_Icc hne hU_usc_Icc ε_y ‖y‖
        have hdist_le := TauCeti.PDE.norm_sub_le_sqrt_of_eq_supConvOn hε_y hM
          (hball_sub y hy.1) ht_Icc heq
        have hsqrt_lt : Real.sqrt (4 * ε_y * M) < σ := sqrt_four_mul_lt hε_y hM0 hσ le_rfl
        have hUt : U t < U ‖y‖ + γ / 2 :=
          hσ_ball (by rw [dist_comm, dist_eq_norm]; exact hdist_le.trans_lt hsqrt_lt)
        have hpen : 0 ≤ ‖‖y‖ - t‖ ^ 2 / (2 * ε_y) := div_nonneg (sq_nonneg _) (by positivity)
        linarith [hK_le y hy]
      choose! ε_fn hε_pos hε_lt using hex_eps
      let V : E → Set E := fun y ↦
        {x : E | TauCeti.PDE.supConvOn (Icc a b) U (ε_fn y) ‖x‖ - Q x < -γ}
      have hV_open : ∀ y ∈ K, IsOpen (V y) := fun y hy ↦ isOpen_lt
        (((TauCeti.PDE.continuous_supConvOn hne (isBounded_Icc a b) (hε_pos y hy) hM_up).comp
          continuous_norm).sub hQ_cont) continuous_const
      obtain ⟨F, hFK, hF_fin, hF_cov⟩ :=
        hK_comp.elim_finite_subcover_image hV_open fun y hy ↦ mem_biUnion hy (hε_lt y hy)
      let Fs : Finset E := hF_fin.toFinset
      have hFs_ne : Fs.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hK_ne; obtain ⟨y, hyF, -⟩ := mem_iUnion₂.mp (hF_cov hy₀)
        exact ⟨y, hF_fin.mem_toFinset.mpr hyF⟩
      set ε₀ : ℝ := Fs.inf' hFs_ne ε_fn
      have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hFs_ne).mpr fun y hy ↦
        hε_pos y (hFK (hF_fin.mem_toFinset.mp hy))
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      by_contra hnot; push Not at hnot
      have hxsK : xs ε ∈ K := ⟨hxs_mem ε hε.1, by simpa [mem_ball] using hnot⟩
      obtain ⟨y, hyF, hxsV⟩ := mem_iUnion₂.mp (hF_cov hxsK)
      have hmono := supConvOn_mono_eps hne hε.1
        (hε.2.le.trans (Finset.inf'_le ε_fn (hF_fin.mem_toFinset.mpr hyF))) hM_up ‖xs ε‖
      have hv : TauCeti.PDE.supConvOn (Icc a b) U (ε_fn y) ‖xs ε‖ - Q (xs ε) < -γ := hxsV
      have h0 := hxs_max ε hε.1 x₀ (mem_closedBall_self hρ.le)
      have hle0 := TauCeti.PDE.le_supConvOn hε.1 hM_up (hball_sub x₀ (mem_closedBall_self hρ.le))
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      filter_upwards [self_mem_nhdsWithin] with ε hε
      by_contra hnot
      have : xs ε ∈ K := ⟨hxs_mem ε hε, by simpa [mem_ball] using hnot⟩
      rwa [hK_ne] at this
  have hval_tendsto : Tendsto (fun ε ↦ TauCeti.PDE.supConvOn (Icc a b) U ε ‖xs ε‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (U ‖x₀‖)) := by
    rw [Metric.tendsto_nhds]; intro η₁ hη₁
    have hlow_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), U ‖x₀‖ - η₁ < Q (xs ε) :=
      ((hQ_eq ▸ hQ_cont.tendsto x₀).comp hxs_tendsto).eventually (Ioi_mem_nhds (by linarith))
    have hx₀_Ioo : ‖x₀‖ ∈ Ioo 0 R := hIcc_sub (hball_sub x₀ (mem_closedBall_self hρ.le))
    have husc_x₀ := hU_usc ‖x₀‖ hx₀_Ioo (U ‖x₀‖ + η₁) (by linarith)
    rw [isOpen_Ioo.nhdsWithin_eq hx₀_Ioo] at husc_x₀
    obtain ⟨σ, hσ, hσ_ball⟩ := Metric.eventually_nhds_iff.mp husc_x₀
    have hnorm_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist ‖xs ε‖ ‖x₀‖ < σ / 2 :=
      ((continuous_norm.tendsto x₀).comp hxs_tendsto).eventually
        (Metric.ball_mem_nhds ‖x₀‖ (half_pos hσ))
    set ε₁ : ℝ := (σ / 2) ^ 2 / (4 * (M + 1))
    filter_upwards [self_mem_nhdsWithin, hlow_ev, hnorm_ev,
      Ioo_mem_nhdsGT (by positivity : 0 < ε₁)] with ε hε hlow hnorm hε_lt
    have hε0 : 0 < ε := hε
    have hge : Q (xs ε) ≤ TauCeti.PDE.supConvOn (Icc a b) U ε ‖xs ε‖ := by
      have h0 := hxs_max ε hε0 x₀ (mem_closedBall_self hρ.le)
      have hle0 := TauCeti.PDE.le_supConvOn hε0 hM_up (hball_sub x₀ (mem_closedBall_self hρ.le))
      linarith
    obtain ⟨t, ht_Icc, heq⟩ :=
      exists_mem_eq_supConvOn_of_usc isCompact_Icc hne hU_usc_Icc ε ‖xs ε‖
    have hdisp := TauCeti.PDE.norm_sub_le_sqrt_of_eq_supConvOn hε0 hM
      (hball_sub (xs ε) (hxs_mem ε hε0)) ht_Icc heq
    have hsqrt_lt := sqrt_four_mul_lt hε0 hM0 (half_pos hσ) hε_lt.2.le
    have ht_dist : dist t ‖x₀‖ < σ := by
      calc dist t ‖x₀‖ ≤ dist t ‖xs ε‖ + dist ‖xs ε‖ ‖x₀‖ := dist_triangle _ _ _
        _ < σ / 2 + σ / 2 := add_lt_add
            (by rw [dist_comm, dist_eq_norm]; exact hdisp.trans_lt hsqrt_lt) hnorm
        _ = σ := by ring
    have hUt : U t < U ‖x₀‖ + η₁ := hσ_ball ht_dist
    have hpen : 0 ≤ ‖‖xs ε‖ - t‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact ⟨hxs_tendsto, hval_tendsto⟩

/-- "If" direction of Proposition 3.8 and the Appendix Remark: a 1D radial viscosity subsolution
lifts to a multidimensional PDE viscosity subsolution on $B_R \setminus \{0\}$. -/
private lemma isSubsolutionOn_radial_of_isRadSubsolutionOn {N : ℕ} {R : ℝ}
    {G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ} {U : ℝ → ℝ}
    (hU_usc : UpperSemicontinuousOn U (Ioo 0 R))
    (hU_bdd : IsLocallyBoundedOn U (Ioo 0 R))
    (hG_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo 0 R ×ˢ Set.univ))
    (hG_ell : ∀ r ∈ Ioo 0 R, ∀ u s : ℝ, ∀ μ ν : Fin N → ℝ,
      (∀ j, μ j ≤ ν j) → G r u s ν ≤ G r u s μ)
    (hU_sub : IsRadSubsolutionOn (Ioo 0 R) (radialSpectralOdeOp G) U) :
    Viscosity.IsSubsolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
      (radialSpectralPdeOp G) (fun x ↦ U ‖x‖) := by
  intro x₀ hx₀ ψ hψ htouch
  set r₀ : ℝ := ‖x₀‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hx₀.2
  have hr₀_mem : r₀ ∈ Ioo 0 R := ⟨hr₀_pos, by simpa [r₀, mem_ball, dist_zero_right] using hx₀.1⟩
  set p₀ : EuclideanSpace ℝ (Fin N) := ∇ ψ x₀
  set X₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := TauCeti.hessianOperator ψ x₀
  have hX₀_symm : X₀.IsSymmetric := hψ.isSelfAdjoint_hessianOperator.isSymmetric
  have hjet₀ : (p₀, X₀) ∈
      TauCeti.PDE.upperSemijet (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (fun x ↦ U ‖x‖) x₀ :=
    TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hψ htouch
  have hU_jet := (isRadSubsolutionOn_iff_upperSemijet (continuousOn_radialSpectralOdeOp hG_cont)).mp
    hU_sub
  have hfor_eta : ∀ η > 0, G r₀ (U r₀) ‖p₀‖ (fun j : Fin N ↦ eigVal j X₀ + 3 * η) ≤ 0 := by
    intro η hη
    have hsymm_add (c : ℝ) :
        (X₀ + c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).IsSymmetric := fun v w ↦ by
      simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [show ⟪X₀ v, w⟫_ℝ = ⟪v, X₀ w⟫_ℝ from hX₀_symm v w]
    set A₀ := X₀ + η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
    set A₁ := X₀ + (3 * η) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
    have hA₀_symm : A₀.IsSymmetric := hsymm_add η
    have hA₁_symm : A₁.IsSymmetric := hsymm_add (3 * η)
    set Q : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      U r₀ + ⟪p₀, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪A₀ (x - x₀), x - x₀⟫_ℝ
    obtain ⟨hQ_cd, hQ_st, -, -⟩ :=
      TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hjet₀ hη
    have hQ_cont : Continuous Q := hQ_cd.continuous
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff,
      (isOpen_ball.sdiff isClosed_singleton).nhdsWithin_eq hx₀] at hQ_st
    obtain ⟨ρ₁, hρ₁, hρ₁_lt⟩ := Metric.eventually_nhds_iff.mp hQ_st.2.2
    set ρ : ℝ := min (min (ρ₁ / 2) (r₀ / 4)) ((R - r₀) / 4)
    have hρ : 0 < ρ := lt_min (lt_min (half_pos hρ₁) (by positivity)) (by linarith [hr₀_mem.2])
    have hρ_le1 : ρ < ρ₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₁)
    have hρ_le2 : ρ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hρ_le3 : ρ ≤ (R - r₀) / 4 := min_le_right _ _
    set a : ℝ := r₀ - 2 * ρ; set b : ℝ := r₀ + 2 * ρ
    have ha : 0 < a := by dsimp only [a]; linarith
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have hIcc_sub : Icc a b ⊆ Ioo 0 R := fun t ht ↦
      ⟨ha.trans_le ht.1, by dsimp only [b] at ht; linarith [ht.2]⟩
    have hIoo_sub : Ioo a b ⊆ Ioo 0 R := Ioo_subset_Icc_self.trans hIcc_sub
    have hball_norm : ∀ x ∈ closedBall x₀ ρ, ‖x‖ ∈ Icc (r₀ - ρ) (r₀ + ρ) := fun x hx ↦ by
      have hd : ‖x - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hx
      have h1 := norm_sub_norm_le x x₀; have h2 := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at h2
      exact ⟨by linarith, by linarith⟩
    have hball_Icc : ∀ x ∈ closedBall x₀ ρ, ‖x‖ ∈ Icc a b := fun x hx ↦ by
      have h := hball_norm x hx
      exact ⟨by dsimp only [a]; linarith [h.1], by dsimp only [b]; linarith [h.2]⟩
    have hQ_strict : ∀ x ∈ closedBall x₀ ρ, x ≠ x₀ → U ‖x‖ < Q x := fun x hx hne ↦
      hρ₁_lt (lt_of_le_of_lt (by simpa [mem_closedBall] using hx) hρ_le1) hne
    obtain ⟨M, hM0, hM_norm⟩ := hU_bdd.exists_nonneg_norm_le_of_isCompact hIcc_sub isCompact_Icc
    have hM : ∀ t ∈ Icc a b, |U t| ≤ M := fun t ht ↦ by simpa [Real.norm_eq_abs] using hM_norm t ht
    have hM_up : ∀ t ∈ Icc a b, U t ≤ M := fun t ht ↦ (abs_le.mp (hM t ht)).2
    have hU_usc_Icc : UpperSemicontinuousOn U (Icc a b) := hU_usc.mono hIcc_sub
    have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
    have hex_max : ∀ ε : ℝ, ∃ x ∈ closedBall x₀ ρ, 0 < ε → ∀ y ∈ closedBall x₀ ρ,
        TauCeti.PDE.supConvOn (Icc a b) U ε ‖y‖ - Q y ≤
          TauCeti.PDE.supConvOn (Icc a b) U ε ‖x‖ - Q x := fun ε ↦ by
      by_cases hε : 0 < ε
      · have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦
            TauCeti.PDE.supConvOn (Icc a b) U ε ‖y‖ - Q y) (closedBall x₀ ρ) :=
          (((TauCeti.PDE.continuous_supConvOn hne (isBounded_Icc a b) hε hM_up).comp
            continuous_norm).sub hQ_cont).continuousOn
        obtain ⟨x, hx, hxmax⟩ :=
          (isCompact_closedBall x₀ ρ).exists_isMaxOn ⟨x₀, mem_closedBall_self hρ.le⟩ hcont
        exact ⟨x, hx, fun _ y hy ↦ hxmax hy⟩
      · exact ⟨x₀, mem_closedBall_self hρ.le, fun hpos ↦ (hε hpos).elim⟩
    choose xs hxs_mem hxs_max using hex_max
    obtain ⟨hxs_lim, hval_lim⟩ := tendsto_maximizers_radial_supConv hab hIcc_sub hρ hU_usc hM
      hQ_cont hball_Icc (by simp [Q, r₀]) hQ_strict (fun ε _ ↦ hxs_mem ε) hxs_max
    let b_eps : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ p₀ + A₀ (xs ε - x₀)
    let r_eps : ℝ → ℝ := fun ε ↦ ‖xs ε‖
    let e_eps : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ (r_eps ε)⁻¹ • xs ε
    let b₁_eps : ℝ → ℝ := fun ε ↦ ⟪b_eps ε, e_eps ε⟫_ℝ
    let t_eps : ℝ → ℝ := fun ε ↦ r_eps ε + ε * b₁_eps ε
    let u_eps_val : ℝ → ℝ := fun ε ↦
      TauCeti.PDE.supConvOn (Icc a b) U ε (r_eps ε) + (ε / 2) * (b₁_eps ε) ^ 2
    have hxs_ball_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), xs ε ∈ ball x₀ (ρ / 2) :=
      hxs_lim.eventually (ball_mem_nhds x₀ (half_pos hρ))
    have hfor_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        G (t_eps ε) (u_eps_val ε) ‖b_eps ε‖ (fun j : Fin N ↦ eigVal j X₀ + 3 * η) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hxs_ball_ev,
        Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (ρ / 2) ^ 2 / (4 * (M + 1)))] with
          ε hε_pos hxs_in hε_small
      have hε : 0 < ε := hε_pos
      have hsqrt_lt := sqrt_four_mul_lt hε hM0 (half_pos hρ) hε_small.2.le
      set xε := xs ε; set Uε := TauCeti.PDE.supConvOn (Icc a b) U ε
      set uε : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Uε ‖x‖
      set Qt : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Q x + η * ‖x - xε‖ ^ 2
      let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
        fun x ↦ p₀ + A₀ (x - x₀) + (2 * η) • (x - xε)
      have hQt_taylor : ∀ x y : EuclideanSpace ℝ (Fin N),
          Qt y = Qt x + ⟪g x, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪A₁ (y - x), y - x⟫_ℝ := fun x y ↦ by
        have hQ_t := quadratic_taylor_exact (U r₀) x₀ p₀ hA₀_symm x y
        have hsq : ‖y - xε‖ ^ 2 = ‖x - xε‖ ^ 2 + 2 * ⟪x - xε, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
          conv_lhs => rw [show y - xε = (x - xε) + (y - x) by abel]
          rw [norm_add_sq_real]
        have hA₁_eval : ⟪A₁ (y - x), y - x⟫_ℝ = ⟪A₀ (y - x), y - x⟫_ℝ + 2 * η * ‖y - x‖ ^ 2 := by
          simp only [A₁, A₀, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
        have hg_eval : ⟪g x, y - x⟫_ℝ =
            ⟪p₀ + A₀ (x - x₀), y - x⟫_ℝ + 2 * η * ⟪x - xε, y - x⟫_ℝ := by
          simp only [g, inner_add_left, real_inner_smul_left]
        dsimp only [Qt, Q]; rw [hQ_t, hsq, hA₁_eval, hg_eval]; ring
      set C : ℝ := 1 / ε + ‖A₁‖
      have hC : 0 ≤ C := by positivity
      have hconv : ConvexOn ℝ univ (fun x ↦ (uε x - Qt x) + (C / 2) * ‖x‖ ^ 2) := by
        have h1 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin N) ↦
            uε x + (1 / (2 * ε)) * ‖x‖ ^ 2) :=
          convexOn_radial_supConvOn_add_sq ha hab hε hM_up
        set B := ‖A₁‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - A₁
        have hB_symm : B.IsSymmetric := fun v w ↦ by
          simp only [B, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
            ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right]
          rw [show ⟪A₁ v, w⟫_ℝ = ⟪v, A₁ w⟫_ℝ from hA₁_symm v w]
        have hB_psd : ∀ v, 0 ≤ ⟪B v, v⟫_ℝ := fun v ↦ by
          simp only [B, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq]
          nlinarith [real_inner_le_norm (A₁ v) v, A₁.le_opNorm v, norm_nonneg v]
        have h2 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin N) ↦
            -Qt x + (‖A₁‖ / 2) * ‖x‖ ^ 2) := by
          rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ -Qt x + (‖A₁‖ / 2) * ‖x‖ ^ 2) =
              fun x ↦ -Qt 0 + ⟪-g 0, x⟫_ℝ + (1 / 2 : ℝ) * ⟪B x, x⟫_ℝ from funext fun x ↦ by
            have ht := hQt_taylor 0 x; simp only [sub_zero] at ht
            simp only [B, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
              inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith]
          exact convexOn_quadratic_of_psd (-Qt 0) (-g 0) hB_symm hB_psd
        convert h1.add h2 using 1; ext x; simp only [Pi.add_apply, C]; ring
      have hcb_sub : closedBall xε (ρ / 2) ⊆ closedBall x₀ ρ := fun y hy ↦ by
        rw [mem_closedBall] at hy ⊢
        linarith [dist_triangle y xε x₀, (by simpa [mem_ball] using hxs_in : dist xε x₀ < ρ / 2)]
      have hstrict_max : ∀ y ∈ closedBall xε (ρ / 2), y ≠ xε → uε y - Qt y < uε xε - Qt xε :=
        fun y hy hne ↦ by
          have hm := hxs_max ε hε y (hcb_sub hy)
          have hpos : 0 < η * ‖y - xε‖ ^ 2 :=
            mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
          simp only [Qt, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]; linarith
      have hstep_k : ∀ k : ℕ, ∃ xk ∈ ball xε (min (ρ / 2) ((k : ℝ) + 1)⁻¹),
          ∃ pk ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ((k : ℝ) + 1)⁻¹,
            (‖xk‖ + ε * ⟪g xk - pk, ‖xk‖⁻¹ • xk⟫_ℝ) ∈ Icc (r₀ - 3 * ρ / 2) (r₀ + 3 * ρ / 2) ∧
              G (‖xk‖ + ε * ⟪g xk - pk, ‖xk‖⁻¹ • xk⟫_ℝ)
                (Uε ‖xk‖ + (ε / 2) * ⟪g xk - pk, ‖xk‖⁻¹ • xk⟫_ℝ ^ 2) ‖g xk - pk‖
                (fun j : Fin N ↦ eigVal j A₁) ≤ 0 := by
        intro k
        set rk_rad : ℝ := min (ρ / 2) ((k : ℝ) + 1)⁻¹
        set δk : ℝ := ((k : ℝ) + 1)⁻¹
        obtain ⟨xk, hxk_ball, pk, hpk_ball, -, -, -, Ak, -, -, hup, hlow, hY_le⟩ :=
          TauCeti.PDE.jensen_lemma_alexandrov (μ := MeasureTheory.volume)
            (r := rk_rad) (δ := δk) hC hconv (lt_min (half_pos hρ) (by positivity))
            (by positivity)
            (fun y hy hne ↦ hstrict_max y (closedBall_subset_closedBall (min_le_left _ _) hy) hne)
        set Yk := Ak - C • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
        set bk := g xk - pk; set Ck := A₁ + Yk
        have hCk_symm : Ck.IsSymmetric := fun v w ↦ by
          have hY_symm : Yk.IsSymmetric := (TauCeti.PDE.mem_upperSemijet_iff.mp hup).2.1
          simp only [Ck, ContinuousLinearMap.coe_coe, add_apply, inner_add_left, inner_add_right]
          rw [show ⟪A₁ v, w⟫_ℝ = ⟪v, A₁ w⟫_ℝ from hA₁_symm v w,
            show ⟪Yk v, w⟫_ℝ = ⟪v, Yk w⟫_ℝ from hY_symm v w]
        have hCk_le_A₁ : ∀ v, ⟪Ck v, v⟫_ℝ ≤ ⟪A₁ v, v⟫_ℝ := fun v ↦ by
          simp only [Ck, add_apply, inner_add_left]; linarith [hY_le v]
        have hxk_cb : xk ∈ closedBall x₀ ρ :=
          hcb_sub (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hxk_ball))
        have hrk_Icc : ‖xk‖ ∈ Icc (r₀ - ρ) (r₀ + ρ) := hball_norm xk hxk_cb
        have hrk_Ioo : ‖xk‖ ∈ Ioo a b :=
          ⟨by dsimp only [a]; linarith [hrk_Icc.1], by dsimp only [b]; linarith [hrk_Icc.2]⟩
        have htaylor_uε : ∀ σ > 0, ∀ᶠ y in 𝓝 xk,
            |uε y - (uε xk + ⟪bk, y - xk⟫_ℝ + (1 / 2 : ℝ) * ⟪Ck (y - xk), y - xk⟫_ℝ)| ≤
              σ * ‖y - xk‖ ^ 2 := fun σ hσ ↦ by
          have hu1 := (TauCeti.PDE.mem_upperSemijet_iff.mp hup).2.2 σ hσ
          have hl1 := (TauCeti.PDE.mem_lowerSemijet_iff.mp hlow).2.2 σ hσ
          rw [isOpen_ball.nhdsWithin_eq hxk_ball] at hu1 hl1
          filter_upwards [hu1, hl1] with y hyu hyl
          have hqt := hQt_taylor xk y
          have hlin : ⟪bk, y - xk⟫_ℝ = ⟪g xk, y - xk⟫_ℝ + ⟪-pk, y - xk⟫_ℝ := by
            rw [show bk = g xk + (-pk) by simp [bk, sub_eq_add_neg], inner_add_left]
          have hquad : ⟪Ck (y - xk), y - xk⟫_ℝ =
              ⟪A₁ (y - xk), y - xk⟫_ℝ + ⟪Yk (y - xk), y - xk⟫_ℝ := by
            simp [Ck, add_apply, inner_add_left]
          rw [abs_le]; constructor <;> linarith
        obtain ⟨hbk_rad, hCk_eq, hUε_jet⟩ :=
          radial_secondOrder_jet_structure ha hCk_symm hrk_Ioo htaylor_uε
        set rk := ‖xk‖; set ek := rk⁻¹ • xk; set b₁k := ⟪bk, ek⟫_ℝ; set c₁₁k := ⟪Ck ek, ek⟫_ℝ
        have hrk_pos' : 0 < rk := ha.trans hrk_Ioo.1
        have hek : ‖ek‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrk_pos',
            inv_mul_cancel₀ hrk_pos'.ne']
        have hb₁k_abs : |b₁k| = ‖bk‖ := by
          conv_rhs => rw [hbk_rad]; rw [norm_smul, Real.norm_eq_abs, hek, mul_one]
        obtain ⟨tk, htk_Icc, heq_tk⟩ :=
          exists_mem_eq_supConvOn_of_usc isCompact_Icc hne hU_usc_Icc ε rk
        have hdisp_tk := TauCeti.PDE.norm_sub_le_sqrt_of_eq_supConvOn hε hM
          (hball_Icc xk hxk_cb) htk_Icc heq_tk
        have htk_mid : tk ∈ Icc (r₀ - 3 * ρ / 2) (r₀ + 3 * ρ / 2) := by
          rw [Real.norm_eq_abs, abs_le] at hdisp_tk
          exact ⟨by linarith [hrk_Icc.1, hdisp_tk.2, hsqrt_lt],
            by linarith [hrk_Icc.2, hdisp_tk.1, hsqrt_lt]⟩
        have htk_Ioo : tk ∈ Ioo a b :=
          ⟨by dsimp only [a]; linarith [htk_mid.1], by dsimp only [b]; linarith [htk_mid.2]⟩
        obtain ⟨htk_eq, hU_jet_ab, -⟩ := TauCeti.PDE.mem_upperSemijet_of_supConvOn
          isOpen_Ioo Ioo_subset_Icc_self hε hM_up htk_Ioo heq_tk hUε_jet
        have htk_eq' : tk = rk + ε * b₁k := by simpa [smul_eq_mul] using htk_eq
        have hU_tk_val : U tk = Uε rk + (ε / 2) * b₁k ^ 2 := by
          have hsq : ‖rk - tk‖ ^ 2 / (2 * ε) = (ε / 2) * b₁k ^ 2 := by
            rw [show rk - tk = -(ε * b₁k) by linarith, Real.norm_eq_abs, sq_abs]
            field_simp [hε.ne']
          linarith
        have hU_jet_R : (b₁k, c₁₁k • ContinuousLinearMap.id ℝ ℝ) ∈
            TauCeti.PDE.upperSemijet (Ioo 0 R) U tk := by
          rw [TauCeti.PDE.mem_upperSemijet_iff] at hU_jet_ab ⊢
          refine ⟨hIoo_sub htk_Ioo, hU_jet_ab.2.1, fun σ hσ ↦ ?_⟩
          have h := hU_jet_ab.2.2 σ hσ
          rwa [isOpen_Ioo.nhdsWithin_eq htk_Ioo, ← isOpen_Ioo.nhdsWithin_eq (hIoo_sub htk_Ioo)] at h
        have h1d := hU_jet tk (hIoo_sub htk_Ioo) b₁k c₁₁k hU_jet_R
        rw [radialSpectralOdeOp_apply, hU_tk_val, hb₁k_abs] at h1d
        have htk_pos : 0 < tk := ha.trans htk_Ioo.1
        have hdiv_le : b₁k / tk ≤ b₁k / rk := by
          have hdiff : b₁k / tk - b₁k / rk = -(ε * b₁k ^ 2) / (tk * rk) := by
            field_simp [htk_pos.ne', hrk_pos'.ne']; rw [htk_eq']; ring
          have hnonpos : -(ε * b₁k ^ 2) / (tk * rk) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg b₁k])
              (mul_pos htk_pos hrk_pos').le
          linarith
        have heig_le : ∀ j : Fin N, radEigOp j tk c₁₁k b₁k ≤ eigVal j A₁ := fun j ↦ by
          have hmono : eigVal j Ck ≤ eigVal j A₁ := by
            rw [eigVal_def, eigVal_def]; exact Viscosity.orderedEig_mono _ j hCk_le_A₁
          exact (radEigOp_mono_div j hdiv_le).trans
            ((by rw [hCk_eq, eigVal_rankOne_eq_radEigOp hek] :
              radEigOp j rk c₁₁k b₁k = eigVal j Ck).trans_le hmono)
        have hG_tk : G tk (Uε rk + (ε / 2) * b₁k ^ 2) ‖bk‖ (fun j ↦ eigVal j A₁) ≤ 0 :=
          (hG_ell tk (hIoo_sub htk_Ioo) _ _ _ _ heig_le).trans h1d
        refine ⟨xk, hxk_ball, pk, hpk_ball, ?_, ?_⟩
        · exact htk_eq' ▸ htk_mid
        · exact htk_eq' ▸ hG_tk
      choose xk hxk_ball pk hpk_ball htk_mid hineq_k using hstep_k
      have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hxk_lim : Tendsto xk atTop (𝓝 xε) := Metric.tendsto_nhds.mpr fun δ hδ ↦
        (hinv_lim.eventually (Iio_mem_nhds hδ)).mono fun k hk ↦
          ((by simpa [mem_ball] using hxk_ball k :
            dist (xk k) xε < min (ρ / 2) ((k : ℝ) + 1)⁻¹).trans_le (min_le_right _ _)).trans hk
      have hpk_lim : Tendsto pk atTop (𝓝 (0 : EuclideanSpace ℝ (Fin N))) :=
        Metric.tendsto_nhds.mpr fun δ hδ ↦ (hinv_lim.eventually (Iio_mem_nhds hδ)).mono fun k hk ↦
          (by simpa [mem_closedBall] using hpk_ball k : dist (pk k) 0 ≤ ((k : ℝ) + 1)⁻¹).trans_lt hk
      have hrk_lim : Tendsto (fun k ↦ ‖xk k‖) atTop (𝓝 (r_eps ε)) :=
        (continuous_norm.tendsto xε).comp hxk_lim
      have hrε_pos : 0 < r_eps ε := ha.trans_le (hball_Icc xε (hxs_mem ε)).1
      have hek_lim : Tendsto (fun k ↦ ‖xk k‖⁻¹ • xk k) atTop (𝓝 (e_eps ε)) :=
        (hrk_lim.inv₀ hrε_pos.ne').smul hxk_lim
      have hg_cont : Continuous g := by dsimp only [g]; fun_prop
      have hbk_lim : Tendsto (fun k ↦ g (xk k) - pk k) atTop (𝓝 (b_eps ε)) := by
        simpa [g, b_eps, xε] using ((hg_cont.tendsto xε).comp hxk_lim).sub hpk_lim
      have hb₁k_lim : Tendsto (fun k ↦ ⟪g (xk k) - pk k, ‖xk k‖⁻¹ • xk k⟫_ℝ) atTop (𝓝 (b₁_eps ε)) :=
        hbk_lim.inner hek_lim
      have htk_lim : Tendsto (fun k ↦ ‖xk k‖ + ε * ⟪g (xk k) - pk k, ‖xk k‖⁻¹ • xk k⟫_ℝ)
          atTop (𝓝 (t_eps ε)) := hrk_lim.add (tendsto_const_nhds.mul hb₁k_lim)
      have htε_mid : t_eps ε ∈ Icc (r₀ - 3 * ρ / 2) (r₀ + 3 * ρ / 2) :=
        isClosed_Icc.mem_of_tendsto htk_lim (.of_forall htk_mid)
      have htε_Ioo : t_eps ε ∈ Ioo 0 R :=
        hIoo_sub ⟨by dsimp only [a]; linarith [htε_mid.1], by dsimp only [b]; linarith [htε_mid.2]⟩
      have huval_lim : Tendsto
          (fun k ↦ Uε ‖xk k‖ + (ε / 2) * ⟪g (xk k) - pk k, ‖xk k‖⁻¹ • xk k⟫_ℝ ^ 2)
          atTop (𝓝 (u_eps_val ε)) :=
        (((TauCeti.PDE.continuous_supConvOn hne (isBounded_Icc a b) hε hM_up).tendsto
          (r_eps ε)).comp hrk_lim).add (tendsto_const_nhds.mul (hb₁k_lim.pow 2))
      have hA₁_eigs : (fun j : Fin N ↦ eigVal j A₁) = fun j : Fin N ↦ eigVal j X₀ + 3 * η :=
        funext fun j ↦ by
          rw [eigVal_def, eigVal_def]
          exact Viscosity.orderedEig_add_smul_id finrank_euclideanSpace_fin j X₀ (3 * η)
      have hq_lim : Tendsto
          (fun k : ℕ ↦
            (‖xk k‖ + ε * ⟪g (xk k) - pk k, ‖xk k‖⁻¹ • xk k⟫_ℝ,
              Uε ‖xk k‖ + (ε / 2) * ⟪g (xk k) - pk k, ‖xk k‖⁻¹ • xk k⟫_ℝ ^ 2,
              ‖g (xk k) - pk k‖, fun j : Fin N ↦ eigVal j X₀ + 3 * η))
          atTop (𝓝[Ioo 0 R ×ˢ Set.univ]
            (t_eps ε, u_eps_val ε, ‖b_eps ε‖, fun j : Fin N ↦ eigVal j X₀ + 3 * η)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (htk_lim.prodMk_nhds (huval_lim.prodMk_nhds
            (hbk_lim.norm.prodMk_nhds tendsto_const_nhds)))
          (.of_forall fun k ↦
            ⟨hIoo_sub ⟨by dsimp only [a]; linarith [(htk_mid k).1],
              by dsimp only [b]; linarith [(htk_mid k).2]⟩, trivial⟩)
      exact le_of_tendsto ((hG_cont _ ⟨htε_Ioo, trivial⟩).tendsto.comp hq_lim)
        (.of_forall fun k ↦ by change G _ _ _ _ ≤ 0; rw [← hA₁_eigs]; exact hineq_k k)
    have hr_eps_lim : Tendsto r_eps (𝓝[>] (0 : ℝ)) (𝓝 r₀) :=
      (continuous_norm.tendsto x₀).comp hxs_lim
    have hb_eps_lim : Tendsto b_eps (𝓝[>] (0 : ℝ)) (𝓝 p₀) := by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ p₀ + A₀ (x - x₀)) := by fun_prop
      exact (show p₀ + A₀ (x₀ - x₀) = p₀ by simp) ▸ (hc.tendsto x₀).comp hxs_lim
    have hb₁_eps_lim : Tendsto b₁_eps (𝓝[>] (0 : ℝ)) (𝓝 ⟪p₀, r₀⁻¹ • x₀⟫_ℝ) :=
      hb_eps_lim.inner ((hr_eps_lim.inv₀ hr₀_pos.ne').smul hxs_lim)
    have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht_eps_lim : Tendsto t_eps (𝓝[>] (0 : ℝ)) (𝓝 r₀) := by
      simpa [t_eps] using hr_eps_lim.add (hε_lim.mul hb₁_eps_lim)
    have hu_eps_lim : Tendsto u_eps_val (𝓝[>] (0 : ℝ)) (𝓝 (U r₀)) := by
      simpa [u_eps_val] using hval_lim.add ((hε_lim.div_const 2).mul (hb₁_eps_lim.pow 2))
    have hq_eps_lim : Tendsto
        (fun ε : ℝ ↦ (t_eps ε, u_eps_val ε, ‖b_eps ε‖, fun j : Fin N ↦ eigVal j X₀ + 3 * η))
        (𝓝[>] (0 : ℝ))
        (𝓝[Ioo 0 R ×ˢ Set.univ] (r₀, U r₀, ‖p₀‖, fun j : Fin N ↦ eigVal j X₀ + 3 * η)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (ht_eps_lim.prodMk_nhds (hu_eps_lim.prodMk_nhds
          (hb_eps_lim.norm.prodMk_nhds tendsto_const_nhds)))
        ((ht_eps_lim.eventually (isOpen_Ioo.mem_nhds hr₀_mem)).mono fun _ ht ↦ ⟨ht, trivial⟩)
    exact le_of_tendsto ((hG_cont _ ⟨hr₀_mem, trivial⟩).tendsto.comp hq_eps_lim) hfor_eps
  have hη_lim : Tendsto (fun η : ℝ ↦ η) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have heig_lim : Tendsto (fun η : ℝ ↦ fun j : Fin N ↦ eigVal j X₀ + 3 * η)
      (𝓝[>] (0 : ℝ)) (𝓝 (fun j : Fin N ↦ eigVal j X₀)) :=
    tendsto_pi_nhds.mpr fun j ↦ by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hη_lim)
  have hq_η_lim : Tendsto
      (fun η : ℝ ↦ (r₀, U r₀, ‖p₀‖, fun j : Fin N ↦ eigVal j X₀ + 3 * η)) (𝓝[>] (0 : ℝ))
      (𝓝[Ioo 0 R ×ˢ Set.univ] (r₀, U r₀, ‖p₀‖, fun j : Fin N ↦ eigVal j X₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds heig_lim)))
      (.of_forall fun _ ↦ ⟨hr₀_mem, trivial⟩)
  rw [radialSpectralPdeOp_apply]
  exact le_of_tendsto ((hG_cont _ ⟨hr₀_mem, trivial⟩).tendsto.comp hq_η_lim)
    (eventually_of_mem self_mem_nhdsWithin fun η hη ↦ hfor_eta η hη)

end AppendixProof

/-! ### Section 4: General Spectral Equivalence (Appendix Remark) and Proposition 3.8 -/

section MainTheorems

/-- **Appendix Remark (Subsolutions)**: for any continuous degenerate elliptic radial spectral
operator `G(r, u, |Du|, λ₁(D²u), ..., λ_N(D²u))` and locally bounded upper semicontinuous profile
`U` on `(0, R)`, `x ↦ U ‖x‖` is a viscosity subsolution of the PDE on $B_R \setminus \{0\}$ if
and only if `U` is a viscosity subsolution of the 1D radial ODE on `(0, R)`. -/
theorem isSubsolutionOn_radial_iff_general {N : ℕ} (hN : 0 < N) {R : ℝ}
    {G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ} {U : ℝ → ℝ}
    (hU_usc : UpperSemicontinuousOn U (Ioo 0 R))
    (hU_bdd : IsLocallyBoundedOn U (Ioo 0 R))
    (hG_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo 0 R ×ˢ Set.univ))
    (hG_ell : ∀ r ∈ Ioo 0 R, ∀ u s : ℝ, ∀ μ ν : Fin N → ℝ,
      (∀ j, μ j ≤ ν j) → G r u s ν ≤ G r u s μ) :
    Viscosity.IsSubsolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (radialSpectralPdeOp G) (fun x ↦ U ‖x‖) ↔
      IsRadSubsolutionOn (Ioo 0 R) (radialSpectralOdeOp G) U :=
  ⟨isRadSubsolutionOn_of_isSubsolutionOn_radial hN,
    isSubsolutionOn_radial_of_isRadSubsolutionOn hU_usc hU_bdd hG_cont hG_ell⟩

/-- **Appendix Remark (Supersolutions)**: exact dual of `isSubsolutionOn_radial_iff_general` for
locally bounded lower semicontinuous profiles `U` on `(0, R)`, proved by negation duality. -/
theorem isSupersolutionOn_radial_iff_general {N : ℕ} (hN : 0 < N) {R : ℝ}
    {G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ} {U : ℝ → ℝ}
    (hU_lsc : LowerSemicontinuousOn U (Ioo 0 R))
    (hU_bdd : IsLocallyBoundedOn U (Ioo 0 R))
    (hG_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo 0 R ×ˢ Set.univ))
    (hG_ell : ∀ r ∈ Ioo 0 R, ∀ u s : ℝ, ∀ μ ν : Fin N → ℝ,
      (∀ j, μ j ≤ ν j) → G r u s ν ≤ G r u s μ) :
    Viscosity.IsSupersolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (radialSpectralPdeOp G) (fun x ↦ U ‖x‖) ↔
      IsRadSupersolutionOn (Ioo 0 R) (radialSpectralOdeOp G) U := by
  let G_dual : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ :=
    fun r v s μ ↦ -G r (-v) s (fun j : Fin N ↦ -μ j.rev)
  have hG_dual_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ G_dual q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ioo 0 R ×ˢ Set.univ) := by
    have hmap : Continuous (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦
        (q.1, -q.2.1, q.2.2.1, fun j : Fin N ↦ -q.2.2.2 j.rev)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).neg.prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_pi fun j ↦
            ((continuous_apply j.rev).comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd))).neg)))
    exact (hG_cont.comp hmap.continuousOn
      (fun (q : ℝ × ℝ × ℝ × (Fin N → ℝ)) (hq : q ∈ Ioo 0 R ×ˢ Set.univ) ↦ ⟨hq.1, trivial⟩)).neg
  have hG_dual_ell : ∀ r ∈ Ioo 0 R, ∀ v s : ℝ, ∀ μ ν : Fin N → ℝ,
      (∀ j, μ j ≤ ν j) → G_dual r v s ν ≤ G_dual r v s μ := fun r hr v s μ ν hle ↦
    neg_le_neg (hG_ell r hr (-v) s _ _ fun j ↦ neg_le_neg (hle j.rev))
  have hsub_dual := isSubsolutionOn_radial_iff_general hN hU_lsc.neg hU_bdd.neg hG_dual_cont
    hG_dual_ell
  have hpde_eq :
      Viscosity.IsSupersolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
          (radialSpectralPdeOp G) (fun x ↦ U ‖x‖) ↔
        Viscosity.IsSubsolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
          (radialSpectralPdeOp G_dual) (fun x ↦ (-U) ‖x‖) := by
    rw [Viscosity.isSupersolutionOn_iff_isSubsolutionOn_neg]
    have hfun : (fun x v q X ↦ -radialSpectralPdeOp G x (-v) (-q) (-X)) =
        radialSpectralPdeOp G_dual := by
      funext x v q X
      simp only [radialSpectralPdeOp_apply, G_dual, norm_neg]
      congr 2; funext j; rw [eigVal_def, eigVal_def, Viscosity.orderedEig_neg]
    rw [hfun]; rfl
  have hode_eq :
      IsRadSupersolutionOn (Ioo 0 R) (radialSpectralOdeOp G) U ↔
        IsRadSubsolutionOn (Ioo 0 R) (radialSpectralOdeOp G_dual) (-U) := by
    rw [isRadSupersolutionOn_iff_isRadSubsolutionOn_neg]
    have hfun : (fun r u p X ↦ -radialSpectralOdeOp G r (-u) (-p) (-X)) =
        radialSpectralOdeOp G_dual := by
      funext r u p X
      simp only [radialSpectralOdeOp_apply, G_dual, abs_neg]
      congr 2; funext j; exact (neg_radEigOp_rev j r X p).symm
    rw [hfun]
  exact hpde_eq.trans (hsub_dual.trans hode_eq.symm)

private lemma isLocallyBoundedOn_of_continuousOn {U : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hU : ContinuousOn U I) : IsLocallyBoundedOn U I := by
  rw [isLocallyBoundedOn_real_iff]
  intro r hr
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hU.continuousAt (hI.mem_nhds hr)) 1 one_pos
  refine ⟨ball r δ, ball_mem_nhds r hδ, |U r| + 1, fun t ht ↦ ?_⟩
  have h1 : |U t - U r| < 1 := by simpa [Real.dist_eq] using hball ht.1
  have h2 : |U t| - |U r| ≤ |U t - U r| := abs_sub_abs_le_abs_sub (U t) (U r)
  linarith

/-- **Appendix Remark (Solutions)**: for a continuous profile `U` on `(0, R)` and any continuous
degenerate elliptic radial spectral operator `G`, `x ↦ U ‖x‖` is a viscosity solution on
$B_R \setminus \{0\}$ if and only if `U` is a 1D radial viscosity solution on `(0, R)`. -/
theorem isSolutionOn_radial_iff_general {N : ℕ} (hN : 0 < N) {R : ℝ}
    {G : ℝ → ℝ → ℝ → (Fin N → ℝ) → ℝ} {U : ℝ → ℝ}
    (hU_cont : ContinuousOn U (Ioo 0 R))
    (hG_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ G q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo 0 R ×ˢ Set.univ))
    (hG_ell : ∀ r ∈ Ioo 0 R, ∀ u s : ℝ, ∀ μ ν : Fin N → ℝ,
      (∀ j, μ j ≤ ν j) → G r u s ν ≤ G r u s μ) :
    Viscosity.IsSolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (radialSpectralPdeOp G) (fun x ↦ U ‖x‖) ↔
      IsRadSolutionOn (Ioo 0 R) (radialSpectralOdeOp G) U := by
  have hbdd := isLocallyBoundedOn_of_continuousOn isOpen_Ioo hU_cont
  rw [Viscosity.isSolutionOn_iff, isRadSolutionOn_iff]
  exact and_congr
    (isSubsolutionOn_radial_iff_general hN hU_cont.upperSemicontinuousOn hbdd hG_cont hG_ell)
    (isSupersolutionOn_radial_iff_general hN hU_cont.lowerSemicontinuousOn hbdd hG_cont hG_ell)

private lemma continuousOn_eigSpectral {N : ℕ} (i : Fin N) {p R : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 R)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ -q.2.2.2 i + |q.2.2.1| ^ p - f q.1)
      (Ioo 0 R ×ˢ Set.univ) := by
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ × (Fin N → ℝ) ↦ -q.2.2.2 i + |q.2.2.1| ^ p) :=
    (((continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).neg).add
      (((continuous_fst.comp (continuous_snd.comp continuous_snd)).abs).rpow_const
        fun _ ↦ Or.inr hp.le)
  exact h1.continuousOn.sub (hf.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1))

private lemma eigOp_eq_radialSpectral {N : ℕ} (i : Fin N) (p : ℝ) (f : ℝ → ℝ) :
    radialSpectralPdeOp (fun r _ s (μ : Fin N → ℝ) ↦ -μ i + |s| ^ p - f r) =
        eigOp i p 0 (fun x ↦ f ‖x‖) ∧
      radialSpectralOdeOp (fun r _ s (μ : Fin N → ℝ) ↦ -μ i + |s| ^ p - f r) =
        radEigOdeOp i p f :=
  ⟨by funext x u q X; simp [radialSpectralPdeOp_apply, eigOp_apply],
    by funext r u q X; simp [radialSpectralOdeOp_apply, radEigOdeOp_apply]⟩

/-- **Proposition 3.8**: for a locally bounded upper semicontinuous profile
`U` and continuous `f` on `(0, R)` with `p > 0`, `x ↦ U ‖x‖` is a viscosity subsolution of
$-\lambda_i(D^2 u) + |Du|^p = f(|x|)$ in $B_R \setminus \{0\}$ if and only if `U` is a 1D viscosity
subsolution of $-\bar\lambda_i(r, U'', U') + |U'|^p = f(r)$ in `(0, R)`. -/
theorem isSubsolutionOn_radial_iff {N : ℕ} (i : Fin N) {p R : ℝ} (hp : 0 < p) {U f : ℝ → ℝ}
    (hU_usc : UpperSemicontinuousOn U (Ioo 0 R)) (hU_bdd : IsLocallyBoundedOn U (Ioo 0 R))
    (hf : ContinuousOn f (Ioo 0 R)) :
    Viscosity.IsSubsolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (eigOp i p 0 (fun x ↦ f ‖x‖)) (fun x ↦ U ‖x‖) ↔
      IsRadSubsolutionOn (Ioo 0 R) (radEigOdeOp i p f) U := by
  have hgen := isSubsolutionOn_radial_iff_general
    (G := fun r _ s (μ : Fin N → ℝ) ↦ -μ i + |s| ^ p - f r)
    (Nat.zero_lt_of_lt i.isLt) hU_usc hU_bdd (continuousOn_eigSpectral i hp hf)
    (fun _ _ _ _ μ ν hle ↦ by linarith [hle i])
  rwa [(eigOp_eq_radialSpectral i p f).1, (eigOp_eq_radialSpectral i p f).2] at hgen

/-- **Parallel supersolution statement to Proposition 3.8 (`BirGalIsh2026v14.tex`, L2169)**: for a
locally bounded lower semicontinuous profile `U` and continuous `f` on `(0, R)` with `p > 0`,
`x ↦ U ‖x‖` is a viscosity supersolution of $-\lambda_i(D^2 u) + |Du|^p = f(|x|)$ in
$B_R \setminus \{0\}$ if and only if `U` is a 1D viscosity supersolution of
$-\bar\lambda_i(r, U'', U') + |U'|^p = f(r)$ in `(0, R)`. -/
theorem isSupersolutionOn_radial_iff {N : ℕ} (i : Fin N) {p R : ℝ} (hp : 0 < p) {U f : ℝ → ℝ}
    (hU_lsc : LowerSemicontinuousOn U (Ioo 0 R)) (hU_bdd : IsLocallyBoundedOn U (Ioo 0 R))
    (hf : ContinuousOn f (Ioo 0 R)) :
    Viscosity.IsSupersolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (eigOp i p 0 (fun x ↦ f ‖x‖)) (fun x ↦ U ‖x‖) ↔
      IsRadSupersolutionOn (Ioo 0 R) (radEigOdeOp i p f) U := by
  have hgen := isSupersolutionOn_radial_iff_general
    (G := fun r _ s (μ : Fin N → ℝ) ↦ -μ i + |s| ^ p - f r)
    (Nat.zero_lt_of_lt i.isLt) hU_lsc hU_bdd (continuousOn_eigSpectral i hp hf)
    (fun _ _ _ _ μ ν hle ↦ by linarith [hle i])
  rwa [(eigOp_eq_radialSpectral i p f).1, (eigOp_eq_radialSpectral i p f).2] at hgen

/-- **Radial PDE–ODE viscosity solution equivalence** (combining Proposition 3.8 and its
supersolution counterpart for continuous `U` and `f` on `(0, R)`). -/
theorem isSolutionOn_radial_iff {N : ℕ} (i : Fin N) {p R : ℝ} (hp : 0 < p) {U f : ℝ → ℝ}
    (hU_cont : ContinuousOn U (Ioo 0 R)) (hf : ContinuousOn f (Ioo 0 R)) :
    Viscosity.IsSolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (eigOp i p 0 (fun x ↦ f ‖x‖)) (fun x ↦ U ‖x‖) ↔
      IsRadSolutionOn (Ioo 0 R) (radEigOdeOp i p f) U := by
  have hbdd := isLocallyBoundedOn_of_continuousOn isOpen_Ioo hU_cont
  rw [Viscosity.isSolutionOn_iff, isRadSolutionOn_iff]
  exact and_congr
    (isSubsolutionOn_radial_iff i hp hU_cont.upperSemicontinuousOn hbdd hf)
    (isSupersolutionOn_radial_iff i hp hU_cont.lowerSemicontinuousOn hbdd hf)

end MainTheorems

end Papers.arxiv_2608_02198
