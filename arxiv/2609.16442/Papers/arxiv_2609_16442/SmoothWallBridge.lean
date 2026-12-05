module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
   M. Romero de Terreros, M. Favela, "A Differential Algebraic Framework for Boundary Layer
   $α$-Models", arXiv:2609.16442, https://arxiv.org/abs/2609.16442v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
M. Romero de Terreros, and M. Favela, "A Differential Algebraic Framework for Boundary Layer
alpha-Models", arXiv:2609.16442 (v1), https://arxiv.org/abs/2609.16442v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_16442/README.md.
-/

public import Papers.arxiv_2609_16442.WallPolynomials
public import Papers.arxiv_2609_16442.PoiseuilleSolutions

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Wall Differential Algebra and Exact Boundary-Layer Evaluation Bridge

This module bridges the Ritt–Kolchin differential polynomial ring
`MvPolynomial (WallIndet × ℕ) ℝ` and Leray-$\alpha$ wall polynomials of
`Papers.arxiv_2609_16442.WallPolynomials` directly with the one-sided planar Leray-$\alpha$
boundary-layer PDE system of `Papers.arxiv_2609_16442.BoundaryLayer` and the explicit
Poiseuille–Helmholtz family of `Papers.arxiv_2609_16442.PoiseuilleSolutions`, formalizing the
exact PDE-to-differential-ideal correspondence from Section 3 of C. Valencia-Negrete, J. Flores,
M. Perez, M. Romero de Terreros, and M. Favela, *A Differential Algebraic Framework for Boundary
Layer $\alpha$-Models* (`arXiv:2609.16442v1`), under standard Lean axioms:

1. **Smooth wall differential `ℝ`-algebra**: constructs the subalgebra
   `smoothWallSubalgebra I ⊆ (I → ℝ)` of functions whose zero-extension `wallExtZero I f` is
   `C^∞` on `I`, together with the canonical restriction `restrictSmoothWall` and streamwise
   `ℝ`-derivation `smoothWallDeriv I hI` intertwining `restrictSmoothWall` with ordinary `deriv`.
2. **Exact wall jet evaluation and vanishing differential ideal**: defines the wall jet assignment
   `wallJetAssign` on any wall domain `I : Set ℝ` satisfying `I ×ˢ {0} ⊆ Ω`, proves that
   `MvPolynomial.differentialAeval` recovers the analytical convective Cauchy product
   `convectiveSeq` and order-`m` wall momentum balance at every point `x : I`, proves that every
   solution of the one-sided boundary-layer system `IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p`
   with smooth streamwise pressure `p` on `(0, L)` annihilates the generated differential ideal
   `lerayAlphaDiffIdeal α ν`, and instantiates this bridge concretely on
   `poiseuilleHelmholtzVelocity`.

## Main declarations

* `Papers.arxiv_2609_16442.wallExtZero`, `Papers.arxiv_2609_16442.wallExtZero_def`,
  `Papers.arxiv_2609_16442.wallExtZero_of_mem`,
  `Papers.arxiv_2609_16442.smoothWallSubalgebra`,
  `Papers.arxiv_2609_16442.mem_smoothWallSubalgebra`,
  `Papers.arxiv_2609_16442.restrictSmoothWall`,
  `Papers.arxiv_2609_16442.restrictSmoothWall_apply`,
  `Papers.arxiv_2609_16442.smoothWallDeriv`,
  `Papers.arxiv_2609_16442.smoothWallDeriv_apply`,
  `Papers.arxiv_2609_16442.smoothWallDeriv_restrictSmoothWall`,
  `Papers.arxiv_2609_16442.smoothWallDeriv_restrictSmoothWall_apply`,
  `Papers.arxiv_2609_16442.isOpen_wallSlice`: smooth wall differential `ℝ`-algebra, restriction,
  streamwise derivation, and wall-slice openness.
* `Papers.arxiv_2609_16442.wallJetAssign`,
  `Papers.arxiv_2609_16442.wallJetAssign_pressure`,
  `Papers.arxiv_2609_16442.wallJetAssign_wallA`,
  `Papers.arxiv_2609_16442.differentialAeval_convectiveWallPoly`,
  `Papers.arxiv_2609_16442.differentialAeval_lerayAlphaWallPoly`: exact evaluation of convective
  and Leray-$\alpha$ wall differential polynomials along smooth wall Taylor jets.
* `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal`,
  `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal_def`,
  `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal_le_vanishingDifferentialIdeal`,
  `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal_le_vanishing_poiseuilleHelmholtz`: generated
  Leray-$\alpha$ differential ideal, vanishing-ideal bridge for `IsLerayAlphaBoundaryLayerOn`, and
  concrete Poiseuille–Helmholtz non-vacuity instantiation on `(0, L)`.

## Source correspondence

Corresponds to the PDE-to-differential-polynomial wall evaluation bridge in Section 3
(`template.tex`, lines 379–479):

* Streamwise wall differential ring on `(0, L)` (lines 379–404):
  `Papers.arxiv_2609_16442.smoothWallSubalgebra`, `Papers.arxiv_2609_16442.smoothWallDeriv`,
  `Papers.arxiv_2609_16442.wallJetAssign`.
* Evaluation of $C_m$ and $P_{\alpha, m} = 0$ along smooth boundary-layer Taylor expansions
  (lines 417–479, Eqs. `\label{eq:3b}` and `\label{eq:2}`):
  `Papers.arxiv_2609_16442.differentialAeval_convectiveWallPoly`,
  `Papers.arxiv_2609_16442.differentialAeval_lerayAlphaWallPoly`,
  `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal`,
  `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal_le_vanishingDifferentialIdeal`,
  `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal_le_vanishing_poiseuilleHelmholtz`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Smooth Wall Differential Algebra -/

section SmoothWallAlgebra

/-- Zero-extension of a function `f : I → ℝ` on a subset `I : Set ℝ` to a total function
`ℝ → ℝ`. -/
noncomputable def wallExtZero (I : Set ℝ) (f : I → ℝ) (x : ℝ) : ℝ :=
  @dite ℝ (x ∈ I) (Classical.propDecidable (x ∈ I)) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `wallExtZero`. -/
theorem wallExtZero_def (I : Set ℝ) (f : I → ℝ) (x : ℝ) :
    wallExtZero I f x =
      @dite ℝ (x ∈ I) (Classical.propDecidable (x ∈ I)) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0) := rfl

/-- On `I`, `wallExtZero I f` agrees with `f`. -/
@[simp]
theorem wallExtZero_of_mem {I : Set ℝ} (f : I → ℝ) {x : ℝ} (hx : x ∈ I) :
    wallExtZero I f x = f ⟨x, hx⟩ := by
  rw [wallExtZero_def]
  simp [hx]

private lemma wallExtZero_zero (I : Set ℝ) : wallExtZero I 0 = 0 := by
  ext x; rw [wallExtZero_def]; split_ifs <;> rfl

private lemma wallExtZero_add (I : Set ℝ) (f g : I → ℝ) :
    wallExtZero I (f + g) = wallExtZero I f + wallExtZero I g := by
  ext x; rw [wallExtZero_def]; split_ifs with hx <;> simp [wallExtZero_def, hx]

private lemma wallExtZero_mul (I : Set ℝ) (f g : I → ℝ) :
    wallExtZero I (f * g) = wallExtZero I f * wallExtZero I g := by
  ext x; rw [wallExtZero_def]; split_ifs with hx <;> simp [wallExtZero_def, hx]

private lemma wallExtZero_smul (I : Set ℝ) (c : ℝ) (f : I → ℝ) :
    wallExtZero I (c • f) = c • wallExtZero I f := by
  ext x; rw [wallExtZero_def]; split_ifs with hx <;> simp [wallExtZero_def, hx]

/-- Subalgebra of smooth wall functions `f : I → ℝ` whose zero-extension `wallExtZero I f` is
`C^∞` (`ContDiffOn ℝ ∞`) on `I`. -/
noncomputable def smoothWallSubalgebra (I : Set ℝ) : Subalgebra ℝ (I → ℝ) where
  carrier := {f : I → ℝ | ContDiffOn ℝ ∞ (wallExtZero I f) I}
  mul_mem' {f g} (hf : ContDiffOn ℝ ∞ (wallExtZero I f) I)
      (hg : ContDiffOn ℝ ∞ (wallExtZero I g) I) := by
    change ContDiffOn ℝ ∞ (wallExtZero I (f * g)) I
    rw [wallExtZero_mul]
    exact hf.mul hg
  one_mem' := contDiffOn_const.congr fun _ hx ↦ wallExtZero_of_mem 1 hx
  add_mem' {f g} (hf : ContDiffOn ℝ ∞ (wallExtZero I f) I)
      (hg : ContDiffOn ℝ ∞ (wallExtZero I g) I) := by
    change ContDiffOn ℝ ∞ (wallExtZero I (f + g)) I
    rw [wallExtZero_add]
    exact hf.add hg
  zero_mem' := by
    change ContDiffOn ℝ ∞ (wallExtZero I 0) I
    rw [wallExtZero_zero]
    exact contDiffOn_const
  algebraMap_mem' r := contDiffOn_const.congr fun _ hx ↦ wallExtZero_of_mem _ hx

/-- Membership criterion for `smoothWallSubalgebra I`. -/
@[simp]
theorem mem_smoothWallSubalgebra {I : Set ℝ} {f : I → ℝ} :
    f ∈ smoothWallSubalgebra I ↔ ContDiffOn ℝ ∞ (wallExtZero I f) I :=
  Iff.rfl

/-- Restriction of a smooth function `F : ℝ → ℝ` (`ContDiffOn ℝ ∞ F I`) into
`smoothWallSubalgebra I`. -/
noncomputable def restrictSmoothWall {I : Set ℝ} {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F I) :
    smoothWallSubalgebra I :=
  ⟨fun x ↦ F x.1, hF.congr fun _ hx ↦ wallExtZero_of_mem (fun y : I ↦ F y.1) hx⟩

/-- Pointwise evaluation of `restrictSmoothWall hF` on `I`. -/
@[simp, grind =]
theorem restrictSmoothWall_apply {I : Set ℝ} {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F I) (x : I) :
    (restrictSmoothWall hF).1 x = F x.1 := rfl

/-- Streamwise `ℝ`-derivation on `smoothWallSubalgebra I` for an open wall domain `I : Set ℝ`,
sending `f` to `x ↦ deriv (wallExtZero I f.1) x.1`. -/
noncomputable def smoothWallDeriv (I : Set ℝ) (hI : IsOpen I) :
    Derivation ℝ (smoothWallSubalgebra I) (smoothWallSubalgebra I) where
  toFun f :=
    ⟨fun x ↦ deriv (wallExtZero I f.1) x.1,
      (f.2.deriv_of_isOpen hI (by simp)).congr fun _ hx ↦
        wallExtZero_of_mem (fun y : I ↦ deriv (wallExtZero I f.1) y.1) hx⟩
  map_add' f g := by
    ext x
    have hdf : DifferentiableAt ℝ (wallExtZero I f.1) x.1 :=
      (f.2.contDiffAt (hI.mem_nhds x.2)).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ (wallExtZero I g.1) x.1 :=
      (g.2.contDiffAt (hI.mem_nhds x.2)).differentiableAt (by simp)
    change deriv (wallExtZero I (f.1 + g.1)) x.1 = _
    rw [wallExtZero_add]
    exact deriv_add hdf hdg
  map_smul' r f := by
    ext x
    have hdf : DifferentiableAt ℝ (wallExtZero I f.1) x.1 :=
      (f.2.contDiffAt (hI.mem_nhds x.2)).differentiableAt (by simp)
    change deriv (wallExtZero I (r • f.1)) x.1 = _
    rw [wallExtZero_smul]
    exact deriv_const_smul r hdf
  map_one_eq_zero' := by
    ext x
    have hev : wallExtZero I (1 : smoothWallSubalgebra I).1 =ᶠ[𝓝 x.1] (1 : ℝ → ℝ) := by
      filter_upwards [hI.mem_nhds x.2] with ξ hξ
      exact wallExtZero_of_mem 1 hξ
    change deriv (wallExtZero I (1 : smoothWallSubalgebra I).1) x.1 = 0
    rw [hev.deriv_eq]
    exact deriv_const x.1 (1 : ℝ)
  leibniz' f g := by
    ext x
    have hdf : DifferentiableAt ℝ (wallExtZero I f.1) x.1 :=
      (f.2.contDiffAt (hI.mem_nhds x.2)).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ (wallExtZero I g.1) x.1 :=
      (g.2.contDiffAt (hI.mem_nhds x.2)).differentiableAt (by simp)
    change deriv (wallExtZero I (f.1 * g.1)) x.1 =
      f.1 x * deriv (wallExtZero I g.1) x.1 + g.1 x * deriv (wallExtZero I f.1) x.1
    rw [wallExtZero_mul, deriv_mul hdf hdg,
      wallExtZero_of_mem f.1 x.2, wallExtZero_of_mem g.1 x.2]
    ring

/-- Pointwise evaluation of `smoothWallDeriv I hI f` at `x : I`. -/
theorem smoothWallDeriv_apply (I : Set ℝ) (hI : IsOpen I) (f : smoothWallSubalgebra I) (x : I) :
    (smoothWallDeriv I hI f).1 x = deriv (wallExtZero I f.1) x.1 := rfl

/-- `smoothWallDeriv I hI` intertwines `restrictSmoothWall` with ordinary `deriv` on `ℝ`. -/
theorem smoothWallDeriv_restrictSmoothWall {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F I) :
    smoothWallDeriv I hI (restrictSmoothWall hF) =
      restrictSmoothWall (hF.deriv_of_isOpen hI (by simp)) := by
  ext x
  rw [smoothWallDeriv_apply, restrictSmoothWall_apply]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hI.mem_nhds x.2] with ξ hξ
  exact wallExtZero_of_mem (fun y : I ↦ F y.1) hξ

/-- Pointwise evaluation of `smoothWallDeriv I hI (restrictSmoothWall hF)` as `deriv F`. -/
@[simp]
theorem smoothWallDeriv_restrictSmoothWall_apply {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F I) (x : I) :
    (smoothWallDeriv I hI (restrictSmoothWall hF)).1 x = deriv F x.1 := by
  rw [smoothWallDeriv_restrictSmoothWall hI hF, restrictSmoothWall_apply]

/-- Openness of the wall slice `{x : ℝ | (x, 0) ∈ Ω}` when `Ω` is open in `ℝ × ℝ`. -/
theorem isOpen_wallSlice {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) : IsOpen {x : ℝ | (x, 0) ∈ Ω} :=
  hΩ.preimage (continuous_id.prodMk continuous_const)

end SmoothWallAlgebra

/-! ### 2. Wall Jet Evaluation Bridge and Vanishing Differential Ideal -/

section WallEvaluationBridge

/-- Wall differential assignment on a wall set `I : Set ℝ` satisfying `I ×ˢ {0} ⊆ Ω`, mapping
`pressure ↦ p` and `wallA k ↦ wallTaylorCoeff (k + 1) U` inside `smoothWallSubalgebra I`. -/
noncomputable def wallJetAssign {I : Set ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω) {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) :
    WallIndet → smoothWallSubalgebra I
  | .pressure => restrictSmoothWall hp
  | .wallA k =>
      restrictSmoothWall
        ((contDiffOn_wallTaylorCoeff hΩ hU (k + 1)).mono fun _ hx ↦ hIΩ ⟨hx, rfl⟩)

/-- Evaluation of `wallJetAssign` on `WallIndet.pressure`. -/
@[simp]
theorem wallJetAssign_pressure {I : Set ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω) {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) :
    wallJetAssign hΩ hIΩ hU hp WallIndet.pressure = restrictSmoothWall hp := rfl

/-- Evaluation of `wallJetAssign` on `WallIndet.wallA k`. -/
@[simp]
theorem wallJetAssign_wallA {I : Set ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω) {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) (k : ℕ) :
    wallJetAssign hΩ hIΩ hU hp (WallIndet.wallA k) =
      restrictSmoothWall
        ((contDiffOn_wallTaylorCoeff hΩ hU (k + 1)).mono fun _ hx ↦ hIΩ ⟨hx, rfl⟩) := rfl

private lemma differentialAeval_wallJet_zero_ord {I : Set ℝ} (hI : IsOpen I)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω)
    {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hU0 : ∀ ξ ∈ I, U (ξ, 0) = 0)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) (j : ℕ) :
    MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
        (wallJet j 0) =
      restrictSmoothWall
        ((contDiffOn_wallTaylorCoeff hΩ hU j).mono fun _ hx ↦ hIΩ ⟨hx, rfl⟩) := by
  ext x
  rcases j with _ | k
  · simp only [wallJet_zero, map_zero, ZeroMemClass.coe_zero, Pi.zero_apply,
      restrictSmoothWall_apply, wallTaylorCoeff_zero]
    exact (hU0 x.1 x.2).symm
  · simp [MvPolynomial.differentialAeval_X]

private lemma differentialAeval_wallJet_one_ord {I : Set ℝ} (hI : IsOpen I)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω)
    {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hU0 : ∀ ξ ∈ I, U (ξ, 0) = 0)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) (j : ℕ) (x : I) :
    (MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
        (wallJet j 1)).1 x =
      deriv (wallTaylorCoeff j U) x.1 := by
  rcases j with _ | k
  · simp only [wallJet_zero, map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
    have hev : wallTaylorCoeff 0 U =ᶠ[𝓝 x.1] (0 : ℝ → ℝ) := by
      filter_upwards [hI.mem_nhds x.2] with ξ hξ
      simp [hU0 ξ hξ]
    rw [hev.deriv_eq]
    simp
  · simp [MvPolynomial.differentialAeval_X]

private lemma contDiffOn_filteredSeq_wall {I : Set ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω) {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (α : ℝ) (j : ℕ) :
    ContDiffOn ℝ ∞ (filteredSeq α (fun n ↦ wallTaylorCoeff n U) j) I := by
  have h1 : ContDiffOn ℝ ∞ (wallTaylorCoeff j U) I :=
    (contDiffOn_wallTaylorCoeff hΩ hU j).mono fun _ hx ↦ hIΩ ⟨hx, rfl⟩
  have h2 : ContDiffOn ℝ ∞ (wallTaylorCoeff (j + 2) U) I :=
    (contDiffOn_wallTaylorCoeff hΩ hU (j + 2)).mono fun _ hx ↦ hIΩ ⟨hx, rfl⟩
  have heq : filteredSeq α (fun n ↦ wallTaylorCoeff n U) j =
      fun x ↦ wallTaylorCoeff j U x -
        (α ^ 2 * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * wallTaylorCoeff (j + 2) U x := by
    ext x; rw [filteredSeq_def]
  rw [heq]
  exact h1.sub (contDiffOn_const.mul h2)

private lemma differentialAeval_filteredWallPoly_eq {I : Set ℝ} (hI : IsOpen I)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω)
    {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hU0 : ∀ ξ ∈ I, U (ξ, 0) = 0)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) (α : ℝ) (j : ℕ) :
    MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
        (filteredWallPoly α j) =
      restrictSmoothWall (contDiffOn_filteredSeq_wall hΩ hIΩ hU α j) := by
  ext x
  rw [filteredWallPoly_def, map_sub, map_mul, MvPolynomial.differentialAeval_C,
    differentialAeval_wallJet_zero_ord hI hΩ hIΩ hU hU0 hp j,
    differentialAeval_wallJet_zero_ord hI hΩ hIΩ hU hU0 hp (j + 2)]
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.sub_apply, Pi.mul_apply,
    restrictSmoothWall_apply, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
    Subalgebra.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, filteredSeq_def]

/-- Evaluating `convectiveWallPoly α m` along `wallJetAssign` recovers the analytical convective
Cauchy-product sequence `convectiveSeq α (fun n ↦ wallTaylorCoeff n U) m` at every wall point
`x : I`. -/
theorem differentialAeval_convectiveWallPoly {I : Set ℝ} (hI : IsOpen I)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω)
    {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hU0 : ∀ ξ ∈ I, U (ξ, 0) = 0)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) (α : ℝ) (m : ℕ) (x : I) :
    (MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
        (convectiveWallPoly α m)).1 x =
      convectiveSeq α (fun n ↦ wallTaylorCoeff n U) m x.1 := by
  rw [convectiveWallPoly_def, map_sub, map_sum, map_sum, Subalgebra.coe_sub, Pi.sub_apply,
    convectiveSeq_def]
  congr 1
  · trans ∑ i ∈ Finset.Icc 1 m,
      ((MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
          (wallJet i 0 * MvPolynomial.differentialDeriv ℝ WallIndet
            (filteredWallPoly α (m - i)))).1 x)
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply,
        differentialAeval_wallJet_zero_ord hI hΩ hIΩ hU hU0 hp i, restrictSmoothWall_apply,
        MvPolynomial.differentialAeval_differentialDeriv,
        differentialAeval_filteredWallPoly_eq hI hΩ hIΩ hU hU0 hp α (m - i),
        smoothWallDeriv_restrictSmoothWall_apply]
  · trans ∑ i ∈ Finset.Icc 2 m,
      ((MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
          (MvPolynomial.C (((m - i + 1 : ℕ) : ℝ) / (i : ℝ)) * wallJet (i - 1) 1 *
            filteredWallPoly α (m - i + 1))).1 x)
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Pi.mul_apply, Pi.mul_apply,
        MvPolynomial.differentialAeval_C,
        differentialAeval_wallJet_one_ord hI hΩ hIΩ hU hU0 hp (i - 1),
        differentialAeval_filteredWallPoly_eq hI hΩ hIΩ hU hU0 hp α (m - i + 1),
        restrictSmoothWall_apply]
      rfl

/-- Evaluating `lerayAlphaWallPoly α ν m` along `wallJetAssign` reproduces the exact order-`m`
wall momentum balance expression at every wall point `x : I`. -/
theorem differentialAeval_lerayAlphaWallPoly {I : Set ℝ} (hI : IsOpen I)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hIΩ : I ×ˢ ({0} : Set ℝ) ⊆ Ω)
    {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hU0 : ∀ ξ ∈ I, U (ξ, 0) = 0)
    {p : ℝ → ℝ} (hp : ContDiffOn ℝ ∞ p I) (α ν : ℝ) (m : ℕ) (x : I) :
    (MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
        (lerayAlphaWallPoly α ν m)).1 x =
      α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ)) *
          wallTaylorCoeff (m + 4) U x.1 -
        ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * wallTaylorCoeff (m + 2) U x.1 +
        convectiveSeq α (fun n ↦ wallTaylorCoeff n U) m x.1 +
        deriv p x.1 * kroneckerZero m := by
  let aev := MvPolynomial.differentialAeval (smoothWallDeriv I hI) (wallJetAssign hΩ hIΩ hU hp)
  change (aev (lerayAlphaWallPoly α ν m)).1 x = _
  have h1 : (aev (MvPolynomial.C (α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ))) *
      MvPolynomial.X (WallIndet.wallA (m + 3), 0))).1 x =
      α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ)) *
        wallTaylorCoeff (m + 4) U x.1 := by
    rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, MvPolynomial.differentialAeval_C,
      MvPolynomial.differentialAeval_X]
    rfl
  have h2 : (aev (MvPolynomial.C (ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
      wallJet (m + 2) 0)).1 x =
      ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * wallTaylorCoeff (m + 2) U x.1 := by
    rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, MvPolynomial.differentialAeval_C,
      differentialAeval_wallJet_zero_ord hI hΩ hIΩ hU hU0 hp (m + 2), restrictSmoothWall_apply]
    rfl
  have h3 : (aev (MvPolynomial.C (kroneckerZero m) *
      MvPolynomial.X (WallIndet.pressure, 1))).1 x =
      kroneckerZero m * deriv p x.1 := by
    rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, MvPolynomial.differentialAeval_C,
      MvPolynomial.differentialAeval_X, Function.iterate_one, wallJetAssign_pressure,
      smoothWallDeriv_restrictSmoothWall_apply]
    rfl
  rw [lerayAlphaWallPoly_def, map_add, map_add, map_sub, Subalgebra.coe_add, Subalgebra.coe_add,
    Subalgebra.coe_sub, Pi.add_apply, Pi.add_apply, Pi.sub_apply, h1, h2,
    differentialAeval_convectiveWallPoly hI hΩ hIΩ hU hU0 hp α m x, h3]
  ring

/-- Generated differential ideal $[\{P_{\alpha, m} \mid m \in \mathbb{N}\}]_{\partial_x}$ of the
Leray-$\alpha$ wall differential system in `MvPolynomial (WallIndet × ℕ) ℝ`. -/
noncomputable def lerayAlphaDiffIdeal (α ν : ℝ) : Ideal (MvPolynomial (WallIndet × ℕ) ℝ) :=
  Ideal.differentialSpan (MvPolynomial.differentialDeriv ℝ WallIndet)
    (Set.range (lerayAlphaWallPoly α ν))

/-- Definitional unfolding of `lerayAlphaDiffIdeal`. -/
theorem lerayAlphaDiffIdeal_def (α ν : ℝ) :
    lerayAlphaDiffIdeal α ν =
      Ideal.differentialSpan (MvPolynomial.differentialDeriv ℝ WallIndet)
        (Set.range (lerayAlphaWallPoly α ν)) := rfl

/-- **Vanishing Differential Ideal Theorem**: for any smooth solution `(U, V, p)` of the one-sided
boundary-layer system `IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p` with `p` smooth on
`Set.Ioo 0 L`, the entire generated differential ideal `lerayAlphaDiffIdeal α ν` lies in
`MvPolynomial.vanishingDifferentialIdeal` along `wallJetAssign` over `(0, L)`. -/
theorem lerayAlphaDiffIdeal_le_vanishingDifferentialIdeal {α ν L δ : ℝ} {Ω : Set (ℝ × ℝ)}
    {U V : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    (hBL : IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p)
    (hp : ContDiffOn ℝ ∞ p (Set.Ioo 0 L)) :
    lerayAlphaDiffIdeal α ν ≤
      MvPolynomial.vanishingDifferentialIdeal
        (smoothWallDeriv (Set.Ioo 0 L) isOpen_Ioo)
        (wallJetAssign
          ((isLerayAlphaBoundaryLayerOn_iff α ν L δ Ω U V p).mp hBL).2.2.1
          ((isLerayAlphaBoundaryLayerOn_iff α ν L δ Ω U V p).mp hBL).2.2.2.1
          ((isLerayAlphaBoundaryLayerOn_iff α ν L δ Ω U V p).mp hBL).2.2.2.2.1 hp) := by
  have h := (isLerayAlphaBoundaryLayerOn_iff α ν L δ Ω U V p).mp hBL
  have hΩ : IsOpen Ω := h.2.2.1
  have hwallΩ : Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω := h.2.2.2.1
  have hU : ContDiffOn ℝ ∞ U Ω := h.2.2.2.2.1
  have hwall : ∀ x ∈ Set.Ioo 0 L, U (x, 0) = 0 ∧ V (x, 0) = 0 := h.2.2.2.2.2.2.1
  rw [lerayAlphaDiffIdeal_def, MvPolynomial.differentialSpan_le_vanishingDifferentialIdeal_iff]
  intro _ hP
  obtain ⟨m, rfl⟩ := hP
  rw [SetLike.mem_coe, MvPolynomial.mem_vanishingDifferentialIdeal_iff]
  ext x
  rw [differentialAeval_lerayAlphaWallPoly isOpen_Ioo hΩ hwallΩ hU
    (fun ξ hξ ↦ (hwall ξ hξ).1) hp α ν m x]
  have hbal := lerayAlpha_momentum_balance hBL m x.2
  change _ = 0
  linarith

/-- Concrete non-vacuity instantiation on `poiseuilleHelmholtzVelocity` (`0 < α`, `0 < ν`,
`0 < L`, `0 < δ`): the Poiseuille–Helmholtz planar velocity field and linear streamwise pressure
annihilate every element of `lerayAlphaDiffIdeal α ν` across the wall interval `(0, L)` while
possessing nonvanishing fourth Taylor coefficient `G / (24 α² ν)` whenever `G ≠ 0`. -/
theorem lerayAlphaDiffIdeal_le_vanishing_poiseuilleHelmholtz {α ν L δ : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hL : 0 < L) (hδ : 0 < δ) (c₁ G : ℝ) :
    lerayAlphaDiffIdeal α ν ≤
      MvPolynomial.vanishingDifferentialIdeal
        (smoothWallDeriv (Set.Ioo 0 L) isOpen_Ioo)
        (wallJetAssign isOpen_univ (subset_univ _)
          ((isLerayAlphaBoundaryLayerOn_iff α ν L δ Set.univ
            (poiseuilleHelmholtzVelocity α ν c₁ G) 0 (linearStreamwisePressure G)).mp
            (isLerayAlphaBoundaryLayerOn_poiseuilleHelmholtz hα hν hL hδ
              isOpen_univ (subset_univ _) c₁ G)).2.2.2.2.1
          (contDiffOn_linearStreamwisePressure G (Set.Ioo 0 L))) :=
  lerayAlphaDiffIdeal_le_vanishingDifferentialIdeal
    (isLerayAlphaBoundaryLayerOn_poiseuilleHelmholtz hα hν hL hδ
      isOpen_univ (subset_univ _) c₁ G)
    (contDiffOn_linearStreamwisePressure G (Set.Ioo 0 L))

end WallEvaluationBridge

end Papers.arxiv_2609_16442
