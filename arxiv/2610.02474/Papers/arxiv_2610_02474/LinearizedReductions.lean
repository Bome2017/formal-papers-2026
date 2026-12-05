module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linearized Eliminations and Normal-Mode Derivatives at Zero Amplitude

This module formalizes the normal-mode continuity elimination in the linearized Oldroyd-B
conformation equations, pressure elimination yielding the fourth-order linearized momentum
equation, and rigorous $\delta = 0$ differentiation of 2D normal-mode expansions for the
conformation, electric body force, and Poisson equations.

## Main declarations

* `Papers.«arxiv-2610.02474».uHat_eq_of_divFree`,
  `Papers.«arxiv-2610.02474».deriv_uHat_eq_of_divFree_of_isOpen`,
  `Papers.«arxiv-2610.02474».satisfiesLinearizedConformationOn_iff_eliminated_of_isOpen`,
  `Papers.«arxiv-2610.02474».satisfiesLinearizedConformationOn_iff_eliminated`: Continuity
  elimination of $\hat{u}$ in the linearized conformation system.
* `Papers.«arxiv-2610.02474».linearizedMomentumFourthOrder_of_momentum_of_isOpen`,
  `Papers.«arxiv-2610.02474».linearizedMomentumFourthOrder_of_momentum`: Fourth-order pressure
  elimination from linearized momentum.
* `Papers.«arxiv-2610.02474».normalModeField`,
  `Papers.«arxiv-2610.02474».normalModeConformation`: Real-valued 2D normal-mode expansions.
* `Papers.«arxiv-2610.02474».normalMode_conformation_deriv_at_zero`,
  `Papers.«arxiv-2610.02474».normalMode_electricForce_deriv_at_zero`,
  `Papers.«arxiv-2610.02474».normalMode_poisson_deriv_at_zero`: First-order $\delta = 0$
  linearizations.

## Source correspondence

Formalizes Section 2.2 (`eq:perturbAxx`--`eq:perturbphi`, `eq:perturbmomentum`) and
Section 3.4.1 (`eq:linear_momentum_work`, `eq:electric_force_work`) of
`FLMguide.tex` (`arXiv:2610.02474v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open Set
open scoped ContDiff

/-! ### 1. Continuity and Pressure Elimination -/

/-- Solving the continuity relation $i k \hat{u} + D\hat{v} = 0$ for $\hat{u}$ when
$k \neq 0$. -/
theorem uHat_eq_of_divFree {k : ℝ} (hk : k ≠ 0) {uHat vHat : ℝ → ℂ} {y : ℝ}
    (hdiv : Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0) :
    uHat y = (Complex.I / (k : ℂ)) * deriv vHat y := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hkC)
  calc
    Complex.I * (k : ℂ) * uHat y = -deriv vHat y := eq_neg_of_add_eq_zero_left hdiv
    _ = Complex.I * (k : ℂ) * ((Complex.I / (k : ℂ)) * deriv vHat y) := by
      field_simp [hkC]; ring_nf; simp [Complex.I_sq]

/-- Eliminating $\hat{u}$ on an open neighborhood of $[y_1, y_2]$ via continuity yields
$D\hat{u} = \frac{i}{k} D^2 \hat{v}$. -/
theorem deriv_uHat_eq_of_divFree_of_isOpen {k : ℝ} (hk : k ≠ 0) {uHat vHat : ℝ → ℂ}
    {s : Set ℝ} (hs : IsOpen s) (hdiv : ∀ y ∈ s, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0)
    {y : ℝ} (hy : y ∈ s) (hv : DifferentiableAt ℝ (deriv vHat) y) :
    deriv uHat y = (Complex.I / (k : ℂ)) * deriv (deriv vHat) y := by
  have heq : uHat =ᶠ[nhds y] fun z ↦ (Complex.I / (k : ℂ)) * deriv vHat z := by
    filter_upwards [hs.mem_nhds hy] with z hz
    exact uHat_eq_of_divFree hk (hdiv z hz)
  rw [heq.deriv_eq, (hv.hasDerivAt.const_mul _).deriv]

/-- Equivalence between the primitive velocity-gradient linearized conformation system and
its eliminated-$\hat{u}$ formulation on any open neighborhood of $[y_1, y_2]$. -/
theorem satisfiesLinearizedConformationOn_iff_eliminated_of_isOpen
    {y₁ y₂ Wi k : ℝ} (hk : k ≠ 0) {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ}
    {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    {s : Set ℝ} (hs : IsOpen s) (hsub : Icc y₁ y₂ ⊆ s)
    (hv : ∀ y ∈ s, DifferentiableAt ℝ (deriv vHat) y)
    (hdiv : ∀ y ∈ s, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0) :
    SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
        uHat vHat AxxHat AxyHat AyyHat ↔
      SatisfiesEliminatedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
        vHat AxxHat AxyHat AyyHat := by
  rw [satisfiesLinearizedConformationOn_iff, satisfiesEliminatedConformationOn_iff]
  refine forall₂_congr fun y hy ↦ ?_
  have hys : y ∈ s := hsub hy
  rw [deriv_uHat_eq_of_divFree_of_isOpen hk hs hdiv hys (hv y hys)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3, rfl⟩
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Equivalence between `SatisfiesLinearizedConformationOn` and
`SatisfiesEliminatedConformationOn` when continuity $ik\hat{u} + D\hat{v} = 0$ holds
globally with $k \neq 0$. -/
theorem satisfiesLinearizedConformationOn_iff_eliminated
    {y₁ y₂ Wi k : ℝ} (hk : k ≠ 0) {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ}
    {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hv2 : Differentiable ℝ (deriv vHat))
    (hdiv : ∀ y, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0) :
    SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
        uHat vHat AxxHat AxyHat AyyHat ↔
      SatisfiesEliminatedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
        vHat AxxHat AxyHat AyyHat :=
  satisfiesLinearizedConformationOn_iff_eliminated_of_isOpen hk isOpen_univ (subset_univ _)
    (fun y _ ↦ hv2 y) (fun y _ ↦ hdiv y)

private lemma cd_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

/-- Eliminating $\hat{p}$ via $D(x\text{-mom}) - ik(y\text{-mom})$ from
`SatisfiesLinearizedMomentumOn` on an open neighborhood $s \supseteq (y_1, y_2)$ yields the
fourth-order linearized momentum equation on $(y_1, y_2)$. -/
theorem linearizedMomentumFourthOrder_of_momentum_of_isOpen
    {y₁ y₂ β Wi k Pe RaE : ℝ} (hk : k ≠ 0) {phiBar : ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    {s : Set ℝ} (hs : IsOpen s) (hsub : Ioo y₁ y₂ ⊆ s)
    (hv : ContDiff ℝ 4 vHat) (hu : ContDiff ℝ 3 uHat)
    (hphiBar : ContDiff ℝ 3 phiBar) (hphiHat : ContDiff ℝ 3 phiHat)
    (hAxx : ContDiff ℝ 2 AxxHat) (hAxy : ContDiff ℝ 2 AxyHat) (hAyy : ContDiff ℝ 2 AyyHat)
    (hp : ContDiff ℝ 2 pHat)
    (hdiv : ∀ y ∈ s, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0)
    (hmom : SatisfiesLinearizedMomentumOn y₁ y₂ β Wi k Pe RaE phiBar
      uHat vHat pHat phiHat AxxHat AxyHat AyyHat) :
    ∀ y ∈ Ioo y₁ y₂,
      (β : ℂ) * (deriv (deriv (deriv (deriv vHat))) y - 2 * (k : ℂ) ^ 2 * deriv (deriv vHat) y +
          (k : ℂ) ^ 4 * vHat y) +
        (((1 - β) / Wi : ℝ) : ℂ) *
          ((k : ℂ) ^ 2 * deriv AxxHat y -
            Complex.I * (k : ℂ) * (deriv (deriv AxyHat) y + (k : ℂ) ^ 2 * AxyHat y) -
            (k : ℂ) ^ 2 * deriv AyyHat y) =
        (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) *
            (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) * ((deriv phiBar y : ℝ) : ℂ) -
          (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) * phiHat y *
            ((deriv (deriv (deriv phiBar)) y : ℝ) : ℂ) := by
  rw [satisfiesLinearizedMomentumOn_iff] at hmom
  have hv1 := cd_diff (n := 3) hv; have hv2 := cd_diff (n := 2) hv.deriv'
  have hv3 := cd_diff (n := 1) hv.deriv'.deriv'
  have hv4 := cd_diff (n := 0) hv.deriv'.deriv'.deriv'
  have hu1 := cd_diff (n := 2) hu; have hu2 := cd_diff (n := 1) hu.deriv'
  have hu3 := cd_diff (n := 0) hu.deriv'.deriv'
  have hpb3 := cd_diff (n := 0) hphiBar.deriv'.deriv'; have hph1 := cd_diff (n := 2) hphiHat
  have hAxx1 := cd_diff (n := 1) hAxx; have hAxy1 := cd_diff (n := 1) hAxy
  have hAxy2 := cd_diff (n := 0) hAxy.deriv'; have hAyy1 := cd_diff (n := 1) hAyy
  have hp1 := cd_diff (n := 1) hp
  intro y hy
  have hys : y ∈ s := hsub hy
  let xMom : ℝ → ℂ := fun z ↦ -(Complex.I * (k : ℂ) * pHat z) +
    (Complex.I * (k : ℂ) * solventStressXX β k uHat z + deriv (solventStressXY β k uHat vHat) z) +
    (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat z) +
      deriv (fun r ↦ polymerStressComp β Wi (AxyHat r)) z) +
    linearizedElectricForceX RaE Pe k phiBar phiHat z
  have hx0 : xMom =ᶠ[nhds y] fun _ ↦ (0 : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (hmom z (Ioo_subset_Icc_self hz)).1.symm
  have hsxy (z : ℝ) : deriv (solventStressXY β k uHat vHat) z =
      (β : ℂ) * (deriv (deriv uHat) z + Complex.I * (k : ℂ) * deriv vHat z) := by
    have hfn : solventStressXY β k uHat vHat =
        fun r ↦ (β : ℂ) * (deriv uHat r + Complex.I * (k : ℂ) * vHat r) := by
      ext r; simp [solventStressXY_apply, shearRate_apply]
    rw [hfn]
    exact (((hu2 z).hasDerivAt.add ((hv1 z).hasDerivAt.const_mul _)).const_mul _).deriv
  have hpxy (z : ℝ) : deriv (fun r ↦ polymerStressComp β Wi (AxyHat r)) z =
      (((1 - β) / Wi : ℝ) : ℂ) * deriv AxyHat z := by
    have hfn : (fun r ↦ polymerStressComp β Wi (AxyHat r)) =
        fun r ↦ (((1 - β) / Wi : ℝ) : ℂ) * AxyHat r := by
      ext r; simp [polymerStressComp_apply]
    rw [hfn]
    exact ((hAxy1 z).hasDerivAt.const_mul _).deriv
  have hx1 := ((hp1 y).hasDerivAt.const_mul (Complex.I * (k : ℂ))).neg
  have hfn2a : (fun z ↦ Complex.I * (k : ℂ) * solventStressXX β k uHat z) =
      fun z ↦ Complex.I * (k : ℂ) * (2 * (β : ℂ) * (Complex.I * (k : ℂ) * uHat z)) := by
    ext z; simp [solventStressXX_apply]
  have hx2a := (((hu1 y).hasDerivAt.const_mul (Complex.I * (k : ℂ))).const_mul
    (2 * (β : ℂ))).const_mul (Complex.I * (k : ℂ))
  rw [← hfn2a] at hx2a
  have hx2b : HasDerivAt (deriv (solventStressXY β k uHat vHat))
      ((β : ℂ) * (deriv (deriv (deriv uHat)) y +
        Complex.I * (k : ℂ) * deriv (deriv vHat) y)) y := by
    rw [funext hsxy]
    exact (((hu3 y).hasDerivAt).add (((hv2 y).hasDerivAt).const_mul _)).const_mul _
  have hfn3a : (fun z ↦ Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat z)) =
      fun z ↦ Complex.I * (k : ℂ) * ((((1 - β) / Wi : ℝ) : ℂ) * AxxHat z) := by
    ext z; simp [polymerStressComp_apply]
  have hx3a := ((hAxx1 y).hasDerivAt.const_mul (((1 - β) / Wi : ℝ) : ℂ)).const_mul
    (Complex.I * (k : ℂ))
  rw [← hfn3a] at hx3a
  have hx3b : HasDerivAt (deriv (fun r ↦ polymerStressComp β Wi (AxyHat r)))
      ((((1 - β) / Wi : ℝ) : ℂ) * deriv (deriv AxyHat) y) y := by
    rw [funext hpxy]
    exact ((hAxy2 y).hasDerivAt).const_mul _
  have hfn4 : linearizedElectricForceX RaE Pe k phiBar phiHat =
      fun z ↦ ((RaE / Pe : ℝ) : ℂ) * (Complex.I * (k : ℂ)) *
        (((deriv (deriv phiBar) z : ℝ) : ℂ) * phiHat z) := by
    ext z; simp [linearizedElectricForceX_apply]; ring
  have hx4 : HasDerivAt (linearizedElectricForceX RaE Pe k phiBar phiHat)
      (((RaE / Pe : ℝ) : ℂ) * (Complex.I * (k : ℂ)) *
        (((deriv (deriv (deriv phiBar)) y : ℝ) : ℂ) * phiHat y +
          ((deriv (deriv phiBar) y : ℝ) : ℂ) * deriv phiHat y)) y := by
    rw [hfn4]
    exact (((hpb3 y).hasDerivAt.ofReal_comp.mul (hph1 y).hasDerivAt).const_mul _)
  have hdxEq : deriv xMom y = 0 := by rw [hx0.deriv_eq, deriv_const]
  have hdx : HasDerivAt xMom _ y := ((hx1.add (hx2a.add hx2b)).add (hx3a.add hx3b)).add hx4
  rw [hdx.deriv] at hdxEq
  have hyEq := (hmom y (Ioo_subset_Icc_self hy)).2
  have hd_syy : deriv (solventStressYY β vHat) y = 2 * (β : ℂ) * deriv (deriv vHat) y := by
    have hfn : solventStressYY β vHat = fun z ↦ 2 * (β : ℂ) * deriv vHat z := by
      ext z; simp [solventStressYY_apply]
    rw [hfn]; exact ((hv2 y).hasDerivAt.const_mul _).deriv
  have hd_pyy : deriv (fun r ↦ polymerStressComp β Wi (AyyHat r)) y =
      (((1 - β) / Wi : ℝ) : ℂ) * deriv AyyHat y := by
    have hfn : (fun r ↦ polymerStressComp β Wi (AyyHat r)) =
        fun r ↦ (((1 - β) / Wi : ℝ) : ℂ) * AyyHat r := by
      ext r; simp [polymerStressComp_apply]
    rw [hfn]; exact ((hAyy1 y).hasDerivAt.const_mul _).deriv
  rw [solventStressXY_apply, shearRate_apply, hd_syy, polymerStressComp_apply, hd_pyy,
    linearizedElectricForceY_apply] at hyEq
  have hdu1 := deriv_uHat_eq_of_divFree_of_isOpen hk hs hdiv hys (hv2 y)
  have hdu2_fn : deriv (deriv uHat) =ᶠ[nhds y]
      fun z ↦ (Complex.I / (k : ℂ)) * deriv (deriv (deriv vHat)) z := by
    filter_upwards [hs.mem_nhds hys] with z hz
    have hloc : deriv uHat =ᶠ[nhds z] fun r ↦ (Complex.I / (k : ℂ)) * deriv (deriv vHat) r := by
      filter_upwards [hs.mem_nhds hz] with r hr
      exact deriv_uHat_eq_of_divFree_of_isOpen hk hs hdiv hr (hv2 r)
    rw [hloc.deriv_eq, ((hv3 z).hasDerivAt.const_mul _).deriv]
  have hdu3 : deriv (deriv (deriv uHat)) y =
      (Complex.I / (k : ℂ)) * deriv (deriv (deriv (deriv vHat))) y := by
    rw [hdu2_fn.deriv_eq, ((hv4 y).hasDerivAt.const_mul _).deriv]
  rw [hdu1, hdu3] at hdxEq
  rw [hdu1] at hyEq
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hcomb := congrArg₂ (fun a b : ℂ ↦ -(Complex.I * (k : ℂ)) * a - (k : ℂ) ^ 2 * b)
    hdxEq hyEq.symm
  rw [mul_zero, mul_zero, sub_zero] at hcomb
  apply sub_eq_zero.mp
  rw [← hcomb]
  field_simp [hkC]; ring_nf; simp [Complex.I_sq]; ring

/-- Eliminating $\hat{p}$ from `SatisfiesLinearizedMomentumOn` under global incompressibility
yields the fourth-order linearized momentum equation on $(y_1, y_2)$. -/
theorem linearizedMomentumFourthOrder_of_momentum
    {y₁ y₂ β Wi k Pe RaE : ℝ} (hk : k ≠ 0) {phiBar : ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hv : ContDiff ℝ 4 vHat) (hu : ContDiff ℝ 3 uHat)
    (hphiBar : ContDiff ℝ 3 phiBar) (hphiHat : ContDiff ℝ 3 phiHat)
    (hAxx : ContDiff ℝ 2 AxxHat) (hAxy : ContDiff ℝ 2 AxyHat) (hAyy : ContDiff ℝ 2 AyyHat)
    (hp : ContDiff ℝ 2 pHat)
    (hdiv : ∀ y, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0)
    (hmom : SatisfiesLinearizedMomentumOn y₁ y₂ β Wi k Pe RaE phiBar
      uHat vHat pHat phiHat AxxHat AxyHat AyyHat) :
    ∀ y ∈ Ioo y₁ y₂,
      (β : ℂ) * (deriv (deriv (deriv (deriv vHat))) y - 2 * (k : ℂ) ^ 2 * deriv (deriv vHat) y +
          (k : ℂ) ^ 4 * vHat y) +
        (((1 - β) / Wi : ℝ) : ℂ) *
          ((k : ℂ) ^ 2 * deriv AxxHat y -
            Complex.I * (k : ℂ) * (deriv (deriv AxyHat) y + (k : ℂ) ^ 2 * AxyHat y) -
            (k : ℂ) ^ 2 * deriv AyyHat y) =
        (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) *
            (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) * ((deriv phiBar y : ℝ) : ℂ) -
          (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) * phiHat y *
            ((deriv (deriv (deriv phiBar)) y : ℝ) : ℂ) :=
  linearizedMomentumFourthOrder_of_momentum_of_isOpen hk isOpen_univ (subset_univ _)
    hv hu hphiBar hphiHat hAxx hAxy hAyy hp (fun y _ ↦ hdiv y) hmom

/-! ### 2. Normal-Mode Expansion and $\delta = 0$ Differentiation -/

/-- Real-valued 2D normal-mode expansion $q_\delta(x,y,t) = \bar{q}(y) +
\delta\,\mathrm{Re}(\hat{q}(y) e^{ikx + \sigma t})$. -/
def normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (δ x y t : ℝ) : ℝ :=
  qbar y + δ * (qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re

/-- Definitional unfolding of `normalModeField`. -/
theorem normalModeField_def :
    normalModeField = fun qbar qhat (k : ℝ) (σ : ℂ) (δ x y t : ℝ) ↦
      qbar y + δ * (qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re :=
  (rfl)

/-- Evaluation of `normalModeField`. -/
@[simp] theorem normalModeField_apply (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x y t : ℝ) :
    normalModeField qbar qhat k σ δ x y t =
      qbar y + δ * (qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re :=
  (rfl)

/-- Real-valued 2D normal-mode symmetric conformation tensor field. -/
def normalModeConformation (AxxBar AxyBar AyyBar : ℝ → ℝ)
    (AxxHat AxyHat AyyHat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (δ x y t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => normalModeField AxxBar AxxHat k σ δ x y t
    | 0, 1 => normalModeField AxyBar AxyHat k σ δ x y t
    | 1, 0 => normalModeField AxyBar AxyHat k σ δ x y t
    | 1, 1 => normalModeField AyyBar AyyHat k σ δ x y t

/-- Definitional unfolding of `normalModeConformation`. -/
theorem normalModeConformation_def :
    normalModeConformation = fun AxxBar AxyBar AyyBar AxxHat AxyHat AyyHat k σ δ x y t ↦
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => normalModeField AxxBar AxxHat k σ δ x y t
        | 0, 1 => normalModeField AxyBar AxyHat k σ δ x y t
        | 1, 0 => normalModeField AxyBar AxyHat k σ δ x y t
        | 1, 1 => normalModeField AyyBar AyyHat k σ δ x y t :=
  (rfl)

/-- Component evaluation of `normalModeConformation`. -/
@[simp] theorem normalModeConformation_apply (AxxBar AxyBar AyyBar : ℝ → ℝ)
    (AxxHat AxyHat AyyHat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (δ x y t : ℝ) (i j : Fin 2) :
    normalModeConformation AxxBar AxyBar AyyBar AxxHat AxyHat AyyHat k σ δ x y t i j =
      match i, j with
      | 0, 0 => normalModeField AxxBar AxxHat k σ δ x y t
      | 0, 1 => normalModeField AxyBar AxyHat k σ δ x y t
      | 1, 0 => normalModeField AxyBar AxyHat k σ δ x y t
      | 1, 1 => normalModeField AyyBar AyyHat k σ δ x y t :=
  (rfl)

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s).re) f'.re x := by
  simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt

private lemma hd_const (c : ℝ) : HasDerivAt (fun _ : ℝ ↦ c) 0 0 := hasDerivAt_const 0 c
private lemma hd_add {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun δ ↦ f δ + g δ) (f' + g') 0 := hf.add hg
private lemma hd_sub {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun δ ↦ f δ - g δ) (f' - g') 0 := hf.sub hg
private lemma hd_cmul (c : ℝ) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun δ ↦ c * f δ) (c * f') 0 := hf.const_mul c
private lemma hd_mul {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun δ ↦ f δ * g δ) (f' * g 0 + f 0 * g') 0 := hf.mul hg
private lemma hd_linear (a₁ : ℝ) : HasDerivAt (fun δ : ℝ ↦ δ * a₁) a₁ 0 := by
  simpa using (hasDerivAt_id 0).mul_const a₁
private lemma hd_affine (a₀ a₁ : ℝ) : HasDerivAt (fun δ : ℝ ↦ a₀ + δ * a₁) a₁ 0 :=
  (hd_linear a₁).const_add a₀

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by
  simp [Complex.mul_re]

private lemma re_mul_ofReal (z : ℂ) (r : ℝ) : z.re * r = (z * (r : ℂ)).re := by
  simp [Complex.mul_re]

private lemma hasDerivAt_modeExp_x (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ qhat y * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ) + σ * (t : ℂ)))
      (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))) x := by
  have harg : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ) + σ * (t : ℂ)) (Complex.I * (k : ℂ)) x := by
    have h1 := ((HasDerivAt.ofReal_comp (hasDerivAt_id x)).const_mul
      (Complex.I * (k : ℂ))).add_const (σ * (t : ℂ))
    simpa using h1
  have hexp := (Complex.hasDerivAt_exp _).comp x harg
  convert hexp.const_mul (qhat y) using 1
  · ext s; simp
  · ring

private lemma hasDerivAt_modeExp_t (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (s : ℂ)))
      (σ * qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))) t := by
  have harg : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (k : ℂ) * (x : ℂ) + σ * (s : ℂ)) σ t := by
    have h1 := ((HasDerivAt.ofReal_comp (hasDerivAt_id t)).const_mul σ).const_add
      (Complex.I * (k : ℂ) * (x : ℂ))
    simpa using h1
  have hexp := (Complex.hasDerivAt_exp _).comp t harg
  convert hexp.const_mul (qhat y) using 1
  · ext s; simp
  · ring

private lemma pdx_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x y t : ℝ) :
    pdx (normalModeField qbar qhat k σ δ) x y t =
      δ * (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  rw [pdx_apply]
  have h : HasDerivAt (fun s ↦ normalModeField qbar qhat k σ δ s y t)
      (δ * (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re) x := by
    have h1 := (hasDerivAt_const x (qbar y)).add
      ((hasDerivAt_re (hasDerivAt_modeExp_x qhat k σ x y t)).const_mul δ)
    convert h1 using 1
    · ext s; simp [normalModeField_apply]
    · ring
  exact h.deriv

private lemma pdy_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x : ℝ) {y : ℝ} (t : ℝ) (hbar : DifferentiableAt ℝ qbar y)
    (hhat : DifferentiableAt ℝ qhat y) :
    pdy (normalModeField qbar qhat k σ δ) x y t =
      deriv qbar y +
        δ * (deriv qhat y *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  rw [pdy_apply]
  have hmul : HasDerivAt
      (fun s : ℝ ↦ qhat s * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ)))
      (deriv qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))) y :=
    hhat.hasDerivAt.mul_const _
  have h : HasDerivAt (fun s ↦ normalModeField qbar qhat k σ δ x s t)
      (deriv qbar y + δ * (deriv qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re) y := by
    have h1 := hbar.hasDerivAt.add ((hasDerivAt_re hmul).const_mul δ)
    convert h1 using 1
    · ext s; simp [normalModeField_apply]
  exact h.deriv

private lemma pdt_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x y t : ℝ) :
    pdt (normalModeField qbar qhat k σ δ) x y t =
      δ * (σ * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  rw [pdt_apply]
  have h : HasDerivAt (fun s ↦ normalModeField qbar qhat k σ δ x y s)
      (δ * (σ * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re) t := by
    have h1 := (hasDerivAt_const t (qbar y)).add
      ((hasDerivAt_re (hasDerivAt_modeExp_t qhat k σ x y t)).const_mul δ)
    convert h1 using 1
    · ext s; simp [normalModeField_apply]
    · ring
  exact h.deriv

private lemma lap2D_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x y t : ℝ) (hbar : ContDiff ℝ 2 qbar) (hhat : ContDiff ℝ 2 qhat) :
    lap2D (normalModeField qbar qhat k σ δ) x y t =
      deriv (deriv qbar) y +
        δ * ((deriv (deriv qhat) y - (k : ℂ) ^ 2 * qhat y) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  have hbar1 := cd_diff (n := 1) hbar; have hbar2 := cd_diff (n := 0) hbar.deriv'
  have hhat1 := cd_diff (n := 1) hhat; have hhat2 := cd_diff (n := 0) hhat.deriv'
  have hpxx : pdx (pdx (normalModeField qbar qhat k σ δ)) x y t =
      δ * (-(k : ℂ) ^ 2 * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
    rw [pdx_apply]
    have hfn : (fun s : ℝ ↦ pdx (normalModeField qbar qhat k σ δ) s y t) =
        fun s : ℝ ↦ δ * (Complex.I * (k : ℂ) * qhat y *
          Complex.exp (Complex.I * (k : ℂ) * (s : ℂ) + σ * (t : ℂ))).re := by
      ext s; exact pdx_normalModeField qbar qhat k σ δ s y t
    rw [hfn]
    have h := (hasDerivAt_re (hasDerivAt_modeExp_x (fun z ↦ Complex.I * (k : ℂ) * qhat z)
      k σ x y t)).const_mul δ
    convert h.deriv using 2
    ring_nf; simp [Complex.I_sq]
  have hpyy : pdy (pdy (normalModeField qbar qhat k σ δ)) x y t =
      deriv (deriv qbar) y +
        δ * (deriv (deriv qhat) y *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
    rw [pdy_apply]
    have hfn : (fun s ↦ pdy (normalModeField qbar qhat k σ δ) x s t) =
        fun s ↦ deriv qbar s + δ * (deriv qhat s *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
      ext s; exact pdy_normalModeField qbar qhat k σ δ x t (hbar1 s) (hhat1 s)
    rw [hfn]
    have hmul : HasDerivAt (fun s : ℝ ↦ deriv qhat s *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ)))
        (deriv (deriv qhat) y *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))) y :=
      (hhat2 y).hasDerivAt.mul_const _
    have h : HasDerivAt (fun s ↦ deriv qbar s + δ * (deriv qhat s *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re)
        (deriv (deriv qbar) y + δ * (deriv (deriv qhat) y *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re) y := by
      convert (hbar2 y).hasDerivAt.add ((hasDerivAt_re hmul).const_mul δ) using 1
    exact h.deriv
  have hre : (-(k : ℂ) ^ 2 * qhat y *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re +
      (deriv (deriv qhat) y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re =
      ((deriv (deriv qhat) y - (k : ℂ) ^ 2 * qhat y) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
    rw [← Complex.add_re]; congr 1; ring
  rw [lap2D_apply, hpxx, hpyy, ← hre]; ring

private lemma hd_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt (fun δ ↦ normalModeField qbar qhat k σ δ x y t)
      (qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [normalModeField_apply]; exact hd_affine _ _

private lemma hd_pdx_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt (fun δ ↦ pdx (normalModeField qbar qhat k σ δ) x y t)
      (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [pdx_normalModeField]; exact hd_linear _

private lemma hd_pdy_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x : ℝ) {y : ℝ} (t : ℝ)
    (hbar : DifferentiableAt ℝ qbar y) (hhat : DifferentiableAt ℝ qhat y) :
    HasDerivAt (fun δ ↦ pdy (normalModeField qbar qhat k σ δ) x y t)
      (deriv qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [pdy_normalModeField _ _ _ _ _ _ t hbar hhat]; exact hd_affine _ _

private lemma hd_pdt_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt (fun δ ↦ pdt (normalModeField qbar qhat k σ δ) x y t)
      (σ * qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [pdt_normalModeField]; exact hd_linear _

private lemma hd_lap2D_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ)
    (hbar : ContDiff ℝ 2 qbar) (hhat : ContDiff ℝ 2 qhat) :
    HasDerivAt (fun δ ↦ lap2D (normalModeField qbar qhat k σ δ) x y t)
      ((deriv (deriv qhat) y - (k : ℂ) ^ 2 * qhat y) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [lap2D_normalModeField _ _ _ _ _ _ _ _ hbar hhat]; exact hd_affine _ _

private lemma nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    normalModeField qbar qhat k σ 0 x y t = qbar y := by simp
private lemma pdx_nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    pdx (normalModeField qbar qhat k σ 0) x y t = 0 := by rw [pdx_normalModeField, zero_mul]
private lemma pdy_nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x : ℝ) {y : ℝ} (t : ℝ)
    (hbar : DifferentiableAt ℝ qbar y) (hhat : DifferentiableAt ℝ qhat y) :
    pdy (normalModeField qbar qhat k σ 0) x y t = deriv qbar y := by
  rw [pdy_normalModeField _ _ _ _ _ _ t hbar hhat, zero_mul, add_zero]
private lemma lap_nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ)
    (hbar : ContDiff ℝ 2 qbar) (hhat : ContDiff ℝ 2 qhat) :
    lap2D (normalModeField qbar qhat k σ 0) x y t = deriv (deriv qbar) y := by
  rw [lap2D_normalModeField _ _ _ _ _ _ _ _ hbar hhat, zero_mul, add_zero]

/-- Differentiating the 2D normal-mode conformation residual at $\delta = 0$ recovers the
three components of `SatisfiesLinearizedConformationOn` when $ik\hat{u} + D\hat{v} = 0$ and
$D\bar{A}_{yy} = 0$. -/
theorem normalMode_conformation_deriv_at_zero {Wi k : ℝ} (σ : ℂ)
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ}
    {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ} {y : ℝ}
    (hU : DifferentiableAt ℝ Ubar y) (hAxx : DifferentiableAt ℝ AxxBar y)
    (hAxy : DifferentiableAt ℝ AxyBar y) (hAyy : DifferentiableAt ℝ AyyBar y)
    (hAyy0 : deriv AyyBar y = 0)
    (hu : DifferentiableAt ℝ uHat y) (hv : DifferentiableAt ℝ vHat y)
    (hAxh : DifferentiableAt ℝ AxxHat y) (hAyh : DifferentiableAt ℝ AxyHat y)
    (hAzh : DifferentiableAt ℝ AyyHat y)
    (hdiv : Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0)
    (x t : ℝ) :
    let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
    let lam := σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)
    let res := fun δ i j ↦
      (upperConvectedLHS
        (normalModeField Ubar uHat k σ δ)
        (normalModeField (fun _ ↦ 0) vHat k σ δ)
        (normalModeConformation AxxBar AxyBar AyyBar AxxHat AxyHat AyyHat k σ δ) x y t +
        (1 / Wi) • (normalModeConformation AxxBar AxyBar AyyBar AxxHat AxyHat AyyHat
          k σ δ x y t - (1 : Matrix (Fin 2) (Fin 2) ℝ))) i j
    deriv (fun δ ↦ res δ 0 0) 0 =
      ((lam * AxxHat y -
        (2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y + 2 * (AxyBar y : ℂ) * deriv uHat y -
          2 * (AxxBar y : ℂ) * deriv vHat y - vHat y * ((deriv AxxBar y : ℝ) : ℂ))) * E).re ∧
    deriv (fun δ ↦ res δ 0 1) 0 =
      ((lam * AxyHat y -
        (((deriv Ubar y : ℝ) : ℂ) * AyyHat y + (AyyBar y : ℂ) * deriv uHat y -
          vHat y * ((deriv AxyBar y : ℝ) : ℂ) +
          (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y))) * E).re ∧
    deriv (fun δ ↦ res δ 1 1) 0 =
      ((lam * AyyHat y -
        (2 * (AxyBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) +
          2 * (AyyBar y : ℂ) * deriv vHat y)) * E).re := by
  have hv0 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) y := differentiableAt_const 0
  have hik_u : Complex.I * (k : ℂ) * uHat y = -deriv vHat y := eq_neg_of_add_eq_zero_left hdiv
  have huD := hd_nm Ubar uHat k σ x y t; have hvD := hd_nm (fun _ ↦ 0) vHat k σ x y t
  have huxD := hd_pdx_nm Ubar uHat k σ x y t
  have huyD := hd_pdy_nm Ubar uHat k σ x t hU hu
  have hvxD := hd_pdx_nm (fun _ ↦ 0) vHat k σ x y t
  have hvyD := hd_pdy_nm (fun _ ↦ 0) vHat k σ x t hv0 hv
  have hAxD := hd_nm AxxBar AxxHat k σ x y t
  have hAyD := hd_nm AxyBar AxyHat k σ x y t
  have hAzD := hd_nm AyyBar AyyHat k σ x y t
  have hAxtD := hd_pdt_nm AxxBar AxxHat k σ x y t
  have hAxxD := hd_pdx_nm AxxBar AxxHat k σ x y t
  have hAxyD := hd_pdy_nm AxxBar AxxHat k σ x t hAxx hAxh
  have hAytD := hd_pdt_nm AxyBar AxyHat k σ x y t
  have hAyxD := hd_pdx_nm AxyBar AxyHat k σ x y t
  have hAyyD := hd_pdy_nm AxyBar AxyHat k σ x t hAxy hAyh
  have hAztD := hd_pdt_nm AyyBar AyyHat k σ x y t
  have hAzxD := hd_pdx_nm AyyBar AyyHat k σ x y t
  have hAzyD := hd_pdy_nm AyyBar AyyHat k σ x t hAyy hAzh
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      upperConvectedLHS_apply, matDeriv2D_apply, adv2D_apply, velGradMat_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      normalModeConformation_apply, smul_eq_mul, ↓reduceIte]
    have hd0 : HasDerivAt (fun δ ↦
        pdt (fun x' y' t' ↦ normalModeField AxxBar AxxHat k σ δ x' y' t') x y t +
          (normalModeField Ubar uHat k σ δ x y t *
              pdx (fun x' y' t' ↦ normalModeField AxxBar AxxHat k σ δ x' y' t') x y t +
            normalModeField (fun _ ↦ 0) vHat k σ δ x y t *
              pdy (fun x' y' t' ↦ normalModeField AxxBar AxxHat k σ δ x' y' t') x y t) -
          (pdx (normalModeField Ubar uHat k σ δ) x y t *
              normalModeField AxxBar AxxHat k σ δ x y t +
            pdy (normalModeField Ubar uHat k σ δ) x y t *
              normalModeField AxyBar AxyHat k σ δ x y t) -
          (normalModeField AxxBar AxxHat k σ δ x y t *
              pdx (normalModeField Ubar uHat k σ δ) x y t +
            normalModeField AxyBar AxyHat k σ δ x y t *
              pdy (normalModeField Ubar uHat k σ δ) x y t) +
          1 / Wi * (normalModeField AxxBar AxxHat k σ δ x y t - 1)) _ 0 :=
      hd_add (hd_sub (hd_sub (hd_add hAxtD (hd_add (hd_mul huD hAxxD) (hd_mul hvD hAxyD)))
        (hd_add (hd_mul huxD hAxD) (hd_mul huyD hAyD)))
        (hd_add (hd_mul hAxD huxD) (hd_mul hAyD huyD)))
        (hd_cmul (1 / Wi) (hd_sub hAxD (hd_const 1)))
    rw [hd0.deriv]
    simp only [nm_zero, pdy_nm_zero _ _ _ _ _ _ hU hu,
      pdx_apply, pdy_apply, deriv_const, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    rw [hik_u]
    simp only [one_div, re_ofReal_mul, re_mul_ofReal]
    simp only [← Complex.add_re, ← Complex.sub_re]
    congr 1; push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      upperConvectedLHS_apply, matDeriv2D_apply, adv2D_apply, velGradMat_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      normalModeConformation_apply, smul_eq_mul, zero_ne_one, ↓reduceIte, sub_zero]
    have hd1 : HasDerivAt (fun δ ↦
        pdt (fun x' y' t' ↦ normalModeField AxyBar AxyHat k σ δ x' y' t') x y t +
          (normalModeField Ubar uHat k σ δ x y t *
              pdx (fun x' y' t' ↦ normalModeField AxyBar AxyHat k σ δ x' y' t') x y t +
            normalModeField (fun _ ↦ 0) vHat k σ δ x y t *
              pdy (fun x' y' t' ↦ normalModeField AxyBar AxyHat k σ δ x' y' t') x y t) -
          (pdx (normalModeField Ubar uHat k σ δ) x y t *
              normalModeField AxyBar AxyHat k σ δ x y t +
            pdy (normalModeField Ubar uHat k σ δ) x y t *
              normalModeField AyyBar AyyHat k σ δ x y t) -
          (normalModeField AxxBar AxxHat k σ δ x y t *
              pdx (normalModeField (fun _ ↦ 0) vHat k σ δ) x y t +
            normalModeField AxyBar AxyHat k σ δ x y t *
              pdy (normalModeField (fun _ ↦ 0) vHat k σ δ) x y t) +
          1 / Wi * normalModeField AxyBar AxyHat k σ δ x y t) _ 0 :=
      hd_add (hd_sub (hd_sub (hd_add hAytD (hd_add (hd_mul huD hAyxD) (hd_mul hvD hAyyD)))
        (hd_add (hd_mul huxD hAyD) (hd_mul huyD hAzD)))
        (hd_add (hd_mul hAxD hvxD) (hd_mul hAyD hvyD)))
        (hd_cmul (1 / Wi) hAyD)
    rw [hd1.deriv]
    simp only [nm_zero, pdy_nm_zero _ _ _ _ _ _ hU hu,
      pdy_nm_zero _ _ _ _ _ _ hv0 hv, pdx_apply, pdy_apply, deriv_const,
      zero_mul, mul_zero, add_zero, zero_add]
    rw [hik_u]
    simp only [one_div, re_ofReal_mul, re_mul_ofReal]
    simp only [← Complex.add_re, ← Complex.sub_re]
    congr 1; push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      upperConvectedLHS_apply, matDeriv2D_apply, adv2D_apply, velGradMat_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      normalModeConformation_apply, smul_eq_mul, ↓reduceIte]
    have hd2 : HasDerivAt (fun δ ↦
        pdt (fun x' y' t' ↦ normalModeField AyyBar AyyHat k σ δ x' y' t') x y t +
          (normalModeField Ubar uHat k σ δ x y t *
              pdx (fun x' y' t' ↦ normalModeField AyyBar AyyHat k σ δ x' y' t') x y t +
            normalModeField (fun _ ↦ 0) vHat k σ δ x y t *
              pdy (fun x' y' t' ↦ normalModeField AyyBar AyyHat k σ δ x' y' t') x y t) -
          (pdx (normalModeField (fun _ ↦ 0) vHat k σ δ) x y t *
              normalModeField AxyBar AxyHat k σ δ x y t +
            pdy (normalModeField (fun _ ↦ 0) vHat k σ δ) x y t *
              normalModeField AyyBar AyyHat k σ δ x y t) -
          (normalModeField AxyBar AxyHat k σ δ x y t *
              pdx (normalModeField (fun _ ↦ 0) vHat k σ δ) x y t +
            normalModeField AyyBar AyyHat k σ δ x y t *
              pdy (normalModeField (fun _ ↦ 0) vHat k σ δ) x y t) +
          1 / Wi * (normalModeField AyyBar AyyHat k σ δ x y t - 1)) _ 0 :=
      hd_add (hd_sub (hd_sub (hd_add hAztD (hd_add (hd_mul huD hAzxD) (hd_mul hvD hAzyD)))
        (hd_add (hd_mul hvxD hAyD) (hd_mul hvyD hAzD)))
        (hd_add (hd_mul hAyD hvxD) (hd_mul hAzD hvyD)))
        (hd_cmul (1 / Wi) (hd_sub hAzD (hd_const 1)))
    rw [hd2.deriv]
    simp only [nm_zero, pdy_nm_zero _ _ _ _ _ _ hv0 hv,
      pdx_apply, pdy_apply, hAyy0, deriv_const, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    simp only [one_div, re_ofReal_mul, re_mul_ofReal]
    simp only [← Complex.add_re, ← Complex.sub_re]
    congr 1; push_cast; ring

/-- Differentiating the 2D electric body force $\frac{Ra_E}{Pe} (\nabla^2 \phi) \nabla \phi$
at $\delta = 0$ recovers `linearizedElectricForceX` and `linearizedElectricForceY`. -/
theorem normalMode_electricForce_deriv_at_zero (RaE Pe k : ℝ) (σ : ℂ)
    {phiBar : ℝ → ℝ} {phiHat : ℝ → ℂ} (hpb : ContDiff ℝ 2 phiBar) (hph : ContDiff ℝ 2 phiHat)
    (x y t : ℝ) :
    let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
    let phi := fun δ ↦ normalModeField phiBar phiHat k σ δ
    deriv (fun δ ↦ (RaE / Pe) * lap2D (phi δ) x y t * pdx (phi δ) x y t) 0 =
      (linearizedElectricForceX RaE Pe k phiBar phiHat y * E).re ∧
    deriv (fun δ ↦ (RaE / Pe) * lap2D (phi δ) x y t * pdy (phi δ) x y t) 0 =
      (linearizedElectricForceY RaE Pe k phiBar phiHat y * E).re := by
  have hpb1 := cd_diff (n := 1) hpb; have hph1 := cd_diff (n := 1) hph
  have hlD := hd_lap2D_nm phiBar phiHat k σ x y t hpb hph
  have hxD := hd_pdx_nm phiBar phiHat k σ x y t
  have hyD := hd_pdy_nm phiBar phiHat k σ x t (hpb1 y) (hph1 y)
  constructor
  · have hd : HasDerivAt (fun δ ↦ (RaE / Pe) * lap2D (normalModeField phiBar phiHat k σ δ)
        x y t * pdx (normalModeField phiBar phiHat k σ δ) x y t) _ 0 :=
      hd_mul (hd_cmul (RaE / Pe) hlD) hxD
    rw [hd.deriv]
    simp only [pdx_nm_zero, lap_nm_zero _ _ _ _ _ _ _ hpb hph, mul_zero, zero_add,
      linearizedElectricForceX_apply, re_ofReal_mul]
    congr 1; push_cast; ring
  · have hd : HasDerivAt (fun δ ↦ (RaE / Pe) * lap2D (normalModeField phiBar phiHat k σ δ)
        x y t * pdy (normalModeField phiBar phiHat k σ δ) x y t) _ 0 :=
      hd_mul (hd_cmul (RaE / Pe) hlD) hyD
    rw [hd.deriv]
    simp only [pdy_nm_zero _ _ _ _ _ _ (hpb1 y) (hph1 y), lap_nm_zero _ _ _ _ _ _ _ hpb hph,
      linearizedElectricForceY_apply, re_ofReal_mul, re_mul_ofReal, ← Complex.add_re]
    congr 1; push_cast; ring

/-- Differentiating the 2D Poisson equation at $\delta = 0$ recovers `eq:perturbphi`. -/
theorem normalMode_poisson_deriv_at_zero (ε V k : ℝ) (σ : ℂ)
    {cPosBar cNegBar phiBar : ℝ → ℝ} {cPosHat cNegHat phiHat : ℝ → ℂ}
    (hpb : ContDiff ℝ 2 phiBar) (hph : ContDiff ℝ 2 phiHat) (x y t : ℝ) :
    let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
    let cPos := fun δ ↦ normalModeField cPosBar cPosHat k σ δ
    let cNeg := fun δ ↦ normalModeField cNegBar cNegHat k σ δ
    let phi := fun δ ↦ normalModeField phiBar phiHat k σ δ
    deriv (fun δ ↦ -2 * ε ^ 2 * V * lap2D (phi δ) x y t -
        (cPos δ x y t - cNeg δ x y t)) 0 =
      ((-2 * (ε : ℂ) ^ 2 * (V : ℂ) * (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) -
        (cPosHat y - cNegHat y)) * E).re := by
  have hlD := hd_cmul (-2 * ε ^ 2 * V) (hd_lap2D_nm phiBar phiHat k σ x y t hpb hph)
  have hcD := hd_sub (hd_nm cPosBar cPosHat k σ x y t) (hd_nm cNegBar cNegHat k σ x y t)
  have hd : HasDerivAt (fun δ ↦ -2 * ε ^ 2 * V * lap2D (normalModeField phiBar phiHat k σ δ)
      x y t - (normalModeField cPosBar cPosHat k σ δ x y t -
        normalModeField cNegBar cNegHat k σ δ x y t)) _ 0 :=
    hd_sub hlD hcD
  dsimp only
  rw [hd.deriv]
  simp only [re_ofReal_mul, ← Complex.sub_re]
  congr 1; push_cast; ring

end Papers.arxiv_2610_02474
