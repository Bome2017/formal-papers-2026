module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Efe Serbest, "Pöschl-Teller type of Jaynes-Cummings Hamiltonians: SUSY
   transformations", arXiv:2610.39401 (v1), https://arxiv.org/abs/2610.39401v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.ODE.CrumDarboux
public import Papers.arxiv_2610_39401.IncreasingHierarchy
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Trigonometric Pöschl–Teller Hierarchy, Eigenstates, and Coherent States

Formalization of §2.2 (`lines 444–470`) together with the Barut–Girardello coherent state
coefficients (`line 564`) and mean excitation number (`line 534`) from `arXiv:2610.39401v1`, under
standard Lean axioms:

* Trigonometric Pöschl–Teller (tPT) Hamiltonian `tptOp ℓ` via `ODE.schrodingerOp` with potential
  `ℓ (ℓ - 1) / cos² x` on `(-π/2, π/2)`, ladder operators `tptAPlus ℓ`, `tptAMinus ℓ`, double
  factorization (`\ref{tpt}`, `\ref{apt}`), and intertwining (`\ref{intt}`).
* Smooth function carrier `SmoothTPT` and instantiation `tptHierarchy : IncreasingHierarchy`.
* Normalized `L²(-π/2, π/2)` eigenfunctions `tptEigenFn`, `tptEigenSmooth`, `tptEigenLp`,
  matching `incEigenstate`, ladder/eigenvalue actions (`\ref{He}`, `\ref{ap}`, `\ref{am}`), and
  orthonormality `orthonormal_tptEigenLp` via integration by parts.
* Regularized `₀F₁` normalization `tptHypergeom0F1`, Bessel-`I` identification, Barut–Girardello
  coherent states `tptCoherentState` (`\ref{cohtptBG}`, `\ref{cohtptBGc}`), unit norm, and mean
  excitation number `n̄ = |z| I_{2ℓ}(2|z|) / I_{2ℓ-1}(2|z|)`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology lp

namespace Papers.arxiv_2610_39401

/-! ### 1. Differential Operators, Double Factorization, and Intertwining -/

/-- Open domain `(-π/2, π/2)` of the trigonometric Pöschl–Teller potential. -/
noncomputable def tptInterval : Set ℝ :=
  Set.Ioo (-Real.pi / 2) (Real.pi / 2)

/-- Defining equality for `tptInterval`. -/
theorem tptInterval_def : tptInterval = Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
  tptInterval.eq_1

/-- Membership characterization for `tptInterval`. -/
@[simp]
theorem mem_tptInterval_iff (x : ℝ) : x ∈ tptInterval ↔ -Real.pi / 2 < x ∧ x < Real.pi / 2 := by
  rw [tptInterval_def]; rfl

/-- `tptInterval` is open. -/
theorem isOpen_tptInterval : IsOpen tptInterval := by
  rw [tptInterval_def]; exact isOpen_Ioo

/-- `0` belongs to `tptInterval`. -/
theorem zero_mem_tptInterval : (0 : ℝ) ∈ tptInterval := by
  simp only [mem_tptInterval_iff]; constructor <;> linarith [Real.pi_pos]

/-- `Real.cos x > 0` for all `x ∈ tptInterval`. -/
theorem cos_pos_of_mem_tptInterval {x : ℝ} (hx : x ∈ tptInterval) : 0 < Real.cos x := by
  refine Real.cos_pos_of_mem_Ioo ?_
  simpa [tptInterval_def, neg_div] using hx

/-- `Real.cos x ≠ 0` for all `x ∈ tptInterval`. -/
theorem cos_ne_zero_of_mem_tptInterval {x : ℝ} (hx : x ∈ tptInterval) : Real.cos x ≠ 0 :=
  (cos_pos_of_mem_tptInterval hx).ne'

/-- Trigonometric Pöschl–Teller potential `ℓ (ℓ - 1) / cos² x`. -/
noncomputable def tptPotential (ℓ x : ℝ) : ℝ :=
  ℓ * (ℓ - 1) / Real.cos x ^ 2

/-- Defining equality for `tptPotential`. -/
theorem tptPotential_def : tptPotential = fun ℓ x ↦ ℓ * (ℓ - 1) / Real.cos x ^ 2 := by
  funext ℓ x; exact tptPotential.eq_1 ℓ x

/-- Pointwise evaluation of `tptPotential`. -/
@[simp]
theorem tptPotential_apply (ℓ x : ℝ) : tptPotential ℓ x = ℓ * (ℓ - 1) / Real.cos x ^ 2 :=
  tptPotential.eq_1 ℓ x

/-- Trigonometric Pöschl–Teller Hamiltonian `H_ℓ = -∂_x² + ℓ(ℓ-1)/cos² x` via
`ODE.schrodingerOp`. -/
noncomputable def tptOp (ℓ : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  ODE.schrodingerOp (tptPotential ℓ)

/-- Defining equality for `tptOp`. -/
theorem tptOp_def (ℓ : ℝ) : tptOp ℓ = ODE.schrodingerOp (tptPotential ℓ) :=
  tptOp.eq_1 ℓ

/-- Pointwise evaluation of `tptOp`. -/
@[simp]
theorem tptOp_apply (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    tptOp ℓ φ x = -deriv (deriv φ) x + ℓ * (ℓ - 1) / Real.cos x ^ 2 * φ x := by
  rw [tptOp_def, ODE.schrodingerOp_apply, tptPotential_apply]

/-- Creation-type ladder operator `A_ℓ^+ φ(x) = -φ'(x) + ℓ tan x · φ(x)`. -/
noncomputable def tptAPlus (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv φ x + ℓ * Real.tan x * φ x

/-- Defining equality for `tptAPlus`. -/
theorem tptAPlus_def (ℓ : ℝ) :
    tptAPlus ℓ = fun φ x ↦ -deriv φ x + ℓ * Real.tan x * φ x := by
  funext φ x; exact tptAPlus.eq_1 ℓ φ x

/-- Pointwise evaluation of `tptAPlus`. -/
@[simp]
theorem tptAPlus_apply (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    tptAPlus ℓ φ x = -deriv φ x + ℓ * Real.tan x * φ x :=
  tptAPlus.eq_1 ℓ φ x

/-- Annihilation-type ladder operator `A_ℓ^- φ(x) = φ'(x) + ℓ tan x · φ(x)`. -/
noncomputable def tptAMinus (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv φ x + ℓ * Real.tan x * φ x

/-- Defining equality for `tptAMinus`. -/
theorem tptAMinus_def (ℓ : ℝ) :
    tptAMinus ℓ = fun φ x ↦ deriv φ x + ℓ * Real.tan x * φ x := by
  funext φ x; exact tptAMinus.eq_1 ℓ φ x

/-- Pointwise evaluation of `tptAMinus`. -/
@[simp]
theorem tptAMinus_apply (ℓ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    tptAMinus ℓ φ x = deriv φ x + ℓ * Real.tan x * φ x :=
  tptAMinus.eq_1 ℓ φ x

private lemma contDiffAt_two_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x := by
  have hd : ContDiffAt ℝ 1 (deriv f) x := hf.derivWithin (m := 1) (by norm_num)
  exact ⟨hf.differentiableAt (by norm_num), hd.differentiableAt (by norm_num)⟩

private lemma hasDerivAt_tptAMinus (ℓ : ℝ) {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ tptInterval)
    (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (tptAMinus ℓ φ)
      (deriv (deriv φ) x + ℓ * (1 / Real.cos x ^ 2) * φ x + ℓ * Real.tan x * deriv φ x) x := by
  obtain ⟨hφd, hφdd⟩ := contDiffAt_two_parts hφ
  have htan := Real.hasDerivAt_tan (cos_ne_zero_of_mem_tptInterval hx)
  rw [tptAMinus_def]
  convert hφdd.hasDerivAt.add ((htan.const_mul ℓ).mul hφd.hasDerivAt) using 1
  ring

private lemma hasDerivAt_tptAPlus (ℓ : ℝ) {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ tptInterval)
    (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (tptAPlus ℓ φ)
      (-deriv (deriv φ) x + ℓ * (1 / Real.cos x ^ 2) * φ x + ℓ * Real.tan x * deriv φ x) x := by
  obtain ⟨hφd, hφdd⟩ := contDiffAt_two_parts hφ
  have htan := Real.hasDerivAt_tan (cos_ne_zero_of_mem_tptInterval hx)
  rw [tptAPlus_def]
  convert hφdd.hasDerivAt.neg.add ((htan.const_mul ℓ).mul hφd.hasDerivAt) using 1
  ring

private lemma tan_sq_add_one {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.tan x ^ 2 + 1 = 1 / Real.cos x ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow, div_add_one (pow_ne_zero 2 hx),
    Real.sin_sq_add_cos_sq]

/-- Right factorization `\ref{tpt}`: `H_ℓ φ = A_ℓ^+ (A_ℓ^- φ) + ℓ² φ` on `tptInterval`. -/
theorem tptOp_eq_tptAPlus_tptAMinus (ℓ : ℝ) {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ tptInterval)
    (hφ : ContDiffAt ℝ 2 φ x) :
    tptOp ℓ φ x = tptAPlus ℓ (tptAMinus ℓ φ) x + ℓ ^ 2 * φ x := by
  have hd := (hasDerivAt_tptAMinus ℓ hx hφ).deriv
  have htan := tan_sq_add_one (cos_ne_zero_of_mem_tptInterval hx)
  simp only [tptOp_apply, tptAPlus_apply, tptAMinus_apply, hd]
  calc -deriv (deriv φ) x + ℓ * (ℓ - 1) / Real.cos x ^ 2 * φ x
      = -deriv (deriv φ) x - ℓ * (1 / Real.cos x ^ 2) * φ x +
          ℓ ^ 2 * (Real.tan x ^ 2 + 1) * φ x := by rw [htan]; ring
    _ = _ := by ring

/-- Left factorization `\ref{tpt}`: `H_{ℓ+1} φ = A_ℓ^- (A_ℓ^+ φ) + ℓ² φ` on `tptInterval`. -/
theorem tptOp_add_one_eq_tptAMinus_tptAPlus (ℓ : ℝ) {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ tptInterval)
    (hφ : ContDiffAt ℝ 2 φ x) :
    tptOp (ℓ + 1) φ x = tptAMinus ℓ (tptAPlus ℓ φ) x + ℓ ^ 2 * φ x := by
  have hd := (hasDerivAt_tptAPlus ℓ hx hφ).deriv
  have htan := tan_sq_add_one (cos_ne_zero_of_mem_tptInterval hx)
  simp only [tptOp_apply, tptAMinus_apply, tptAPlus_apply, hd]
  calc -deriv (deriv φ) x + (ℓ + 1) * (ℓ + 1 - 1) / Real.cos x ^ 2 * φ x
      = -deriv (deriv φ) x + ℓ * (1 / Real.cos x ^ 2) * φ x +
          ℓ ^ 2 * (Real.tan x ^ 2 + 1) * φ x := by rw [htan]; ring
    _ = _ := by ring

private lemma contDiffAt_tan {x : ℝ} (hx : x ∈ tptInterval) (n : ℕ∞ω) :
    ContDiffAt ℝ n Real.tan x := by
  have hdiv : ContDiffAt ℝ n (fun t ↦ Real.sin t / Real.cos t) x :=
    Real.contDiff_sin.contDiffAt.div Real.contDiff_cos.contDiffAt
      (cos_ne_zero_of_mem_tptInterval hx)
  exact hdiv.congr_of_eventuallyEq (Eventually.of_forall Real.tan_eq_sin_div_cos)

private lemma tptAPlus_congr {ℓ : ℝ} {φ₁ φ₂ : ℝ → ℝ} {x : ℝ} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    tptAPlus ℓ φ₁ x = tptAPlus ℓ φ₂ x := by
  simp only [tptAPlus_apply, h.eq_of_nhds, h.deriv_eq]

private lemma tptAMinus_congr {ℓ : ℝ} {φ₁ φ₂ : ℝ → ℝ} {x : ℝ} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    tptAMinus ℓ φ₁ x = tptAMinus ℓ φ₂ x := by
  simp only [tptAMinus_apply, h.eq_of_nhds, h.deriv_eq]

/-- Pointwise intertwining `\ref{intt}`: `A_ℓ^+ (H_{ℓ+1} φ) = H_ℓ (A_ℓ^+ φ)` on `tptInterval`. -/
theorem tptAPlus_tptOp_succ (ℓ : ℝ) {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ tptInterval)
    (hφ : ContDiffAt ℝ 3 φ x) :
    tptAPlus ℓ (tptOp (ℓ + 1) φ) x = tptOp ℓ (tptAPlus ℓ φ) x := by
  have hev : tptOp (ℓ + 1) φ =ᶠ[𝓝 x] fun t ↦ tptAMinus ℓ (tptAPlus ℓ φ) t + ℓ ^ 2 * φ t := by
    filter_upwards [isOpen_tptInterval.mem_nhds hx, hφ.eventually (by norm_num)] with t ht ht3
    exact tptOp_add_one_eq_tptAMinus_tptAPlus ℓ ht (ht3.of_le (by norm_num))
  have hAp2 : ContDiffAt ℝ 2 (tptAPlus ℓ φ) x := by
    rw [tptAPlus_def]
    exact (hφ.derivWithin (m := 2) (by norm_num)).neg.add
      ((contDiffAt_const.mul (contDiffAt_tan hx 2)).mul (hφ.of_le (by norm_num)))
  have hAm1 : ContDiffAt ℝ 1 (tptAMinus ℓ (tptAPlus ℓ φ)) x := by
    rw [tptAMinus_def]
    exact (hAp2.derivWithin (m := 1) (by norm_num)).add
      ((contDiffAt_const.mul (contDiffAt_tan hx 1)).mul (hAp2.of_le (by norm_num)))
  rw [tptAPlus_congr hev, tptOp_eq_tptAPlus_tptAMinus ℓ hx hAp2]
  simp only [tptAPlus_apply]
  rw [deriv_fun_add (hAm1.differentiableAt (by norm_num))
      ((hφ.differentiableAt (by norm_num)).const_mul _), deriv_const_mul_field]
  ring

/-- Pointwise intertwining `\ref{intt}`: `H_{ℓ+1} (A_ℓ^- φ) = A_ℓ^- (H_ℓ φ)` on `tptInterval`. -/
theorem tptOp_succ_tptAMinus (ℓ : ℝ) {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ tptInterval)
    (hφ : ContDiffAt ℝ 3 φ x) :
    tptOp (ℓ + 1) (tptAMinus ℓ φ) x = tptAMinus ℓ (tptOp ℓ φ) x := by
  have hev : tptOp ℓ φ =ᶠ[𝓝 x] fun t ↦ tptAPlus ℓ (tptAMinus ℓ φ) t + ℓ ^ 2 * φ t := by
    filter_upwards [isOpen_tptInterval.mem_nhds hx, hφ.eventually (by norm_num)] with t ht ht3
    exact tptOp_eq_tptAPlus_tptAMinus ℓ ht (ht3.of_le (by norm_num))
  have hAm2 : ContDiffAt ℝ 2 (tptAMinus ℓ φ) x := by
    rw [tptAMinus_def]
    exact (hφ.derivWithin (m := 2) (by norm_num)).add
      ((contDiffAt_const.mul (contDiffAt_tan hx 2)).mul (hφ.of_le (by norm_num)))
  have hAp1 : ContDiffAt ℝ 1 (tptAPlus ℓ (tptAMinus ℓ φ)) x := by
    rw [tptAPlus_def]
    exact (hAm2.derivWithin (m := 1) (by norm_num)).neg.add
      ((contDiffAt_const.mul (contDiffAt_tan hx 1)).mul (hAm2.of_le (by norm_num)))
  rw [tptAMinus_congr hev, tptOp_add_one_eq_tptAMinus_tptAPlus ℓ hx hAm2]
  simp only [tptAMinus_apply]
  rw [deriv_fun_add (hAp1.differentiableAt (by norm_num))
      ((hφ.differentiableAt (by norm_num)).const_mul _), deriv_const_mul_field]
  ring

/-- Ground-state annihilation `A_ℓ^- (cos^ℓ) = 0` on `tptInterval`. -/
theorem tptAMinus_cos_pow (ℓ : ℕ) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAMinus (ℓ : ℝ) (fun t ↦ Real.cos t ^ ℓ) x = 0 := by
  have hd : deriv (fun t ↦ Real.cos t ^ ℓ) x =
      (ℓ : ℝ) * Real.cos x ^ (ℓ - 1) * (-Real.sin x) := by
    convert ((Real.hasDerivAt_cos x).pow ℓ).deriv using 1
  rw [tptAMinus_apply, hd]
  cases ℓ with
  | zero => simp
  | succ k =>
    have hcos := cos_ne_zero_of_mem_tptInterval hx
    rw [Nat.add_sub_cancel, Real.tan_eq_sin_div_cos, pow_succ]
    field_simp [hcos]; ring

/-- Ground-state eigenvalue equation `H_ℓ (cos^ℓ) = ℓ² cos^ℓ` on `tptInterval`. -/
theorem tptOp_cos_pow (ℓ : ℕ) {x : ℝ} (hx : x ∈ tptInterval) :
    tptOp (ℓ : ℝ) (fun t ↦ Real.cos t ^ ℓ) x = (ℓ : ℝ) ^ 2 * Real.cos x ^ ℓ := by
  have h2 : ContDiffAt ℝ 2 (fun t ↦ Real.cos t ^ ℓ) x := (Real.contDiff_cos.pow ℓ).contDiffAt
  have hev : tptAMinus (ℓ : ℝ) (fun t ↦ Real.cos t ^ ℓ) =ᶠ[𝓝 x] 0 :=
    eventually_of_mem (isOpen_tptInterval.mem_nhds hx) fun t ht ↦ tptAMinus_cos_pow ℓ ht
  rw [tptOp_eq_tptAPlus_tptAMinus (ℓ : ℝ) hx h2, tptAPlus_congr hev]
  simp

/-! ### 2. `SmoothTPT` Carrier and `IncreasingHierarchy` Instantiation -/

/-- Complex-valued smooth functions on `tptInterval` extended by `0` outside `tptInterval`. -/
structure SmoothTPT where
  /-- Underlying function `ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Smoothness (`C^∞`) on `tptInterval`. -/
  contDiffOn' : ContDiffOn ℝ ∞ toFun tptInterval
  /-- Vanishing outside `tptInterval`. -/
  eq_zero_of_notMem' : ∀ x, x ∉ tptInterval → toFun x = 0

instance : FunLike SmoothTPT ℝ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for `SmoothTPT`. -/
@[ext]
theorem SmoothTPT.ext {f g : SmoothTPT} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `SmoothTPT` functions are `C^∞` on `tptInterval`. -/
theorem SmoothTPT.contDiffOn (f : SmoothTPT) : ContDiffOn ℝ ∞ (⇑f) tptInterval :=
  f.contDiffOn'

/-- `SmoothTPT` functions vanish outside `tptInterval`. -/
theorem SmoothTPT.eq_zero_of_notMem (f : SmoothTPT) {x : ℝ} (hx : x ∉ tptInterval) : f x = 0 :=
  f.eq_zero_of_notMem' x hx

instance : AddCommGroup SmoothTPT where
  zero := ⟨0, contDiffOn_const, fun _ _ ↦ rfl⟩
  add f g := ⟨fun x ↦ f x + g x, f.contDiffOn.add g.contDiffOn,
    fun x hx ↦ by simp [f.eq_zero_of_notMem hx, g.eq_zero_of_notMem hx]⟩
  neg f := ⟨fun x ↦ -f x, f.contDiffOn.neg, fun x hx ↦ by simp [f.eq_zero_of_notMem hx]⟩
  sub f g := ⟨fun x ↦ f x - g x, f.contDiffOn.sub g.contDiffOn,
    fun x hx ↦ by simp [f.eq_zero_of_notMem hx, g.eq_zero_of_notMem hx]⟩
  nsmul n f := ⟨fun x ↦ (n : ℂ) * f x, contDiffOn_const.mul f.contDiffOn,
    fun x hx ↦ by simp [f.eq_zero_of_notMem hx]⟩
  zsmul z f := ⟨fun x ↦ (z : ℂ) * f x, contDiffOn_const.mul f.contDiffOn,
    fun x hx ↦ by simp [f.eq_zero_of_notMem hx]⟩
  add_assoc f g h := by ext x; exact add_assoc (f x) (g x) (h x)
  zero_add f := by ext x; exact zero_add (f x)
  add_zero f := by ext x; exact add_zero (f x)
  neg_add_cancel f := by ext x; exact neg_add_cancel (f x)
  add_comm f g := by ext x; exact add_comm (f x) (g x)
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg (f x) (g x)
  nsmul_zero f := by ext x; change ((0 : ℕ) : ℂ) * f x = (0 : ℂ); simp
  nsmul_succ n f := by
    ext x; change ((n + 1 : ℕ) : ℂ) * f x = ((n : ℂ) * f x + f x)
    push_cast; ring
  zsmul_zero' f := by ext x; change ((0 : ℤ) : ℂ) * f x = (0 : ℂ); simp
  zsmul_succ' n f := by
    ext x; change (((n.succ : ℕ) : ℤ) : ℂ) * f x = (((n : ℤ) : ℂ) * f x + f x)
    push_cast; ring
  zsmul_neg' n f := by
    ext x; change ((Int.negSucc n : ℤ) : ℂ) * f x = -(((n + 1 : ℕ) : ℂ) * f x)
    push_cast; ring

instance : Module ℂ SmoothTPT where
  smul c f := ⟨fun x ↦ c * f x, contDiffOn_const.mul f.contDiffOn,
    fun x hx ↦ by simp [f.eq_zero_of_notMem hx]⟩
  one_smul f := by ext x; change (1 : ℂ) * f x = f x; exact one_mul (f x)
  mul_smul a b f := by ext x; change (a * b) * f x = a * (b * f x); exact mul_assoc a b (f x)
  smul_zero c := by ext x; change c * (0 : ℂ) = 0; exact mul_zero c
  smul_add c f g := by ext x; change c * (f x + g x) = c * f x + c * g x; exact mul_add c _ _
  add_smul a b f := by ext x; change (a + b) * f x = a * f x + b * f x; exact add_mul a b (f x)
  zero_smul f := by ext x; change (0 : ℂ) * f x = 0; exact zero_mul (f x)

@[simp] theorem SmoothTPT.zero_apply (x : ℝ) : (0 : SmoothTPT) x = 0 := rfl
@[simp] theorem SmoothTPT.add_apply (f g : SmoothTPT) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] theorem SmoothTPT.neg_apply (f : SmoothTPT) (x : ℝ) : (-f) x = -f x := rfl
@[simp] theorem SmoothTPT.sub_apply (f g : SmoothTPT) (x : ℝ) : (f - g) x = f x - g x := rfl
@[simp] theorem SmoothTPT.smul_apply (c : ℂ) (f : SmoothTPT) (x : ℝ) :
    (c • f) x = c * f x := rfl

private lemma contDiffOn_tanC :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ (Real.tan x : ℂ)) tptInterval :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn fun _ hx ↦ (contDiffAt_tan hx ∞).contDiffWithinAt

private lemma contDiffOn_potentialC (j : ℤ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ((tptPotential (j : ℝ) x : ℝ) : ℂ)) tptInterval := by
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn fun x hx ↦ ?_
  have hcos : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 (cos_ne_zero_of_mem_tptInterval hx)
  exact (contDiffAt_const.div (Real.contDiff_cos.pow 2).contDiffAt hcos).contDiffWithinAt

private lemma SmoothTPT.contDiffAt {f : SmoothTPT} {x : ℝ} (hx : x ∈ tptInterval) :
    ContDiffAt ℝ ∞ (⇑f) x :=
  f.contDiffOn.contDiffAt (isOpen_tptInterval.mem_nhds hx)

private lemma SmoothTPT.contDiffOn_deriv (f : SmoothTPT) :
    ContDiffOn ℝ ∞ (deriv ⇑f) tptInterval :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_tptInterval).mp f.contDiffOn).2

private lemma SmoothTPT.differentiableAt {f : SmoothTPT} {x : ℝ} (hx : x ∈ tptInterval) :
    DifferentiableAt ℝ (⇑f) x :=
  (f.contDiffAt hx).differentiableAt (by norm_num)

private lemma SmoothTPT.differentiableAt_deriv {f : SmoothTPT} {x : ℝ} (hx : x ∈ tptInterval) :
    DifferentiableAt ℝ (deriv ⇑f) x :=
  (f.contDiffOn_deriv.contDiffAt (isOpen_tptInterval.mem_nhds hx)).differentiableAt (by norm_num)

private lemma SmoothTPT.deriv_add {f g : SmoothTPT} {x : ℝ} (hx : x ∈ tptInterval) :
    deriv ⇑(f + g) x = deriv ⇑f x + deriv ⇑g x := by
  have hev : (⇑(f + g)) =ᶠ[𝓝 x] fun t ↦ f t + g t := Eventually.of_forall fun _ ↦ rfl
  rw [hev.deriv_eq, deriv_fun_add (f.differentiableAt hx) (g.differentiableAt hx)]

private lemma SmoothTPT.deriv_smul {c : ℂ} {f : SmoothTPT} {x : ℝ} (hx : x ∈ tptInterval) :
    deriv ⇑(c • f) x = c * deriv ⇑f x := by
  have hev : (⇑(c • f)) =ᶠ[𝓝 x] fun t ↦ c * f t := Eventually.of_forall fun _ ↦ rfl
  rw [hev.deriv_eq, deriv_const_mul c (f.differentiableAt hx)]

private lemma SmoothTPT.deriv_deriv_add {f g : SmoothTPT} {x : ℝ} (hx : x ∈ tptInterval) :
    deriv (deriv ⇑(f + g)) x = deriv (deriv ⇑f) x + deriv (deriv ⇑g) x := by
  have hev : deriv ⇑(f + g) =ᶠ[𝓝 x] fun t ↦ deriv ⇑f t + deriv ⇑g t :=
    eventually_of_mem (isOpen_tptInterval.mem_nhds hx) fun _ ht ↦ SmoothTPT.deriv_add ht
  rw [hev.deriv_eq, deriv_fun_add (f.differentiableAt_deriv hx) (g.differentiableAt_deriv hx)]

private lemma SmoothTPT.deriv_deriv_smul {c : ℂ} {f : SmoothTPT} {x : ℝ} (hx : x ∈ tptInterval) :
    deriv (deriv ⇑(c • f)) x = c * deriv (deriv ⇑f) x := by
  have hev : deriv ⇑(c • f) =ᶠ[𝓝 x] fun t ↦ c * deriv ⇑f t :=
    eventually_of_mem (isOpen_tptInterval.mem_nhds hx) fun _ ht ↦ SmoothTPT.deriv_smul ht
  rw [hev.deriv_eq, deriv_const_mul c (f.differentiableAt_deriv hx)]

private lemma smoothTPT_mk_apply (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f tptInterval)
    (h0 : ∀ x, x ∉ tptInterval → f x = 0) (x : ℝ) :
    ({ toFun := f, contDiffOn' := hf, eq_zero_of_notMem' := h0 } : SmoothTPT) x = f x := rfl

/-- Smooth trigonometric Pöschl–Teller Hamiltonian `H_j : SmoothTPT →ₗ[ℂ] SmoothTPT`. -/
noncomputable def tptOpSmooth (j : ℤ) : SmoothTPT →ₗ[ℂ] SmoothTPT where
  toFun f := ⟨tptInterval.indicator (fun x ↦
      -deriv (deriv ⇑f) x + ((tptPotential (j : ℝ) x : ℝ) : ℂ) * f x),
    ((f.contDiffOn_deriv.deriv_of_isOpen isOpen_tptInterval (by norm_num)).neg.add
      ((contDiffOn_potentialC j).mul f.contDiffOn)).congr fun _ hx ↦ indicator_of_mem hx _,
    fun _ hx ↦ indicator_of_notMem hx _⟩
  map_add' f g := by
    ext x; simp only [SmoothTPT.add_apply, smoothTPT_mk_apply]
    by_cases hx : x ∈ tptInterval
    · simp only [indicator_of_mem hx, SmoothTPT.deriv_deriv_add hx]; ring
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    ext x; simp only [SmoothTPT.smul_apply, RingHom.id_apply, smoothTPT_mk_apply]
    by_cases hx : x ∈ tptInterval
    · simp only [indicator_of_mem hx, SmoothTPT.deriv_deriv_smul hx]; ring
    · simp only [indicator_of_notMem hx, mul_zero]

/-- Defining equality for `tptOpSmooth`. -/
theorem tptOpSmooth_def (j : ℤ) (f : SmoothTPT) (x : ℝ) :
    tptOpSmooth j f x =
      tptInterval.indicator (fun t ↦
        -deriv (deriv ⇑f) t + ((tptPotential (j : ℝ) t : ℝ) : ℂ) * f t) x :=
  congrArg (fun L : SmoothTPT →ₗ[ℂ] SmoothTPT ↦ L f x) (tptOpSmooth.eq_1 j)

/-- Pointwise evaluation of `tptOpSmooth` on `tptInterval`. -/
@[simp]
theorem tptOpSmooth_apply (j : ℤ) (f : SmoothTPT) {x : ℝ} (hx : x ∈ tptInterval) :
    tptOpSmooth j f x =
      -deriv (deriv ⇑f) x + ((tptPotential (j : ℝ) x : ℝ) : ℂ) * f x := by
  rw [tptOpSmooth_def, indicator_of_mem hx]

/-- Pointwise evaluation of `tptOpSmooth` outside `tptInterval`. -/
@[simp]
theorem tptOpSmooth_apply_of_notMem (j : ℤ) (f : SmoothTPT) {x : ℝ} (hx : x ∉ tptInterval) :
    tptOpSmooth j f x = 0 := by
  rw [tptOpSmooth_def, indicator_of_notMem hx]

/-- Smooth creation operator `A_j^+ : SmoothTPT →ₗ[ℂ] SmoothTPT`. -/
noncomputable def tptAPlusSmooth (j : ℤ) : SmoothTPT →ₗ[ℂ] SmoothTPT where
  toFun f := ⟨tptInterval.indicator (fun x ↦
      -deriv ⇑f x + (j : ℂ) * (Real.tan x : ℂ) * f x),
    (f.contDiffOn_deriv.neg.add
      ((contDiffOn_tanC.const_smul (j : ℂ)).mul f.contDiffOn)).congr
      fun _ hx ↦ indicator_of_mem hx _,
    fun _ hx ↦ indicator_of_notMem hx _⟩
  map_add' f g := by
    ext x; simp only [SmoothTPT.add_apply, smoothTPT_mk_apply]
    by_cases hx : x ∈ tptInterval
    · simp only [indicator_of_mem hx, SmoothTPT.deriv_add hx]; ring
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    ext x; simp only [SmoothTPT.smul_apply, RingHom.id_apply, smoothTPT_mk_apply]
    by_cases hx : x ∈ tptInterval
    · simp only [indicator_of_mem hx, SmoothTPT.deriv_smul hx]; ring
    · simp only [indicator_of_notMem hx, mul_zero]

/-- Defining equality for `tptAPlusSmooth`. -/
theorem tptAPlusSmooth_def (j : ℤ) (f : SmoothTPT) (x : ℝ) :
    tptAPlusSmooth j f x =
      tptInterval.indicator (fun t ↦ -deriv ⇑f t + (j : ℂ) * (Real.tan t : ℂ) * f t) x :=
  congrArg (fun L : SmoothTPT →ₗ[ℂ] SmoothTPT ↦ L f x) (tptAPlusSmooth.eq_1 j)

/-- Pointwise evaluation of `tptAPlusSmooth` on `tptInterval`. -/
@[simp]
theorem tptAPlusSmooth_apply (j : ℤ) (f : SmoothTPT) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAPlusSmooth j f x = -deriv ⇑f x + (j : ℂ) * (Real.tan x : ℂ) * f x := by
  rw [tptAPlusSmooth_def, indicator_of_mem hx]

/-- Pointwise evaluation of `tptAPlusSmooth` outside `tptInterval`. -/
@[simp]
theorem tptAPlusSmooth_apply_of_notMem (j : ℤ) (f : SmoothTPT) {x : ℝ} (hx : x ∉ tptInterval) :
    tptAPlusSmooth j f x = 0 := by
  rw [tptAPlusSmooth_def, indicator_of_notMem hx]

/-- Smooth annihilation operator `A_j^- : SmoothTPT →ₗ[ℂ] SmoothTPT`. -/
noncomputable def tptAMinusSmooth (j : ℤ) : SmoothTPT →ₗ[ℂ] SmoothTPT where
  toFun f := ⟨tptInterval.indicator (fun x ↦
      deriv ⇑f x + (j : ℂ) * (Real.tan x : ℂ) * f x),
    (f.contDiffOn_deriv.add
      ((contDiffOn_tanC.const_smul (j : ℂ)).mul f.contDiffOn)).congr
      fun _ hx ↦ indicator_of_mem hx _,
    fun _ hx ↦ indicator_of_notMem hx _⟩
  map_add' f g := by
    ext x; simp only [SmoothTPT.add_apply, smoothTPT_mk_apply]
    by_cases hx : x ∈ tptInterval
    · simp only [indicator_of_mem hx, SmoothTPT.deriv_add hx]; ring
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    ext x; simp only [SmoothTPT.smul_apply, RingHom.id_apply, smoothTPT_mk_apply]
    by_cases hx : x ∈ tptInterval
    · simp only [indicator_of_mem hx, SmoothTPT.deriv_smul hx]; ring
    · simp only [indicator_of_notMem hx, mul_zero]

/-- Defining equality for `tptAMinusSmooth`. -/
theorem tptAMinusSmooth_def (j : ℤ) (f : SmoothTPT) (x : ℝ) :
    tptAMinusSmooth j f x =
      tptInterval.indicator (fun t ↦ deriv ⇑f t + (j : ℂ) * (Real.tan t : ℂ) * f t) x :=
  congrArg (fun L : SmoothTPT →ₗ[ℂ] SmoothTPT ↦ L f x) (tptAMinusSmooth.eq_1 j)

/-- Pointwise evaluation of `tptAMinusSmooth` on `tptInterval`. -/
@[simp]
theorem tptAMinusSmooth_apply (j : ℤ) (f : SmoothTPT) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAMinusSmooth j f x = deriv ⇑f x + (j : ℂ) * (Real.tan x : ℂ) * f x := by
  rw [tptAMinusSmooth_def, indicator_of_mem hx]

/-- Pointwise evaluation of `tptAMinusSmooth` outside `tptInterval`. -/
@[simp]
theorem tptAMinusSmooth_apply_of_notMem (j : ℤ) (f : SmoothTPT) {x : ℝ} (hx : x ∉ tptInterval) :
    tptAMinusSmooth j f x = 0 := by
  rw [tptAMinusSmooth_def, indicator_of_notMem hx]

private lemma deriv_ofReal_eq {f : SmoothTPT} {φ : ℝ → ℝ}
    (h : ∀ y ∈ tptInterval, f y = (φ y : ℂ)) {x : ℝ} (hx : x ∈ tptInterval) :
    deriv ⇑f x = ((deriv φ x : ℝ) : ℂ) := by
  have hev : (⇑f) =ᶠ[𝓝 x] fun t ↦ (φ t : ℂ) :=
    eventually_of_mem (isOpen_tptInterval.mem_nhds hx) h
  have hf2 : ContDiffAt ℝ 2 (fun t ↦ (φ t : ℂ)) x :=
    ((f.contDiffAt hx).of_le (by norm_num)).congr_of_eventuallyEq hev.symm
  have hφ2 : ContDiffAt ℝ 2 φ x := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.contDiff.contDiffAt.comp x hf2
  rw [hev.deriv_eq]
  exact (hφ2.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.deriv

/-- Matching of `tptOpSmooth` with `tptOp` on real-valued functions on `tptInterval`. -/
theorem tptOpSmooth_ofReal (j : ℤ) {f : SmoothTPT} {φ : ℝ → ℝ}
    (h : ∀ x ∈ tptInterval, f x = (φ x : ℂ)) {x : ℝ} (hx : x ∈ tptInterval) :
    tptOpSmooth j f x = (tptOp (j : ℝ) φ x : ℂ) := by
  have hev : (⇑f) =ᶠ[𝓝 x] fun t ↦ (φ t : ℂ) :=
    eventually_of_mem (isOpen_tptInterval.mem_nhds hx) h
  have hdev : deriv ⇑f =ᶠ[𝓝 x] fun t ↦ ((deriv φ t : ℝ) : ℂ) :=
    eventually_of_mem (isOpen_tptInterval.mem_nhds hx) fun y hy ↦ deriv_ofReal_eq h hy
  have hf2 : ContDiffAt ℝ 2 (fun t ↦ (φ t : ℂ)) x :=
    ((f.contDiffAt hx).of_le (by norm_num)).congr_of_eventuallyEq hev.symm
  have hφ2 : ContDiffAt ℝ 2 φ x := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.contDiff.contDiffAt.comp x hf2
  have hdd : deriv (deriv ⇑f) x = ((deriv (deriv φ) x : ℝ) : ℂ) := by
    rw [hdev.deriv_eq]
    exact (contDiffAt_two_parts hφ2).2.hasDerivAt.ofReal_comp.deriv
  rw [tptOpSmooth_apply j f hx, hdd, h x hx, tptOp_apply, tptPotential_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_intCast]

/-- Matching of `tptAPlusSmooth` with `tptAPlus` on real-valued functions on `tptInterval`. -/
theorem tptAPlusSmooth_ofReal (j : ℤ) {f : SmoothTPT} {φ : ℝ → ℝ}
    (h : ∀ x ∈ tptInterval, f x = (φ x : ℂ)) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAPlusSmooth j f x = (tptAPlus (j : ℝ) φ x : ℂ) := by
  rw [tptAPlusSmooth_apply j f hx, deriv_ofReal_eq h hx, h x hx, tptAPlus_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast]

/-- Matching of `tptAMinusSmooth` with `tptAMinus` on real-valued functions on `tptInterval`. -/
theorem tptAMinusSmooth_ofReal (j : ℤ) {f : SmoothTPT} {φ : ℝ → ℝ}
    (h : ∀ x ∈ tptInterval, f x = (φ x : ℂ)) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAMinusSmooth j f x = (tptAMinus (j : ℝ) φ x : ℂ) := by
  rw [tptAMinusSmooth_apply j f hx, deriv_ofReal_eq h hx, h x hx, tptAMinus_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]

private lemma hasDerivAt_tanC {x : ℝ} (hx : x ∈ tptInterval) :
    HasDerivAt (fun t : ℝ ↦ (Real.tan t : ℂ)) ((1 / Real.cos x ^ 2 : ℝ) : ℂ) x :=
  (Real.hasDerivAt_tan (cos_ne_zero_of_mem_tptInterval hx)).ofReal_comp

private lemma tptSmooth_factor_right (j : ℤ) (f : SmoothTPT) :
    tptOpSmooth j f =
      tptAPlusSmooth j (tptAMinusSmooth j f) + (((j : ℝ) ^ 2 : ℝ) : ℂ) • f := by
  ext x; by_cases hx : x ∈ tptInterval
  · have hev : ⇑(tptAMinusSmooth j f) =ᶠ[𝓝 x]
        fun t ↦ deriv ⇑f t + (j : ℂ) * (Real.tan t : ℂ) * f t :=
      eventually_of_mem (isOpen_tptInterval.mem_nhds hx) fun t ht ↦ tptAMinusSmooth_apply j f ht
    obtain ⟨hfd, hfdd⟩ := contDiffAt_two_parts ((f.contDiffAt hx).of_le (by norm_num))
    have hder : HasDerivAt (fun t ↦ deriv ⇑f t + (j : ℂ) * (Real.tan t : ℂ) * f t)
        (deriv (deriv ⇑f) x + (j : ℂ) * ((1 / Real.cos x ^ 2 : ℝ) : ℂ) * f x +
          (j : ℂ) * (Real.tan x : ℂ) * deriv ⇑f x) x := by
      convert hfdd.hasDerivAt.add (((hasDerivAt_tanC hx).const_mul (j : ℂ)).mul hfd.hasDerivAt)
        using 1
      ring
    have htanC : ((1 / Real.cos x ^ 2 : ℝ) : ℂ) = (Real.tan x : ℂ) ^ 2 + 1 := by
      rw [← tan_sq_add_one (cos_ne_zero_of_mem_tptInterval hx)]
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one]
    have hpot : ((tptPotential (j : ℝ) x : ℝ) : ℂ) =
        (j : ℂ) * ((j : ℂ) - 1) * ((Real.tan x : ℂ) ^ 2 + 1) := by
      have hr : tptPotential (j : ℝ) x = (j : ℝ) * ((j : ℝ) - 1) * (Real.tan x ^ 2 + 1) := by
        rw [tptPotential_apply, tan_sq_add_one (cos_ne_zero_of_mem_tptInterval hx)]; ring
      rw [hr]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_intCast]
    simp only [SmoothTPT.add_apply, SmoothTPT.smul_apply, tptOpSmooth_apply j f hx,
      tptAPlusSmooth_apply j (tptAMinusSmooth j f) hx, hev.eq_of_nhds, hev.deriv_eq, hder.deriv]
    rw [hpot, htanC]
    simp only [Complex.ofReal_pow, Complex.ofReal_intCast]
    ring
  · simp [hx, f.eq_zero_of_notMem hx]

private lemma tptSmooth_factor_left (j : ℤ) (f : SmoothTPT) :
    tptOpSmooth (j + 1) f =
      tptAMinusSmooth j (tptAPlusSmooth j f) + (((j : ℝ) ^ 2 : ℝ) : ℂ) • f := by
  ext x; by_cases hx : x ∈ tptInterval
  · have hev : ⇑(tptAPlusSmooth j f) =ᶠ[𝓝 x]
        fun t ↦ -deriv ⇑f t + (j : ℂ) * (Real.tan t : ℂ) * f t :=
      eventually_of_mem (isOpen_tptInterval.mem_nhds hx) fun t ht ↦ tptAPlusSmooth_apply j f ht
    obtain ⟨hfd, hfdd⟩ := contDiffAt_two_parts ((f.contDiffAt hx).of_le (by norm_num))
    have hder : HasDerivAt (fun t ↦ -deriv ⇑f t + (j : ℂ) * (Real.tan t : ℂ) * f t)
        (-deriv (deriv ⇑f) x + (j : ℂ) * ((1 / Real.cos x ^ 2 : ℝ) : ℂ) * f x +
          (j : ℂ) * (Real.tan x : ℂ) * deriv ⇑f x) x := by
      convert hfdd.hasDerivAt.neg.add
        (((hasDerivAt_tanC hx).const_mul (j : ℂ)).mul hfd.hasDerivAt) using 1
      ring
    have htanC : ((1 / Real.cos x ^ 2 : ℝ) : ℂ) = (Real.tan x : ℂ) ^ 2 + 1 := by
      rw [← tan_sq_add_one (cos_ne_zero_of_mem_tptInterval hx)]
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one]
    have hpot : ((tptPotential ((j + 1 : ℤ) : ℝ) x : ℝ) : ℂ) =
        ((j : ℂ) + 1) * ((j : ℂ) + 1 - 1) * ((Real.tan x : ℂ) ^ 2 + 1) := by
      have hr : tptPotential ((j + 1 : ℤ) : ℝ) x =
          ((j : ℝ) + 1) * ((j : ℝ) + 1 - 1) * (Real.tan x ^ 2 + 1) := by
        rw [tptPotential_apply, tan_sq_add_one (cos_ne_zero_of_mem_tptInterval hx)]
        push_cast; ring
      rw [hr]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_intCast]
    simp only [SmoothTPT.add_apply, SmoothTPT.smul_apply, tptOpSmooth_apply (j + 1) f hx,
      tptAMinusSmooth_apply j (tptAPlusSmooth j f) hx, hev.eq_of_nhds, hev.deriv_eq, hder.deriv]
    rw [hpot, htanC]
    simp only [Complex.ofReal_pow, Complex.ofReal_intCast]
    ring
  · simp [hx, f.eq_zero_of_notMem hx]

/-- Instantiation of `IncreasingHierarchy` for the trigonometric Pöschl–Teller operators on
`SmoothTPT` with `lam j = (j : ℝ) ^ 2`. -/
noncomputable def tptHierarchy : IncreasingHierarchy (fun _ : ℤ ↦ SmoothTPT) where
  H := tptOpSmooth
  Ap := tptAPlusSmooth
  Am := tptAMinusSmooth
  lam j := (j : ℝ) ^ 2
  factor_right j := LinearMap.ext fun f ↦ by
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact tptSmooth_factor_right j f
  factor_left j := LinearMap.ext fun f ↦ by
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact tptSmooth_factor_left j f

/-- Defining components of `tptHierarchy`. -/
theorem tptHierarchy_def :
    tptHierarchy.H = tptOpSmooth ∧ tptHierarchy.Ap = tptAPlusSmooth ∧
      tptHierarchy.Am = tptAMinusSmooth ∧ tptHierarchy.lam = fun j : ℤ ↦ (j : ℝ) ^ 2 := by
  rw [tptHierarchy.eq_1]; exact ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem tptHierarchy_H (j : ℤ) : tptHierarchy.H j = tptOpSmooth j :=
  congrFun tptHierarchy_def.1 j
@[simp] theorem tptHierarchy_Ap (j : ℤ) : tptHierarchy.Ap j = tptAPlusSmooth j :=
  congrFun tptHierarchy_def.2.1 j
@[simp] theorem tptHierarchy_Am (j : ℤ) : tptHierarchy.Am j = tptAMinusSmooth j :=
  congrFun tptHierarchy_def.2.2.1 j
@[simp] theorem tptHierarchy_lam (j : ℤ) : tptHierarchy.lam j = (j : ℝ) ^ 2 :=
  congrFun tptHierarchy_def.2.2.2 j

/-! ### 3. Concrete `L²(-π/2, π/2)` Orthonormal Eigenstates `ψ_ℓ^n` -/

/-- Restricted Lebesgue measure on `tptInterval = (-π/2, π/2)`. -/
noncomputable def tptMeasure : Measure ℝ :=
  volume.restrict tptInterval

/-- Defining equality for `tptMeasure`. -/
theorem tptMeasure_def : tptMeasure = volume.restrict tptInterval :=
  tptMeasure.eq_1

private lemma isFiniteMeasure_tptMeasure : IsFiniteMeasure tptMeasure := by
  refine ⟨?_⟩
  rw [tptMeasure_def, Measure.restrict_apply_univ, tptInterval_def]
  exact measure_Ioo_lt_top

/-- Ground-state normalization constant `(∫_{-π/2}^{π/2} cos^{2ℓ} x dx)^{-1/2}`. -/
noncomputable def tptGroundNormConst (ℓ : ℕ) : ℝ :=
  (Real.sqrt (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x ^ (2 * ℓ)))⁻¹

/-- Defining equality for `tptGroundNormConst`. -/
theorem tptGroundNormConst_def :
    tptGroundNormConst = fun ℓ ↦
      (Real.sqrt (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x ^ (2 * ℓ)))⁻¹ := by
  funext ℓ; exact tptGroundNormConst.eq_1 ℓ

/-- Evaluation of `tptGroundNormConst`. -/
@[simp]
theorem tptGroundNormConst_apply (ℓ : ℕ) :
    tptGroundNormConst ℓ =
      (Real.sqrt (∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x ^ (2 * ℓ)))⁻¹ :=
  tptGroundNormConst.eq_1 ℓ

private lemma integral_cos_pow_two_mul_pos (ℓ : ℕ) :
    0 < ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x ^ (2 * ℓ) := by
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    ((Real.continuous_cos.pow (2 * ℓ)).continuousOn)
    (fun x _ ↦ by rw [mul_comm 2 ℓ, pow_mul]; exact sq_nonneg _) ?_
  exact ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩

/-- Positivity of `tptGroundNormConst ℓ`. -/
theorem tptGroundNormConst_pos (ℓ : ℕ) : 0 < tptGroundNormConst ℓ := by
  rw [tptGroundNormConst_apply]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (integral_cos_pow_two_mul_pos ℓ))

/-- Polynomial ladder `P_ℓ^n(s)` such that `ψ_ℓ^n(x) = cos^ℓ x · P_ℓ^n(sin x)`. -/
noncomputable def tptPoly (ℓ : ℕ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.C (tptGroundNormConst ℓ)
  | n + 1 =>
    Polynomial.C ((Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2))⁻¹) *
      (Polynomial.C (2 * (ℓ : ℝ) + 1) * Polynomial.X * tptPoly (ℓ + 1) n -
        (1 - Polynomial.X ^ 2) * Polynomial.derivative (tptPoly (ℓ + 1) n))

/-- Defining equality for `tptPoly`. -/
theorem tptPoly_def (ℓ n : ℕ) :
    tptPoly ℓ n = match n with
      | 0 => Polynomial.C (tptGroundNormConst ℓ)
      | n + 1 =>
        Polynomial.C ((Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2))⁻¹) *
          (Polynomial.C (2 * (ℓ : ℝ) + 1) * Polynomial.X * tptPoly (ℓ + 1) n -
            (1 - Polynomial.X ^ 2) * Polynomial.derivative (tptPoly (ℓ + 1) n)) := by
  cases n with
  | zero => exact tptPoly.eq_1 ℓ
  | succ n => exact tptPoly.eq_2 ℓ n

/-- Base case `tptPoly ℓ 0`. -/
@[simp]
theorem tptPoly_zero (ℓ : ℕ) : tptPoly ℓ 0 = Polynomial.C (tptGroundNormConst ℓ) :=
  tptPoly.eq_1 ℓ

/-- Step formula `tptPoly ℓ (n + 1)`. -/
@[simp]
theorem tptPoly_succ (ℓ n : ℕ) :
    tptPoly ℓ (n + 1) =
      Polynomial.C ((Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2))⁻¹) *
        (Polynomial.C (2 * (ℓ : ℝ) + 1) * Polynomial.X * tptPoly (ℓ + 1) n -
          (1 - Polynomial.X ^ 2) * Polynomial.derivative (tptPoly (ℓ + 1) n)) :=
  tptPoly.eq_2 ℓ n

/-- Real-valued orthonormal eigenfunction `ψ_ℓ^n(x) = cos^ℓ x · P_ℓ^n(sin x)`. -/
noncomputable def tptEigenFn (ℓ n : ℕ) (x : ℝ) : ℝ :=
  Real.cos x ^ ℓ * (tptPoly ℓ n).eval (Real.sin x)

/-- Defining equality for `tptEigenFn`. -/
theorem tptEigenFn_def (ℓ n : ℕ) :
    tptEigenFn ℓ n = fun x ↦ Real.cos x ^ ℓ * (tptPoly ℓ n).eval (Real.sin x) := by
  funext x; exact tptEigenFn.eq_1 ℓ n x

/-- Pointwise evaluation of `tptEigenFn`. -/
@[simp]
theorem tptEigenFn_apply (ℓ n : ℕ) (x : ℝ) :
    tptEigenFn ℓ n x = Real.cos x ^ ℓ * (tptPoly ℓ n).eval (Real.sin x) :=
  tptEigenFn.eq_1 ℓ n x

/-- `tptEigenFn ℓ n` is `C^∞` on all of `ℝ`. -/
theorem contDiff_tptEigenFn (ℓ n : ℕ) : ContDiff ℝ ∞ (tptEigenFn ℓ n) := by
  rw [tptEigenFn_def]
  have hcos : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.cos x ^ ℓ) := Real.contDiff_cos.pow ℓ
  have hpoly : ContDiff ℝ ∞ (fun s : ℝ ↦ (tptPoly ℓ n).eval s) := by
    convert (tptPoly ℓ n).contDiff_aeval (𝕜 := ℝ) ∞ using 2 with s
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hcos.mul (hpoly.comp Real.contDiff_sin)

/-- Boundary vanishing at `-π/2` for `1 ≤ ℓ`. -/
theorem tptEigenFn_neg_pi_div_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    tptEigenFn ℓ n (-Real.pi / 2) = 0 := by
  have hcos : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  rw [tptEigenFn_apply, hcos, zero_pow (by omega), zero_mul]

/-- Boundary vanishing at `π/2` for `1 ≤ ℓ`. -/
theorem tptEigenFn_pi_div_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    tptEigenFn ℓ n (Real.pi / 2) = 0 := by
  rw [tptEigenFn_apply, Real.cos_pi_div_two, zero_pow (by omega), zero_mul]

private lemma tptEnergyDiff_pos (ℓ n : ℕ) :
    0 < ((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2 := by
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) n]

/-- Ground-state annihilation `A_ℓ^- ψ_ℓ^0 = 0` on `tptInterval`. -/
theorem tptAMinus_tptEigenFn_zero (ℓ : ℕ) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAMinus (ℓ : ℝ) (tptEigenFn ℓ 0) x = 0 := by
  have hfn : tptEigenFn ℓ 0 = fun t ↦ tptGroundNormConst ℓ * Real.cos t ^ ℓ := by
    ext t; simp [mul_comm]
  rw [hfn, tptAMinus_apply, deriv_const_mul_field]
  have h0 := tptAMinus_cos_pow ℓ hx
  rw [tptAMinus_apply] at h0
  linear_combination tptGroundNormConst ℓ * h0

/-- Creation operator action `\ref{ap}`: `A_ℓ^+ ψ_{ℓ+1}^n = √((ℓ+n+1)² - ℓ²) ψ_ℓ^{n+1}`. -/
theorem tptAPlus_tptEigenFn (ℓ n : ℕ) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAPlus (ℓ : ℝ) (tptEigenFn (ℓ + 1) n) x =
      Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) * tptEigenFn ℓ (n + 1) x := by
  set P := tptPoly (ℓ + 1) n
  have hcos_d : HasDerivAt (fun t ↦ Real.cos t ^ (ℓ + 1))
      (((ℓ + 1 : ℕ) : ℝ) * Real.cos x ^ ℓ * (-Real.sin x)) x := by
    convert (Real.hasDerivAt_cos x).pow (ℓ + 1) using 1
    simp
  have hP_d : HasDerivAt (fun t ↦ P.eval (Real.sin t))
      ((Polynomial.derivative P).eval (Real.sin x) * Real.cos x) x :=
    (P.hasDerivAt (Real.sin x)).comp x (Real.hasDerivAt_sin x)
  have hu_d : deriv (tptEigenFn (ℓ + 1) n) x =
      (((ℓ + 1 : ℕ) : ℝ) * Real.cos x ^ ℓ * (-Real.sin x)) * P.eval (Real.sin x) +
        Real.cos x ^ (ℓ + 1) * ((Polynomial.derivative P).eval (Real.sin x) * Real.cos x) := by
    rw [tptEigenFn_def]
    exact (hcos_d.mul hP_d).deriv
  have hcos_ne := cos_ne_zero_of_mem_tptInterval hx
  have hsq : Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) *
      (Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (tptEnergyDiff_pos ℓ n)).ne'
  rw [tptAPlus_apply, hu_d, tptEigenFn_apply (ℓ + 1) n, tptEigenFn_apply ℓ (n + 1)]
  simp only [tptPoly_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
  have htan : Real.tan x * Real.cos x ^ (ℓ + 1) = Real.sin x * Real.cos x ^ ℓ := by
    rw [Real.tan_eq_sin_div_cos, pow_succ]; field_simp [hcos_ne]
  have htrig : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [htrig]
  calc -((((ℓ + 1 : ℕ) : ℝ) * Real.cos x ^ ℓ * -Real.sin x) * P.eval (Real.sin x) +
          Real.cos x ^ (ℓ + 1) * ((Polynomial.derivative P).eval (Real.sin x) * Real.cos x)) +
        (ℓ : ℝ) * Real.tan x * (Real.cos x ^ (ℓ + 1) * P.eval (Real.sin x))
      = -(((ℓ + 1 : ℕ) : ℝ) * Real.cos x ^ ℓ * -Real.sin x * P.eval (Real.sin x) +
          Real.cos x ^ 2 * Real.cos x ^ ℓ * (Polynomial.derivative P).eval (Real.sin x)) +
        (ℓ : ℝ) * (Real.tan x * Real.cos x ^ (ℓ + 1)) * P.eval (Real.sin x) := by
        rw [pow_succ]; ring
    _ = Real.cos x ^ ℓ * ((2 * (ℓ : ℝ) + 1) * Real.sin x * P.eval (Real.sin x) -
          Real.cos x ^ 2 * (Polynomial.derivative P).eval (Real.sin x)) := by
        rw [htan]; push_cast; ring
    _ = Real.cos x ^ ℓ * ((Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) *
          (Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2))⁻¹) *
            ((2 * (ℓ : ℝ) + 1) * Real.sin x * P.eval (Real.sin x) -
              Real.cos x ^ 2 * (Polynomial.derivative P).eval (Real.sin x))) := by
        rw [hsq, one_mul]
    _ = _ := by ring

/-- Embedding of `tptEigenFn ℓ n` into `SmoothTPT` (extended by `0` outside `tptInterval`). -/
noncomputable def tptEigenSmooth (ℓ n : ℕ) : SmoothTPT :=
  ⟨tptInterval.indicator (fun x ↦ (tptEigenFn ℓ n x : ℂ)),
    (Complex.ofRealCLM.contDiff.comp (contDiff_tptEigenFn ℓ n)).contDiffOn.congr
      fun _ hx ↦ indicator_of_mem hx _,
    fun _ hx ↦ indicator_of_notMem hx _⟩

/-- Defining equality for `tptEigenSmooth`. -/
theorem tptEigenSmooth_def (ℓ n : ℕ) :
    (tptEigenSmooth ℓ n : ℝ → ℂ) = tptInterval.indicator (fun x ↦ (tptEigenFn ℓ n x : ℂ)) := by
  funext x; exact congrArg (fun g : SmoothTPT ↦ g x) (tptEigenSmooth.eq_1 ℓ n)

/-- Pointwise evaluation of `tptEigenSmooth` on `tptInterval`. -/
@[simp]
theorem tptEigenSmooth_apply (ℓ n : ℕ) {x : ℝ} (hx : x ∈ tptInterval) :
    tptEigenSmooth ℓ n x = (tptEigenFn ℓ n x : ℂ) := by
  rw [congrFun (tptEigenSmooth_def ℓ n) x, indicator_of_mem hx]

/-- Pointwise evaluation of `tptEigenSmooth` outside `tptInterval`. -/
@[simp]
theorem tptEigenSmooth_apply_of_notMem (ℓ n : ℕ) {x : ℝ} (hx : x ∉ tptInterval) :
    tptEigenSmooth ℓ n x = 0 := by
  rw [congrFun (tptEigenSmooth_def ℓ n) x, indicator_of_notMem hx]

/-- Family of ground eigenstates on `ℤ` (`tptEigenSmooth j.toNat 0` for `0 ≤ j`, else `0`). -/
noncomputable def tptGroundSmooth (j : ℤ) : SmoothTPT :=
  if 0 ≤ j then tptEigenSmooth j.toNat 0 else 0

/-- Defining equality for `tptGroundSmooth`. -/
theorem tptGroundSmooth_def :
    tptGroundSmooth = fun j : ℤ ↦ if 0 ≤ j then tptEigenSmooth j.toNat 0 else 0 := by
  funext j; exact tptGroundSmooth.eq_1 j

/-- Evaluation of `tptGroundSmooth` at nonnegative integer `ℓ : ℕ`. -/
@[simp]
theorem tptGroundSmooth_natCast (ℓ : ℕ) : tptGroundSmooth (ℓ : ℤ) = tptEigenSmooth ℓ 0 := by
  rw [tptGroundSmooth_def]; simp

/-- Annihilation of all ground states in `tptHierarchy`: `A_j^- (tptGroundSmooth j) = 0`. -/
theorem tptAMinusSmooth_tptGroundSmooth (j : ℤ) :
    tptHierarchy.Am j (tptGroundSmooth j) = 0 := by
  rw [tptHierarchy_Am, tptGroundSmooth_def]
  dsimp only
  split_ifs with hj
  · obtain ⟨ℓ, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simp only [Int.toNat_natCast]
    ext x; by_cases hx : x ∈ tptInterval
    · rw [tptAMinusSmooth_ofReal (ℓ : ℤ) (fun y hy ↦ tptEigenSmooth_apply ℓ 0 hy) hx,
        Int.cast_natCast, tptAMinus_tptEigenFn_zero ℓ hx, Complex.ofReal_zero,
        SmoothTPT.zero_apply]
    · simp [hx]
  · simp

/-- `tptEigenSmooth ℓ n` equals `incEigenstate tptHierarchy tptGroundSmooth (ℓ : ℤ) n`. -/
theorem tptEigenSmooth_eq_incEigenstate (ℓ n : ℕ) :
    tptEigenSmooth ℓ n = incEigenstate tptHierarchy tptGroundSmooth (ℓ : ℤ) n := by
  induction n generalizing ℓ with
  | zero => simp [incEigenstate_zero]
  | succ n ih =>
    have hpos :
        0 < tptHierarchy.lam ((ℓ : ℤ) + ((n + 1 : ℕ) : ℤ)) - tptHierarchy.lam (ℓ : ℤ) := by
      simpa [tptHierarchy_lam, add_assoc] using tptEnergyDiff_pos ℓ n
    rw [incEigenstate_succ_of_pos tptHierarchy tptGroundSmooth hpos, tptHierarchy_Ap,
      tptHierarchy_lam, tptHierarchy_lam, show (ℓ : ℤ) + 1 = ((ℓ + 1 : ℕ) : ℤ) by push_cast; ring,
      ← ih (ℓ + 1)]
    ext x; by_cases hx : x ∈ tptInterval
    · have hAp := tptAPlusSmooth_ofReal (ℓ : ℤ)
        (f := tptEigenSmooth (ℓ + 1) n) (φ := tptEigenFn (ℓ + 1) n)
        (fun y hy ↦ tptEigenSmooth_apply (ℓ + 1) n hy) hx
      have hcast : (((ℓ : ℤ) + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2 =
          ((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2 := by push_cast; ring
      have hne : Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (tptEnergyDiff_pos ℓ n)).ne'
      rw [tptEigenSmooth_apply ℓ (n + 1) hx, SmoothTPT.smul_apply, hAp, Int.cast_natCast,
        tptAPlus_tptEigenFn ℓ n hx, hcast, ← Complex.ofReal_inv, Complex.ofReal_mul, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
    · simp [hx]

/-- Eigenvalue equation `\ref{He}`: `H_ℓ ψ_ℓ^n = (ℓ + n)² ψ_ℓ^n` on `tptInterval`. -/
theorem tptOp_tptEigenFn (ℓ n : ℕ) {x : ℝ} (hx : x ∈ tptInterval) :
    tptOp (ℓ : ℝ) (tptEigenFn ℓ n) x = ((ℓ + n : ℕ) : ℝ) ^ 2 * tptEigenFn ℓ n x := by
  have hH := H_incEigenstate tptHierarchy tptAMinusSmooth_tptGroundSmooth (ℓ : ℤ) n
  rw [← tptEigenSmooth_eq_incEigenstate, tptHierarchy_H, tptHierarchy_lam] at hH
  have hxEq := congrArg (fun g : SmoothTPT ↦ (g x).re) hH
  rw [tptOpSmooth_ofReal (ℓ : ℤ) (fun y hy ↦ tptEigenSmooth_apply ℓ n hy) hx,
    SmoothTPT.smul_apply, tptEigenSmooth_apply ℓ n hx] at hxEq
  have hcast : (((ℓ : ℤ) + (n : ℤ) : ℤ) : ℝ) = ((ℓ + n : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hxEq
  exact hxEq

/-- Annihilation operator action `\ref{am}`:
`A_ℓ^- ψ_ℓ^{n+1} = √((ℓ+n+1)² - ℓ²) ψ_{ℓ+1}^n` on `tptInterval`. -/
theorem tptAMinus_tptEigenFn (ℓ n : ℕ) {x : ℝ} (hx : x ∈ tptInterval) :
    tptAMinus (ℓ : ℝ) (tptEigenFn ℓ (n + 1)) x =
      Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) * tptEigenFn (ℓ + 1) n x := by
  have hpos :
      0 < tptHierarchy.lam ((ℓ : ℤ) + ((n + 1 : ℕ) : ℤ)) - tptHierarchy.lam (ℓ : ℤ) := by
    simpa [tptHierarchy_lam, add_assoc] using tptEnergyDiff_pos ℓ n
  have hAm := Am_incEigenstate tptHierarchy tptAMinusSmooth_tptGroundSmooth hpos
  rw [← tptEigenSmooth_eq_incEigenstate, show (ℓ : ℤ) + 1 = ((ℓ + 1 : ℕ) : ℤ) by push_cast; ring,
    ← tptEigenSmooth_eq_incEigenstate, tptHierarchy_Am, tptHierarchy_lam, tptHierarchy_lam] at hAm
  have hxEq := congrArg (fun g : SmoothTPT ↦ (g x).re) hAm
  rw [tptAMinusSmooth_ofReal (ℓ : ℤ) (fun y hy ↦ tptEigenSmooth_apply ℓ (n + 1) hy) hx,
    SmoothTPT.smul_apply, tptEigenSmooth_apply (ℓ + 1) n hx] at hxEq
  have hcast : (((ℓ : ℤ) + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 - ((ℓ : ℤ) : ℝ) ^ 2 =
      ((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2 := by push_cast; ring
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hxEq
  exact hxEq

/-- Membership of `fun x ↦ (tptEigenFn ℓ n x : ℂ)` in `L²(tptMeasure)`. -/
theorem memLp_tptEigenFn (ℓ n : ℕ) :
    MemLp (fun x ↦ (tptEigenFn ℓ n x : ℂ)) 2 tptMeasure := by
  have := isFiniteMeasure_tptMeasure
  have hcont : Continuous (fun x : ℝ ↦ (tptEigenFn ℓ n x : ℂ)) :=
    Complex.continuous_ofReal.comp (contDiff_tptEigenFn ℓ n).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-Real.pi / 2) (Real.pi / 2)) hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  rw [tptMeasure_def, tptInterval_def, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun x hx ↦ hC x (Ioo_subset_Icc_self hx)

/-- `L²(-π/2, π/2)` eigenstate `ψ_ℓ^n : Lp ℂ 2 tptMeasure`. -/
noncomputable def tptEigenLp (ℓ n : ℕ) : Lp ℂ 2 tptMeasure :=
  (memLp_tptEigenFn ℓ n).toLp (fun x ↦ (tptEigenFn ℓ n x : ℂ))

/-- Defining equality for `tptEigenLp`. -/
theorem tptEigenLp_def (ℓ n : ℕ) :
    tptEigenLp ℓ n = (memLp_tptEigenFn ℓ n).toLp (fun x ↦ (tptEigenFn ℓ n x : ℂ)) :=
  tptEigenLp.eq_1 ℓ n

/-- Almost-everywhere representative of `tptEigenLp ℓ n` on `tptMeasure`. -/
theorem tptEigenLp_ae_eq (ℓ n : ℕ) :
    (tptEigenLp ℓ n : ℝ → ℂ) =ᵐ[tptMeasure] fun x ↦ (tptEigenFn ℓ n x : ℂ) := by
  rw [tptEigenLp_def]; exact (memLp_tptEigenFn ℓ n).coeFn_toLp

private lemma inner_toLp_real_eq_intervalIntegral {u v : ℝ → ℝ}
    (hu : MemLp (fun x ↦ (u x : ℂ)) 2 tptMeasure)
    (hv : MemLp (fun x ↦ (v x : ℂ)) 2 tptMeasure) :
    inner ℂ (hu.toLp _) (hv.toLp _) =
      ((∫ x in (-Real.pi / 2)..(Real.pi / 2), u x * v x : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ inner ℂ ((hu.toLp _) x) ((hv.toLp _) x)) =ᵐ[tptMeasure]
      fun x ↦ ((u x * v x : ℝ) : ℂ) := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
    rw [hxu, hxv, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, tptMeasure_def, tptInterval_def, ← integral_Ioc_eq_integral_Ioo]
  simp_rw [← RCLike.ofReal_eq_complex_ofReal]
  rw [integral_ofReal, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma ae_uIoc_mem_tptInterval :
    ∀ᵐ x ∂volume, x ∈ uIoc (-Real.pi / 2) (Real.pi / 2) → x ∈ tptInterval := by
  have hneq : ∀ᵐ x ∂volume, x ≠ Real.pi / 2 := ae_iff.mpr (by simp)
  rw [uIoc_of_le (by linarith [Real.pi_pos])]
  exact hneq.mono fun x hxneq hxIoc ↦ ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxneq⟩

/-- Adjointness of `tptAPlus` and `tptAMinus` on eigenfunctions via integration by parts on
`[-π/2, π/2]`. -/
theorem inner_tptAPlus_eq_tptAMinus (ℓ m n : ℕ) :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2),
        tptAPlus (ℓ : ℝ) (tptEigenFn (ℓ + 1) m) x * tptEigenFn ℓ n x =
      ∫ x in (-Real.pi / 2)..(Real.pi / 2),
        tptEigenFn (ℓ + 1) m x * tptAMinus (ℓ : ℝ) (tptEigenFn ℓ n) x := by
  set u := tptEigenFn (ℓ + 1) m
  set v := tptEigenFn ℓ n
  set uRed : ℝ → ℝ := fun x ↦ Real.cos x ^ ℓ * (tptPoly (ℓ + 1) m).eval (Real.sin x)
  have huC : ContDiff ℝ ∞ u := contDiff_tptEigenFn (ℓ + 1) m
  have hvC : ContDiff ℝ ∞ v := contDiff_tptEigenFn ℓ n
  have hudC : Continuous (deriv u) := (contDiff_infty_iff_deriv.mp huC).2.continuous
  have hvdC : Continuous (deriv v) := (contDiff_infty_iff_deriv.mp hvC).2.continuous
  have huRedC : Continuous uRed :=
    (Real.continuous_cos.pow ℓ).mul ((tptPoly (ℓ + 1) m).continuous.comp Real.continuous_sin)
  have hIBP : ∫ x in (-Real.pi / 2)..(Real.pi / 2), u x * deriv v x =
      u (Real.pi / 2) * v (Real.pi / 2) - u (-Real.pi / 2) * v (-Real.pi / 2) -
        ∫ x in (-Real.pi / 2)..(Real.pi / 2), deriv u x * v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (huC.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ ↦ (hvC.differentiable (by norm_num) x).hasDerivAt)
      (hudC.intervalIntegrable _ _) (hvdC.intervalIntegrable _ _)
  have hu0a : u (-Real.pi / 2) = 0 := tptEigenFn_neg_pi_div_two (by omega) m
  have hu0b : u (Real.pi / 2) = 0 := tptEigenFn_pi_div_two (by omega) m
  rw [hu0a, hu0b, zero_mul, zero_mul, sub_self, zero_sub,
    ← intervalIntegral.integral_neg] at hIBP
  have hint_deriv : ∫ x in (-Real.pi / 2)..(Real.pi / 2), (-deriv u x) * v x =
      ∫ x in (-Real.pi / 2)..(Real.pi / 2), u x * deriv v x := by
    rw [hIBP]; congr 1; ext x; ring
  have htailC : Continuous (fun x ↦ (ℓ : ℝ) * Real.sin x * uRed x * v x) :=
    ((continuous_const.mul Real.continuous_sin).mul huRedC).mul hvC.continuous
  have hL_int : ∫ x in (-Real.pi / 2)..(Real.pi / 2), tptAPlus (ℓ : ℝ) u x * v x =
      ∫ x in (-Real.pi / 2)..(Real.pi / 2),
        ((-deriv u x) * v x + (ℓ : ℝ) * Real.sin x * uRed x * v x) := by
    refine intervalIntegral.integral_congr_ae (ae_uIoc_mem_tptInterval.mono fun x hx hmem ↦ ?_)
    have hcos := cos_ne_zero_of_mem_tptInterval (hx hmem)
    simp only [tptAPlus_apply, u, tptEigenFn_apply, uRed]
    rw [Real.tan_eq_sin_div_cos, pow_succ]; field_simp [hcos]
  have hR_int : ∫ x in (-Real.pi / 2)..(Real.pi / 2), u x * tptAMinus (ℓ : ℝ) v x =
      ∫ x in (-Real.pi / 2)..(Real.pi / 2),
        (u x * deriv v x + (ℓ : ℝ) * Real.sin x * uRed x * v x) := by
    refine intervalIntegral.integral_congr_ae (ae_uIoc_mem_tptInterval.mono fun x hx hmem ↦ ?_)
    have hcos := cos_ne_zero_of_mem_tptInterval (hx hmem)
    simp only [tptAMinus_apply, u, tptEigenFn_apply, uRed]
    rw [Real.tan_eq_sin_div_cos, pow_succ]; field_simp [hcos]
  have hint1 : IntervalIntegrable (fun x ↦ (-deriv u x) * v x) volume
      (-Real.pi / 2) (Real.pi / 2) :=
    (hudC.neg.mul hvC.continuous).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x ↦ u x * deriv v x) volume
      (-Real.pi / 2) (Real.pi / 2) :=
    (huC.continuous.mul hvdC).intervalIntegrable _ _
  rw [hL_int, hR_int, intervalIntegral.integral_add hint1 (htailC.intervalIntegrable _ _),
    intervalIntegral.integral_add hint2 (htailC.intervalIntegrable _ _), hint_deriv]

private lemma integral_tptEigenFn_succ_left (ℓ m k : ℕ) :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), tptEigenFn ℓ (m + 1) x * tptEigenFn ℓ k x =
      (Real.sqrt (((ℓ + m + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2))⁻¹ *
        ∫ x in (-Real.pi / 2)..(Real.pi / 2),
          tptEigenFn (ℓ + 1) m x * tptAMinus (ℓ : ℝ) (tptEigenFn ℓ k) x := by
  have hne : Real.sqrt (((ℓ + m + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (tptEnergyDiff_pos ℓ m)).ne'
  rw [← inner_tptAPlus_eq_tptAMinus ℓ m k, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (ae_uIoc_mem_tptInterval.mono fun x hx hmem ↦ ?_)
  rw [tptAPlus_tptEigenFn ℓ m (hx hmem)]
  field_simp [hne]

private lemma integral_tptEigenFn_mul_ground_eq_zero (ℓ m : ℕ) :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2),
        tptEigenFn (ℓ + 1) m x * tptAMinus (ℓ : ℝ) (tptEigenFn ℓ 0) x = 0 := by
  calc _ = ∫ _ in (-Real.pi / 2)..(Real.pi / 2), (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (ae_uIoc_mem_tptInterval.mono fun x hx hmem ↦ by
          rw [tptAMinus_tptEigenFn_zero ℓ (hx hmem), mul_zero])
    _ = 0 := intervalIntegral.integral_zero

private lemma integral_tptEigenFn_eq (ℓ m n : ℕ) :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), tptEigenFn ℓ m x * tptEigenFn ℓ n x =
      if m = n then 1 else 0 := by
  induction m generalizing ℓ n with
  | zero =>
    cases n with
    | zero =>
      simp only [↓reduceIte, tptEigenFn_apply, tptPoly_zero, Polynomial.eval_C]
      have hsq : (fun x ↦ Real.cos x ^ ℓ * tptGroundNormConst ℓ *
          (Real.cos x ^ ℓ * tptGroundNormConst ℓ)) =
          fun x ↦ tptGroundNormConst ℓ ^ 2 * Real.cos x ^ (2 * ℓ) := by
        ext x; rw [two_mul, pow_add]; ring
      rw [hsq, intervalIntegral.integral_const_mul, tptGroundNormConst_apply, inv_pow,
        Real.sq_sqrt (integral_cos_pow_two_mul_pos ℓ).le,
        inv_mul_cancel₀ (integral_cos_pow_two_mul_pos ℓ).ne']
    | succ n =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte]
      have hcomm :
          ∫ x in (-Real.pi / 2)..(Real.pi / 2), tptEigenFn ℓ 0 x * tptEigenFn ℓ (n + 1) x =
            ∫ x in (-Real.pi / 2)..(Real.pi / 2), tptEigenFn ℓ (n + 1) x * tptEigenFn ℓ 0 x := by
        congr 1; ext x; ring
      rw [hcomm, integral_tptEigenFn_succ_left, integral_tptEigenFn_mul_ground_eq_zero, mul_zero]
  | succ m ih =>
    cases n with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, integral_tptEigenFn_succ_left,
        integral_tptEigenFn_mul_ground_eq_zero, mul_zero]
    | succ n =>
      rw [integral_tptEigenFn_succ_left]
      have h2 : ∫ x in (-Real.pi / 2)..(Real.pi / 2),
          tptEigenFn (ℓ + 1) m x * tptAMinus (ℓ : ℝ) (tptEigenFn ℓ (n + 1)) x =
          Real.sqrt (((ℓ + n + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) *
            ∫ x in (-Real.pi / 2)..(Real.pi / 2),
              tptEigenFn (ℓ + 1) m x * tptEigenFn (ℓ + 1) n x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae
          (ae_uIoc_mem_tptInterval.mono fun x hx hmem ↦ ?_)
        rw [tptAMinus_tptEigenFn ℓ n (hx hmem)]; ring
      rw [h2, ih (ℓ + 1) n]
      by_cases hmn : m = n
      · subst hmn
        have hne : Real.sqrt (((ℓ + m + 1 : ℕ) : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) ≠ 0 :=
          (Real.sqrt_pos.mpr (tptEnergyDiff_pos ℓ m)).ne'
        simp only [↓reduceIte, mul_one]
        exact inv_mul_cancel₀ hne
      · simp only [hmn, Nat.succ_inj, ↓reduceIte, mul_zero]

/-- Inner product of `L²` eigenstates: `⟪tptEigenLp ℓ m, tptEigenLp ℓ n⟫ = δ_{mn}`. -/
theorem inner_tptEigenLp (ℓ m n : ℕ) :
    inner ℂ (tptEigenLp ℓ m) (tptEigenLp ℓ n) = if m = n then (1 : ℂ) else 0 := by
  rw [tptEigenLp_def, tptEigenLp_def, inner_toLp_real_eq_intervalIntegral,
    integral_tptEigenFn_eq]
  split_ifs <;> simp

/-- Orthonormality of `tptEigenLp ℓ` in `Lp ℂ 2 tptMeasure`. -/
theorem orthonormal_tptEigenLp (ℓ : ℕ) : Orthonormal ℂ (tptEigenLp ℓ) :=
  orthonormal_iff_ite.mpr (inner_tptEigenLp ℓ)

/-- Unit norm `‖tptEigenLp ℓ n‖ = 1` for all `ℓ n : ℕ`. -/
theorem norm_tptEigenLp (ℓ n : ℕ) : ‖tptEigenLp ℓ n‖ = 1 :=
  (orthonormal_tptEigenLp ℓ).norm_eq_one n

/-! ### 4. Barut–Girardello Coherent States and Mean Excitation Number -/

/-- Unregularized hypergeometric function `₀F₁(; b; y) = Γ(b) · ₀F̃₁(; b; y)`. -/
noncomputable def tptHypergeom0F1 (b y : ℝ) : ℝ :=
  Real.Gamma b * (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℂ)).re

/-- Defining equality for `tptHypergeom0F1`. -/
theorem tptHypergeom0F1_def :
    tptHypergeom0F1 =
      fun b y : ℝ ↦ Real.Gamma b * (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℂ)).re := by
  funext b y; exact tptHypergeom0F1.eq_1 b y

/-- Pointwise evaluation of `tptHypergeom0F1`. -/
@[simp]
theorem tptHypergeom0F1_apply (b y : ℝ) :
    tptHypergeom0F1 b y = Real.Gamma b * (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℂ)).re :=
  tptHypergeom0F1.eq_1 b y

/-- Power-series expansion `₀F₁(; b; y) = ∑ yⁿ / (n! (b)_n)` for `0 < b`. -/
theorem hasSum_tptHypergeom0F1 {b : ℝ} (hb : 0 < b) (y : ℝ) :
    HasSum (fun n : ℕ ↦ y ^ n / ((Nat.factorial n : ℝ) * ∏ j ∈ Finset.range n, (b + j)))
      (tptHypergeom0F1 b y) := by
  rw [tptHypergeom0F1_apply]
  convert (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re b y).mul_left
    (Real.Gamma b) using 2 with n
  have hG : (∏ j ∈ Finset.range n, (b + j)) * Real.Gamma b = Real.Gamma (b + n) :=
    Real.prod_range_add_mul_Gamma hb n
  have hG0 : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  rw [← hG]
  field_simp [hG0]

/-- `1 ≤ tptHypergeom0F1 b y` for `0 < b` and `0 ≤ y`. -/
theorem one_le_tptHypergeom0F1 {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    1 ≤ tptHypergeom0F1 b y := by
  have hsum := hasSum_tptHypergeom0F1 hb y
  have hle : (1 : ℝ) = y ^ 0 / ((Nat.factorial 0 : ℝ) * ∏ j ∈ Finset.range 0, (b + j)) := by simp
  rw [hle]
  exact le_hasSum hsum 0 fun n _ ↦ by
    have hprod : 0 < ∏ j ∈ Finset.range n, (b + j) := Finset.prod_pos fun j _ ↦ by positivity
    positivity

/-- Positivity `0 < tptHypergeom0F1 b y` for `0 < b` and `0 ≤ y`. -/
theorem tptHypergeom0F1_pos {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) : 0 < tptHypergeom0F1 b y :=
  zero_lt_one.trans_le (one_le_tptHypergeom0F1 hb hy)

/-- Bessel-`I` relation `₀F₁(; b; r²) = Γ(b) r^{1 - b} I_{b - 1}(2 r)` for `0 < r`. -/
theorem tptHypergeom0F1_eq_besselI (b : ℝ) {r : ℝ} (hr : 0 < r) :
    tptHypergeom0F1 b (r ^ 2) = Real.Gamma b * r ^ (1 - b) * Real.besselI (b - 1) (2 * r) := by
  have h2r : 0 < 2 * r := by positivity
  have harg : (2 * r) ^ 2 / 4 = r ^ 2 := by ring
  have hhalf : (2 * r) / 2 = r := by ring
  rw [tptHypergeom0F1_apply, ← harg,
    Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI b h2r, hhalf, mul_assoc]

/-- Barut–Girardello coherent state coefficient `C_ℓ^n(z)` (`\ref{cohtptBGc}`, `line 564`). -/
noncomputable def tptCoherentCoeff (ℓ : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  z ^ n /
    ((Real.sqrt (tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖z‖ ^ 2)) : ℂ) *
      (Real.sqrt ((Nat.factorial n : ℝ) * ∏ j ∈ Finset.range n, (2 * (ℓ : ℝ) + j)) : ℂ))

/-- Defining equality for `tptCoherentCoeff`. -/
theorem tptCoherentCoeff_def (ℓ : ℕ) (z : ℂ) (n : ℕ) :
    tptCoherentCoeff ℓ z n =
      z ^ n /
        ((Real.sqrt (tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖z‖ ^ 2)) : ℂ) *
          (Real.sqrt ((Nat.factorial n : ℝ) *
            ∏ j ∈ Finset.range n, (2 * (ℓ : ℝ) + j)) : ℂ)) :=
  tptCoherentCoeff.eq_1 ℓ z n

/-- Pointwise evaluation of `tptCoherentCoeff`. -/
@[simp]
theorem tptCoherentCoeff_apply (ℓ : ℕ) (z : ℂ) (n : ℕ) :
    tptCoherentCoeff ℓ z n =
      z ^ n /
        ((Real.sqrt (tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖z‖ ^ 2)) : ℂ) *
          (Real.sqrt ((Nat.factorial n : ℝ) *
            ∏ j ∈ Finset.range n, (2 * (ℓ : ℝ) + j)) : ℂ)) :=
  tptCoherentCoeff.eq_1 ℓ z n

private lemma pochhammer_tpt_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    0 < (Nat.factorial n : ℝ) * ∏ j ∈ Finset.range n, (2 * (ℓ : ℝ) + j) := by
  have h1 : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : 0 < ∏ j ∈ Finset.range n, (2 * (ℓ : ℝ) + j) := Finset.prod_pos fun j _ ↦ by positivity
  positivity

/-- Squared norm `‖C_ℓ^n(z)‖² = |z|^{2n} / (₀F₁(2ℓ, |z|²) · n! · (2ℓ)_n)` for `1 ≤ ℓ`. -/
theorem norm_sq_tptCoherentCoeff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) (n : ℕ) :
    ‖tptCoherentCoeff ℓ z n‖ ^ 2 =
      (‖z‖ ^ 2) ^ n /
        (tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖z‖ ^ 2) *
          ((Nat.factorial n : ℝ) * ∏ j ∈ Finset.range n, (2 * (ℓ : ℝ) + j))) := by
  have hb : (0 : ℝ) < 2 * (ℓ : ℝ) := by positivity
  have hF : 0 < tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖z‖ ^ 2) := tptHypergeom0F1_pos hb (sq_nonneg _)
  have hP := pochhammer_tpt_pos hℓ n
  rw [tptCoherentCoeff_apply, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, mul_pow, Real.sq_sqrt hF.le, Real.sq_sqrt hP.le, pow_right_comm]

/-- Normalization series `∑_{n=0}^∞ ‖C_ℓ^n(z)‖² = 1` for `1 ≤ ℓ`. -/
theorem hasSum_norm_sq_tptCoherentCoeff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ‖tptCoherentCoeff ℓ z n‖ ^ 2) 1 := by
  have hb : (0 : ℝ) < 2 * (ℓ : ℝ) := by positivity
  have hF : 0 < tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖z‖ ^ 2) := tptHypergeom0F1_pos hb (sq_nonneg _)
  have hsum := (hasSum_tptHypergeom0F1 hb (‖z‖ ^ 2)).div_const
    (tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖z‖ ^ 2))
  rw [div_self hF.ne'] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [norm_sq_tptCoherentCoeff hℓ z n]
  ring

/-- Barut–Girardello coherent state `ψ^{tPT}(z) = ∑_{n=0}^∞ C_ℓ^n(z) ψ_ℓ^n` (`\ref{cohtptBG}`). -/
noncomputable def tptCoherentState (ℓ : ℕ) (z : ℂ) : Lp ℂ 2 tptMeasure :=
  ∑' n : ℕ, tptCoherentCoeff ℓ z n • tptEigenLp ℓ n

/-- Defining equality for `tptCoherentState`. -/
theorem tptCoherentState_def :
    tptCoherentState = fun ℓ z ↦ ∑' n : ℕ, tptCoherentCoeff ℓ z n • tptEigenLp ℓ n := by
  funext ℓ z; exact tptCoherentState.eq_1 ℓ z

/-- Series expansion of `tptCoherentState`. -/
@[simp]
theorem tptCoherentState_apply (ℓ : ℕ) (z : ℂ) :
    tptCoherentState ℓ z = ∑' n : ℕ, tptCoherentCoeff ℓ z n • tptEigenLp ℓ n :=
  tptCoherentState.eq_1 ℓ z

private noncomputable def tptCoherentSeq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) : ℓ²(ℕ, ℂ) :=
  ⟨tptCoherentCoeff ℓ z, (memℓp_gen_iff (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (hasSum_norm_sq_tptCoherentCoeff hℓ z).summable)⟩

/-- Unconditional `L²` convergence `HasSum (fun n ↦ C_ℓ^n(z) • ψ_ℓ^n) (tptCoherentState ℓ z)`. -/
theorem hasSum_tptCoherentState {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ tptCoherentCoeff ℓ z n • tptEigenLp ℓ n) (tptCoherentState ℓ z) := by
  have hsum := (orthonormal_tptEigenLp ℓ).orthogonalFamily.summable_of_lp (tptCoherentSeq hℓ z)
  rw [tptCoherentState_apply]
  simpa [tptCoherentSeq, LinearIsometry.toSpanSingleton_apply] using hsum.hasSum

/-- Eigenstate overlap `⟪ψ_ℓ^m, ψ^{tPT}(z)⟫ = C_ℓ^m(z)` for `1 ≤ ℓ`. -/
theorem inner_tptEigenLp_tptCoherentState {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) (m : ℕ) :
    inner ℂ (tptEigenLp ℓ m) (tptCoherentState ℓ z) = tptCoherentCoeff ℓ z m := by
  have hsum := (hasSum_tptCoherentState hℓ z).mapL (innerSL ℂ (tptEigenLp ℓ m))
  have hite : HasSum (fun n : ℕ ↦ if m = n then tptCoherentCoeff ℓ z m else 0)
      (tptCoherentCoeff ℓ z m) := by
    convert hasSum_ite_eq m (tptCoherentCoeff ℓ z m) using 1
    ext n; simp [eq_comm]
  refine hsum.unique ?_
  convert hite using 1
  ext n
  simp only [innerSL_apply_apply, inner_smul_right, inner_tptEigenLp]
  split_ifs with h
  · subst h; simp
  · simp

/-- Unit `L²` norm `‖tptCoherentState ℓ z‖ = 1` for `1 ≤ ℓ`. -/
theorem norm_tptCoherentState {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) :
    ‖tptCoherentState ℓ z‖ = 1 := by
  have hV := (orthonormal_tptEigenLp ℓ).orthogonalFamily
  have hlin : hV.linearIsometry (tptCoherentSeq hℓ z) = tptCoherentState ℓ z := by
    simp [OrthogonalFamily.linearIsometry_apply, tptCoherentSeq,
      LinearIsometry.toSpanSingleton_apply]
  have hsq : ‖tptCoherentState ℓ z‖ ^ 2 = 1 := by
    rw [← hlin, hV.linearIsometry.norm_map]
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hl := lp.hasSum_norm hp (tptCoherentSeq hℓ z)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hl
    exact hl.unique (hasSum_norm_sq_tptCoherentCoeff hℓ z)
  nlinarith [norm_nonneg (tptCoherentState ℓ z)]

/-- At `z = 0`, the Barut–Girardello coherent state reduces to the ground state `ψ_ℓ^0`. -/
theorem tptCoherentState_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    tptCoherentState ℓ 0 = tptEigenLp ℓ 0 := by
  have h0 : tptCoherentCoeff ℓ 0 0 = 1 := by
    have hb : (0 : ℝ) < 2 * (ℓ : ℝ) := by positivity
    have hF : tptHypergeom0F1 (2 * (ℓ : ℝ)) (‖(0 : ℂ)‖ ^ 2) = 1 := by
      have hre := Complex.regularizedHGFun_zero_singleton_ofReal_zero_re (2 * (ℓ : ℝ))
      have hG0 : Real.Gamma (2 * (ℓ : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
      rw [tptHypergeom0F1_apply]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Complex.ofReal_zero]
      rw [hre, mul_inv_cancel₀ hG0]
    rw [tptCoherentCoeff_apply, hF]
    simp
  refine (hasSum_tptCoherentState hℓ 0).unique ?_
  convert hasSum_ite_eq 0 (tptEigenLp ℓ 0) using 1
  funext n
  cases n with
  | zero => rw [h0, one_smul]; simp only [↓reduceIte]
  | succ n => simp [tptCoherentCoeff_apply]

/-- Mean excitation number `n̄ = |z| I_{2ℓ}(2|z|) / I_{2ℓ-1}(2|z|)` (`line 534`). -/
noncomputable def tptMeanExcitation (ℓ : ℕ) (z : ℂ) : ℝ :=
  ‖z‖ * Real.besselI (2 * (ℓ : ℝ)) (2 * ‖z‖) / Real.besselI (2 * (ℓ : ℝ) - 1) (2 * ‖z‖)

/-- Defining equality for `tptMeanExcitation`. -/
theorem tptMeanExcitation_def :
    tptMeanExcitation = fun (ℓ : ℕ) (z : ℂ) ↦
      ‖z‖ * Real.besselI (2 * (ℓ : ℝ)) (2 * ‖z‖) / Real.besselI (2 * (ℓ : ℝ) - 1) (2 * ‖z‖) := by
  funext ℓ z; exact tptMeanExcitation.eq_1 ℓ z

/-- Evaluation of `tptMeanExcitation`. -/
@[simp]
theorem tptMeanExcitation_apply (ℓ : ℕ) (z : ℂ) :
    tptMeanExcitation ℓ z =
      ‖z‖ * Real.besselI (2 * (ℓ : ℝ)) (2 * ‖z‖) / Real.besselI (2 * (ℓ : ℝ) - 1) (2 * ‖z‖) :=
  tptMeanExcitation.eq_1 ℓ z

/-- Exact mean excitation series (`line 534`):
`∑_{n=0}^∞ n ‖C_ℓ^n(z)‖² = |z| I_{2ℓ}(2|z|) / I_{2ℓ-1}(2|z|)` for `1 ≤ ℓ` and `z ≠ 0`. -/
theorem hasSum_meanExcitation_tptCoherentCoeff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖tptCoherentCoeff ℓ z n‖ ^ 2)
      (‖z‖ * Real.besselI (2 * (ℓ : ℝ)) (2 * ‖z‖) /
        Real.besselI (2 * (ℓ : ℝ) - 1) (2 * ‖z‖)) := by
  set b : ℝ := 2 * (ℓ : ℝ)
  set r : ℝ := ‖z‖
  have hb : 0 < b := by positivity
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hF0 : 0 < tptHypergeom0F1 b (r ^ 2) := tptHypergeom0F1_pos hb (sq_nonneg _)
  have hsum1 := (hasSum_tptHypergeom0F1 (b := b + 1) (by positivity) (r ^ 2)).mul_left
    (r ^ 2 / (b * tptHypergeom0F1 b (r ^ 2)))
  have hshift : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖tptCoherentCoeff ℓ z (m + 1)‖ ^ 2)
      (r ^ 2 / (b * tptHypergeom0F1 b (r ^ 2)) * tptHypergeom0F1 (b + 1) (r ^ 2)) := by
    refine hsum1.congr_fun fun m ↦ ?_
    rw [norm_sq_tptCoherentCoeff hℓ z (m + 1)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hprod : ∏ j ∈ Finset.range (m + 1), (b + j) =
        b * ∏ j ∈ Finset.range m, ((b + 1) + j) := by
      rw [Finset.prod_range_succ', mul_comm b]
      simp only [Nat.cast_zero, add_zero]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring
    have hP : 0 < ∏ j ∈ Finset.range m, ((b + 1) + j) := Finset.prod_pos fun j _ ↦ by positivity
    have hm_fac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    change ((m + 1 : ℕ) : ℝ) * ((r ^ 2) ^ (m + 1) /
      (tptHypergeom0F1 b (r ^ 2) * ((Nat.factorial (m + 1) : ℝ) *
        ∏ j ∈ Finset.range (m + 1), (b + j)))) = _
    rw [hfac, hprod, pow_succ']
    field_simp [hm1, hm_fac, hP.ne', hb.ne', hF0.ne']
  have hfull : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖tptCoherentCoeff ℓ z n‖ ^ 2)
      (r ^ 2 / (b * tptHypergeom0F1 b (r ^ 2)) * tptHypergeom0F1 (b + 1) (r ^ 2)) :=
    (hasSum_nat_add_iff' 1).mp (by simpa using hshift)
  convert hfull using 1
  have hI_pos : 0 < Real.besselI (b - 1) (2 * r) := by
    refine Real.besselI_pos ?_ (by positivity)
    have hℓ1 : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ
    linarith
  rw [tptHypergeom0F1_eq_besselI b hr, tptHypergeom0F1_eq_besselI (b + 1) hr,
    Real.Gamma_add_one hb.ne', show (b + 1 - 1 : ℝ) = b by ring,
    show 1 - (b + 1) = -b by ring, show (1 - b : ℝ) = (-b) + 1 by ring,
    Real.rpow_add hr, Real.rpow_one]
  have hG : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hrp : r ^ (-b) ≠ 0 := (Real.rpow_pos_of_pos hr (-b)).ne'
  field_simp [hb.ne', hG, hrp, hr.ne', hI_pos.ne']

/-- Mean excitation series (`line 534`) for the `k`-partner coherent state `ℓ ↦ k + ℓ`. -/
theorem hasSum_meanExcitation_tptCoherentCoeff_partner {ℓ k : ℕ} (hℓk : 1 ≤ k + ℓ)
    {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖tptCoherentCoeff (k + ℓ) z n‖ ^ 2)
      (‖z‖ * Real.besselI (2 * ((k + ℓ : ℕ) : ℝ)) (2 * ‖z‖) /
        Real.besselI (2 * ((k + ℓ : ℕ) : ℝ) - 1) (2 * ‖z‖)) :=
  hasSum_meanExcitation_tptCoherentCoeff hℓk hz

/-- Mean excitation expectation `∑' n, n ‖C_ℓ^n(z)‖² = tptMeanExcitation ℓ z` (`line 534`). -/
theorem tsum_meanExcitation_tptCoherentCoeff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {z : ℂ} (hz : z ≠ 0) :
    ∑' n : ℕ, (n : ℝ) * ‖tptCoherentCoeff ℓ z n‖ ^ 2 = tptMeanExcitation ℓ z := by
  rw [tptMeanExcitation_apply]
  exact (hasSum_meanExcitation_tptCoherentCoeff hℓ hz).tsum_eq

end Papers.arxiv_2610_39401
