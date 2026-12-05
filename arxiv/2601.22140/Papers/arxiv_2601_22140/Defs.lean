module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spacetime Fields, Schwinger–Keldysh Basis, and Symmetries

Foundational carriers for the quantum-complete Schwinger–Keldysh (SK) effective field theory
of scalar charge diffusion (`arXiv:2601.22140v1`).

## Main declarations

* `Spacetime`, `FourMomentum`: $(1+d)$-dimensional spacetime $\mathbb{R} \times \mathbb{R}^d$ and
  momentum space $(\omega, \mathbf{k})$ using `EuclideanSpace ℝ (Fin d)`.
* `SmoothField`: algebra $C^\infty(\mathbb{R} \times \mathbb{R}^d, \mathbb{C})$ with time
  derivative `dt`, spatial partials `di`, Schwartz embedding `ofSchwartz`, iterated Leibniz
  formula `dt_pow_mul`, temporal decay predicates `SmoothField.IsTimeVanishing` and
  `SmoothField.IsAsymptoticallyStatic`, Gaussian witness `gaussianTime`, and vanishing of total
  time-derivative integrals `integral_dt_schwartz` / `integral_eq_zero_of_dt_eq`.
* `ContourPair`, `RAFieldPair`, `SKFields`, `toRA`, `to12`: SK $(1, 2)$ contour basis vs
  average-difference $(r, a)$ basis (`f_r = (f_1 + f_2)/2`, `f_a = (f_1 - f_2)/ħ`).
* `fieldBt`, `fieldBi`, `u1Transform`, `diagShiftTransform`, `electricField`:
  global $U(1)$ gauge invariants $B_{rt,at}$, $B_{ri,ai}$, and diagonal time-independent
  shift symmetry (`∂_t λ = 0`).
* `DiscreteParity`, `paritySigns`, `freqD`, `diffusiveDenom`, `diffusiveSymDenom`: discrete
  C/P/T parity choices (`tab:CPT`) and Fourier-space symbols $\mathfrak{D}(\omega)$ and
  $\Delta(p) = D\mathbf{k}^2 - i\omega$.

## Source correspondence

* `main.tex`:
  - `\label{sec:SK-formalism-general}` (lines 345–443): `ContourPair`, `RAFieldPair`, `toRA`,
    `to12`, `u1Transform`, `diagShiftTransform`, `electricField`.
  - `\label{sec:KMS}` (`\label{tab:CPT}`, lines 445–498): `DiscreteParity`, `paritySigns`.
  - `\label{sec:Feynman-rules}` (lines 1132–1158): `freqD`, `diffusiveDenom`, `diffusiveSymDenom`.
-/

namespace Papers.arxiv_2601_22140

open Complex MeasureTheory
open scoped Nat

section SmoothFieldSec

open scoped ContDiff

@[expose] public section

/-- $(1 + d)$-dimensional spacetime $(t, \mathbf{x}) \in \mathbb{R} \times \mathbb{R}^d$. -/
abbrev Spacetime (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

/-- $(1 + d)$-dimensional four-momentum
$(\omega, \mathbf{k}) \in \mathbb{R} \times \mathbb{R}^d$. -/
abbrev FourMomentum (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

/-- Smooth complex-valued fields $C^\infty(\mathbb{R} \times \mathbb{R}^d, \mathbb{C})$. -/
@[ext]
structure SmoothField (d : ℕ) where
  /-- Underlying spacetime function. -/
  toFun : Spacetime d → ℂ
  /-- Smoothness on spacetime. -/
  contDiff : ContDiff ℝ ∞ toFun

instance instFunLikeSmoothField (d : ℕ) : FunLike (SmoothField d) (Spacetime d) ℂ where
  coe := SmoothField.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp]
theorem SmoothField.coe_mk {d : ℕ} (f : Spacetime d → ℂ) (hf : ContDiff ℝ ∞ f) :
    ((⟨f, hf⟩ : SmoothField d) : Spacetime d → ℂ) = f := rfl

@[simp]
theorem SmoothField.toFun_eq_coe {d : ℕ} (f : SmoothField d) : f.toFun = f := rfl

instance instZeroSmoothField (d : ℕ) : Zero (SmoothField d) :=
  ⟨⟨0, contDiff_zero_fun⟩⟩

instance instOneSmoothField (d : ℕ) : One (SmoothField d) :=
  ⟨⟨1, contDiff_const⟩⟩

instance instAddSmoothField (d : ℕ) : Add (SmoothField d) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.contDiff.add g.contDiff⟩⟩

instance instNegSmoothField (d : ℕ) : Neg (SmoothField d) :=
  ⟨fun f ↦ ⟨-f.toFun, f.contDiff.neg⟩⟩

instance instSubSmoothField (d : ℕ) : Sub (SmoothField d) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, f.contDiff.sub g.contDiff⟩⟩

instance instMulSmoothField (d : ℕ) : Mul (SmoothField d) :=
  ⟨fun f g ↦ ⟨f.toFun * g.toFun, f.contDiff.mul g.contDiff⟩⟩

instance instSMulNatSmoothField (d : ℕ) : SMul ℕ (SmoothField d) :=
  ⟨fun n f ↦ ⟨fun p ↦ (n : ℂ) * f.toFun p, contDiff_const.mul f.contDiff⟩⟩

instance instSMulIntSmoothField (d : ℕ) : SMul ℤ (SmoothField d) :=
  ⟨fun n f ↦ ⟨fun p ↦ (n : ℂ) * f.toFun p, contDiff_const.mul f.contDiff⟩⟩

instance instSMulComplexSmoothField (d : ℕ) : SMul ℂ (SmoothField d) :=
  ⟨fun c f ↦ ⟨c • f.toFun, contDiff_const.smul f.contDiff⟩⟩

instance instPowNatSmoothField (d : ℕ) : Pow (SmoothField d) ℕ :=
  ⟨fun f n ↦ ⟨f.toFun ^ n, f.contDiff.pow n⟩⟩

instance instNatCastSmoothField (d : ℕ) : NatCast (SmoothField d) :=
  ⟨fun n ↦ ⟨(n : Spacetime d → ℂ), contDiff_const⟩⟩

instance instIntCastSmoothField (d : ℕ) : IntCast (SmoothField d) :=
  ⟨fun n ↦ ⟨(n : Spacetime d → ℂ), contDiff_const⟩⟩

instance instCommRingSmoothField (d : ℕ) : CommRing (SmoothField d) :=
  Function.Injective.commRing SmoothField.toFun
    (fun f g h ↦ by cases f; cases g; cases h; rfl)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by funext p; exact (nsmul_eq_mul _ _).symm)
    (fun _ _ ↦ by funext p; exact (zsmul_eq_mul _ _).symm)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

instance instAlgebraComplexSmoothField (d : ℕ) : Algebra ℂ (SmoothField d) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, contDiff_const⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := by ext p; change c • f p = c * f p; exact smul_eq_mul c (f p)

@[simp]
theorem SmoothField.zero_apply {d : ℕ} (p : Spacetime d) : (0 : SmoothField d) p = 0 := rfl

@[simp]
theorem SmoothField.one_apply {d : ℕ} (p : Spacetime d) : (1 : SmoothField d) p = 1 := rfl

@[simp]
theorem SmoothField.add_apply {d : ℕ} (f g : SmoothField d) (p : Spacetime d) :
    (f + g) p = f p + g p := rfl

@[simp]
theorem SmoothField.sub_apply {d : ℕ} (f g : SmoothField d) (p : Spacetime d) :
    (f - g) p = f p - g p := rfl

@[simp]
theorem SmoothField.neg_apply {d : ℕ} (f : SmoothField d) (p : Spacetime d) :
    (-f) p = -f p := rfl

@[simp]
theorem SmoothField.mul_apply {d : ℕ} (f g : SmoothField d) (p : Spacetime d) :
    (f * g) p = f p * g p := rfl

@[simp]
theorem SmoothField.smul_apply {d : ℕ} (c : ℂ) (f : SmoothField d) (p : Spacetime d) :
    (c • f) p = c * f p := by
  change c • f p = c * f p
  exact smul_eq_mul c (f p)

@[simp]
theorem SmoothField.algebraMap_apply {d : ℕ} (c : ℂ) (p : Spacetime d) :
    (algebraMap ℂ (SmoothField d) c) p = c := rfl

@[simp]
theorem SmoothField.coe_add {d : ℕ} (f g : SmoothField d) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp]
theorem SmoothField.coe_sub {d : ℕ} (f g : SmoothField d) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp]
theorem SmoothField.coe_neg {d : ℕ} (f : SmoothField d) : ⇑(-f) = -⇑f := rfl

@[simp]
theorem SmoothField.coe_mul {d : ℕ} (f g : SmoothField d) : ⇑(f * g) = ⇑f * ⇑g := rfl

@[simp]
theorem SmoothField.coe_smul {d : ℕ} (c : ℂ) (f : SmoothField d) :
    ⇑(c • f) = c • ⇑f := rfl

@[simp]
theorem SmoothField.coe_algebraMap {d : ℕ} (c : ℂ) :
    ⇑(algebraMap ℂ (SmoothField d) c) = fun _ ↦ c := rfl

/-- Embed a Schwartz function on spacetime as a `SmoothField`. -/
def SmoothField.ofSchwartz {d : ℕ} (f : SchwartzMap (Spacetime d) ℂ) : SmoothField d :=
  ⟨f, (f.smooth (⊤ : ℕ∞)).of_le (by simp)⟩

@[simp]
theorem SmoothField.ofSchwartz_apply {d : ℕ} (f : SchwartzMap (Spacetime d) ℂ)
    (p : Spacetime d) : SmoothField.ofSchwartz f p = f p := rfl

@[simp]
theorem SmoothField.coe_ofSchwartz {d : ℕ} (f : SchwartzMap (Spacetime d) ℂ) :
    ⇑(SmoothField.ofSchwartz f) = f := rfl

/-- Directional derivative $\partial_v$ on `SmoothField d`. -/
noncomputable def dvec {d : ℕ} (v : Spacetime d) : SmoothField d →ₗ[ℂ] SmoothField d where
  toFun f := ⟨fun p ↦ fderiv ℝ f.toFun p v,
    (f.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    ext p
    have hf : DifferentiableAt ℝ (f : Spacetime d → ℂ) p :=
      (f.contDiff.differentiable (by simp)).differentiableAt
    have hg : DifferentiableAt ℝ (g : Spacetime d → ℂ) p :=
      (g.contDiff.differentiable (by simp)).differentiableAt
    exact congrArg (fun L : Spacetime d →L[ℝ] ℂ ↦ L v) (fderiv_add hf hg)
  map_smul' c f := by
    ext p
    have hf : DifferentiableAt ℝ (f : Spacetime d → ℂ) p :=
      (f.contDiff.differentiable (by simp)).differentiableAt
    exact congrArg (fun L : Spacetime d →L[ℝ] ℂ ↦ L v) (fderiv_const_smul hf c)

@[simp]
theorem dvec_apply {d : ℕ} (v : Spacetime d) (f : SmoothField d) (p : Spacetime d) :
    dvec v f p = fderiv ℝ f p v := rfl

/-- Time derivative $\partial_t$ on `SmoothField d`. -/
noncomputable def dt {d : ℕ} : SmoothField d →ₗ[ℂ] SmoothField d :=
  dvec (1, 0)

/-- Definitional unfolding of `dt`. -/
theorem dt_def {d : ℕ} : (dt : SmoothField d →ₗ[ℂ] SmoothField d) = dvec (1, 0) := rfl

@[simp]
theorem dt_apply {d : ℕ} (f : SmoothField d) (p : Spacetime d) :
    dt f p = fderiv ℝ f p (1, 0) := rfl

/-- Spatial derivative $\partial_i$ ($i : \mathrm{Fin}\;d$) on `SmoothField d`. -/
noncomputable def di {d : ℕ} (i : Fin d) : SmoothField d →ₗ[ℂ] SmoothField d :=
  dvec (0, EuclideanSpace.single i 1)

/-- Definitional unfolding of `di`. -/
theorem di_def {d : ℕ} (i : Fin d) :
    (di i : SmoothField d →ₗ[ℂ] SmoothField d) = dvec (0, EuclideanSpace.single i 1) := rfl

@[simp]
theorem di_apply {d : ℕ} (i : Fin d) (f : SmoothField d) (p : Spacetime d) :
    di i f p = fderiv ℝ f p (0, EuclideanSpace.single i 1) := rfl

/-- Pair of contour fields $(f_1, f_2)$ on the two legs of the Schwinger–Keldysh contour. -/
@[ext]
structure ContourPair (α : Type*) where
  /-- Forward-contour ("1") field component. -/
  leg1 : α
  /-- Backward-contour ("2") field component. -/
  leg2 : α

/-- Average-difference $(r, a)$ field pair on the Schwinger–Keldysh contour. -/
@[ext]
structure RAFieldPair (α : Type*) where
  /-- Average ("physical" $r$) field component. -/
  r : α
  /-- Difference ("noise" $a$) field component. -/
  a : α

/-- Pair of SK $(r, a)$ spacetime fields `(φ_r, φ_a)` and gauge potentials
`(A_{rt}, A_{ri}, A_{at}, A_{ai})`. -/
@[ext]
structure SKFields (d : ℕ) where
  /-- Phase field pair $(\varphi_r, \varphi_a)$. -/
  phi : RAFieldPair (SmoothField d)
  /-- Temporal background gauge field pair $(A_{rt}, A_{at})$. -/
  gaugeT : RAFieldPair (SmoothField d)
  /-- Spatial background gauge field pairs $(A_{ri}, A_{ai})$ for each $i \in \mathrm{Fin}\;d$. -/
  gaugeX : Fin d → RAFieldPair (SmoothField d)

/-- Discrete anti-unitary symmetry options in Table 1 of `main.tex`. -/
inductive DiscreteParity : Type
  | T
  | PT
  | CT
  | CPT
  deriving DecidableEq

/-- Convert from contour $(f_1, f_2)$ to average-difference $(r, a)$ basis with parameter `ħ`. -/
noncomputable def toRA {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (p : ContourPair α) :
    RAFieldPair α where
  r := ((1 / 2 : ℂ)) • (p.leg1 + p.leg2)
  a := ħ⁻¹ • (p.leg1 - p.leg2)

/-- Definitional unfolding of `toRA`. -/
theorem toRA_def {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (p : ContourPair α) :
    toRA ħ p = ⟨((1 / 2 : ℂ)) • (p.leg1 + p.leg2), ħ⁻¹ • (p.leg1 - p.leg2)⟩ := rfl

@[simp]
theorem toRA_r {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (p : ContourPair α) :
    (toRA ħ p).r = ((1 / 2 : ℂ)) • (p.leg1 + p.leg2) := rfl

@[simp]
theorem toRA_a {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (p : ContourPair α) :
    (toRA ħ p).a = ħ⁻¹ • (p.leg1 - p.leg2) := rfl

/-- Convert from average-difference $(r, a)$ to contour $(f_1, f_2)$ basis with parameter `ħ`. -/
noncomputable def to12 {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (q : RAFieldPair α) :
    ContourPair α where
  leg1 := q.r + ((1 / 2 : ℂ) * ħ) • q.a
  leg2 := q.r - ((1 / 2 : ℂ) * ħ) • q.a

/-- Definitional unfolding of `to12`. -/
theorem to12_def {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (q : RAFieldPair α) :
    to12 ħ q = ⟨q.r + ((1 / 2 : ℂ) * ħ) • q.a, q.r - ((1 / 2 : ℂ) * ħ) • q.a⟩ := rfl

@[simp]
theorem to12_leg1 {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (q : RAFieldPair α) :
    (to12 ħ q).leg1 = q.r + ((1 / 2 : ℂ) * ħ) • q.a := rfl

@[simp]
theorem to12_leg2 {α : Type*} [Ring α] [Module ℂ α] (ħ : ℂ) (q : RAFieldPair α) :
    (to12 ħ q).leg2 = q.r - ((1 / 2 : ℂ) * ħ) • q.a := rfl

/-- Global $U(1)$ symmetry invariant $B_{rt} = \partial_t \varphi_r + A_{rt}$ and
$B_{at} = \partial_t \varphi_a + A_{at}$. -/
noncomputable def fieldBt {d : ℕ} (s : SKFields d) : RAFieldPair (SmoothField d) where
  r := dt s.phi.r + s.gaugeT.r
  a := dt s.phi.a + s.gaugeT.a

/-- Global $U(1)$ symmetry invariant $B_{ri} = \partial_i \varphi_r + A_{ri}$ and
$B_{ai} = \partial_i \varphi_a + A_{ai}$. -/
noncomputable def fieldBi {d : ℕ} (s : SKFields d) (i : Fin d) : RAFieldPair (SmoothField d) where
  r := di i s.phi.r + (s.gaugeX i).r
  a := di i s.phi.a + (s.gaugeX i).a

@[simp]
theorem fieldBt_r {d : ℕ} (s : SKFields d) : (fieldBt s).r = dt s.phi.r + s.gaugeT.r := rfl

@[simp]
theorem fieldBt_a {d : ℕ} (s : SKFields d) : (fieldBt s).a = dt s.phi.a + s.gaugeT.a := rfl

@[simp]
theorem fieldBi_r {d : ℕ} (s : SKFields d) (i : Fin d) :
    (fieldBi s i).r = di i s.phi.r + (s.gaugeX i).r := rfl

@[simp]
theorem fieldBi_a {d : ℕ} (s : SKFields d) (i : Fin d) :
    (fieldBi s i).a = di i s.phi.a + (s.gaugeX i).a := rfl

/-- Background-gauged $U(1)$ transformation parameterized by `(Λ_r, Λ_a)`. -/
noncomputable def u1Transform {d : ℕ} (lam : RAFieldPair (SmoothField d))
    (s : SKFields d) : SKFields d where
  phi := ⟨s.phi.r - lam.r, s.phi.a - lam.a⟩
  gaugeT := ⟨s.gaugeT.r + dt lam.r, s.gaugeT.a + dt lam.a⟩
  gaugeX i := ⟨(s.gaugeX i).r + di i lam.r, (s.gaugeX i).a + di i lam.a⟩

/-- Diagonal time-independent shift transformation $\varphi_{1,2} \to \varphi_{1,2} + \lambda$
($\varphi_r \to \varphi_r + \lambda$, $\varphi_a \to \varphi_a$). -/
def diagShiftTransform {d : ℕ} (lam : SmoothField d) (s : SKFields d) : SKFields d where
  phi := ⟨s.phi.r + lam, s.phi.a⟩
  gaugeT := s.gaugeT
  gaugeX := s.gaugeX

/-- Background electric field $E_i = \partial_i A_{rt} - \partial_t A_{ri}$. -/
noncomputable def electricField {d : ℕ} (s : SKFields d) (i : Fin d) : SmoothField d :=
  di i s.gaugeT.r - dt (s.gaugeX i).r

/-- Discrete symmetry sign tuple `(ε_t, ε_x, ε_φ, ε_μ)` from Table 1:
`(sign of t, sign of x^i, sign of φ, sign of μ = B_{rt} = J^t = A_t)`. -/
def paritySigns : DiscreteParity → ℤ × ℤ × ℤ × ℤ
  | .T   => (-1,  1, -1,  1)
  | .PT  => (-1, -1, -1,  1)
  | .CT  => (-1,  1,  1, -1)
  | .CPT => (-1, -1,  1, -1)

/-- Definitional unfolding of `u1Transform`. -/
theorem u1Transform_def {d : ℕ} (lam : RAFieldPair (SmoothField d)) (s : SKFields d) :
    u1Transform lam s =
      { phi := ⟨s.phi.r - lam.r, s.phi.a - lam.a⟩
        gaugeT := ⟨s.gaugeT.r + dt lam.r, s.gaugeT.a + dt lam.a⟩
        gaugeX := fun i ↦ ⟨(s.gaugeX i).r + di i lam.r, (s.gaugeX i).a + di i lam.a⟩ } := rfl

@[simp]
theorem u1Transform_phi {d : ℕ} (lam : RAFieldPair (SmoothField d)) (s : SKFields d) :
    (u1Transform lam s).phi = ⟨s.phi.r - lam.r, s.phi.a - lam.a⟩ := rfl

@[simp]
theorem u1Transform_gaugeT {d : ℕ} (lam : RAFieldPair (SmoothField d)) (s : SKFields d) :
    (u1Transform lam s).gaugeT = ⟨s.gaugeT.r + dt lam.r, s.gaugeT.a + dt lam.a⟩ := rfl

@[simp]
theorem u1Transform_gaugeX {d : ℕ} (lam : RAFieldPair (SmoothField d)) (s : SKFields d)
    (i : Fin d) :
    (u1Transform lam s).gaugeX i =
      ⟨(s.gaugeX i).r + di i lam.r, (s.gaugeX i).a + di i lam.a⟩ := rfl

/-- Definitional unfolding of `diagShiftTransform`. -/
theorem diagShiftTransform_def {d : ℕ} (lam : SmoothField d) (s : SKFields d) :
    diagShiftTransform lam s =
      { phi := ⟨s.phi.r + lam, s.phi.a⟩
        gaugeT := s.gaugeT
        gaugeX := s.gaugeX } := rfl

@[simp]
theorem diagShiftTransform_phi {d : ℕ} (lam : SmoothField d) (s : SKFields d) :
    (diagShiftTransform lam s).phi = ⟨s.phi.r + lam, s.phi.a⟩ := rfl

@[simp]
theorem diagShiftTransform_gaugeT {d : ℕ} (lam : SmoothField d) (s : SKFields d) :
    (diagShiftTransform lam s).gaugeT = s.gaugeT := rfl

@[simp]
theorem diagShiftTransform_gaugeX {d : ℕ} (lam : SmoothField d) (s : SKFields d) :
    (diagShiftTransform lam s).gaugeX = s.gaugeX := rfl

/-- Definitional unfolding of `electricField`. -/
theorem electricField_def {d : ℕ} (s : SKFields d) (i : Fin d) :
    electricField s i = di i s.gaugeT.r - dt (s.gaugeX i).r := rfl

@[simp] theorem paritySigns_T : paritySigns .T = (-1, 1, -1, 1) := rfl
@[simp] theorem paritySigns_PT : paritySigns .PT = (-1, -1, -1, 1) := rfl
@[simp] theorem paritySigns_CT : paritySigns .CT = (-1, 1, 1, -1) := rfl
@[simp] theorem paritySigns_CPT : paritySigns .CPT = (-1, -1, 1, -1) := rfl

end

end SmoothFieldSec

@[expose] public section

/-- Fourier-space quantum fluctuation factor
$\mathfrak{D}(\omega) = \frac{\hbar\beta\omega}{2}\coth\!\left(\frac{\hbar\beta\omega}{2}\right)$
with removable singularity $\mathfrak{D}(0) = 1$, using `Complex.mulCoth`. -/
noncomputable def freqD (hb ω : ℂ) : ℂ :=
  Complex.mulCoth (hb * ω / 2)

/-- Definitional unfolding of `freqD`. -/
theorem freqD_def (hb ω : ℂ) : freqD hb ω = Complex.mulCoth (hb * ω / 2) := rfl

/-- Diffusive denominator $\Delta(\omega, \mathbf{k}) = D\mathbf{k}^2 - i\omega$. -/
noncomputable def diffusiveDenom {d : ℕ} (D : ℂ) (p : FourMomentum d) : ℂ :=
  D * (‖p.2‖ ^ 2 : ℂ) - Complex.I * (p.1 : ℂ)

/-- Definitional unfolding of `diffusiveDenom`. -/
theorem diffusiveDenom_def {d : ℕ} (D : ℂ) (p : FourMomentum d) :
    diffusiveDenom D p = D * (‖p.2‖ ^ 2 : ℂ) - Complex.I * (p.1 : ℂ) := rfl

/-- Symmetric denominator
$\Delta_{\mathrm{S}}(\omega, \mathbf{k}) = (D\mathbf{k}^2)^2 + \omega^2$. -/
noncomputable def diffusiveSymDenom {d : ℕ} (D : ℂ) (p : FourMomentum d) : ℂ :=
  (D * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2

/-- Definitional unfolding of `diffusiveSymDenom`. -/
theorem diffusiveSymDenom_def {d : ℕ} (D : ℂ) (p : FourMomentum d) :
    diffusiveSymDenom D p = (D * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2 := rfl

end

public section

section SmoothFieldLemmas

open scoped ContDiff

theorem dvec_mul {d : ℕ} (v : Spacetime d) (f g : SmoothField d) :
    dvec v (f * g) = dvec v f * g + f * dvec v g := by
  ext p
  have hf : DifferentiableAt ℝ (f : Spacetime d → ℂ) p :=
    (f.contDiff.differentiable (by simp)).differentiableAt
  have hg : DifferentiableAt ℝ (g : Spacetime d → ℂ) p :=
    (g.contDiff.differentiable (by simp)).differentiableAt
  have hL := congrArg (fun L : Spacetime d →L[ℝ] ℂ ↦ L v) (fderiv_mul hf hg)
  simp only [add_apply, smul_apply, smul_eq_mul] at hL
  simp only [SmoothField.toFun_eq_coe, dvec_apply, SmoothField.coe_mul, SmoothField.add_apply,
    SmoothField.mul_apply, hL]
  ring

theorem dt_mul {d : ℕ} (f g : SmoothField d) : dt (f * g) = dt f * g + f * dt g :=
  dvec_mul (1, 0) f g

theorem di_mul {d : ℕ} (i : Fin d) (f g : SmoothField d) :
    di i (f * g) = di i f * g + f * di i g :=
  dvec_mul (0, EuclideanSpace.single i 1) f g

theorem dvec_algebraMap {d : ℕ} (v : Spacetime d) (c : ℂ) :
    dvec v (algebraMap ℂ (SmoothField d) c) = 0 := by
  ext p
  simp [dvec_apply, SmoothField.coe_algebraMap]

@[simp]
theorem dt_algebraMap {d : ℕ} (c : ℂ) :
    dt (algebraMap ℂ (SmoothField d) c) = 0 :=
  dvec_algebraMap (1, 0) c

@[simp]
theorem di_algebraMap {d : ℕ} (i : Fin d) (c : ℂ) :
    di i (algebraMap ℂ (SmoothField d) c) = 0 :=
  dvec_algebraMap (0, EuclideanSpace.single i 1) c

theorem dt_one {d : ℕ} : dt (1 : SmoothField d) = 0 := by
  have h : (1 : SmoothField d) = algebraMap ℂ (SmoothField d) 1 := rfl
  rw [h, dt_algebraMap]

theorem dvec_comm {d : ℕ} (v w : Spacetime d) (f : SmoothField d) :
    dvec v (dvec w f) = dvec w (dvec v f) := by
  ext p
  have hsch := (f.contDiff.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  have hf' : DifferentiableAt ℝ (fderiv ℝ (f : Spacetime d → ℂ)) p :=
    ((f.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have h1 : fderiv ℝ (fun q ↦ fderiv ℝ f q w) p v =
      fderiv ℝ (fderiv ℝ (f : Spacetime d → ℂ)) p v w := by
    have hclm := fderiv_clm_apply hf' (differentiableAt_const w)
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : Spacetime d →L[ℝ] ℂ ↦ L v) hclm
  have h2 : fderiv ℝ (fun q ↦ fderiv ℝ f q v) p w =
      fderiv ℝ (fderiv ℝ (f : Spacetime d → ℂ)) p w v := by
    have hclm := fderiv_clm_apply hf' (differentiableAt_const v)
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : Spacetime d →L[ℝ] ℂ ↦ L w) hclm
  have hcoe (u : Spacetime d) : ⇑(dvec u f) = fun q ↦ fderiv ℝ f q u := rfl
  simp only [SmoothField.toFun_eq_coe, dvec_apply]
  rw [hcoe w, hcoe v, h1, h2]
  exact hsch.eq v w

theorem dt_di {d : ℕ} (i : Fin d) (f : SmoothField d) : dt (di i f) = di i (dt f) :=
  dvec_comm (1, 0) (0, EuclideanSpace.single i 1) f

theorem di_comm {d : ℕ} (i j : Fin d) (f : SmoothField d) : di i (di j f) = di j (di i f) :=
  dvec_comm (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) f

/-- Iterated time derivative obeys the Leibniz rule. -/
theorem dt_pow_mul {d : ℕ} (k : ℕ) (f g : SmoothField d) :
    ((dt ^ k) (f * g)) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • (((dt ^ j) f) * ((dt ^ (k - j)) g)) := by
  induction k with
  | zero =>
    simp [one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp_rw [map_smul, dt_mul, smul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ x ∈ Finset.range (k + 1),
            (Nat.choose k x : ℂ) • (dt ((dt ^ x) f) * ((dt ^ (k - x)) g)) =
          ∑ x ∈ Finset.range (k + 1),
            (Nat.choose k x : ℂ) • ((dt ^ (x + 1)) f * (dt ^ (k - x)) g) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [pow_succ' (dt : SmoothField d →ₗ[ℂ] SmoothField d) x, mul_apply_eq_comp]
    have h2 :
        ∑ x ∈ Finset.range (k + 1),
            (Nat.choose k x : ℂ) • ((dt ^ x) f * dt ((dt ^ (k - x)) g)) =
          ∑ x ∈ Finset.range (k + 1),
            (Nat.choose k x : ℂ) • ((dt ^ x) f * (dt ^ (k + 1 - x)) g) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxle : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        rw [show k + 1 - x = (k - x) + 1 by omega,
          pow_succ' (dt : SmoothField d →ₗ[ℂ] SmoothField d) (k - x), mul_apply_eq_comp]
    rw [h1, h2]
    rw [Finset.sum_range_succ
      (fun x ↦ (Nat.choose k x : ℂ) • ((dt ^ (x + 1)) f * (dt ^ (k - x)) g)) k]
    rw [Finset.sum_range_succ'
      (fun x ↦ (Nat.choose k x : ℂ) • ((dt ^ x) f * (dt ^ (k + 1 - x)) g)) k]
    rw [Finset.sum_range_succ'
      (fun j ↦ (Nat.choose (k + 1) j : ℂ) • ((dt ^ j) f * (dt ^ (k + 1 - j)) g)) (k + 1)]
    rw [Finset.sum_range_succ
      (fun j ↦
        (Nat.choose (k + 1) (j + 1) : ℂ) • ((dt ^ (j + 1)) f * (dt ^ (k + 1 - (j + 1))) g)) k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, pow_zero,
      one_apply_eq_self, Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ]
    have hsum :
        (∑ x ∈ Finset.range k,
            (Nat.choose k x : ℂ) • ((dt ^ (x + 1)) f * (dt ^ (k - x)) g)) +
          ∑ x ∈ Finset.range k,
            (Nat.choose k (x + 1) : ℂ) • ((dt ^ (x + 1)) f * (dt ^ (k - x)) g) =
          ∑ x ∈ Finset.range k,
            (Nat.choose (k + 1) (x + 1) : ℂ) • ((dt ^ (x + 1)) f * (dt ^ (k - x)) g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, Nat.choose_succ_succ k j]
      push_cast
      rw [add_comm (Nat.choose k j : ℂ)]
    rw [← hsum]
    abel

/-- Spacetime integral of the total time derivative of a Schwartz field vanishes identically. -/
theorem integral_dt_schwartz {d : ℕ} (f : SchwartzMap (Spacetime d) ℂ) :
    ∫ p : Spacetime d, dt (SmoothField.ofSchwartz f) p = 0 := by
  let g : SchwartzMap (Spacetime d) ℂ :=
    LineDeriv.lineDerivOp ((1, 0) : Spacetime d) f
  have hfg : ∀ p : Spacetime d, dt (SmoothField.ofSchwartz f) p = g p := by
    intro p
    rw [dt_apply, SmoothField.coe_ofSchwartz]
    exact (SchwartzMap.lineDerivOp_apply_eq_fderiv ((1, 0) : Spacetime d) f p).symm
  simp_rw [hfg]
  have hint_g : Integrable (fun p : Spacetime d ↦ g p) (volume.prod volume) := g.integrable
  have hint_f : Integrable (fun p : Spacetime d ↦ f p) (volume.prod volume) := f.integrable
  have hslice_g := (integrable_prod_iff' hint_g.aestronglyMeasurable).mp hint_g
  have hslice_f := (integrable_prod_iff' hint_f.aestronglyMeasurable).mp hint_f
  have hvol : (volume : Measure (Spacetime d)) = volume.prod volume := rfl
  rw [hvol, integral_prod_symm _ hint_g]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hslice_g.1, hslice_f.1] with x hgx hfx
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t : ℝ ↦ f (t, x))
    (f' := fun t : ℝ ↦ g (t, x)) ?_ hgx hfx
  intro t
  have hdiff : HasFDerivAt (fun p : Spacetime d ↦ f p)
      (fderiv ℝ (fun p ↦ f p) (t, x)) (t, x) :=
    (f.differentiableAt).hasFDerivAt
  have hin : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hcomp := hdiff.comp_hasDerivAt t hin
  refine hcomp.congr_deriv ?_
  symm
  rw [← hfg, dt_apply, SmoothField.coe_ofSchwartz]

end SmoothFieldLemmas

end

section TemporalDecay

open Filter
open scoped Topology

@[expose] public section

/-- A smooth field decays to `0` as `|t| → ∞` along with all its spacetime directional
derivatives. -/
def SmoothField.IsTimeVanishing {d : ℕ} (u : SmoothField d) : Prop :=
  ∀ (vs : List (Spacetime d)) (x : EuclideanSpace ℝ (Fin d)),
    Tendsto (fun t : ℝ ↦ (vs.foldr (fun v f ↦ dvec v f) u) (t, x)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (vs.foldr (fun v f ↦ dvec v f) u) (t, x)) atBot (𝓝 0)

/-- A smooth field decomposes into a time-independent smooth field (`dt c = 0`) plus a
time-vanishing field. -/
def SmoothField.IsAsymptoticallyStatic {d : ℕ} (u : SmoothField d) : Prop :=
  ∃ c : SmoothField d, dt c = 0 ∧ (u - c).IsTimeVanishing

/-- Non-zero smooth Gaussian-in-time test field $e^{-t^2}$. -/
noncomputable def gaussianTime (d : ℕ) : SmoothField d :=
  ⟨fun p ↦ ((Real.exp (-(p.1 ^ 2)) : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_fst.pow 2).neg)⟩

end

public section

@[simp]
theorem gaussianTime_apply {d : ℕ} (p : Spacetime d) :
    gaussianTime d p = ((Real.exp (-(p.1 ^ 2)) : ℝ) : ℂ) := rfl

private theorem dvec_foldr_zero {d : ℕ} (vs : List (Spacetime d)) :
    vs.foldr (fun v f ↦ dvec v f) (0 : SmoothField d) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

private theorem dvec_foldr_add {d : ℕ} (vs : List (Spacetime d)) (f g : SmoothField d) :
    vs.foldr (fun v h ↦ dvec v h) (f + g) =
      vs.foldr (fun v h ↦ dvec v h) f + vs.foldr (fun v h ↦ dvec v h) g := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih, map_add]

private theorem dvec_foldr_neg {d : ℕ} (vs : List (Spacetime d)) (f : SmoothField d) :
    vs.foldr (fun v h ↦ dvec v h) (-f) = -(vs.foldr (fun v h ↦ dvec v h) f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih, map_neg]

private theorem dvec_foldr_sub {d : ℕ} (vs : List (Spacetime d)) (f g : SmoothField d) :
    vs.foldr (fun v h ↦ dvec v h) (f - g) =
      vs.foldr (fun v h ↦ dvec v h) f - vs.foldr (fun v h ↦ dvec v h) g := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih, map_sub]

private theorem dvec_foldr_smul {d : ℕ} (vs : List (Spacetime d)) (c : ℂ) (f : SmoothField d) :
    vs.foldr (fun v h ↦ dvec v h) (c • f) = c • vs.foldr (fun v h ↦ dvec v h) f := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih, map_smul]

theorem dt_dvec_foldr_eq_zero {d : ℕ} (vs : List (Spacetime d)) {c : SmoothField d}
    (hc : dt c = 0) : dt (vs.foldr (fun v h ↦ dvec v h) c) = 0 := by
  induction vs with
  | nil => exact hc
  | cons v vs ih =>
    change dt (dvec v (vs.foldr (fun v h ↦ dvec v h) c)) = 0
    rw [dt_def, dvec_comm, ← dt_def, ih, map_zero]

private theorem hasDerivAt_timeSlice {d : ℕ} (f : SmoothField d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ f (s, x)) (dt f (t, x)) t := by
  have hdiff : DifferentiableAt ℝ (f : Spacetime d → ℂ) (t, x) :=
    (f.contDiff.differentiable (by simp)).differentiableAt
  have hin : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  rw [dt_apply]
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hin

theorem eq_zero_time_of_dt_eq_zero {d : ℕ} {c : SmoothField d} (hc : dt c = 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : c (t, x) = c (0, x) := by
  refine is_const_of_deriv_eq_zero (f := fun s : ℝ ↦ c (s, x))
    (fun s ↦ (hasDerivAt_timeSlice c s x).differentiableAt) ?_ t 0
  intro s
  have hd := (hasDerivAt_timeSlice c s x).deriv
  rw [hc, SmoothField.zero_apply] at hd
  exact hd

theorem SmoothField.IsTimeVanishing.tendsto_atTop {d : ℕ} {u : SmoothField d}
    (hu : u.IsTimeVanishing) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ u (t, x)) atTop (𝓝 0) :=
  (hu [] x).1

theorem SmoothField.IsTimeVanishing.tendsto_atBot {d : ℕ} {u : SmoothField d}
    (hu : u.IsTimeVanishing) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ u (t, x)) atBot (𝓝 0) :=
  (hu [] x).2

theorem isTimeVanishing_zero {d : ℕ} : (0 : SmoothField d).IsTimeVanishing := by
  intro vs x
  simp only [dvec_foldr_zero, SmoothField.zero_apply]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem isTimeVanishing_add {d : ℕ} {u v : SmoothField d}
    (hu : u.IsTimeVanishing) (hv : v.IsTimeVanishing) : (u + v).IsTimeVanishing := by
  intro vs x
  simp only [dvec_foldr_add, SmoothField.add_apply]
  exact ⟨by simpa using (hu vs x).1.add (hv vs x).1,
    by simpa using (hu vs x).2.add (hv vs x).2⟩

theorem isTimeVanishing_neg {d : ℕ} {u : SmoothField d}
    (hu : u.IsTimeVanishing) : (-u).IsTimeVanishing := by
  intro vs x
  simp only [dvec_foldr_neg, SmoothField.neg_apply]
  exact ⟨by simpa using (hu vs x).1.neg, by simpa using (hu vs x).2.neg⟩

theorem isTimeVanishing_sub {d : ℕ} {u v : SmoothField d}
    (hu : u.IsTimeVanishing) (hv : v.IsTimeVanishing) : (u - v).IsTimeVanishing := by
  intro vs x
  simp only [dvec_foldr_sub, SmoothField.sub_apply]
  exact ⟨by simpa using (hu vs x).1.sub (hv vs x).1,
    by simpa using (hu vs x).2.sub (hv vs x).2⟩

theorem isTimeVanishing_smul {d : ℕ} (c : ℂ) {u : SmoothField d}
    (hu : u.IsTimeVanishing) : (c • u).IsTimeVanishing := by
  intro vs x
  simp only [dvec_foldr_smul, SmoothField.smul_apply]
  exact ⟨by simpa using tendsto_const_nhds.mul (hu vs x).1,
    by simpa using tendsto_const_nhds.mul (hu vs x).2⟩

theorem isTimeVanishing_dvec {d : ℕ} (v : Spacetime d) {u : SmoothField d}
    (hu : u.IsTimeVanishing) : (dvec v u).IsTimeVanishing := by
  intro ws x
  simpa [List.foldr_append] using hu (ws ++ [v]) x

theorem isTimeVanishing_dt {d : ℕ} {u : SmoothField d}
    (hu : u.IsTimeVanishing) : (dt u).IsTimeVanishing :=
  isTimeVanishing_dvec (1, 0) hu

theorem isTimeVanishing_di {d : ℕ} (i : Fin d) {u : SmoothField d}
    (hu : u.IsTimeVanishing) : (di i u).IsTimeVanishing :=
  isTimeVanishing_dvec (0, EuclideanSpace.single i 1) hu

theorem isTimeVanishing_dt_pow {d : ℕ} (k : ℕ) {u : SmoothField d}
    (hu : u.IsTimeVanishing) : ((dt ^ k) u).IsTimeVanishing := by
  induction k with
  | zero => simpa [one_apply_eq_self] using hu
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact isTimeVanishing_dt ih

theorem isTimeVanishing_mul_of_dt_eq_zero {d : ℕ} {c u : SmoothField d}
    (hc : dt c = 0) (hu : u.IsTimeVanishing) : (c * u).IsTimeVanishing := by
  intro vs x
  induction vs using List.reverseRecOn generalizing c u with
  | nil =>
    simp only [List.foldr_nil, SmoothField.mul_apply]
    have hconst : ∀ t : ℝ, c (t, x) = c (0, x) := fun t ↦ eq_zero_time_of_dt_eq_zero hc t x
    simp_rw [hconst]
    exact ⟨by simpa using tendsto_const_nhds.mul (hu.tendsto_atTop x),
      by simpa using tendsto_const_nhds.mul (hu.tendsto_atBot x)⟩
  | append_singleton vs v ih =>
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, dvec_mul, dvec_foldr_add,
      SmoothField.add_apply]
    have hvc : dt (dvec v c) = 0 := by rw [dt_def, dvec_comm, ← dt_def, hc, map_zero]
    have h1 := ih hvc hu
    have h2 := ih hc (isTimeVanishing_dvec v hu)
    exact ⟨by simpa using h1.1.add h2.1, by simpa using h1.2.add h2.2⟩

theorem isTimeVanishing_mul {d : ℕ} {u v : SmoothField d}
    (hu : u.IsTimeVanishing) (hv : v.IsTimeVanishing) : (u * v).IsTimeVanishing := by
  intro vs x
  induction vs using List.reverseRecOn generalizing u v with
  | nil =>
    simp only [List.foldr_nil, SmoothField.mul_apply]
    exact ⟨by simpa using (hu.tendsto_atTop x).mul (hv.tendsto_atTop x),
      by simpa using (hu.tendsto_atBot x).mul (hv.tendsto_atBot x)⟩
  | append_singleton vs w ih =>
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, dvec_mul, dvec_foldr_add,
      SmoothField.add_apply]
    have h1 := ih (isTimeVanishing_dvec w hu) hv
    have h2 := ih hu (isTimeVanishing_dvec w hv)
    exact ⟨by simpa using h1.1.add h2.1, by simpa using h1.2.add h2.2⟩

theorem isTimeVanishing_ofSchwartz {d : ℕ} (f : SchwartzMap (Spacetime d) ℂ) :
    (SmoothField.ofSchwartz f).IsTimeVanishing := by
  have hfold : ∀ (vs : List (Spacetime d)) (g : SchwartzMap (Spacetime d) ℂ),
      ∃ h : SchwartzMap (Spacetime d) ℂ,
        vs.foldr (fun v u ↦ dvec v u) (SmoothField.ofSchwartz g) = SmoothField.ofSchwartz h := by
    intro vs g
    induction vs with
    | nil => exact ⟨g, rfl⟩
    | cons v vs ih =>
      rcases ih with ⟨h, hh⟩
      refine ⟨LineDeriv.lineDerivOp v h, ?_⟩
      change dvec v (vs.foldr (fun v u ↦ dvec v u) (SmoothField.ofSchwartz g)) = _
      rw [hh]
      ext p
      rw [SmoothField.toFun_eq_coe, dvec_apply, SmoothField.toFun_eq_coe,
        SmoothField.ofSchwartz_apply, SmoothField.coe_ofSchwartz]
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv v h p).symm
  have hdecay : ∀ (h : SchwartzMap (Spacetime d) ℂ) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ h (t, x)) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ h (t, x)) atBot (𝓝 0) := by
    intro h x
    obtain ⟨C, hC⟩ := h.decay' 1 0
    have hbound : ∀ t : ℝ, t ≠ 0 → ‖h (t, x)‖ ≤ C / |t| := by
      intro t ht
      have htpos : 0 < |t| := abs_pos.mpr ht
      have h1 := hC (t, x)
      rw [pow_one, norm_iteratedFDeriv_zero] at h1
      have hnt : |t| ≤ ‖(t, x)‖ := by simp
      have h2 : |t| * ‖h (t, x)‖ ≤ C :=
        (mul_le_mul_of_nonneg_right hnt (norm_nonneg _)).trans h1
      exact (le_div_iff₀' htpos).mpr h2
    have hzero : Tendsto (fun t : ℝ ↦ C / |t|) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_abs_atTop_atTop.comp tendsto_id)
    have hzero' : Tendsto (fun t : ℝ ↦ C / |t|) atBot (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_abs_atBot_atTop.comp tendsto_id)
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
      tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact hbound t ht.ne'
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero'
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      exact hbound t ht.ne
  intro vs x
  rcases hfold vs f with ⟨h, hh⟩
  rw [hh]
  simpa only [SmoothField.ofSchwartz_apply] using hdecay h x

private lemma contDiff_poly_eval (P : Polynomial ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

private noncomputable def gaussPolyField {d : ℕ} (P : Polynomial ℝ) : SmoothField d :=
  ⟨fun p ↦ ((P.eval p.1 * Real.exp (-(p.1 ^ 2)) : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_poly_eval P).comp contDiff_fst).mul
        (Real.contDiff_exp.comp (contDiff_fst.pow 2).neg))⟩

private theorem dvec_gaussPolyField {d : ℕ} (v : Spacetime d) (P : Polynomial ℝ) :
    dvec v (gaussPolyField P) =
      gaussPolyField (Polynomial.C v.1 * (P.derivative - 2 * Polynomial.X * P)) := by
  ext p
  have hP : HasDerivAt (fun t : ℝ ↦ P.eval t) (P.derivative.eval p.1) p.1 := P.hasDerivAt p.1
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
      (Real.exp (-(p.1 ^ 2)) * (-2 * p.1)) p.1 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * p.1) p.1 := by
      convert (hasDerivAt_pow 2 p.1).neg using 1
      ring
    simpa [mul_comm] using hinner.exp
  have hmul : HasDerivAt (fun t : ℝ ↦ P.eval t * Real.exp (-(t ^ 2)))
      ((P.derivative.eval p.1 - 2 * p.1 * P.eval p.1) * Real.exp (-(p.1 ^ 2))) p.1 := by
    convert hP.mul hexp using 1
    ring
  have hf : HasFDerivAt (fun q : Spacetime d ↦ ((P.eval q.1 * Real.exp (-(q.1 ^ 2)) : ℝ) : ℂ))
      ((Complex.ofRealCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((P.derivative.eval p.1 - 2 * p.1 * P.eval p.1) * Real.exp (-(p.1 ^ 2)))).comp
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))))) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p
      (hmul.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt)
  rw [SmoothField.toFun_eq_coe, dvec_apply]
  change fderiv ℝ (fun q : Spacetime d ↦ ((P.eval q.1 * Real.exp (-(q.1 ^ 2)) : ℝ) : ℂ)) p v = _
  rw [hf.fderiv]
  simp [gaussPolyField, mul_assoc]

theorem gaussianTime_isTimeVanishing {d : ℕ} : (gaussianTime d).IsTimeVanishing := by
  have hfold : ∀ (vs : List (Spacetime d)) (P : Polynomial ℝ),
      ∃ Q : Polynomial ℝ,
        vs.foldr (fun v f ↦ dvec v f) (gaussPolyField P) = gaussPolyField Q := by
    intro vs P
    induction vs with
    | nil => exact ⟨P, rfl⟩
    | cons v vs ih =>
      rcases ih with ⟨Q, hQ⟩
      refine ⟨Polynomial.C v.1 * (Q.derivative - 2 * Polynomial.X * Q), ?_⟩
      change dvec v (vs.foldr (fun v f ↦ dvec v f) (gaussPolyField P)) = _
      rw [hQ, dvec_gaussPolyField]
  have hpow : ∀ n : ℕ, Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-(t ^ 2))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-(t ^ 2))) atBot (𝓝 0) := by
    intro n
    have htop := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have hle : ∀ t : ℝ, 1 ≤ |t| → ‖t ^ n * Real.exp (-(t ^ 2))‖ ≤ |t| ^ n * Real.exp (-|t|) := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg t) n)
      nlinarith [sq_abs t]
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
      tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (htop.comp tendsto_abs_atTop_atTop)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact hle t (le_abs_self t |>.trans' ht)
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (htop.comp tendsto_abs_atBot_atTop)
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
      exact hle t (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hbase : gaussianTime d = gaussPolyField (1 : Polynomial ℝ) := by
    ext p; simp [gaussianTime, gaussPolyField]
  intro vs x
  rw [hbase]
  rcases hfold vs 1 with ⟨Q, hQ⟩
  rw [hQ]
  change Tendsto (fun t : ℝ ↦ ((Q.eval t * Real.exp (-(t ^ 2)) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ((Q.eval t * Real.exp (-(t ^ 2)) : ℝ) : ℂ)) atBot (𝓝 0)
  have hsum : ∀ (s : Finset ℕ) (l : Filter ℝ)
      (g : ℕ → ℝ → ℝ), (∀ k ∈ s, Tendsto (g k) l (𝓝 0)) →
        Tendsto (fun t : ℝ ↦ ∑ k ∈ s, g k t) l (𝓝 0) := by
    classical
    intro s l g hg
    induction s using Finset.induction with
    | empty => simp [tendsto_const_nhds]
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      simpa using (hg k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  have hreal : Tendsto (fun t : ℝ ↦ Q.eval t * Real.exp (-(t ^ 2))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Q.eval t * Real.exp (-(t ^ 2))) atBot (𝓝 0) := by
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine ⟨hsum _ _ _ fun k _ ↦ ?_, hsum _ _ _ fun k _ ↦ ?_⟩
    · simpa [mul_assoc] using tendsto_const_nhds.mul (hpow k).1
    · simpa [mul_assoc] using tendsto_const_nhds.mul (hpow k).2
  exact ⟨by simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal.1,
    by simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal.2⟩

theorem not_isTimeVanishing_one {d : ℕ} : ¬ (1 : SmoothField d).IsTimeVanishing := by
  intro h
  have ht := h.tendsto_atTop 0
  have h1 : (fun t : ℝ ↦ (1 : SmoothField d) (t, (0 : EuclideanSpace ℝ (Fin d)))) =
      fun _ ↦ (1 : ℂ) := rfl
  rw [h1] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem integral_eq_zero_of_dt_eq {d : ℕ} {h : SmoothField d} (hh : h.IsTimeVanishing)
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (fun t : ℝ ↦ dt h (t, x))) :
    ∫ t : ℝ, dt h (t, x) = 0 := by
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun t ↦ hasDerivAt_timeSlice h t x) hint (hh.tendsto_atBot x) (hh.tendsto_atTop x)

theorem dt_ne_one_of_isTimeVanishing {d : ℕ} {h : SmoothField d} (hh : h.IsTimeVanishing) :
    dt h ≠ 1 := by
  intro heq
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ h (s, 0) - (s : ℂ)) 0 t := by
    intro t
    have ht := (hasDerivAt_timeSlice h t 0).sub Complex.ofRealCLM.hasDerivAt
    exact ht.congr_deriv (by simp [heq])
  have hconst : ∀ t : ℝ, h (t, 0) - (t : ℂ) = h (0, 0) := fun t ↦ by
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have ht_eq : ∀ t : ℝ, h (t, 0) = h (0, 0) + (t : ℂ) := fun t ↦ by
    have := hconst t
    linear_combination this
  have hre : Tendsto (fun t : ℝ ↦ (h (t, 0)).re) atTop (𝓝 0) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hh.tendsto_atTop 0))
  have hre' : Tendsto (fun t : ℝ ↦ (h (0, 0)).re + t) atTop (𝓝 0) := by
    refine hre.congr fun t ↦ ?_
    simp [ht_eq t]
  have htop : Tendsto (fun t : ℝ ↦ (h (0, 0)).re + t) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 hre'

theorem dt_ne_gaussianTime_of_isTimeVanishing {d : ℕ} {h : SmoothField d}
    (hh : h.IsTimeVanishing) : dt h ≠ gaussianTime d := by
  intro heq
  have hint_r : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hint : Integrable (fun t : ℝ ↦ dt h (t, 0)) := by
    simp_rw [heq, gaussianTime_apply]
    exact Complex.ofRealCLM.integrable_comp hint_r
  have hz := integral_eq_zero_of_dt_eq hh hint
  have hg : ∫ t : ℝ, dt h (t, 0) = ((√Real.pi : ℝ) : ℂ) := by
    simp_rw [heq, gaussianTime_apply]
    change ∫ t : ℝ, Complex.ofRealCLM (Real.exp (-(t ^ 2))) = _
    rw [Complex.ofRealCLM.integral_comp_comm hint_r]
    have hgauss : ∫ t : ℝ, Real.exp (-(t ^ 2)) = √Real.pi := by
      simpa using integral_gaussian 1
    rw [hgauss]
    rfl
  rw [hg] at hz
  have hpi : √Real.pi = 0 := by exact_mod_cast hz
  exact Real.sqrt_ne_zero'.mpr Real.pi_pos hpi

theorem isAsymptoticallyStatic_of_isTimeVanishing {d : ℕ} {u : SmoothField d}
    (hu : u.IsTimeVanishing) : u.IsAsymptoticallyStatic :=
  ⟨0, map_zero dt, by simpa using hu⟩

theorem isAsymptoticallyStatic_of_dt_eq_zero {d : ℕ} {c : SmoothField d}
    (hc : dt c = 0) : c.IsAsymptoticallyStatic :=
  ⟨c, hc, by simpa using isTimeVanishing_zero⟩

theorem isAsymptoticallyStatic_zero {d : ℕ} :
    (0 : SmoothField d).IsAsymptoticallyStatic :=
  isAsymptoticallyStatic_of_dt_eq_zero (map_zero dt)

theorem isAsymptoticallyStatic_one {d : ℕ} :
    (1 : SmoothField d).IsAsymptoticallyStatic :=
  isAsymptoticallyStatic_of_dt_eq_zero dt_one

theorem isAsymptoticallyStatic_algebraMap {d : ℕ} (a : ℂ) :
    (algebraMap ℂ (SmoothField d) a).IsAsymptoticallyStatic :=
  isAsymptoticallyStatic_of_dt_eq_zero (dt_algebraMap a)

theorem isAsymptoticallyStatic_add {d : ℕ} {u v : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) (hv : v.IsAsymptoticallyStatic) :
    (u + v).IsAsymptoticallyStatic := by
  rcases hu with ⟨cu, hcu, hu'⟩
  rcases hv with ⟨cv, hcv, hv'⟩
  refine ⟨cu + cv, by rw [map_add, hcu, hcv, add_zero], ?_⟩
  rw [show u + v - (cu + cv) = (u - cu) + (v - cv) by abel]
  exact isTimeVanishing_add hu' hv'

theorem isAsymptoticallyStatic_neg {d : ℕ} {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : (-u).IsAsymptoticallyStatic := by
  rcases hu with ⟨cu, hcu, hu'⟩
  refine ⟨-cu, by rw [map_neg, hcu, neg_zero], ?_⟩
  rw [show -u - -cu = -(u - cu) by abel]
  exact isTimeVanishing_neg hu'

theorem isAsymptoticallyStatic_sub {d : ℕ} {u v : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) (hv : v.IsAsymptoticallyStatic) :
    (u - v).IsAsymptoticallyStatic := by
  rcases hu with ⟨cu, hcu, hu'⟩
  rcases hv with ⟨cv, hcv, hv'⟩
  refine ⟨cu - cv, by rw [map_sub, hcu, hcv, sub_zero], ?_⟩
  rw [show u - v - (cu - cv) = (u - cu) - (v - cv) by abel]
  exact isTimeVanishing_sub hu' hv'

theorem isAsymptoticallyStatic_smul {d : ℕ} (a : ℂ) {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : (a • u).IsAsymptoticallyStatic := by
  rcases hu with ⟨cu, hcu, hu'⟩
  refine ⟨a • cu, by rw [map_smul, hcu, smul_zero], ?_⟩
  rw [show a • u - a • cu = a • (u - cu) by rw [smul_sub]]
  exact isTimeVanishing_smul a hu'

theorem isAsymptoticallyStatic_mul {d : ℕ} {u v : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) (hv : v.IsAsymptoticallyStatic) :
    (u * v).IsAsymptoticallyStatic := by
  rcases hu with ⟨cu, hcu, hu'⟩
  rcases hv with ⟨cv, hcv, hv'⟩
  refine ⟨cu * cv, by rw [dt_mul, hcu, hcv, zero_mul, mul_zero, add_zero], ?_⟩
  have hdecomp : u * v - cu * cv = cu * (v - cv) + cv * (u - cu) + (u - cu) * (v - cv) := by
    ring
  rw [hdecomp]
  exact isTimeVanishing_add
    (isTimeVanishing_add (isTimeVanishing_mul_of_dt_eq_zero hcu hv')
      (isTimeVanishing_mul_of_dt_eq_zero hcv hu'))
    (isTimeVanishing_mul hu' hv')

theorem isAsymptoticallyStatic_pow {d : ℕ} (n : ℕ) {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : (u ^ n).IsAsymptoticallyStatic := by
  induction n with
  | zero => simpa using isAsymptoticallyStatic_one
  | succ n ih => rw [pow_succ]; exact isAsymptoticallyStatic_mul ih hu

theorem isAsymptoticallyStatic_dvec {d : ℕ} (v : Spacetime d) {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : (dvec v u).IsAsymptoticallyStatic := by
  rcases hu with ⟨cu, hcu, hu'⟩
  refine ⟨dvec v cu, by rw [dt_def, dvec_comm, ← dt_def, hcu, map_zero], ?_⟩
  rw [← map_sub]
  exact isTimeVanishing_dvec v hu'

theorem isAsymptoticallyStatic_di {d : ℕ} (i : Fin d) {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : (di i u).IsAsymptoticallyStatic :=
  isAsymptoticallyStatic_dvec (0, EuclideanSpace.single i 1) hu

theorem isAsymptoticallyStatic_dt_isTimeVanishing {d : ℕ} {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : (dt u).IsTimeVanishing := by
  rcases hu with ⟨cu, hcu, hu'⟩
  have h : dt u = dt (u - cu) := by rw [map_sub, hcu, sub_zero]
  rw [h]
  exact isTimeVanishing_dt hu'

theorem isAsymptoticallyStatic_dt {d : ℕ} {u : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) : (dt u).IsAsymptoticallyStatic :=
  isAsymptoticallyStatic_of_isTimeVanishing (isAsymptoticallyStatic_dt_isTimeVanishing hu)

theorem isAsymptoticallyStatic_mul_isTimeVanishing {d : ℕ} {u v : SmoothField d}
    (hu : u.IsAsymptoticallyStatic) (hv : v.IsTimeVanishing) : (u * v).IsTimeVanishing := by
  rcases hu with ⟨cu, hcu, hu'⟩
  rw [show u * v = cu * v + (u - cu) * v by ring]
  exact isTimeVanishing_add (isTimeVanishing_mul_of_dt_eq_zero hcu hv)
    (isTimeVanishing_mul hu' hv)

theorem isAsymptoticallyStatic_isTimeVanishing_mul {d : ℕ} {u v : SmoothField d}
    (hu : u.IsTimeVanishing) (hv : v.IsAsymptoticallyStatic) : (u * v).IsTimeVanishing := by
  rw [mul_comm]
  exact isAsymptoticallyStatic_mul_isTimeVanishing hv hu

end

end TemporalDecay

public section

theorem toRA_to12 {α : Type*} [CommRing α] [Module ℂ α] {ħ : ℂ} (hħ : ħ ≠ 0)
    (q : RAFieldPair α) : toRA ħ (to12 ħ q) = q := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [toRA_r, to12_leg1, to12_leg2]
    module
  · simp only [toRA_a, to12_leg1, to12_leg2, smul_add, smul_sub, smul_smul]
    rw [show ħ⁻¹ * ((1 / 2 : ℂ) * ħ) = 1 / 2 by field_simp]
    module

theorem to12_toRA {α : Type*} [CommRing α] [Module ℂ α] {ħ : ℂ} (hħ : ħ ≠ 0)
    (p : ContourPair α) : to12 ħ (toRA ħ p) = p := by
  refine ContourPair.ext ?_ ?_
  · simp only [to12_leg1, toRA_r, toRA_a, smul_add, smul_sub, smul_smul]
    rw [show (1 / 2 : ℂ) * ħ * ħ⁻¹ = 1 / 2 by field_simp]
    module
  · simp only [to12_leg2, toRA_r, toRA_a, smul_add, smul_sub, smul_smul]
    rw [show (1 / 2 : ℂ) * ħ * ħ⁻¹ = 1 / 2 by field_simp]
    module

theorem fieldBt_u1Transform {d : ℕ} (lam : RAFieldPair (SmoothField d)) (s : SKFields d) :
    fieldBt (u1Transform lam s) = fieldBt s := by
  refine RAFieldPair.ext ?_ ?_ <;>
    simp only [fieldBt_r, fieldBt_a, u1Transform, map_sub] <;> abel

theorem fieldBi_u1Transform {d : ℕ} (lam : RAFieldPair (SmoothField d)) (s : SKFields d)
    (i : Fin d) : fieldBi (u1Transform lam s) i = fieldBi s i := by
  refine RAFieldPair.ext ?_ ?_ <;>
    simp only [fieldBi_r, fieldBi_a, u1Transform, map_sub] <;> abel

theorem fieldBt_diagShift_of_dt_eq_zero {d : ℕ} {lam : SmoothField d} (hlam : dt lam = 0)
    (s : SKFields d) : fieldBt (diagShiftTransform lam s) = fieldBt s := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [fieldBt_r, diagShiftTransform, map_add, hlam, add_zero]
  · simp only [fieldBt_a, diagShiftTransform]

theorem fieldBi_diagShift {d : ℕ} (lam : SmoothField d) (s : SKFields d) (i : Fin d) :
    fieldBi (diagShiftTransform lam s) i =
      ⟨(fieldBi s i).r + di i lam, (fieldBi s i).a⟩ := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [fieldBi_r, diagShiftTransform, map_add]
    abel
  · simp only [fieldBi_a, diagShiftTransform]

theorem di_fieldBt_sub_electricField {d : ℕ} (s : SKFields d) (i : Fin d) :
    di i (fieldBt s).r - electricField s i = dt (fieldBi s i).r := by
  simp only [fieldBt_r, fieldBi_r, electricField, map_add, dt_di]
  abel

@[simp]
theorem freqD_zero (hb : ℂ) : freqD hb 0 = 1 := by
  simp [freqD_def]

@[simp]
theorem freqD_neg (hb ω : ℂ) : freqD hb (-ω) = freqD hb ω := by
  simp [freqD_def, mul_neg, neg_div]

theorem freqD_hb_zero (ω : ℂ) : freqD 0 ω = 1 := by
  simp [freqD_def]

theorem diffusiveDenom_mul_neg {d : ℕ} (D : ℂ) (p : FourMomentum d) :
    diffusiveDenom D p * diffusiveDenom D (-p) = diffusiveSymDenom D p := by
  simp only [diffusiveDenom_def, diffusiveSymDenom_def, Prod.fst_neg, Prod.snd_neg, norm_neg,
    Complex.ofReal_neg]
  linear_combination -((p.1 : ℂ) ^ 2) * Complex.I_sq

end

end Papers.arxiv_2601_22140
