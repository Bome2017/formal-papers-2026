module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Dimensional Multi-Species Vlasov–Ampère System and Non-Dimensionalization

Formalization of the dimensional multi-species Vlasov–Ampère equations, charge conservation
(both via Maxwell's equations and directly from the Vlasov PDE), reference scaling parameters,
non-dimensionalization, and the non-dimensional scaling equivalence from Section 2 of Gambo and
Rossmanith (`arXiv:2609.32206v1`).

## Main declarations

* `DimensionalParams`, `vecDiv`, `dimensionalTotalCharge`, `dimensionalTotalCurrent`,
  `IsDimensionalVlasovAmpere`, `dimensional_charge_conservation`,
  `dimensional_charge_conservation_of_vlasov`.
* `NonDimScaling`, `electronScaling`, `nonDimTime`, `nonDimPos`, `nonDimVel`, `nonDimMass`,
  `nonDimCharge`, `nonDimField`, `nonDimPDF`, `NonDimParams`, `nonDimTotalCharge`,
  `nonDimTotalCurrent`, `IsNonDimVlasovAmpere`, `isNonDimVlasovAmpere_of_dimensional`,
  `nonDim_charge_conservation`, `nonDim_charge_conservation_of_vlasov`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`,
  lines 256–331): `\eqref{Vlasov_eqn}`–`\eqref{ampere_eqn}` and
  `\eqref{eq:dimensionless_vars}`–`\eqref{eq:ampere-multid}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32206

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Dimensional Multi-Species Vlasov–Ampère System -/

section Dimensional

/-- Dimensional physical parameters for an `S`-species plasma: particle masses `m s > 0`,
particle charges `q s`, and vacuum permittivity `eps0 > 0`. -/
structure DimensionalParams (S : ℕ) where
  /-- Species particle masses $\tilde{m}_s$. -/
  m : Fin S → ℝ
  /-- Species particle charges $\tilde{q}_s$. -/
  q : Fin S → ℝ
  /-- Permittivity of free space $\tilde{\varepsilon}_0$. -/
  eps0 : ℝ
  /-- Positivity of every species mass. -/
  m_pos : ∀ s, 0 < m s
  /-- Positivity of the vacuum permittivity. -/
  eps0_pos : 0 < eps0

/-- Positivity implies nonzero species mass. -/
lemma DimensionalParams.m_ne_zero {S : ℕ} (p : DimensionalParams S) (s : Fin S) :
    p.m s ≠ 0 := (p.m_pos s).ne'

/-- Positivity implies nonzero vacuum permittivity. -/
lemma DimensionalParams.eps0_ne_zero {S : ℕ} (p : DimensionalParams S) :
    p.eps0 ≠ 0 := p.eps0_pos.ne'

/-- Spatial divergence $\nabla_x \cdot F(x) = \sum_i \partial_{x_i} F_i(x)$ on
$\mathbb{R}^d$. -/
def vecDiv {d : ℕ} (F : Ed(d) → Ed(d)) (x : Ed(d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `vecDiv`. -/
lemma vecDiv_def {d : ℕ} (F : Ed(d) → Ed(d)) :
    vecDiv F = fun x ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) :=
  rfl

/-- Pointwise evaluation of `vecDiv`. -/
@[simp, grind =]
lemma vecDiv_apply {d : ℕ} (F : Ed(d) → Ed(d)) (x : Ed(d)) :
    vecDiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := rfl

/-- Divergence of the zero vector field vanishes. -/
@[grind =]
lemma vecDiv_zero {d : ℕ} (x : Ed(d)) : vecDiv (0 : Ed(d) → Ed(d)) x = 0 := by
  simp [vecDiv_apply]

/-- Dimensional total charge density $\tilde{\sigma}(t, x) = \sum_s \tilde{q}_s \int
\tilde{f}_s(t, x, v)\,dv$. -/
def dimensionalTotalCharge {S d : ℕ} (p : DimensionalParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : ℝ :=
  ∑ s : Fin S, p.q s * ∫ v : Ed(d), f s t x v

/-- Definitional unfolding of `dimensionalTotalCharge`. -/
lemma dimensionalTotalCharge_def {S d : ℕ} (p : DimensionalParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) :
    dimensionalTotalCharge p f =
      fun t x ↦ ∑ s : Fin S, p.q s * ∫ v : Ed(d), f s t x v := rfl

/-- Pointwise evaluation of `dimensionalTotalCharge`. -/
@[simp, grind =]
lemma dimensionalTotalCharge_apply {S d : ℕ} (p : DimensionalParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    dimensionalTotalCharge p f t x = ∑ s : Fin S, p.q s * ∫ v : Ed(d), f s t x v := rfl

/-- Dimensional total current density $\tilde{J}(t, x) = \sum_s \tilde{q}_s \int v \,
\tilde{f}_s(t, x, v)\,dv$. -/
def dimensionalTotalCurrent {S d : ℕ} (p : DimensionalParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : Ed(d) :=
  ∑ s : Fin S, p.q s • ∫ v : Ed(d), f s t x v • v

/-- Definitional unfolding of `dimensionalTotalCurrent`. -/
lemma dimensionalTotalCurrent_def {S d : ℕ} (p : DimensionalParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) :
    dimensionalTotalCurrent p f =
      fun t x ↦ ∑ s : Fin S, p.q s • ∫ v : Ed(d), f s t x v • v := rfl

/-- Pointwise evaluation of `dimensionalTotalCurrent`. -/
@[simp, grind =]
lemma dimensionalTotalCurrent_apply {S d : ℕ} (p : DimensionalParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    dimensionalTotalCurrent p f t x = ∑ s : Fin S, p.q s • ∫ v : Ed(d), f s t x v • v := rfl

/-- Predicate expressing that `(E, f)` solves the dimensional `S`-species Vlasov–Ampère
system (Vlasov transport PDE, Gauss's law, and Ampère's law) in dimension `d`. -/
def IsDimensionalVlasovAmpere {S d : ℕ} (p : DimensionalParams S)
    (E : ℝ → Ed(d) → Ed(d)) (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) : Prop :=
  (∀ s t x v,
    deriv (fun τ ↦ f s τ x v) t +
      fderiv ℝ (fun y ↦ f s t y v) x v +
      fderiv ℝ (fun w ↦ f s t x w) v ((p.q s / p.m s) • E t x) = 0) ∧
  (∀ t x,
    (∑ i : Fin d, fderiv ℝ (fun y ↦ E t y i) x (EuclideanSpace.single i 1)) =
      dimensionalTotalCharge p f t x / p.eps0) ∧
  (∀ t x, p.eps0 • deriv (fun τ ↦ E τ x) t + dimensionalTotalCurrent p f t x = 0)

/-- Characterization of `IsDimensionalVlasovAmpere`. -/
@[simp, grind =]
lemma isDimensionalVlasovAmpere_iff {S d : ℕ} {p : DimensionalParams S}
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} :
    IsDimensionalVlasovAmpere p E f ↔
      (∀ s t x v,
        deriv (fun τ ↦ f s τ x v) t +
          fderiv ℝ (fun y ↦ f s t y v) x v +
          fderiv ℝ (fun w ↦ f s t x w) v ((p.q s / p.m s) • E t x) = 0) ∧
      (∀ t x,
        (∑ i : Fin d, fderiv ℝ (fun y ↦ E t y i) x (EuclideanSpace.single i 1)) =
          dimensionalTotalCharge p f t x / p.eps0) ∧
      (∀ t x, p.eps0 • deriv (fun τ ↦ E τ x) t + dimensionalTotalCurrent p f t x = 0) :=
  Iff.rfl

/-- Extract the Vlasov PDE from `IsDimensionalVlasovAmpere`. -/
lemma IsDimensionalVlasovAmpere.vlasov {S d : ℕ} {p : DimensionalParams S}
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (h : IsDimensionalVlasovAmpere p E f) :
    ∀ s t x v, deriv (fun τ ↦ f s τ x v) t + fderiv ℝ (fun y ↦ f s t y v) x v +
      fderiv ℝ (fun w ↦ f s t x w) v ((p.q s / p.m s) • E t x) = 0 := h.1

/-- Extract Gauss's law from `IsDimensionalVlasovAmpere`. -/
lemma IsDimensionalVlasovAmpere.gauss {S d : ℕ} {p : DimensionalParams S}
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (h : IsDimensionalVlasovAmpere p E f) :
    ∀ t x, (∑ i : Fin d, fderiv ℝ (fun y ↦ E t y i) x (EuclideanSpace.single i 1)) =
      dimensionalTotalCharge p f t x / p.eps0 := h.2.1

/-- Extract Ampère's law from `IsDimensionalVlasovAmpere`. -/
lemma IsDimensionalVlasovAmpere.ampere {S d : ℕ} {p : DimensionalParams S}
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (h : IsDimensionalVlasovAmpere p E f) :
    ∀ t x, p.eps0 • deriv (fun τ ↦ E τ x) t + dimensionalTotalCurrent p f t x = 0 := h.2.2

private lemma deriv_fderiv_comm_scalar {d : ℕ} {F : ℝ → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × Ed(d) ↦ F q.1 q.2) (t, x)) (w : Ed(d)) :
    deriv (fun τ ↦ fderiv ℝ (F τ) x w) t =
      fderiv ℝ (fun y ↦ deriv (fun τ ↦ F τ y) t) x w := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × Ed(d) ↦ F q.1 q.2) (t, x) := hF.of_le (by norm_num)
  have hnear : ∀ᶠ q in 𝓝 (t, x), DifferentiableAt ℝ (fun q : ℝ × Ed(d) ↦ F q.1 q.2) q :=
    (h1.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero
  have hslice_ev : (fun τ ↦ fderiv ℝ (F τ) x w) =ᶠ[𝓝 t]
      fun τ ↦ spatialFDeriv (𝕜 := ℝ) (fun q : ℝ × Ed(d) ↦ F q.1 q.2) x τ w := by
    have hnear_t : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (fun q : ℝ × Ed(d) ↦ F q.1 q.2) (τ, x) :=
      (Continuous.continuousAt (continuous_id.prodMk continuous_const) (x := t)).eventually hnear
    filter_upwards [hnear_t] with τ hτ
    exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L w)
      (fderiv_timeSlice (F := fun q : ℝ × Ed(d) ↦ F q.1 q.2) hτ)
  have htime_ev : (fun y ↦ deriv (fun τ ↦ F τ y) t) =ᶠ[𝓝 x]
      timeFDeriv (fun q : ℝ × Ed(d) ↦ F q.1 q.2) t :=
    h1.deriv_parameterCurve_eventuallyEq_timeFDeriv
  rw [hslice_ev.deriv_eq, htime_ev.fderiv_eq]
  have hFm : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × Ed(d) ↦ F q.1 q.2) (t, x) := by
    simpa using hF
  exact deriv_spatialFDeriv_apply (𝕜 := ℝ) (F := fun q : ℝ × Ed(d) ↦ F q.1 q.2) hFm

private lemma contDiffAt_proj_pair {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {d : ℕ} {n : WithTop ℕ∞} {E : ℝ → α → Ed(d)} {p : ℝ × α}
    (hE : ContDiffAt ℝ n (fun q : ℝ × α ↦ E q.1 q.2) p) (i : Fin d) :
    ContDiffAt ℝ n (fun q : ℝ × α ↦ E q.1 q.2 i) p :=
  let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
  L.contDiff.contDiffAt.comp p hE

private lemma deriv_apply_eq_deriv_proj {d : ℕ} {E : ℝ → Ed(d)} {t : ℝ}
    (hE : DifferentiableAt ℝ E t) (i : Fin d) :
    (deriv E t) i = deriv (fun τ ↦ E τ i) t := by
  let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
  exact (L.hasFDerivAt.comp_hasDerivAt t hE.hasDerivAt).deriv.symm

/-- **Charge conservation from Gauss's law and Ampère's law**: for a `C²` electric field
solving Gauss's law and Ampère's law, $\partial_t \tilde{\sigma} + \nabla_{\tilde{x}} \cdot
\tilde{J} = 0$. -/
theorem dimensional_charge_conservation {S d : ℕ} {p : DimensionalParams S}
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (hva : IsDimensionalVlasovAmpere p E f)
    (hE : ∀ t x, ContDiffAt ℝ 2 (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (t, x))
    (t : ℝ) (x : Ed(d)) :
    deriv (fun τ ↦ dimensionalTotalCharge p f τ x) t +
      vecDiv (dimensionalTotalCurrent p f t) x = 0 := by
  have heps : p.eps0 ≠ 0 := p.eps0_ne_zero
  have hσ : (fun τ ↦ dimensionalTotalCharge p f τ x) =
      fun τ ↦ p.eps0 * ∑ i : Fin d, fderiv ℝ (fun y ↦ E τ y i) x (EuclideanSpace.single i 1) := by
    funext τ
    rw [hva.gauss τ x, mul_div_cancel₀ _ heps]
  have hJ : ∀ y : Ed(d), ∀ i : Fin d,
      dimensionalTotalCurrent p f t y i = -p.eps0 * deriv (fun τ ↦ E τ y i) t := by
    intro y i
    have hamp := congrArg (fun v : Ed(d) ↦ v i) (hva.ampere t y)
    have hdiff_t : DifferentiableAt ℝ (fun τ ↦ E τ y) t := by
      have hd : HasDerivAt (fun τ ↦ (τ, y)) (1, (0 : Ed(d))) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact ((((hE t y).of_le (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd).differentiableAt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      deriv_apply_eq_deriv_proj hdiff_t i] at hamp
    linarith
  have hdiff_div_i : ∀ i : Fin d,
      DifferentiableAt ℝ (fun τ ↦ fderiv ℝ (fun y ↦ E τ y i) x (EuclideanSpace.single i 1)) t := by
    intro i
    have hFi : ContDiffAt ℝ 2 (fun q : ℝ × Ed(d) ↦ E q.1 q.2 i) (t, x) :=
      contDiffAt_proj_pair (hE t x) i
    have hnear : ∀ᶠ q in 𝓝 (t, x), DifferentiableAt ℝ (fun q : ℝ × Ed(d) ↦ E q.1 q.2 i) q :=
      ((hFi.of_le (by norm_num)).eventually (by simp)).mono fun _ hq ↦
        hq.differentiableAt one_ne_zero
    have hev : (fun τ ↦ fderiv ℝ (fun y ↦ E τ y i) x (EuclideanSpace.single i 1)) =ᶠ[𝓝 t]
        fun τ ↦ spatialFDeriv (𝕜 := ℝ) (fun q : ℝ × Ed(d) ↦ E q.1 q.2 i) x τ
          (EuclideanSpace.single i 1) := by
      have hnear_t : ∀ᶠ τ in 𝓝 t,
          DifferentiableAt ℝ (fun q : ℝ × Ed(d) ↦ E q.1 q.2 i) (τ, x) :=
        (Continuous.continuousAt (continuous_id.prodMk continuous_const) (x := t)).eventually
          hnear
      filter_upwards [hnear_t] with τ hτ
      exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        (fderiv_timeSlice (F := fun q : ℝ × Ed(d) ↦ E q.1 q.2 i) hτ)
    have hFim : ContDiffAt ℝ (minSmoothness ℝ 2)
        (fun q : ℝ × Ed(d) ↦ E q.1 q.2 i) (t, x) := by
      simpa using hFi
    exact (((hasDerivAt_spatialFDeriv (𝕜 := ℝ) hFim).clm_apply
      (hasDerivAt_const t (EuclideanSpace.single i 1))).differentiableAt).congr_of_eventuallyEq
      hev
  have hdiff_sum : DifferentiableAt ℝ
      (fun τ ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ E τ y i) x (EuclideanSpace.single i 1)) t :=
    DifferentiableAt.fun_sum fun i _ ↦ hdiff_div_i i
  rw [hσ, deriv_const_mul _ hdiff_sum, deriv_fun_sum fun i _ ↦ hdiff_div_i i, vecDiv_apply]
  have hsumJ : ∑ i : Fin d, fderiv ℝ (fun y ↦ dimensionalTotalCurrent p f t y i) x
        (EuclideanSpace.single i 1) =
      ∑ i : Fin d, (-p.eps0) *
        fderiv ℝ (fun y ↦ deriv (fun τ ↦ E τ y i) t) x (EuclideanSpace.single i 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hFi : ContDiffAt ℝ 2 (fun q : ℝ × Ed(d) ↦ E q.1 q.2 i) (t, x) :=
      contDiffAt_proj_pair (hE t x) i
    have hdt_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun τ ↦ E τ y i) t) x :=
      ((TauCeti.contDiffAt_deriv_slice_left (hFi.of_le (by norm_num))).differentiableAt
        one_ne_zero)
    rw [show (fun y ↦ dimensionalTotalCurrent p f t y i) =
        fun y ↦ (-p.eps0) * deriv (fun τ ↦ E τ y i) t from funext fun y ↦ hJ y i,
      fderiv_const_mul hdt_diff]
    simp
  rw [hsumJ]
  have hcomm : ∀ i : Fin d,
      deriv (fun τ ↦ fderiv ℝ (fun y ↦ E τ y i) x (EuclideanSpace.single i 1)) t =
        fderiv ℝ (fun y ↦ deriv (fun τ ↦ E τ y i) t) x (EuclideanSpace.single i 1) := fun i ↦
    deriv_fderiv_comm_scalar (contDiffAt_proj_pair (hE t x) i) (EuclideanSpace.single i 1)
  simp_rw [hcomm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

namespace Detail

/-- Time-slice differentiability of a jointly `C¹` phase-space distribution. -/
lemma diff_t_slice {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    (τ : ℝ) (x v : Ed(d)) : DifferentiableAt ℝ (fun τ' ↦ f τ' x v) τ :=
  (hf_cd.differentiable one_ne_zero).fun_comp
    (differentiable_id.prodMk (differentiable_const (x, v))) τ

/-- Spatial-slice differentiability of a jointly `C¹` phase-space distribution. -/
lemma diff_x_slice {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    (t : ℝ) (y v : Ed(d)) : DifferentiableAt ℝ (fun y' ↦ f t y' v) y :=
  (hf_cd.differentiable one_ne_zero).fun_comp
    ((differentiable_const t).prodMk (differentiable_id.prodMk (differentiable_const v))) y

/-- Velocity-slice differentiability of a jointly `C¹` phase-space distribution. -/
lemma diff_v_slice {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    (t : ℝ) (x v : Ed(d)) : DifferentiableAt ℝ (fun w ↦ f t x w) v :=
  (hf_cd.differentiable one_ne_zero).fun_comp
    ((differentiable_const t).prodMk ((differentiable_const x).prodMk differentiable_id)) v

/-- Continuity in velocity of the time derivative of a jointly `C¹` distribution. -/
lemma continuous_t_deriv {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d)) : Continuous (fun v : Ed(d) ↦ deriv (fun τ ↦ f τ x v) t) := by
  have heq : ∀ v : Ed(d), deriv (fun τ ↦ f τ x v) t =
      fderiv ℝ (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2) (t, x, v) (1, 0, 0) :=
    fun v ↦ by
      have hd : HasDerivAt (fun τ ↦ (τ, x, v)) (1, (0 : Ed(d)), (0 : Ed(d))) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, v))
      exact ((hf_cd.differentiable one_ne_zero (t, x, v)).hasFDerivAt.comp_hasDerivAt t hd).deriv
  simp_rw [heq]
  exact ((hf_cd.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).clm_apply continuous_const

/-- Continuity in velocity of the spatial gradient of a jointly `C¹` distribution. -/
lemma continuous_x_fderiv {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d)) : Continuous (fun v : Ed(d) ↦ fderiv ℝ (fun y ↦ f t y v) x) := by
  let K : Ed(d) →L[ℝ] ℝ × Ed(d) × Ed(d) :=
    (0 : Ed(d) →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ (Ed(d))).prod 0)
  have hfderiv_eq : ∀ v, fderiv ℝ (fun y ↦ f t y v) x =
      (fderiv ℝ (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2) (t, x, v)).comp K :=
    fun v ↦ by
      have hp : HasFDerivAt (fun y : Ed(d) ↦ (t, y, v)) K x :=
        (hasFDerivAt_const (E := Ed(d)) t x).prodMk
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (E := Ed(d)) v x))
      exact (((hf_cd.differentiable one_ne_zero) (t, x, v)).hasFDerivAt.comp x hp).fderiv
  simp_rw [hfderiv_eq]
  exact ((hf_cd.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).clm_comp continuous_const

/-- Continuity in velocity of a directional velocity derivative of a jointly `C¹` distribution. -/
lemma continuous_vel_deriv {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    (t : ℝ) (x w : Ed(d)) : Continuous (fun v : Ed(d) ↦ fderiv ℝ (fun u ↦ f t x u) v w) := by
  have heq : ∀ v : Ed(d), fderiv ℝ (fun u ↦ f t x u) v w =
      fderiv ℝ (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2) (t, x, v) (0, 0, w) := fun v ↦ by
    have hp : HasFDerivAt (fun u : Ed(d) ↦ (t, x, u))
        ((0 : Ed(d) →L[ℝ] ℝ).prod ((0 : Ed(d) →L[ℝ] Ed(d)).prod
          (ContinuousLinearMap.id ℝ (Ed(d))))) v :=
      (hasFDerivAt_const (E := Ed(d)) t v).prodMk
        ((hasFDerivAt_const (E := Ed(d)) x v).prodMk (hasFDerivAt_id v))
    have h1 := ((hf_cd.differentiable one_ne_zero (t, x, v)).hasFDerivAt.comp v hp).fderiv
    change fderiv ℝ (fun u ↦ f t x u) v = _ at h1
    rw [h1]
    simp
  simp_rw [heq]
  exact ((hf_cd.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).clm_apply continuous_const

/-- Differentiating a scalar velocity-moment integral in time under dominated bounds. -/
lemma hasDerivAt_velIntegral_of_dom {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : Ed(d) → ℝ} (hφ_cont : Continuous φ)
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    {t : ℝ} {x : Ed(d)} (hint : Integrable (fun v ↦ φ v * f t x v))
    {δ : ℝ} (hδ : 0 < δ) {b : Ed(d) → ℝ} (hb : Integrable b)
    (hdom : ∀ τ ∈ Metric.ball t δ, ∀ v, ‖φ v‖ * |deriv (fun τ' ↦ f τ' x v) τ| ≤ b v) :
    HasDerivAt (fun τ ↦ ∫ v : Ed(d), φ v * f τ x v)
      (∫ v : Ed(d), φ v * deriv (fun τ' ↦ f τ' x v) t) t := by
  have hmeas_F : ∀ τ, Continuous (fun v ↦ φ v * f τ x v) := fun τ ↦
    hφ_cont.mul ((hf_cd.continuous).comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id)))
  have hmeas_F' : Continuous (fun v ↦ φ v * deriv (fun τ' ↦ f τ' x v) t) :=
    hφ_cont.mul (continuous_t_deriv hf_cd t x)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ v ↦ φ v * f τ x v) (F' := fun τ v ↦ φ v * deriv (fun τ' ↦ f τ' x v) τ)
    (Metric.ball_mem_nhds t hδ)
    (Eventually.of_forall fun τ ↦ (hmeas_F τ).aestronglyMeasurable) hint
    hmeas_F'.aestronglyMeasurable ?_ hb ?_).2
  · refine ae_of_all _ fun v τ hτ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact hdom τ hτ v
  · refine ae_of_all _ fun v τ _ ↦ (diff_t_slice hf_cd τ x v).hasDerivAt.const_mul (φ v)

/-- Differentiating a scalar velocity-moment integral in space under dominated bounds. -/
lemma hasFDerivAt_velIntegral_of_dom {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : Ed(d) → ℝ} (hφ_cont : Continuous φ)
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    {t : ℝ} {x : Ed(d)} (hint : Integrable (fun v ↦ φ v * f t x v))
    {δ : ℝ} (hδ : 0 < δ) {b : Ed(d) → ℝ} (hb : Integrable b)
    (hdom : ∀ y ∈ Metric.ball x δ, ∀ v,
      ‖φ v‖ * ‖fderiv ℝ (fun y' ↦ f t y' v) y‖ ≤ b v) :
    HasFDerivAt (fun y ↦ ∫ v : Ed(d), φ v * f t y v)
      (∫ v : Ed(d), φ v • fderiv ℝ (fun y' ↦ f t y' v) x) x := by
  have hmeas_F : ∀ y, Continuous (fun v ↦ φ v * f t y v) := fun y ↦
    hφ_cont.mul ((hf_cd.continuous).comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id)))
  have hmeas_F' : Continuous (fun v ↦ φ v • fderiv ℝ (fun y' ↦ f t y' v) x) :=
    hφ_cont.smul (continuous_x_fderiv hf_cd t x)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y v ↦ φ v * f t y v) (F' := fun y v ↦ φ v • fderiv ℝ (fun y' ↦ f t y' v) y)
    (Metric.ball_mem_nhds x hδ)
    (Eventually.of_forall fun y ↦ (hmeas_F y).aestronglyMeasurable) hint
    hmeas_F'.aestronglyMeasurable ?_ hb ?_
  · refine ae_of_all _ fun v y hy ↦ ?_
    rw [norm_smul]
    exact hdom y hy v
  · refine ae_of_all _ fun v y _ ↦ (diff_x_slice hf_cd t y v).hasFDerivAt.const_mul (φ v)

/-- Local integrability in a neighborhood of `x` for vector-weighted velocity moments. -/
lemma integrable_near_vec_of_dom_x {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : Ed(d) → Ed(d)} (hφ_cont : Continuous φ)
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    {t : ℝ} {x : Ed(d)} (hint : Integrable (fun v ↦ f t x v • φ v))
    {δ : ℝ} (hδ : 0 < δ) {b : Ed(d) → ℝ} (hb : Integrable b)
    (hdom : ∀ y ∈ Metric.ball x δ, ∀ v, ‖φ v‖ * ‖fderiv ℝ (fun y' ↦ f t y' v) y‖ ≤ b v) :
    ∀ y ∈ Metric.ball x δ, Integrable (fun v ↦ f t y v • φ v) := by
  intro y hy
  have hmeas : AEStronglyMeasurable (fun v ↦ f t y v • φ v) volume :=
    ((hf_cd.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))).smul hφ_cont).aestronglyMeasurable
  refine integrable_of_norm_sub_le hmeas hint (hb.const_mul ‖y - x‖) (ae_of_all _ fun v ↦ ?_)
  have hlip := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z ↦ f t z v • φ v)
    (fun z _ ↦ (diff_x_slice hf_cd t z v).hasFDerivAt.smul_const (φ v) |>.differentiableAt)
    (fun z hz ↦ by
      rw [((diff_x_slice hf_cd t z v).hasFDerivAt.smul_const (φ v)).fderiv,
        ContinuousLinearMap.norm_smulRight_apply, mul_comm]
      exact hdom z hz v)
    (Metric.mem_ball_self hδ) hy
  rw [norm_sub_rev] at hlip
  simpa only [mul_comm (b v) ‖y - x‖] using hlip

/-- Spatial divergence of a vector-weighted velocity integral under dominated bounds. -/
lemma vecDiv_velIntegral_eq {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    {φ : Ed(d) → Ed(d)} (hφ_cont : Continuous φ)
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f q.1 q.2.1 q.2.2))
    {t : ℝ} {x : Ed(d)} (hvf_int : Integrable (fun v ↦ f t x v • φ v))
    {δ : ℝ} (hδ : 0 < δ) {b : Ed(d) → ℝ} (hb : Integrable b)
    (hdom : ∀ y ∈ Metric.ball x δ, ∀ v, ‖φ v‖ * ‖fderiv ℝ (fun y' ↦ f t y' v) y‖ ≤ b v) :
    vecDiv (fun y ↦ ∫ v : Ed(d), f t y v • φ v) x =
      ∫ v : Ed(d), fderiv ℝ (fun y' ↦ f t y' v) x (φ v) := by
  have hvf_near : ∀ᶠ y in 𝓝 x, Integrable (fun v ↦ f t y v • φ v) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x hδ)
      (integrable_near_vec_of_dom_x hφ_cont hf_cd hvf_int hδ hb hdom)
  have hcoord : ∀ i : Fin d,
      (fun y ↦ (∫ v : Ed(d), f t y v • φ v) i) =ᶠ[𝓝 x]
        fun y ↦ ∫ v : Ed(d), φ v i * f t y v := by
    intro i
    filter_upwards [hvf_near] with y hy
    let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
    simpa [L, mul_comm] using (L.integral_comp_comm hy).symm
  have hderiv_i : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ (∫ v : Ed(d), f t y v • φ v) i) x (EuclideanSpace.single i 1) =
        ∫ v : Ed(d), φ v i * fderiv ℝ (fun y' ↦ f t y' v) x (EuclideanSpace.single i 1) := by
    intro i
    let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
    have hint_i : Integrable (fun v ↦ φ v i * f t x v) := by
      simpa [L, mul_comm] using L.integrable_comp hvf_int
    have hφi_cont : Continuous fun v ↦ φ v i := L.continuous.comp hφ_cont
    have hfd := hasFDerivAt_velIntegral_of_dom hφi_cont hf_cd hint_i hδ hb
      (fun y hy v ↦ (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (φ v) i)
        (norm_nonneg _)).trans (hdom y hy v))
    rw [(hcoord i).fderiv_eq, hfd.fderiv]
    have hint_grad : Integrable (fun v ↦ φ v i • fderiv ℝ (fun y' ↦ f t y' v) x) :=
      hb.mono' (hφi_cont.smul (continuous_x_fderiv hf_cd t x)).aestronglyMeasurable
        (ae_of_all _ fun v ↦ by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (φ v) i) (norm_nonneg _)).trans
            (hdom x (Metric.mem_ball_self hδ) v))
    simpa [smul_eq_mul] using
      ContinuousLinearMap.integral_apply hint_grad (EuclideanSpace.single i 1)
  rw [vecDiv_apply]
  simp_rw [hderiv_i]
  have hint_term : ∀ i : Fin d,
      Integrable (fun v : Ed(d) ↦
        φ v i * fderiv ℝ (fun y' ↦ f t y' v) x (EuclideanSpace.single i 1)) := by
    intro i
    let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
    refine hb.mono'
      (((L.continuous.comp hφ_cont).mul
        ((continuous_x_fderiv hf_cd t x).clm_apply continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |φ v i| ≤ ‖φ v‖ := PiLp.norm_apply_le (φ v) i
        have h2 : ‖fderiv ℝ (fun y' ↦ f t y' v) x (EuclideanSpace.single i 1)‖ ≤
            ‖fderiv ℝ (fun y' ↦ f t y' v) x‖ := by
          refine ((fderiv ℝ (fun y' ↦ f t y' v) x).le_opNorm _).trans_eq ?_
          simp [PiLp.norm_single]
        exact (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans
          (hdom x (Metric.mem_ball_self hδ) v))
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hv : ∑ i : Fin d, φ v i • EuclideanSpace.single i (1 : ℝ) = φ v := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (φ v)
  dsimp only
  conv_rhs => rw [← hv, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

/-- Integration by parts in velocity for a directional derivative without boundary terms. -/
lemma integral_fderiv_vel_eq_zero {d : ℕ} {g : Ed(d) → ℝ}
    (hg_diff : ∀ v, DifferentiableAt ℝ g v) (hg_int : Integrable g)
    (w : Ed(d)) (hgw_int : Integrable (fun v ↦ fderiv ℝ g v w)) :
    ∫ v : Ed(d), fderiv ℝ g v w = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure (Ed(d))))
    (f := fun _ : Ed(d) ↦ (1 : ℝ)) (g := g) (v := w) (by simp)
    (by simpa using hgw_int) (by simpa using hg_int)
    (fun _ _ ↦ differentiableAt_const 1) (fun v _ ↦ hg_diff v)
  simpa using h

end Detail

/-- **Charge conservation from the Vlasov PDE**: for a `C¹` distribution `f` solving the Vlasov
equation with integrable moments and locally dominated `t, x`-derivatives,
$\partial_t \tilde{\sigma} + \nabla_{\tilde{x}} \cdot \tilde{J} = 0$. -/
theorem dimensional_charge_conservation_of_vlasov {S d : ℕ} {p : DimensionalParams S}
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (hva : IsDimensionalVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d))
    (hf_int : ∀ s, Integrable (fun v ↦ f s t x v))
    (hvf_int : ∀ s, Integrable (fun v ↦ f s t x v • v))
    (hfv_int : ∀ s, Integrable (fun v ↦ fderiv ℝ (fun w ↦ f s t x w) v (E t x)))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v, ‖v‖ * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v) :
    deriv (fun τ ↦ dimensionalTotalCharge p f τ x) t +
      vecDiv (dimensionalTotalCurrent p f t) x = 0 := by
  choose δt hδt bt hbt hdomt using hdom_t
  choose δx hδx bx hbx hdomx using hdom_x
  have hdt_s : ∀ s : Fin S, HasDerivAt (fun τ ↦ ∫ v : Ed(d), f s τ x v)
      (∫ v : Ed(d), deriv (fun τ' ↦ f s τ' x v) t) t := fun s ↦ by
    simpa using Detail.hasDerivAt_velIntegral_of_dom (φ := fun _ : Ed(d) ↦ (1 : ℝ))
      continuous_const (hf_cd s) (by simpa using hf_int s) (hδt s) (hbt s)
      (fun τ hτ v ↦ by simpa using hdomt s τ hτ v)
  have hdt_sum : deriv (fun τ ↦ dimensionalTotalCharge p f τ x) t =
      ∑ s : Fin S, p.q s * ∫ v : Ed(d), deriv (fun τ' ↦ f s τ' x v) t := by
    have hsum : HasDerivAt (fun τ ↦ dimensionalTotalCharge p f τ x)
        (∑ s : Fin S, p.q s * ∫ v : Ed(d), deriv (fun τ' ↦ f s τ' x v) t) t := by
      simp_rw [dimensionalTotalCharge_def]
      exact HasDerivAt.fun_sum fun s _ ↦ (hdt_s s).const_mul (p.q s)
    exact hsum.deriv
  have hvf_near : ∀ s : Fin S, ∀ᶠ y in 𝓝 x, Integrable (fun v ↦ f s t y v • v) := fun s ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (hδx s))
      (Detail.integrable_near_vec_of_dom_x continuous_id (hf_cd s) (hvf_int s) (hδx s) (hbx s)
        (hdomx s))
  have hdiv_s : ∀ s : Fin S,
      vecDiv (fun y ↦ ∫ v : Ed(d), f s t y v • v) x =
        ∫ v : Ed(d), fderiv ℝ (fun y' ↦ f s t y' v) x v := fun s ↦
    Detail.vecDiv_velIntegral_eq continuous_id (hf_cd s) (hvf_int s) (hδx s) (hbx s) (hdomx s)
  have hdiff_s : ∀ s : Fin S, ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ (∫ v : Ed(d), f s t y v • v) i) x := by
    intro s i
    let L : Ed(d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) i
    have hcoord : (fun y ↦ (∫ v : Ed(d), f s t y v • v) i) =ᶠ[𝓝 x]
        fun y ↦ ∫ v : Ed(d), v i * f s t y v := by
      filter_upwards [hvf_near s] with y hy
      simpa [L, mul_comm] using (L.integral_comp_comm hy).symm
    have hint_i : Integrable (fun v ↦ v i * f s t x v) := by
      simpa [L, mul_comm] using L.integrable_comp (hvf_int s)
    have hfd := Detail.hasFDerivAt_velIntegral_of_dom L.continuous (hf_cd s) hint_i (hδx s)
      (hbx s) (fun y hy v ↦ (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i)
        (norm_nonneg _)).trans (hdomx s y hy v))
    exact hfd.differentiableAt.congr_of_eventuallyEq hcoord
  have hdivJ : vecDiv (dimensionalTotalCurrent p f t) x =
      ∑ s : Fin S, p.q s * ∫ v : Ed(d), fderiv ℝ (fun y' ↦ f s t y' v) x v := by
    rw [vecDiv_apply]
    have hcoord_sum : ∀ i : Fin d,
        fderiv ℝ (fun y ↦ dimensionalTotalCurrent p f t y i) x (EuclideanSpace.single i 1) =
          ∑ s : Fin S, p.q s * fderiv ℝ (fun y ↦ (∫ v : Ed(d), f s t y v • v) i) x
            (EuclideanSpace.single i 1) := by
      intro i
      have hfun : (fun y ↦ dimensionalTotalCurrent p f t y i) =
          fun y ↦ ∑ s : Fin S, p.q s * (∫ v : Ed(d), f s t y v • v) i := by
        funext y
        simp [dimensionalTotalCurrent_apply]
      rw [hfun, fderiv_fun_sum fun s _ ↦ ((hdiff_s s i).const_mul (p.q s))]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [fderiv_const_mul (hdiff_s s i)]
      rfl
    simp_rw [hcoord_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    rw [← vecDiv_apply, hdiv_s s]
  rw [hdt_sum, hdivJ, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hint_t : Integrable (fun v ↦ deriv (fun τ' ↦ f s τ' x v) t) :=
    (hbt s).mono' (Detail.continuous_t_deriv (hf_cd s) t x).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        simpa [Real.norm_eq_abs] using hdomt s t (Metric.mem_ball_self (hδt s)) v)
  have hint_x : Integrable (fun v ↦ fderiv ℝ (fun y' ↦ f s t y' v) x v) :=
    (hbx s).mono'
      ((Detail.continuous_x_fderiv (hf_cd s) t x).clm_apply continuous_id).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs]
        exact ((fderiv ℝ (fun y' ↦ f s t y' v) x).le_opNorm v).trans
          (by rw [mul_comm]; exact hdomx s x (Metric.mem_ball_self (hδx s)) v))
  rw [← mul_add, ← integral_add hint_t hint_x]
  have hpde : ∀ v : Ed(d),
      deriv (fun τ' ↦ f s τ' x v) t + fderiv ℝ (fun y' ↦ f s t y' v) x v =
        -(p.q s / p.m s) * fderiv ℝ (fun w ↦ f s t x w) v (E t x) := fun v ↦ by
    have h1 := hva.vlasov s t x v
    rw [map_smul, smul_eq_mul] at h1
    linarith
  simp_rw [hpde, integral_const_mul]
  have hibp := Detail.integral_fderiv_vel_eq_zero (Detail.diff_v_slice (hf_cd s) t x) (hf_int s)
    (E t x) (hfv_int s)
  rw [hibp, mul_zero, mul_zero]

end Dimensional

/-! ### 2. Non-Dimensionalization -/

section NonDimensionalization

/-- Positive dimensional reference scaling parameters `(x0, v0, m0, q0, E0, eps0, n0, T0)`
defining the change to dimensionless variables. -/
structure NonDimScaling where
  /-- Reference length $\tilde{x}_0$. -/
  x0 : ℝ
  /-- Reference velocity $\tilde{v}_0$. -/
  v0 : ℝ
  /-- Reference mass $\tilde{m}_0$. -/
  m0 : ℝ
  /-- Reference charge $\tilde{q}_0$. -/
  q0 : ℝ
  /-- Reference electric field $\tilde{E}_0$. -/
  E0 : ℝ
  /-- Vacuum permittivity $\tilde{\varepsilon}_0$. -/
  eps0 : ℝ
  /-- Reference number density $\tilde{n}_0$. -/
  n0 : ℝ
  /-- Reference temperature $\tilde{T}_0$. -/
  T0 : ℝ
  /-- Positivity of reference length. -/
  x0_pos : 0 < x0
  /-- Positivity of reference velocity. -/
  v0_pos : 0 < v0
  /-- Positivity of reference mass. -/
  m0_pos : 0 < m0
  /-- Positivity of reference charge. -/
  q0_pos : 0 < q0
  /-- Positivity of reference electric field. -/
  E0_pos : 0 < E0
  /-- Positivity of permittivity. -/
  eps0_pos : 0 < eps0
  /-- Positivity of reference number density. -/
  n0_pos : 0 < n0
  /-- Positivity of reference temperature. -/
  T0_pos : 0 < T0

/-- Scaling consistency condition $\tilde{E}_0 = \tilde{m}_0 \tilde{v}_0^2 /
(\tilde{q}_0 \tilde{x}_0)$ equating the advective and acceleration time scales. -/
def NonDimScaling.IsConsistent (sc : NonDimScaling) : Prop :=
  sc.E0 = sc.m0 * sc.v0 ^ 2 / (sc.q0 * sc.x0)

/-- Characterization of `NonDimScaling.IsConsistent`. -/
@[simp, grind =]
lemma NonDimScaling.isConsistent_iff (sc : NonDimScaling) :
    sc.IsConsistent ↔ sc.E0 = sc.m0 * sc.v0 ^ 2 / (sc.q0 * sc.x0) := Iff.rfl

/-- Electron-anchored reference scaling from electron mass, elementary charge, initial electron
number density, initial electron temperature, vacuum permittivity, and Boltzmann constant. -/
def electronScaling (m_e q_e n_e T_e eps0 kB : ℝ) (hm : 0 < m_e) (hq : 0 < q_e)
    (hn : 0 < n_e) (hT : 0 < T_e) (heps : 0 < eps0) (hkB : 0 < kB) : NonDimScaling where
  x0 := Real.sqrt (eps0 * kB * T_e / (n_e * q_e ^ 2))
  v0 := Real.sqrt (kB * T_e / m_e)
  m0 := m_e
  q0 := q_e
  E0 := m_e * (Real.sqrt (kB * T_e / m_e)) ^ 2 /
    (q_e * Real.sqrt (eps0 * kB * T_e / (n_e * q_e ^ 2)))
  eps0 := eps0
  n0 := n_e
  T0 := T_e
  x0_pos := Real.sqrt_pos.mpr (by positivity)
  v0_pos := Real.sqrt_pos.mpr (by positivity)
  m0_pos := hm
  q0_pos := hq
  E0_pos := by positivity
  eps0_pos := heps
  n0_pos := hn
  T0_pos := hT

/-- The electron-anchored scaling is consistent. -/
theorem electronScaling_isConsistent (m_e q_e n_e T_e eps0 kB : ℝ) (hm : 0 < m_e) (hq : 0 < q_e)
    (hn : 0 < n_e) (hT : 0 < T_e) (heps : 0 < eps0) (hkB : 0 < kB) :
    (electronScaling m_e q_e n_e T_e eps0 kB hm hq hn hT heps hkB).IsConsistent := rfl

/-- Thermal-energy identity for the electron-anchored reference electric field:
$\tilde{E}_0 = \tilde{k}_B \tilde{T}_e / (\tilde{q}_e \tilde{x}_0)$. -/
theorem electronScaling_E0_eq_kB_mul_T_div (m_e q_e n_e T_e eps0 kB : ℝ) (hm : 0 < m_e)
    (hq : 0 < q_e) (hn : 0 < n_e) (hT : 0 < T_e) (heps : 0 < eps0) (hkB : 0 < kB) :
    let sc := electronScaling m_e q_e n_e T_e eps0 kB hm hq hn hT heps hkB
    sc.E0 = kB * T_e / (q_e * sc.x0) := by
  dsimp [electronScaling]
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne']

/-- Debye-length scaling identity $\tilde{\varepsilon}_0 \tilde{E}_0 /
(\tilde{q}_e \tilde{x}_0) = \tilde{n}_e$. -/
theorem electronScaling_eps0_mul_E0_div_q0_x0_eq_n0 (m_e q_e n_e T_e eps0 kB : ℝ) (hm : 0 < m_e)
    (hq : 0 < q_e) (hn : 0 < n_e) (hT : 0 < T_e) (heps : 0 < eps0) (hkB : 0 < kB) :
    let sc := electronScaling m_e q_e n_e T_e eps0 kB hm hq hn hT heps hkB
    sc.eps0 * sc.E0 / (sc.q0 * sc.x0) = sc.n0 := by
  dsimp [electronScaling]
  have hx : Real.sqrt (eps0 * kB * T_e / (n_e * q_e ^ 2)) ^ 2 =
      eps0 * kB * T_e / (n_e * q_e ^ 2) := Real.sq_sqrt (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne']
  have hne : Real.sqrt (eps0 * kB * T_e / (n_e * q_e ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  calc eps0 * (kB * T_e / (q_e * Real.sqrt (eps0 * kB * T_e / (n_e * q_e ^ 2)))) /
        (q_e * Real.sqrt (eps0 * kB * T_e / (n_e * q_e ^ 2)))
      = eps0 * kB * T_e / (q_e ^ 2 * Real.sqrt (eps0 * kB * T_e / (n_e * q_e ^ 2)) ^ 2) := by
        field_simp
    _ = eps0 * kB * T_e / (q_e ^ 2 * (eps0 * kB * T_e / (n_e * q_e ^ 2))) := by rw [hx]
    _ = n_e := by field_simp

/-- Dimensionless time $t = (\tilde{v}_0 / \tilde{x}_0) \tilde{t}$. -/
def nonDimTime (sc : NonDimScaling) (tDim : ℝ) : ℝ := (sc.v0 / sc.x0) * tDim

/-- Definitional unfolding of `nonDimTime`. -/
lemma nonDimTime_def (sc : NonDimScaling) :
    nonDimTime sc = fun tDim ↦ (sc.v0 / sc.x0) * tDim := rfl

/-- Pointwise evaluation of `nonDimTime`. -/
@[simp, grind =]
lemma nonDimTime_apply (sc : NonDimScaling) (tDim : ℝ) :
    nonDimTime sc tDim = (sc.v0 / sc.x0) * tDim := rfl

/-- Dimensionless spatial coordinate $x = \tilde{x} / \tilde{x}_0$. -/
def nonDimPos {d : ℕ} (sc : NonDimScaling) (xDim : Ed(d)) : Ed(d) := sc.x0⁻¹ • xDim

/-- Definitional unfolding of `nonDimPos`. -/
lemma nonDimPos_def {d : ℕ} (sc : NonDimScaling) :
    nonDimPos (d := d) sc = fun xDim ↦ sc.x0⁻¹ • xDim := rfl

/-- Pointwise evaluation of `nonDimPos`. -/
@[simp, grind =]
lemma nonDimPos_apply {d : ℕ} (sc : NonDimScaling) (xDim : Ed(d)) :
    nonDimPos sc xDim = sc.x0⁻¹ • xDim := rfl

/-- Dimensionless velocity coordinate $v = \tilde{v} / \tilde{v}_0$. -/
def nonDimVel {d : ℕ} (sc : NonDimScaling) (vDim : Ed(d)) : Ed(d) := sc.v0⁻¹ • vDim

/-- Definitional unfolding of `nonDimVel`. -/
lemma nonDimVel_def {d : ℕ} (sc : NonDimScaling) :
    nonDimVel (d := d) sc = fun vDim ↦ sc.v0⁻¹ • vDim := rfl

/-- Pointwise evaluation of `nonDimVel`. -/
@[simp, grind =]
lemma nonDimVel_apply {d : ℕ} (sc : NonDimScaling) (vDim : Ed(d)) :
    nonDimVel sc vDim = sc.v0⁻¹ • vDim := rfl

/-- Dimensionless mass $m = \tilde{m} / \tilde{m}_0$. -/
def nonDimMass (sc : NonDimScaling) (mDim : ℝ) : ℝ := mDim / sc.m0

/-- Definitional unfolding of `nonDimMass`. -/
lemma nonDimMass_def (sc : NonDimScaling) : nonDimMass sc = fun mDim ↦ mDim / sc.m0 := rfl

/-- Pointwise evaluation of `nonDimMass`. -/
@[simp, grind =]
lemma nonDimMass_apply (sc : NonDimScaling) (mDim : ℝ) : nonDimMass sc mDim = mDim / sc.m0 := rfl

/-- Dimensionless charge $q = \tilde{q} / \tilde{q}_0$. -/
def nonDimCharge (sc : NonDimScaling) (qDim : ℝ) : ℝ := qDim / sc.q0

/-- Definitional unfolding of `nonDimCharge`. -/
lemma nonDimCharge_def (sc : NonDimScaling) : nonDimCharge sc = fun qDim ↦ qDim / sc.q0 := rfl

/-- Pointwise evaluation of `nonDimCharge`. -/
@[simp, grind =]
lemma nonDimCharge_apply (sc : NonDimScaling) (qDim : ℝ) :
    nonDimCharge sc qDim = qDim / sc.q0 := rfl

/-- Dimensionless electric field $E(t, x) = \tilde{E}(\tilde{t}, \tilde{x}) / \tilde{E}_0$. -/
def nonDimField {d : ℕ} (sc : NonDimScaling) (EDim : ℝ → Ed(d) → Ed(d)) (t : ℝ) (x : Ed(d)) :
    Ed(d) :=
  sc.E0⁻¹ • EDim ((sc.x0 / sc.v0) * t) (sc.x0 • x)

/-- Definitional unfolding of `nonDimField`. -/
lemma nonDimField_def {d : ℕ} (sc : NonDimScaling) (EDim : ℝ → Ed(d) → Ed(d)) :
    nonDimField sc EDim = fun t x ↦ sc.E0⁻¹ • EDim ((sc.x0 / sc.v0) * t) (sc.x0 • x) := rfl

/-- Pointwise evaluation of `nonDimField`. -/
@[simp, grind =]
lemma nonDimField_apply {d : ℕ} (sc : NonDimScaling) (EDim : ℝ → Ed(d) → Ed(d))
    (t : ℝ) (x : Ed(d)) :
    nonDimField sc EDim t x = sc.E0⁻¹ • EDim ((sc.x0 / sc.v0) * t) (sc.x0 • x) := rfl

/-- Dimensionless particle distribution function $f(t, x, v) =
(\tilde{q}_0 \tilde{x}_0 \tilde{v}_0^d / (\tilde{\varepsilon}_0 \tilde{E}_0))
\tilde{f}(\tilde{t}, \tilde{x}, \tilde{v})$. -/
def nonDimPDF (d : ℕ) (sc : NonDimScaling) (fDim : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x v : Ed(d)) : ℝ :=
  (sc.q0 * sc.x0 * sc.v0 ^ d / (sc.eps0 * sc.E0)) *
    fDim ((sc.x0 / sc.v0) * t) (sc.x0 • x) (sc.v0 • v)

/-- Definitional unfolding of `nonDimPDF`. -/
lemma nonDimPDF_def (d : ℕ) (sc : NonDimScaling) (fDim : ℝ → Ed(d) → Ed(d) → ℝ) :
    nonDimPDF d sc fDim = fun t x v ↦
      (sc.q0 * sc.x0 * sc.v0 ^ d / (sc.eps0 * sc.E0)) *
        fDim ((sc.x0 / sc.v0) * t) (sc.x0 • x) (sc.v0 • v) := rfl

/-- Pointwise evaluation of `nonDimPDF`. -/
@[simp, grind =]
lemma nonDimPDF_apply (d : ℕ) (sc : NonDimScaling) (fDim : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x v : Ed(d)) :
    nonDimPDF d sc fDim t x v =
      (sc.q0 * sc.x0 * sc.v0 ^ d / (sc.eps0 * sc.E0)) *
        fDim ((sc.x0 / sc.v0) * t) (sc.x0 • x) (sc.v0 • v) := rfl

/-- Inverse evaluation of `nonDimField` at `(nonDimTime sc tDim, nonDimPos sc xDim)`. -/
lemma nonDimField_nonDimTime_nonDimPos {d : ℕ} (sc : NonDimScaling) (EDim : ℝ → Ed(d) → Ed(d))
    (tDim : ℝ) (xDim : Ed(d)) :
    nonDimField sc EDim (nonDimTime sc tDim) (nonDimPos sc xDim) = sc.E0⁻¹ • EDim tDim xDim := by
  simp [nonDimField_apply, nonDimTime_apply, nonDimPos_apply, ← mul_assoc,
    show (sc.x0 / sc.v0) * (sc.v0 / sc.x0) = 1 by field_simp [sc.x0_pos.ne', sc.v0_pos.ne'],
    smul_smul, mul_inv_cancel₀ sc.x0_pos.ne']

/-- Inverse evaluation of `nonDimPDF` at
`(nonDimTime sc tDim, nonDimPos sc xDim, nonDimVel sc vDim)`. -/
lemma nonDimPDF_nonDimTime_nonDimPos_nonDimVel {d : ℕ} (sc : NonDimScaling)
    (fDim : ℝ → Ed(d) → Ed(d) → ℝ) (tDim : ℝ) (xDim vDim : Ed(d)) :
    nonDimPDF d sc fDim (nonDimTime sc tDim) (nonDimPos sc xDim) (nonDimVel sc vDim) =
      (sc.q0 * sc.x0 * sc.v0 ^ d / (sc.eps0 * sc.E0)) * fDim tDim xDim vDim := by
  simp [nonDimPDF_apply, nonDimTime_apply, nonDimPos_apply, nonDimVel_apply, ← mul_assoc,
    show (sc.x0 / sc.v0) * (sc.v0 / sc.x0) = 1 by field_simp [sc.x0_pos.ne', sc.v0_pos.ne'],
    smul_smul, mul_inv_cancel₀ sc.x0_pos.ne', mul_inv_cancel₀ sc.v0_pos.ne']

/-- Non-dimensional physical parameters for an `S`-species plasma: species masses `m s > 0`
and charges `q s`. -/
structure NonDimParams (S : ℕ) where
  /-- Dimensionless species masses $m_s$. -/
  m : Fin S → ℝ
  /-- Dimensionless species charges $q_s$. -/
  q : Fin S → ℝ
  /-- Positivity of every species mass. -/
  m_pos : ∀ s, 0 < m s

/-- Positivity implies nonzero dimensionless species mass. -/
lemma NonDimParams.m_ne_zero {S : ℕ} (p : NonDimParams S) (s : Fin S) :
    p.m s ≠ 0 := (p.m_pos s).ne'

/-- Rescale dimensional plasma parameters to dimensionless ones via `sc`. -/
def nonDimParams {S : ℕ} (sc : NonDimScaling) (p : DimensionalParams S) : NonDimParams S where
  m := fun s ↦ nonDimMass sc (p.m s)
  q := fun s ↦ nonDimCharge sc (p.q s)
  m_pos := fun s ↦ div_pos (p.m_pos s) sc.m0_pos

/-- View dimensionless parameters as dimensional parameters with `eps0 = 1`. -/
def NonDimParams.toDimensionalParams {S : ℕ} (p : NonDimParams S) : DimensionalParams S where
  m := p.m
  q := p.q
  eps0 := 1
  m_pos := p.m_pos
  eps0_pos := one_pos

/-- Non-dimensional total charge density $\sigma(t, x) = \sum_s q_s \int f_s(t, x, v)\,dv$. -/
def nonDimTotalCharge {S d : ℕ} (p : NonDimParams S) (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) : ℝ :=
  ∑ s : Fin S, p.q s * ∫ v : Ed(d), f s t x v

/-- Definitional unfolding of `nonDimTotalCharge`. -/
lemma nonDimTotalCharge_def {S d : ℕ} (p : NonDimParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) :
    nonDimTotalCharge p f = fun t x ↦ ∑ s : Fin S, p.q s * ∫ v : Ed(d), f s t x v := rfl

/-- Pointwise evaluation of `nonDimTotalCharge`. -/
@[simp, grind =]
lemma nonDimTotalCharge_apply {S d : ℕ} (p : NonDimParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    nonDimTotalCharge p f t x = ∑ s : Fin S, p.q s * ∫ v : Ed(d), f s t x v := rfl

/-- Non-dimensional total current density $J(t, x) = \sum_s q_s \int v \, f_s(t, x, v)\,dv$. -/
def nonDimTotalCurrent {S d : ℕ} (p : NonDimParams S) (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) : Ed(d) :=
  ∑ s : Fin S, p.q s • ∫ v : Ed(d), f s t x v • v

/-- Definitional unfolding of `nonDimTotalCurrent`. -/
lemma nonDimTotalCurrent_def {S d : ℕ} (p : NonDimParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) :
    nonDimTotalCurrent p f = fun t x ↦ ∑ s : Fin S, p.q s • ∫ v : Ed(d), f s t x v • v := rfl

/-- Pointwise evaluation of `nonDimTotalCurrent`. -/
@[simp, grind =]
lemma nonDimTotalCurrent_apply {S d : ℕ} (p : NonDimParams S)
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    nonDimTotalCurrent p f t x = ∑ s : Fin S, p.q s • ∫ v : Ed(d), f s t x v • v := rfl

/-- Predicate expressing that `(E, f)` solves the non-dimensional multi-dimensional `S`-species
Vlasov–Ampère system. -/
def IsNonDimVlasovAmpere {S d : ℕ} (p : NonDimParams S) (E : ℝ → Ed(d) → Ed(d))
    (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) : Prop :=
  (∀ s t x v,
    deriv (fun τ ↦ f s τ x v) t +
      fderiv ℝ (fun y ↦ f s t y v) x v +
      fderiv ℝ (fun w ↦ f s t x w) v ((p.q s / p.m s) • E t x) = 0) ∧
  (∀ t x,
    (∑ i : Fin d, fderiv ℝ (fun y ↦ E t y i) x (EuclideanSpace.single i 1)) =
      nonDimTotalCharge p f t x) ∧
  (∀ t x, deriv (fun τ ↦ E τ x) t + nonDimTotalCurrent p f t x = 0)

/-- Characterization of `IsNonDimVlasovAmpere`. -/
@[simp, grind =]
lemma isNonDimVlasovAmpere_iff {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} :
    IsNonDimVlasovAmpere p E f ↔
      (∀ s t x v,
        deriv (fun τ ↦ f s τ x v) t +
          fderiv ℝ (fun y ↦ f s t y v) x v +
          fderiv ℝ (fun w ↦ f s t x w) v ((p.q s / p.m s) • E t x) = 0) ∧
      (∀ t x,
        (∑ i : Fin d, fderiv ℝ (fun y ↦ E t y i) x (EuclideanSpace.single i 1)) =
          nonDimTotalCharge p f t x) ∧
      (∀ t x, deriv (fun τ ↦ E τ x) t + nonDimTotalCurrent p f t x = 0) :=
  Iff.rfl

/-- Extract the Vlasov PDE from `IsNonDimVlasovAmpere`. -/
lemma IsNonDimVlasovAmpere.vlasov {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (h : IsNonDimVlasovAmpere p E f) :
    ∀ s t x v, deriv (fun τ ↦ f s τ x v) t + fderiv ℝ (fun y ↦ f s t y v) x v +
      fderiv ℝ (fun w ↦ f s t x w) v ((p.q s / p.m s) • E t x) = 0 := h.1

/-- Extract Gauss's law from `IsNonDimVlasovAmpere`. -/
lemma IsNonDimVlasovAmpere.gauss {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (h : IsNonDimVlasovAmpere p E f) :
    ∀ t x, (∑ i : Fin d, fderiv ℝ (fun y ↦ E t y i) x (EuclideanSpace.single i 1)) =
      nonDimTotalCharge p f t x := h.2.1

/-- Extract Ampère's law from `IsNonDimVlasovAmpere`. -/
lemma IsNonDimVlasovAmpere.ampere {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (h : IsNonDimVlasovAmpere p E f) :
    ∀ t x, deriv (fun τ ↦ E τ x) t + nonDimTotalCurrent p f t x = 0 := h.2.2

/-- Non-dimensional Vlasov–Ampère coincides with dimensional Vlasov–Ampère at `eps0 = 1`. -/
theorem isNonDimVlasovAmpere_iff_dimensional {S d : ℕ} (p : NonDimParams S)
    (E : ℝ → Ed(d) → Ed(d)) (f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ) :
    IsNonDimVlasovAmpere p E f ↔ IsDimensionalVlasovAmpere p.toDimensionalParams E f := by
  simp [IsNonDimVlasovAmpere, IsDimensionalVlasovAmpere, NonDimParams.toDimensionalParams,
    nonDimTotalCharge_apply, dimensionalTotalCharge_apply, nonDimTotalCurrent_apply,
    dimensionalTotalCurrent_apply]

/-- Non-dimensional charge conservation from Gauss's law and Ampère's law. -/
theorem nonDim_charge_conservation {S d : ℕ} {p : NonDimParams S} {E : ℝ → Ed(d) → Ed(d)}
    {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ} (hva : IsNonDimVlasovAmpere p E f)
    (hE : ∀ t x, ContDiffAt ℝ 2 (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (t, x))
    (t : ℝ) (x : Ed(d)) :
    deriv (fun τ ↦ nonDimTotalCharge p f τ x) t +
      vecDiv (nonDimTotalCurrent p f t) x = 0 :=
  dimensional_charge_conservation ((isNonDimVlasovAmpere_iff_dimensional p E f).mp hva) hE t x

/-- Non-dimensional charge conservation directly from the Vlasov PDE. -/
theorem nonDim_charge_conservation_of_vlasov {S d : ℕ} {p : NonDimParams S}
    {E : ℝ → Ed(d) → Ed(d)} {f : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (hva : IsNonDimVlasovAmpere p E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q : ℝ × Ed(d) × Ed(d) ↦ f s q.1 q.2.1 q.2.2))
    (t : ℝ) (x : Ed(d))
    (hf_int : ∀ s, Integrable (fun v ↦ f s t x v))
    (hvf_int : ∀ s, Integrable (fun v ↦ f s t x v • v))
    (hfv_int : ∀ s, Integrable (fun v ↦ fderiv ℝ (fun w ↦ f s t x w) v (E t x)))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ s, ∃ δ > (0 : ℝ), ∃ b : Ed(d) → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v, ‖v‖ * ‖fderiv ℝ (fun y' ↦ f s t y' v) y‖ ≤ b v) :
    deriv (fun τ ↦ nonDimTotalCharge p f τ x) t +
      vecDiv (nonDimTotalCurrent p f t) x = 0 :=
  dimensional_charge_conservation_of_vlasov
    ((isNonDimVlasovAmpere_iff_dimensional p E f).mp hva) hf_cd t x hf_int hvf_int hfv_int
    hdom_t hdom_x

/-- **Non-dimensionalization scaling theorem**: given a consistent reference scaling
(`sc.E0 = sc.m0 * sc.v0 ^ 2 / (sc.q0 * sc.x0)`) with `sc.eps0 = p.eps0`, rescaling any
solution `(EDim, fDim)` of the dimensional Vlasov–Ampère system yields an exact solution of the
non-dimensional Vlasov–Ampère system. -/
theorem isNonDimVlasovAmpere_of_dimensional {S d : ℕ} (sc : NonDimScaling)
    (hcons : sc.IsConsistent) {p : DimensionalParams S} (heps : sc.eps0 = p.eps0)
    {EDim : ℝ → Ed(d) → Ed(d)} {fDim : Fin S → ℝ → Ed(d) → Ed(d) → ℝ}
    (hva : IsDimensionalVlasovAmpere p EDim fDim) :
    IsNonDimVlasovAmpere (nonDimParams sc p) (nonDimField sc EDim)
      (fun s ↦ nonDimPDF d sc (fDim s)) := by
  let cf : ℝ := sc.q0 * sc.x0 * sc.v0 ^ d / (sc.eps0 * sc.E0)
  let at0 : ℝ := sc.x0 / sc.v0
  have hx0 : sc.x0 ≠ 0 := sc.x0_pos.ne'
  have hv0 : sc.v0 ≠ 0 := sc.v0_pos.ne'
  have hm0 : sc.m0 ≠ 0 := sc.m0_pos.ne'
  have hq0 : sc.q0 ≠ 0 := sc.q0_pos.ne'
  have hE0 : sc.E0 ≠ 0 := sc.E0_pos.ne'
  have heps0 : sc.eps0 ≠ 0 := sc.eps0_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro s t x v
    dsimp only [nonDimParams]
    have hdt : deriv (fun τ ↦ nonDimPDF d sc (fDim s) τ x v) t =
        cf * at0 * deriv (fun τDim ↦ fDim s τDim (sc.x0 • x) (sc.v0 • v)) (at0 * t) := by
      have h1 : (fun τ ↦ nonDimPDF d sc (fDim s) τ x v) =
          cf • fun τ ↦ fDim s (at0 * τ) (sc.x0 • x) (sc.v0 • v) := rfl
      rw [h1, show deriv (cf • fun τ ↦ fDim s (at0 * τ) (sc.x0 • x) (sc.v0 • v)) t =
          cf * deriv (fun τ ↦ fDim s (at0 * τ) (sc.x0 • x) (sc.v0 • v)) t from by
        rw [← fderiv_apply_one_eq_deriv, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
          fderiv_apply_one_eq_deriv, smul_eq_mul]]
      rw [deriv_comp_mul_left at0 (fun τDim ↦ fDim s τDim (sc.x0 • x) (sc.v0 • v)) t,
        smul_eq_mul]
      ring
    have hdx : fderiv ℝ (fun y ↦ nonDimPDF d sc (fDim s) t y v) x v =
        cf * at0 * fderiv ℝ (fun yDim ↦ fDim s (at0 * t) yDim (sc.v0 • v))
          (sc.x0 • x) (sc.v0 • v) := by
      have h1 : (fun y ↦ nonDimPDF d sc (fDim s) t y v) =
          cf • fun y ↦ fDim s (at0 * t) (sc.x0 • y) (sc.v0 • v) := rfl
      rw [h1, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
        fderiv_comp_smul (f := fun yDim ↦ fDim s (at0 * t) yDim (sc.v0 • v)) (c := sc.x0),
        smul_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [at0]
      calc cf * (sc.x0 * fderiv ℝ (fun yDim ↦ fDim s (sc.x0 / sc.v0 * t) yDim (sc.v0 • v))
            (sc.x0 • x) v)
          = cf * (sc.x0 / sc.v0) * (sc.v0 * fderiv ℝ (fun yDim ↦ fDim s (sc.x0 / sc.v0 * t) yDim
              (sc.v0 • v)) (sc.x0 • x) v) := by field_simp [hv0]
        _ = cf * at0 * fderiv ℝ (fun yDim ↦ fDim s (at0 * t) yDim (sc.v0 • v))
              (sc.x0 • x) (sc.v0 • v) := by
            rw [← smul_eq_mul (a := sc.v0), ← map_smul]
    have hdv : fderiv ℝ (fun w ↦ nonDimPDF d sc (fDim s) t x w) v
          ((nonDimCharge sc (p.q s) / nonDimMass sc (p.m s)) • nonDimField sc EDim t x) =
        cf * at0 * fderiv ℝ (fun wDim ↦ fDim s (at0 * t) (sc.x0 • x) wDim) (sc.v0 • v)
          ((p.q s / p.m s) • EDim (at0 * t) (sc.x0 • x)) := by
      have h1 : (fun w ↦ nonDimPDF d sc (fDim s) t x w) =
          cf • fun w ↦ fDim s (at0 * t) (sc.x0 • x) (sc.v0 • w) := rfl
      have hE_eq : (nonDimCharge sc (p.q s) / nonDimMass sc (p.m s)) • nonDimField sc EDim t x =
          (sc.m0 / (sc.q0 * sc.E0)) • ((p.q s / p.m s) • EDim (at0 * t) (sc.x0 • x)) := by
        simp only [nonDimCharge_apply, nonDimMass_apply, nonDimField_apply, smul_smul, at0]
        congr 1
        field_simp [hm0, hq0, hE0]
      rw [h1, hE_eq, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
        fderiv_comp_smul (f := fun wDim ↦ fDim s (at0 * t) (sc.x0 • x) wDim) (c := sc.v0),
        smul_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hfac : cf * (sc.v0 * (sc.m0 / (sc.q0 * sc.E0))) = cf * at0 := by
        rw [hcons]
        dsimp only [at0]
        field_simp [hx0, hv0, hm0, hq0]
      calc cf * (sc.v0 * (sc.m0 / (sc.q0 * sc.E0) *
              fderiv ℝ (fun wDim ↦ fDim s (at0 * t) (sc.x0 • x) wDim) (sc.v0 • v)
                ((p.q s / p.m s) • EDim (at0 * t) (sc.x0 • x))))
          = (cf * (sc.v0 * (sc.m0 / (sc.q0 * sc.E0)))) *
              fderiv ℝ (fun wDim ↦ fDim s (at0 * t) (sc.x0 • x) wDim) (sc.v0 • v)
                ((p.q s / p.m s) • EDim (at0 * t) (sc.x0 • x)) := by ring
        _ = cf * at0 * fderiv ℝ (fun wDim ↦ fDim s (at0 * t) (sc.x0 • x) wDim) (sc.v0 • v)
              ((p.q s / p.m s) • EDim (at0 * t) (sc.x0 • x)) := by rw [hfac]
    rw [hdt, hdx, hdv, ← mul_add, ← mul_add, hva.vlasov s (at0 * t) (sc.x0 • x) (sc.v0 • v),
      mul_zero]
  · intro t x
    have hdiv_i : ∀ i : Fin d,
        fderiv ℝ (fun y ↦ nonDimField sc EDim t y i) x (EuclideanSpace.single i 1) =
          (sc.x0 / sc.E0) * fderiv ℝ (fun yDim ↦ EDim (at0 * t) yDim i) (sc.x0 • x)
            (EuclideanSpace.single i 1) := by
      intro i
      have h1 : (fun y ↦ nonDimField sc EDim t y i) =
          sc.E0⁻¹ • fun y ↦ EDim (at0 * t) (sc.x0 • y) i := rfl
      rw [h1, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
        fderiv_comp_smul (f := fun yDim ↦ EDim (at0 * t) yDim i) (c := sc.x0),
        smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_eq_inv_mul,
        mul_comm sc.E0⁻¹ sc.x0]
    simp_rw [hdiv_i, ← Finset.mul_sum, hva.gauss (at0 * t) (sc.x0 • x), ← heps]
    rw [nonDimTotalCharge_apply, dimensionalTotalCharge_apply]
    dsimp only [nonDimParams]
    simp_rw [nonDimCharge_apply, nonDimPDF_apply, integral_const_mul]
    have hint_v : ∀ s : Fin S,
        ∫ v : Ed(d), fDim s (sc.x0 / sc.v0 * t) (sc.x0 • x) (sc.v0 • v) =
          (sc.v0 ^ d)⁻¹ * ∫ vDim : Ed(d), fDim s (at0 * t) (sc.x0 • x) vDim := fun s ↦ by
      have hcov := Measure.integral_comp_smul_of_nonneg (volume : Measure (Ed(d)))
        (fun vDim ↦ fDim s (at0 * t) (sc.x0 • x) vDim) sc.v0 (hR := sc.v0_pos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcov
      exact hcov
    simp_rw [hint_v]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [cf, at0]
    field_simp [hx0, hv0, hq0, hE0, heps0]
  · intro t x
    have hdt : deriv (fun τ ↦ nonDimField sc EDim τ x) t =
        (sc.x0 / (sc.v0 * sc.E0)) • deriv (fun τDim ↦ EDim τDim (sc.x0 • x)) (at0 * t) := by
      have h1 : (fun τ ↦ nonDimField sc EDim τ x) =
          sc.E0⁻¹ • fun τ ↦ EDim (at0 * τ) (sc.x0 • x) := rfl
      rw [h1, ← fderiv_apply_one_eq_deriv, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
        fderiv_apply_one_eq_deriv,
        deriv_comp_mul_left at0 (fun τDim ↦ EDim τDim (sc.x0 • x)) t, smul_smul]
      congr 1
      dsimp only [at0]
      field_simp [hv0, hE0]
    have hJ : nonDimTotalCurrent (nonDimParams sc p) (fun s ↦ nonDimPDF d sc (fDim s)) t x =
        (sc.x0 / (sc.eps0 * sc.v0 * sc.E0)) •
          dimensionalTotalCurrent p fDim (at0 * t) (sc.x0 • x) := by
      rw [nonDimTotalCurrent_apply, dimensionalTotalCurrent_apply]
      have hterm : ∀ s : Fin S,
          nonDimCharge sc (p.q s) • ∫ v : Ed(d), nonDimPDF d sc (fDim s) t x v • v =
            (sc.x0 / (sc.eps0 * sc.v0 * sc.E0)) •
              (p.q s • ∫ vDim : Ed(d), fDim s (at0 * t) (sc.x0 • x) vDim • vDim) := by
        intro s
        have hpull : (fun v : Ed(d) ↦ nonDimPDF d sc (fDim s) t x v • v) =
            fun v ↦ (cf * sc.v0⁻¹) •
              (fDim s (at0 * t) (sc.x0 • x) (sc.v0 • v) • (sc.v0 • v)) := by
          funext v
          simp only [nonDimPDF_apply, smul_smul]
          congr 1
          dsimp only [cf, at0]
          field_simp [hv0]
        rw [hpull, integral_smul]
        have hcov := Measure.integral_comp_smul_of_nonneg (volume : Measure (Ed(d)))
          (fun vDim ↦ fDim s (at0 * t) (sc.x0 • x) vDim • vDim) sc.v0 (hR := sc.v0_pos.le)
        rw [finrank_euclideanSpace_fin] at hcov
        rw [hcov, nonDimCharge_apply, smul_smul, smul_smul, smul_smul]
        congr 1
        dsimp only [cf]
        field_simp [hv0, hq0, heps0, hE0]
      simp_rw [nonDimParams, hterm, ← Finset.smul_sum]
    rw [hdt, hJ, show sc.x0 / (sc.v0 * sc.E0) =
        (sc.x0 / (sc.eps0 * sc.v0 * sc.E0)) * p.eps0 by rw [← heps]; field_simp [heps0],
      ← smul_smul, ← smul_add, hva.ampere (at0 * t) (sc.x0 • x), smul_zero]

end NonDimensionalization

end

end Papers.arxiv_2609_32206
